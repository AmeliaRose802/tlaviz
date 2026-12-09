"""Review mode: model-check an (often AI-generated) spec and judge whether its
checks are meaningful.  Deterministic: every statement is backed by a TLC run
or a SANY-based analysis, otherwise it is reported as unknown.

Runs (see :func:`run_review`):

1. **Main run** - TLC on the user's spec and model exactly as configured
   (invariants, properties, deadlock) with coverage.  Authoritative verdict.
2. **Exploration run** - a wrapper module (see :mod:`tlaviz.tlc_flatten`) whose
   next-state relation is the flattened, logically equivalent relation (one
   operator per action, so TLC's coverage counts each real action separately)
   plus one *probe* per invariant antecedent ``A``::

       TLAVIZ_Probe_i == (A) /\\ UNCHANGED <<all variables>>

   A probe only adds self-loops, so the set of reachable states is unchanged;
   TLC's coverage reports how many times each probe fired, i.e. whether ``A``
   is true in some reachable state.  Invariants, properties, deadlock, SYMMETRY
   and VIEW are not checked/applied here, so the run explores every reachable
   state of the model (CONSTANTS, CONSTRAINT, ACTION_CONSTRAINT kept).  Counts of
   zero are only reported when this run finished (exhaustive).
3. **Witness runs** - for each antecedent that can be true, TLC with
   ``INVARIANT ~(A)`` finds the shortest behavior reaching such a state.
"""

from __future__ import annotations

import os
import re
import threading
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import tlc as _tlc
from .results import TLCResult, TraceState
from .review_types import (
    ConjunctStatus,
    Finding,
    InductivenessResult,
    MutationResult,
    Prose,
    ReviewReport,
    TrustQuestion,
    VacuityResult,
)
from .tlc import TLCError

__all__ = ["run_review", "witness", "explain_violation"]

_SEVERITY_ORDER = {"error": 0, "warning": 1, "info": 2, "ok": 3}
_COVERAGE_INTERVAL = ["-coverage", "1"]  # minutes: partial counts survive a timeout


# ---------------------------------------------------------------------------- helpers


class _Ctx:
    """Everything derived from the spec/model once."""

    def __init__(self, spec_path: str, cfg_path: str | None):
        self.spec, self.cfg = _tlc._require_cfg(spec_path, cfg_path)
        self.sections = _tlc._cfg_sections(_tlc._read_text(self.cfg))
        self.ir = None
        self.ir_error: str | None = None
        try:
            from . import analyze

            self.ir = analyze.analyze(self.spec, self.cfg)
        except Exception as exc:  # the TLC runs still work without the analysis
            self.ir_error = str(exc)
        self.flat = _tlc._flat_behavior(self.spec, self.cfg, self.sections)

    @property
    def invariants(self) -> list[str]:
        return _tlc._cfg_names(_tlc._read_text(self.cfg), ("INVARIANT", "INVARIANTS"))

    @property
    def has_action_constraint(self) -> bool:
        return any(kw in ("ACTION_CONSTRAINT", "ACTION_CONSTRAINTS") for kw, _ in self.sections)

    def variables(self) -> list[str] | None:
        if self.ir is None:
            return None
        closure = {self.ir.root}
        todo = [self.ir.root]
        while todo:
            m = todo.pop()
            for src, dst, kind in self.ir.module_edges:
                if src == m and kind == "extends" and dst not in closure:
                    closure.add(dst)
                    todo.append(dst)
        names = sorted({v.name for m in self.ir.modules.values() if m.name in closure for v in m.variables})
        return names or None


_PROGRESS_RE = re.compile(
    r"Progress\((\d+)\) at .*?: ([\d,]+) states generated.*?, ([\d,]+) distinct states found.*?, "
    r"([\d,]+) states left on queue"
)


def _progress_relay(progress: Callable[[str], None], what: str) -> Callable[[str], None]:
    """on_output callback turning TLC's periodic progress lines into plain English."""

    def on_line(line: str) -> None:
        m = _PROGRESS_RE.search(line)
        if m:
            depth, _gen, distinct, queue = m.groups()
            progress(f"{what}: explored {distinct} states so far (depth {depth}, {queue} still to explore)…")

    return on_line


def _english():
    try:
        from . import english

        return english
    except Exception:
        return None


def _block(text: str) -> str:
    """Splice a (possibly multi-line, layout-sensitive) formula on its own lines."""
    return " (\n" + text + "\n )"


def _sort_findings(findings: list[Finding]) -> list[Finding]:
    return sorted(findings, key=lambda f: (_SEVERITY_ORDER.get(f.severity, 9), f.category, f.id))


def _plural(n: int, word: str) -> str:
    return f"{n:,} {word}" + ("" if n == 1 else "s")


def _strip_var(trace: list[TraceState], var: str) -> list[TraceState]:
    """Remove an auxiliary variable from a trace (values and verbatim text).  For
    ``TLAVIZ_args`` its value becomes the step's ``args``."""
    out = []
    for st in trace:
        values = {k: v for k, v in st.values.items() if k != var}
        raw = _tlc._strip_label_var(st.raw, var)
        args = st.args
        if var == _tlc.ARGS_VAR and var in st.values and st.index > 1 and st.kind == "state":
            a = _tlc.args_dict(st.values[var])
            args = [a] if a is not None else None
        out.append(
            TraceState(
                index=st.index,
                action=st.action,
                action_loc=st.action_loc,
                values=values,
                raw=raw,
                kind=st.kind,
                back_to=st.back_to,
                args=args,
            )
        )
    _tlc._fill_changed(out)
    return out


def _args_prelude(flat) -> tuple[str, str, bool]:
    """(VARIABLE declaration + relation definitions, extra Init conjunct, with_args)."""
    if flat.args_defs:
        return f"VARIABLE {_tlc.ARGS_VAR}\n" + flat.args_defs, f" /\\ {_tlc.ARGS_VAR} = <<>>", True
    return flat.defs, "", False


def _relabel_trace(trace: list[TraceState], labels: dict[str, str]) -> None:
    """Replace wrapper operator names (and their locations) by the action names."""
    for st in trace:
        if st.action is not None and st.action.startswith("TLAVIZ_"):
            st.action = labels.get(st.action, st.action)
            st.action_loc = None
        st.raw = re.sub(
            r"<(TLAVIZ_\w+) line \d+, col \d+ to line \d+, col \d+ of module \w+(?: \(\d+ \d+ \d+ \d+\))?>",
            lambda m: f"<{labels.get(m.group(1), m.group(1))}>",
            st.raw,
        )


# ---------------------------------------------------------------------------- witness


def witness(spec_path: str, cfg_path: str | None, action: str, *, timeout: float | None = 300) -> TLCResult:
    """Shortest behavior whose last step is an ``action`` step.

    The flattened next-state relation (see :mod:`tlaviz.tlc_flatten`) is extended
    with a history variable ``TLAVIZ_hit``: every step sets it to whether the step
    was taken by one of the disjuncts labelled ``action``.  TLC (one worker,
    breadth-first) then checks ``INVARIANT ~TLAVIZ_hit``; its counterexample is a
    shortest behavior ending with an ``action`` step.  Invariants, properties and
    deadlock checking of the model are disabled for this run; CONSTANTS,
    CONSTRAINT and ACTION_CONSTRAINT are kept.

    A step that changes no variable is only used as the example when the action
    can do nothing else (first search: steps that change something; second
    search, only if the first finds none: any step).

    Returns status ``ok`` with the trace, ``not_found`` if no reachable state
    allows the action (exhaustive search), or the TLC status (``timeout``,
    ``error`` ...) otherwise.
    """
    ctx = _Ctx(spec_path, cfg_path)
    deadline = None if timeout is None else time.monotonic() + timeout
    variables = ctx.variables()
    if variables:
        r = _witness(ctx, action, timeout, require_change=variables)
        if r.status != "not_found":
            return r
        timeout = None if deadline is None else max(1.0, deadline - time.monotonic())
        r2 = _witness(ctx, action, timeout)
        if r2.status == "ok":
            r2.summary = f"{action} can happen, but only as a step that changes nothing: shortest example has {_plural(len(r2.trace) - 1, 'step')}."
        return r2
    return _witness(ctx, action, timeout)


def _witness(
    ctx: _Ctx,
    action: str,
    timeout: float | None,
    cancel_event: threading.Event | None = None,
    require_change: list[str] | None = None,
) -> TLCResult:
    flat = ctx.flat
    if flat is None:
        msg = "Cannot isolate individual actions of this spec (its next-state relation could not be analysed)."
        return TLCResult(status="error", summary=msg, errors=[msg])
    targets = [a for a in flat.acts if flat.labels.get(a) == action]
    if not targets:
        known = sorted({flat.labels[a] for a in flat.acts})
        msg = f"Unknown action {action!r}; known actions: {', '.join(known)}."
        return TLCResult(status="error", summary=msg, errors=[msg])
    rel, args_init, with_args = _args_prelude(flat)
    body = "VARIABLE TLAVIZ_hit\n" + rel
    for act in flat.acts:
        hit = "FALSE"
        if act in targets:
            hit = f"~UNCHANGED <<{', '.join(require_change)}>>" if require_change else "TRUE"
        body += f"TLAVIZ_W_{act} == {act} /\\ TLAVIZ_hit' = {hit}\n"
    body += "TLAVIZ_WNext ==\n" + "\n".join(f"  \\/ TLAVIZ_W_{a}" for a in flat.acts) + "\n"
    body += f"TLAVIZ_HitInit == TLAVIZ_hit = FALSE{args_init}\nTLAVIZ_NotHit == ~TLAVIZ_hit\n"
    defs, cfg_lines = flat.behavior("TLAVIZ_WNext", extra_init="TLAVIZ_HitInit")
    body += defs
    cfg_text = _tlc._wrapper_cfg(ctx.sections, keep_behavior=False, extra=cfg_lines + "INVARIANT TLAVIZ_NotHit\n")
    result, _ = _tlc._run_wrapper(ctx.spec, body, cfg_text, timeout=timeout, dump=False, cancel_event=cancel_event)
    labels = dict(flat.labels)
    for act in flat.acts:
        labels[f"TLAVIZ_W_{act}"] = flat.labels[act]
    if result.status == "invariant_violated" and result.violated == "TLAVIZ_NotHit":
        trace = _strip_var(_strip_var(result.trace, "TLAVIZ_hit"), _tlc.ARGS_VAR)
        _relabel_trace(trace, labels)
        if not trace or trace[-1].action != action:
            result.status = "error"
            result.summary = "Internal check failed: the witness does not end with the requested action."
            result.errors.append(result.summary)
            return result
        result.trace = trace
        result.status = "ok"
        result.violated = None
        steps = len(trace) - 1
        result.summary = f"{action} can happen: shortest example has {_plural(steps, 'step')}."
        return result
    if result.status == "ok":
        result.status = "not_found"
        result.summary = (
            f"{action} can never happen: no reachable state of the checked model allows it "
            f"({_plural(result.stats.distinct or 0, 'state')} explored)."
        )
        return result
    _relabel_trace(result.trace, labels)
    result.trace = _strip_var(_strip_var(result.trace, "TLAVIZ_hit"), _tlc.ARGS_VAR)
    return result


# ---------------------------------------------------------------------------- explain_violation


def explain_violation(
    spec_path: str,
    cfg_path: str | None,
    invariant: str,
    values: dict,
    *,
    timeout: float | None = 60,
) -> list[ConjunctStatus]:
    """Evaluate each top-level conjunct of ``invariant`` in the state ``values``.

    A wrapper whose initial state is exactly ``values`` checks one invariant per
    conjunct, each printing ``<<"TLAVIZ_C", i, value>>`` with ``PrintT``.  A
    conjunct whose evaluation fails gets ``holds=None`` (TLC stops at the first
    failing one; the remaining conjuncts are evaluated in a further run)."""
    ctx = _Ctx(spec_path, cfg_path)
    return _explain(ctx, invariant, values, timeout)


def _explain(ctx: _Ctx, invariant: str, values: dict, timeout: float | None) -> list[ConjunctStatus]:
    eng = _english()
    conjuncts: list[tuple[str, Prose | None]] = []
    if eng is not None and ctx.ir is not None:
        try:
            conjuncts = [(t, p) for t, p in eng.invariant_conjuncts(ctx.ir, invariant)]
        except Exception:
            conjuncts = []
    if not conjuncts:
        conjuncts = [(invariant, None)]
    holds: dict[int, bool | None] = {}
    deadline = None if timeout is None else time.monotonic() + timeout
    todo = list(range(len(conjuncts)))
    while todo:
        remaining = None if deadline is None else max(1.0, deadline - time.monotonic())
        printed, status = _explain_run(ctx, conjuncts, todo, values, remaining)
        holds.update(printed)
        rest = [i for i in todo if i not in printed]
        if status == "ok" or not rest:
            break
        if status == "parse_error" and len(todo) > 1:
            # isolate the conjunct(s) SANY rejects: evaluate one at a time
            for i in rest:
                remaining = None if deadline is None else max(1.0, deadline - time.monotonic())
                one, _ = _explain_run(ctx, conjuncts, [i], values, remaining)
                holds.update(one)
            break
        if status in ("timeout", "cancelled"):
            break
        holds[rest[0]] = None  # evaluation failed on the first unprinted conjunct
        todo = rest[1:]
    return [ConjunctStatus(tla=t, prose=p, holds=holds.get(i)) for i, (t, p) in enumerate(conjuncts)]


def _explain_run(
    ctx: _Ctx, conjuncts: list[tuple[str, Prose | None]], idx: list[int], values: dict, timeout: float | None
) -> tuple[dict[int, bool | None], str]:
    try:
        state_defs, cfg_extra, extends = _tlc._state_definitions(values)
    except TLCError:
        return {}, "error"
    var_list = ", ".join(sorted(values))
    body = state_defs + f"TLAVIZ_Stay == UNCHANGED <<{var_list}>>\n"
    inv_names = []
    for i in idx:
        name = f"TLAVIZ_C_{i}"
        inv_names.append(name)
        body += f'{name} == TLAVIZ_TLC!PrintT(<<"TLAVIZ_C", {i},\n{_block(conjuncts[i][0])}\n >>)\n'
    cfg_text = _tlc._wrapper_cfg(
        ctx.sections,
        keep_behavior=False,
        constants_only=True,
        extra=cfg_extra + "INIT TLAVIZ_Start\nNEXT TLAVIZ_Stay\n" + "".join(f"INVARIANT {n}\n" for n in inv_names),
    )
    result, _ = _tlc._run_wrapper(ctx.spec, body, cfg_text, extends=extends, timeout=timeout, dump=False)
    printed: dict[int, bool | None] = {}
    for m in re.finditer(r'^<<"TLAVIZ_C", (\d+), (.*)>>\s*$', result.output, re.MULTILINE):
        i = int(m.group(1))
        if i in idx and i not in printed:
            v = m.group(2).strip()
            printed[i] = True if v == "TRUE" else False if v == "FALSE" else None
    return printed, result.status


# ---------------------------------------------------------------------------- run_review


def run_review(
    spec_path: str,
    cfg_path: str | None = None,
    *,
    timeout: float | None = 600,
    on_progress: Callable[[str], None] | None = None,
    cancel_event: threading.Event | None = None,
    workers: int | None = None,
    mutations: bool = True,
    proofs: bool = True,
) -> ReviewReport:
    """Model-check the spec and judge whether its checks mean anything.

    ``timeout`` bounds the whole review (seconds).  ``workers`` is the number of
    TLC worker threads.  By default the main (verdict) run uses a single worker:
    with one worker TLC's breadth-first search is deterministic and reports a
    shortest counterexample, so the same spec always yields the same story.  The
    coverage-only exploration run uses up to 4 workers (its totals do not depend
    on scheduling once it completes).

    Phases: (A) in parallel: main run, exploration run with probes, tlapm on the
    proof modules; (B) a bounded pool of independent TLC jobs: example traces for
    invariant conditions, inductiveness/CTI checks, mutation tests (only when the
    main run finished exhaustively in under 30 s)."""
    t0 = time.monotonic()
    deadline = None if timeout is None else t0 + timeout

    def remaining(fraction: float = 1.0) -> float | None:
        if deadline is None:
            return None
        return max(1.0, (deadline - time.monotonic()) * fraction)

    lock = threading.Lock()

    def progress(msg: str) -> None:
        if on_progress is not None:
            with lock:
                try:
                    on_progress(msg)
                except Exception:
                    pass

    def cancelled() -> bool:
        return cancel_event is not None and cancel_event.is_set()

    main_workers = 1 if workers is None else workers
    if workers is None:
        workers = max(1, min(4, (os.cpu_count() or 2) // 2))
    pool_size = max(1, min(4, (os.cpu_count() or 2) // 2))
    progress("Reading the specification…")
    try:
        ctx = _Ctx(spec_path, cfg_path)
    except TLCError as exc:
        report = ReviewReport(spec_path=spec_path, cfg_path=cfg_path)
        report.findings = [Finding("review-error", "error", "analysis", "The review could not start", str(exc))]
        return report
    report = ReviewReport(spec_path=ctx.spec, cfg_path=ctx.cfg)
    findings: list[Finding] = []
    eng = _english()

    # -- static part -------------------------------------------------------------
    static: list[Finding] = []
    proof_reports, proof_specs = ([], {})
    if proofs and ctx.ir is not None:
        try:
            from . import proofs as _proofs

            proof_reports, proof_specs = _proofs.proofs_for(ctx.spec, ctx.ir)
        except Exception as exc:
            findings.append(Finding("proof-analysis-failed", "info", "proofs", "The proofs could not be analysed", str(exc)))
    if ctx.ir is not None:
        try:
            from .review_static import static_findings

            try:  # static proof findings come from the reports analysed above
                static = static_findings(ctx.ir, proofs=proof_reports, proof_specs=proof_specs)
            except TypeError:
                static = static_findings(ctx.ir)
        except Exception as exc:
            findings.append(Finding("static-analysis-failed", "info", "analysis", "Part of the analysis failed", str(exc)))
        if eng is not None:
            try:
                report.scope = eng.model_scope(ctx.ir)
            except Exception:
                pass
    else:
        findings.append(
            Finding("analysis-failed", "warning", "analysis", "The specification could not be analysed", ctx.ir_error or "")
        )

    invariants = ctx.invariants
    # antecedents: (invariant, verbatim A, closed formula or None)
    antecedents: list[tuple[str, str, str | None]] = []
    if eng is not None and ctx.ir is not None:
        for inv in invariants:
            try:
                for a, closed in eng.implication_antecedent_formulas(ctx.ir, inv):
                    antecedents.append((inv, a, closed))
            except Exception:
                pass
    candidates = _invariant_candidates(ctx, static)
    variables = ctx.variables()
    checkable = [i for i, (_, _, c) in enumerate(antecedents) if c is not None]
    use_probes = ctx.flat is not None and variables is not None and not ctx.has_action_constraint
    probes: list[tuple[str, str]] = []  # (probe operator name, state predicate text)
    if use_probes:
        probes += [(f"TLAVIZ_Probe_A{i}", antecedents[i][2] or "") for i in checkable]
        probes += [(f"TLAVIZ_Probe_C{k}", f"~{c}") for k, c in enumerate(candidates)]

    # -- phase A: main run + exploration run + proofs, in parallel --------------------
    progress("Running the model checker…")
    phase_a = remaining(0.5)

    def main_run() -> TLCResult:
        return _tlc.run_tlc(
            ctx.spec,
            ctx.cfg,
            workers=main_workers,
            timeout=phase_a,
            coverage=False,
            extra_args=_COVERAGE_INTERVAL,
            cancel_event=cancel_event,
            on_output=_progress_relay(progress, "Model checker"),
        )

    def exploration_run() -> TLCResult | None:
        if ctx.flat is None:
            return None
        flat = ctx.flat
        body = flat.defs
        next_name = _tlc.FLAT_NEXT
        if probes:
            unchanged = "UNCHANGED <<" + ", ".join(variables or []) + ">>"
            for name, pred in probes:
                # IF (not \E-enumeration): exactly one self-loop per state where pred holds
                body += f"{name} ==\n IF\n{_block(pred)}\n THEN {unchanged} ELSE FALSE\n"
            body += "TLAVIZ_ProbeNext ==\n  \\/ " + _tlc.FLAT_NEXT + "\n"
            body += "".join(f"  \\/ {name}\n" for name, _ in probes)
            next_name = "TLAVIZ_ProbeNext"
        defs, cfg_lines = flat.behavior(next_name)
        cfg_text = _tlc._wrapper_cfg(ctx.sections, keep_behavior=False, extra=cfg_lines)
        result, _ = _tlc._run_wrapper(
            ctx.spec,
            body + defs,
            cfg_text,
            timeout=phase_a,
            dump=False,
            workers=workers,
            extra_args=_COVERAGE_INTERVAL,
            cancel_event=cancel_event,
            on_output=_progress_relay(progress, "Checking which actions can happen"),
        )
        return result

    def proof_runs() -> None:
        from . import tlaps

        seen: set[str] = set()
        for rep in proof_reports:
            if cancelled():
                break
            if rep.path in seen or not rep.path:
                continue
            seen.add(rep.path)
            progress(f"Checking the proof in {rep.module}…")
            tlaps.run_tlapm(rep.path, timeout=remaining(0.95), on_progress=progress, cancel_event=cancel_event, report=rep)
        # reports of the same file share the run
        by_path = {r.path: r for r in proof_reports if r.tlapm_ran or r.tlapm_status}
        for rep in proof_reports:
            src = by_path.get(rep.path)
            if src is not None and src is not rep and not rep.tlapm_status:
                rep.obligations, rep.tlapm_ran, rep.tlapm_status = src.obligations, src.tlapm_ran, src.tlapm_status
                rep.tlapm_summary, rep.tlapm_output, rep.tlapm_version = src.tlapm_summary, src.tlapm_output, src.tlapm_version
                rep.tlapm_exit_code = src.tlapm_exit_code
                tlaps.apply_obligations(rep)

    outer = ThreadPoolExecutor(max_workers=3)
    f_main = outer.submit(main_run)
    f_expl = outer.submit(exploration_run)
    f_proof = outer.submit(proof_runs) if proof_reports else None
    main = f_main.result()
    try:
        expl = f_expl.result()
    except Exception:
        expl = None
    report.tlc = main
    if ctx.flat is not None and main.trace and len(main.trace) <= 50 and not cancelled():
        # TLC's labels come from the original spec (e.g. every step "Next"): recompute
        # each step with the flattened relation to name the real action
        progress("Naming the actions of the counterexample…")
        try:
            from .explore_viz import relabel_trace

            relabel_trace(ctx.spec, ctx.cfg, main.trace, timeout=remaining(0.15))
        except Exception:
            pass

    # -- action coverage + probes ------------------------------------------------------
    report.action_coverage, coverage_complete, cov_note = _action_coverage(ctx, main, expl)
    probe_found: dict[str, int] = {}
    probes_complete = False
    if probes and expl is not None and expl.coverage:
        names = {n for n, _ in probes}
        for c in expl.coverage:
            if c.kind == "action" and c.action in names:
                probe_found[c.action] = probe_found.get(c.action, 0) + (c.found or 0)
        probes_complete = expl.status == "ok" and set(probe_found) == names
    total_states = expl.stats.distinct if (expl is not None and probes_complete) else None

    # -- vacuity -------------------------------------------------------------------
    vac: dict[int, VacuityResult] = {}
    for i, (inv, a, closed) in enumerate(antecedents):
        name = f"TLAVIZ_Probe_A{i}"
        if closed is None:
            vac[i] = VacuityResult(
                inv, a, None, note="Not checked: this condition depends on local definitions or binders we cannot isolate."
            )
        elif probe_found.get(name, 0) > 0:
            vac[i] = VacuityResult(
                inv, a, True, states_true=probe_found[name] if probes_complete else None, states_total=total_states
            )
        elif name in probe_found and probes_complete:
            vac[i] = VacuityResult(
                inv,
                a,
                False,
                note=f"Never true in any of the {_plural(total_states or 0, 'reachable state')}.",
                states_true=0,
                states_total=total_states,
            )

    # -- phase B: independent TLC jobs ----------------------------------------------------
    jobs: list[tuple[str, Callable[[], object]]] = []
    need = [i for i in checkable if i not in vac or vac[i].reachable]
    budget_b = remaining(0.9)
    for i in need:
        jobs.append((f"vacuity:{i}", lambda i=i: _antecedent_run(ctx, antecedents[i][2] or "", budget_b, cancel_event)))
    ind_targets = _inductive_targets(ctx, proof_reports, invariants, main)
    for inv, from_proof in ind_targets:
        jobs.append((f"ind:{inv}", lambda inv=inv, fp=from_proof: _inductive(ctx, inv, fp, budget_b, cancel_event)))
    refs: list = []
    if ctx.ir is not None:
        try:
            from . import refinement as _refinement

            refs = _refinement.refinements(ctx.ir, spec_dir=os.path.dirname(ctx.spec))
        except Exception:
            refs = []
    cfg_text_now = _tlc._read_text(ctx.cfg)
    for k, ref in enumerate(refs):
        if _claim_names(ref, cfg_text_now, ctx.ir):
            jobs.append(
                (
                    f"ref:{k}",
                    lambda ref=ref: refinement_correspondence(
                        ctx.spec, ctx.cfg, ref, timeout=budget_b, main=main, cancel_event=cancel_event
                    ),
                )
            )
        else:
            ref.status, notes = _claim_status(ref, cfg_text_now, main, ctx.ir)
            ref.notes = list(ref.notes) + notes
    mutants: list[_Mutant] = []
    mutation_note = ""
    if mutations:
        mutants, mutation_note = _plan_mutants(ctx, main, eng)
        per = None if budget_b is None else min(budget_b, max(10.0, 5 * (main.stats.duration_ms or 1000) / 1000))
        for k, m in enumerate(mutants):
            jobs.append((f"mut:{k}", lambda m=m: _run_mutant(ctx, m, per, cancel_event)))
    results: dict[str, object] = {}
    if jobs and not cancelled():
        done = 0
        with ThreadPoolExecutor(max_workers=pool_size) as pool:
            futs = {pool.submit(fn): key for key, fn in jobs}
            from concurrent.futures import as_completed

            for fut in as_completed(futs):
                key = futs[fut]
                done += 1
                try:
                    results[key] = fut.result()
                except Exception as exc:  # a job failing must not break the review
                    results[key] = exc
                progress(_job_progress(key, antecedents, ind_targets, mutants) + f" ({done}/{len(jobs)})…")

    for i in need:
        r = results.get(f"vacuity:{i}")
        inv, a, _ = antecedents[i]
        prev = vac.get(i)
        if not isinstance(r, TLCResult):
            if prev is None:
                vac[i] = VacuityResult(inv, a, None, note="Could not determine (the check did not run).")
            continue
        if r.status == "invariant_violated":
            if ctx.flat is not None:
                _relabel_trace(r.trace, ctx.flat.labels)
            if prev is not None and prev.reachable:
                prev.witness = r.trace
            else:
                vac[i] = VacuityResult(inv, a, True, witness=r.trace)
        elif r.status == "ok" and prev is None:
            vac[i] = VacuityResult(
                inv, a, False, note=f"Never true in any of the {_plural(r.stats.distinct or 0, 'reachable state')}."
            )
        elif prev is None:
            vac[i] = VacuityResult(inv, a, None, note=f"Could not determine: {r.summary}")
        elif prev.reachable and not prev.witness:
            prev.note = f"No example trace: {r.summary}"
    for i, (inv, a, _) in enumerate(antecedents):
        if i not in vac:
            vac[i] = VacuityResult(inv, a, None, note="Could not determine (the model checker did not finish).")
    report.vacuity = [vac[i] for i in range(len(antecedents))]
    for inv, _ in ind_targets:
        r = results.get(f"ind:{inv}")
        report.inductiveness.append(
            r if isinstance(r, InductivenessResult) else InductivenessResult(inv, None, note="The check did not run.")
        )
    for k, m in enumerate(mutants):
        r = results.get(f"mut:{k}")
        report.mutations.append(r if isinstance(r, MutationResult) else m.result(None, note="The check did not run."))

    # -- violation explanation -------------------------------------------------------
    if main.status == "invariant_violated" and main.violated and main.trace and not cancelled():
        progress(f"Explaining why invariant {main.violated} fails…")
        last = next((s for s in reversed(main.trace) if s.kind == "state" and s.values), None)
        if last is not None:
            try:
                report.violation_explanation = _explain(ctx, main.violated, last.values, remaining())
            except Exception:
                report.violation_explanation = []

    # -- proofs ---------------------------------------------------------------------------
    if f_proof is not None:
        try:
            f_proof.result(timeout=remaining())
        except Exception:
            pass
    outer.shutdown(wait=False, cancel_futures=True)
    report.proofs = proof_reports
    report.refinements = refs

    # -- findings -----------------------------------------------------------------------
    cand_findings, replaced = _candidate_findings(candidates, probe_found, probes_complete, total_states)
    findings += [f for f in static if f.id not in replaced]
    findings += _run_findings(ctx, main, invariants)
    findings += _coverage_findings(report.action_coverage, coverage_complete, cov_note, expl)
    findings += _vacuity_findings(report.vacuity)
    findings += cand_findings
    findings += _inductive_findings(report.inductiveness, ind_targets)
    findings += _mutation_findings(report.mutations, mutation_note, ctx)
    findings += _proof_findings(ctx, proof_reports, proof_specs)
    static_ids = {f.id for f in static}
    findings += [
        f
        for f in _refinement_findings(refs, main)
        # the analyzer already explains a constant mapping; do not say it twice
        if not (f.id.startswith("refinement-frozen:") and f.id.replace("frozen", "constant-mapping", 1) in static_ids)
    ]
    if cancelled():
        findings.append(Finding("review-cancelled", "info", "analysis", "The review was cancelled; results are partial"))
    report.findings = _sort_findings(_dedupe(findings))
    report.trust = _trust_questions(ctx, report, eng)
    progress(f"Review finished in {time.monotonic() - t0:.1f}s.")
    return report


def _antecedent_run(ctx: _Ctx, closed: str, timeout: float | None, cancel_event) -> TLCResult:
    body = f"TLAVIZ_NotA == ~\n{_block(closed)}\n"
    if ctx.flat is not None:  # same states and steps, but precise action names in the example trace
        defs, lines = ctx.flat.behavior(_tlc.FLAT_NEXT)
        body += ctx.flat.defs + defs
        cfg_text = _tlc._wrapper_cfg(ctx.sections, keep_behavior=False, extra=lines + "INVARIANT TLAVIZ_NotA\n")
    else:
        cfg_text = _tlc._wrapper_cfg(ctx.sections, keep_behavior=True, extra="INVARIANT TLAVIZ_NotA\n")
    result, _ = _tlc._run_wrapper(ctx.spec, body, cfg_text, timeout=timeout, dump=False, cancel_event=cancel_event)
    if result.status == "invariant_violated" and result.violated != "TLAVIZ_NotA":
        result.status = "error"
    return result


def _action_coverage(
    ctx: _Ctx, main: TLCResult, expl: TLCResult | None
) -> tuple[dict[str, int | None], bool, str]:
    """action -> number of steps TLC took with it (coverage "found" column; counts
    transitions, not distinct states, so 0 means: not enabled in any explored
    state).  0 is only kept when the exploration was exhaustive."""
    if ctx.flat is not None and expl is not None:
        labels = ctx.flat.labels
        expected = sorted({labels[a] for a in ctx.flat.acts})
        counts: dict[str, int] = {}
        unattributed = 0
        for c in expl.coverage:
            if c.kind != "action" or c.action.startswith("TLAVIZ_Probe_"):
                continue
            if c.action.startswith("TLAVIZ_"):
                if c.action not in labels:
                    unattributed += c.found or 0
                    continue
                name = labels[c.action]
            else:
                name = c.action
            counts[name] = counts.get(name, 0) + (c.found or 0)
        # coverage is printed once a minute and at the end: a run killed earlier has none
        complete = expl.status == "ok" and unattributed == 0 and bool(expl.coverage)
        names = sorted(set(expected) | set(counts))
        out: dict[str, int | None] = {}
        for n in names:
            if n in counts and (counts[n] > 0 or complete):
                out[n] = counts[n]
            else:
                out[n] = None
        note = "" if complete else _incomplete_note(expl)
        return out, complete, note
    # fall back to TLC's own action names in the main run
    counts = {}
    for c in main.coverage:
        if c.kind == "action":
            counts[c.action] = counts.get(c.action, 0) + (c.found or 0)
    complete = main.status == "ok"
    out = {n: (v if v > 0 or complete else None) for n, v in sorted(counts.items())}
    return out, complete, "" if complete else _incomplete_note(main)


def _incomplete_note(r: TLCResult | None) -> str:
    if r is None:
        return "the exploration did not run"
    if r.status == "timeout":
        return f"the exploration ran out of time after {_plural(r.stats.distinct or 0, 'state')}"
    if r.status == "cancelled":
        return "the review was cancelled"
    if _out_of_memory(r):
        return (
            f"there was not enough memory to finish (the model checker ran out of memory after "
            f"{_plural(r.stats.distinct or 0, 'state')})"
        )
    return f"the exploration stopped early ({r.summary})"


def _out_of_memory(r: TLCResult | None) -> bool:
    """TLC reports running out of Java heap as "Java ran out of memory...", "GC overhead
    limit exceeded" or "Java heap space" (OutOfMemoryError)."""
    if r is None or r.status in ("ok", "timeout", "cancelled"):
        return False
    text = " ".join([r.summary or "", *(r.errors or [])])
    return any(m in text for m in ("ran out of memory", "OutOfMemoryError", "GC overhead limit exceeded", "Java heap space"))


def _run_findings(ctx: _Ctx, main: TLCResult, invariants: list[str]) -> list[Finding]:
    st = main.stats
    n_states = st.distinct or 0
    depth = f" (longest behavior: {_plural(st.depth, 'step')})" if st.depth else ""
    ev = {"status": main.status, "distinct": st.distinct, "generated": st.generated, "depth": st.depth}
    out: list[Finding] = []
    s = main.status
    if s == "ok" and st.left_on_queue not in (0, None):
        s = "unfinished"  # never call it verified unless TLC emptied its queue
    if s == "ok":
        n = len(invariants)
        title = (
            f"All {n} checked invariant{'s' if n != 1 else ''} held in all {_plural(n_states, 'reachable state')}"
            if n
            else f"No errors in {_plural(n_states, 'reachable state')} (but no invariants are checked)"
        )
        out.append(Finding("tlc:ok", "ok", "model", title, f"The model checker explored every reachable state{depth}.", evidence=ev))
        out.append(
            Finding(
                "state-space",
                "info",
                "model",
                f"Exhaustively explored {_plural(n_states, 'state')} - the guarantees only hold for this configuration",
                "Larger configurations (more processes, values, steps) were not checked.",
                evidence=ev,
            )
        )
    elif s == "invariant_violated":
        out.append(
            Finding(
                f"tlc:invariant-violated:{main.violated}",
                "error",
                "invariants",
                f"Invariant {main.violated} is violated",
                f"The model checker found a behavior of {_plural(len(main.trace), 'state')} that breaks "
                f"{{{{def:{main.violated}}}}}.",
                subjects=[main.violated] if main.violated else [],
                evidence=ev,
            )
        )
    elif s == "property_violated":
        name = main.violated or "a temporal property"
        out.append(
            Finding(
                f"tlc:property-violated:{main.violated or ''}",
                "error",
                "liveness",
                f"Property {name} is violated",
                main.summary,
                subjects=[main.violated] if main.violated else [],
                evidence=ev,
            )
        )
    elif s == "deadlock":
        out.append(
            Finding(
                "tlc:deadlock",
                "error",
                "model",
                "The system can get stuck: a state is reachable where no action can happen",
                f"The model checker found a behavior of {_plural(len(main.trace), 'state')} ending in a state with no possible next step.",
                evidence=ev,
            )
        )
    elif s == "assumption_failed":
        out.append(Finding("tlc:assumption-failed", "error", "model", "An assumption about the constants is false", main.summary, evidence=ev))
    elif s in ("timeout", "unfinished") or (s == "error" and "OutOfMemory" in main.output):
        waiting = st.left_on_queue
        out.append(
            Finding(
                f"tlc:{'timeout' if s == 'timeout' else 'unfinished'}",
                "error",
                "model",
                f"UNCHECKED: the model checker did not finish - {_plural(n_states, 'state')} explored"
                + (f", {waiting:,} still waiting" if waiting else ""),
                "Nothing is verified beyond what was explored: no violation was found in the explored part, but "
                "the rest of the state space was never checked. A claim that \"all invariants hold\" based on this "
                "run is not supported.",
                evidence={**ev, "left_on_queue": waiting},
            )
        )
    elif s == "cancelled":
        out.append(Finding("tlc:cancelled", "info", "model", "The model check was cancelled", evidence=ev))
    else:
        out.append(
            Finding(
                f"tlc:{s}",
                "error",
                "model",
                "The model checker could not check this model",
                main.summary + ("\n" + main.errors[0] if main.errors else ""),
                evidence=ev,
            )
        )
    return out


_DEAD_WHY = (
    "Either this is a bug (its conditions can never all be true at the same time - common in generated "
    "specs), or this model's configuration deliberately leaves the feature out. Either way, the model "
    "checker never tested what it does."
)


def _coverage_findings(
    coverage: dict[str, int | None], complete: bool, note: str, expl: TLCResult | None
) -> list[Finding]:
    out: list[Finding] = []
    n_states = expl.stats.distinct if expl is not None and expl.stats.distinct is not None else None
    where = f" any of the {_plural(n_states, 'reachable state')}" if n_states else " any reachable state"
    dead = sorted(name for name, count in coverage.items() if count == 0)
    if 0 < len(dead) <= 3:
        for name in dead:
            out.append(
                Finding(
                    f"dead-action:{name}",
                    "warning",
                    "actions",
                    f"{name} can never happen in the checked model",
                    f"{{{{action:{name}}}}} is not possible in{where}. {_DEAD_WHY}",
                    subjects=[name],
                    evidence={"steps": 0, "reachable_states": n_states},
                )
            )
    elif dead:
        listed = ", ".join(f"{{{{action:{n}}}}}" for n in dead)
        out.append(
            Finding(
                "dead-actions",
                "warning",
                "actions",
                f"{len(dead)} actions can never happen in the checked model",
                f"Not possible in{where}: {listed}. {_DEAD_WHY}",
                subjects=dead,
                evidence={"actions": dead, "reachable_states": n_states},
            )
        )
    unknown = sorted(n for n, c in coverage.items() if c is None)
    if unknown and not complete:
        out.append(
            Finding(
                "coverage-incomplete",
                "info",
                "actions",
                "Could not determine whether every action can happen",
                f"Not determined for: {', '.join(unknown)} - {note}.",
                subjects=unknown,
            )
        )
    return out


def _vacuity_findings(vacuity: list[VacuityResult]) -> list[Finding]:
    out: list[Finding] = []
    by_inv: dict[str, list[tuple[int, VacuityResult]]] = {}
    for i, v in enumerate(vacuity):
        by_inv.setdefault(v.invariant, []).append((i, v))
    for inv, items in sorted(by_inv.items()):
        for k, (_, v) in enumerate(items):
            if v.reachable is False:
                out.append(
                    Finding(
                        f"vacuous:{inv}:{k + 1}",
                        "error",
                        "invariants",
                        f"Invariant {inv} can never be tested: the situation it talks about never happens",
                        f"{{{{def:{inv}}}}} only says something when `{v.antecedent_tla}`, but that is never true "
                        f"in the checked model, so the check passes without ever being exercised. {v.note} Either the condition "
                        "can never hold (a bug in the invariant or the model), or this configuration deliberately "
                        "leaves that situation out.",
                        subjects=[inv],
                        evidence={"antecedent": v.antecedent_tla},
                    )
                )
        if items and all(v.reachable for _, v in items):
            out.append(
                Finding(
                    f"exercised:{inv}",
                    "ok",
                    "invariants",
                    f"Invariant {inv} is really tested: the situations it talks about do happen",
                    "",
                    subjects=[inv],
                )
            )
        for k, (_, v) in enumerate(items):
            if v.reachable and v.states_true is not None and v.states_total and v.states_true * 100 < v.states_total:
                out.append(
                    Finding(
                        f"rarely:{inv}:{k + 1}",
                        "info",
                        "invariants",
                        f"Invariant {inv} rarely applies: its situation occurs in only "
                        f"{v.states_true:,} of {v.states_total:,} reachable states",
                        f"{{{{def:{inv}}}}} only says something when `{v.antecedent_tla}`, which is true in less than "
                        "1% of the states. Check that the model really reaches the situations the rule is about.",
                        subjects=[inv],
                        evidence={"states_true": v.states_true, "states_total": v.states_total},
                    )
                )
        unknown = [v for _, v in items if v.reachable is None]
        if unknown:
            out.append(
                Finding(
                    f"vacuity-unknown:{inv}",
                    "info",
                    "invariants",
                    f"Could not determine whether invariant {inv} is ever really tested",
                    " ".join(sorted({v.note for v in unknown if v.note})),
                    subjects=[inv],
                )
            )
    return out


# ---------------------------------------------------------------------------- candidates


def _invariant_candidates(ctx: _Ctx, static: list[Finding]) -> list[str]:
    """Zero-parameter state predicates that look like rules but are not checked."""
    names: list[str] = []
    if ctx.ir is not None:
        for modname in ("proofs", "review_static", "english"):
            try:
                mod = __import__(f"tlaviz.{modname}", fromlist=["invariant_candidates"])
                fn = getattr(mod, "invariant_candidates", None)
            except Exception:
                fn = None
            if fn is not None:
                try:
                    for c in fn(ctx.ir):
                        n = c if isinstance(c, str) else getattr(c, "name", None)
                        if n and n not in names:
                            names.append(n)
                    break
                except Exception:
                    pass
    for f in static:
        if f.id.startswith("unchecked-invariant:"):
            n = f.id.split(":", 1)[1]
            if n not in names:
                names.append(n)
    checked = set(ctx.invariants)
    ok = []
    for n in names:
        if n in checked or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", n):
            continue
        d = _definition(ctx, n)
        if d is not None and not d.params and not d.local:
            ok.append(n)
    return ok


def _definition(ctx: _Ctx, name: str):
    if ctx.ir is None:
        return None
    for m in ctx.ir.modules.values():
        for d in m.definitions:
            if d.name == name:
                return d
    return None


def _candidate_findings(
    candidates: list[str], found: dict[str, int], complete: bool, total: int | None
) -> tuple[list[Finding], set[str]]:
    out: list[Finding] = []
    replaced: set[str] = set()
    for k, name in enumerate(candidates):
        probe = f"TLAVIZ_Probe_C{k}"
        if probe not in found:
            continue
        false_in = found[probe]
        if false_in > 0:
            replaced.add(f"unchecked-invariant:{name}")
            where = f" (false in {_plural(false_in, 'state')} of {_plural(total, 'reachable state')})" if complete and total else ""
            out.append(
                Finding(
                    f"candidate-condition:{name}",
                    "info",
                    "invariants",
                    f"{name} is a condition, not a rule: it is false in some reachable states{where}",
                    f"{{{{def:{name}}}}} looks like an invariant but is not always true, so it is presumably used as "
                    "a condition (e.g. a goal or a guard). That is fine as long as it is not meant to be a safety rule.",
                    subjects=[name],
                    evidence={"states_false": false_in if complete else None, "states_total": total},
                )
            )
        elif complete:
            replaced.add(f"unchecked-invariant:{name}")
            out.append(
                Finding(
                    f"candidate-holds:{name}",
                    "warning",
                    "invariants",
                    f"{name} would pass but isn't checked - add it to the model",
                    f"{{{{def:{name}}}}} is true in all {_plural(total or 0, 'reachable state')}, but the model "
                    "configuration does not list it as an INVARIANT, so nothing guarantees it stays true when the "
                    "spec changes.",
                    subjects=[name],
                    evidence={"states_total": total},
                )
            )
    return out, replaced


# ---------------------------------------------------------------------------- inductiveness


def _type_invariant(ctx: _Ctx) -> str | None:
    if ctx.ir is None:
        return None
    names = [d.name for m in ctx.ir.modules.values() for d in m.definitions if "type_invariant" in d.roles]
    checked = [n for n in names if n in ctx.invariants]
    return (checked or names or [None])[0]


def _inductive_targets(ctx: _Ctx, reports, invariants: list[str], main: TLCResult) -> list[tuple[str, bool]]:
    out: list[tuple[str, bool]] = []
    for rep in reports:
        for inv in rep.inductive_invariants:
            if (inv, True) not in out:
                out.append((inv, True))
    small = (
        main.status == "ok"
        and (main.stats.duration_ms or 10**9) < 30_000
        and (main.stats.distinct or 10**9) <= 1_000_000
    )
    if small:
        tinv = _type_invariant(ctx)
        for inv in invariants:
            if inv != tinv and all(inv != n for n, _ in out):
                out.append((inv, False))
    return out


_ENUM_ERROR_RE = re.compile(
    r"enumerat|too many|infinite|Nat\b|Int\b|not a finite|cannot be|was not given a value|not assigned"
    r"|is either undefined or not an operator",
    re.I,
)


def _enumerable_type_invariant(ctx: _Ctx, tinv: str) -> str:
    """``TLAVIZ_TypeInit == <tinv's conjuncts>`` with ``v \\subseteq S`` written as the
    equivalent ``v \\in SUBSET (S)``, which TLC can enumerate as an initial predicate
    (it cannot enumerate ``\\subseteq``).  Empty string when not needed/possible."""
    eng = _english()
    if eng is None or ctx.ir is None:
        return ""
    try:
        conjuncts = [t for t, _ in eng.invariant_conjuncts(ctx.ir, tinv)]
    except Exception:
        return ""
    variables = set(ctx.variables() or [])
    changed = False
    parts = []
    for t in conjuncts:
        m = re.fullmatch(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*\\subseteq\s*([^\n]+?)\s*", t)
        if m and m.group(1) in variables:
            parts.append(f"{m.group(1)} \\in SUBSET ({m.group(2)})")
            changed = True
        else:
            parts.append(t)
    if not changed or not parts:
        return ""
    return "TLAVIZ_TypeInit ==\n" + " /\\\n".join(_block(p) for p in parts) + "\n"


def _inductive(ctx: _Ctx, inv: str, from_proof: bool, timeout: float | None, cancel_event) -> InductivenessResult:
    """Inv /\\ TypeInv /\\ Next => Inv' checked by TLC from EVERY such state (depth 1)."""
    tinv = _type_invariant(ctx)
    if tinv is None:
        return InductivenessResult(inv, None, note="No type invariant to enumerate the starting states from.")
    if _definition(ctx, inv) is None:
        return InductivenessResult(inv, None, note=f"{inv} is not defined in the model's modules (e.g. only in a proof module).")
    if ctx.flat is not None:
        next_name, next_def = _tlc.FLAT_NEXT, ctx.flat.defs
    else:
        try:
            next_name, next_def = _tlc._next_relation(ctx.spec, ctx.sections)
        except TLCError as exc:
            return InductivenessResult(inv, None, note=str(exc))
    init = tinv if tinv == inv else f"{tinv} /\\ {inv}"
    type_init = _enumerable_type_invariant(ctx, tinv)
    first = "TLAVIZ_TypeInit" if type_init else tinv
    body = next_def + type_init + f"TLAVIZ_IndInit == {first} /\\ {inv}\n" + 'TLAVIZ_OneStep == TLAVIZ_TLC!TLCGet("level") < 2\n'
    cfg_text = _tlc._wrapper_cfg(
        ctx.sections,
        keep_behavior=False,
        constants_only=True,
        extra=f"INIT TLAVIZ_IndInit\nNEXT {next_name}\nACTION_CONSTRAINT TLAVIZ_OneStep\nINVARIANT {inv}\n",
    )
    r, _ = _tlc._run_wrapper(ctx.spec, body, cfg_text, timeout=timeout, dump=False, cancel_event=cancel_event)
    m = re.search(r"Finished computing initial states: (\d+) distinct state", r.output)
    starts = int(m.group(1)) if m else None
    if r.status == "invariant_violated" and r.violated == inv and len(r.trace) >= 2:
        if ctx.flat is not None:
            _relabel_trace(r.trace, ctx.flat.labels)
        cti = r.trace[:2]
        return InductivenessResult(
            inv,
            False,
            cti=cti,
            cti_action=cti[1].action,
            states_checked=starts,
            note=f"Starting from a state where {tinv} and {inv} hold, one {cti[1].action or 'step'} step breaks {inv}.",
        )
    if r.status == "ok":
        return InductivenessResult(
            inv,
            True,
            states_checked=starts,
            note=f"Every one of the {_plural(starts or 0, 'state')} satisfying {init} keeps {inv} true after any step.",
        )
    text = r.summary + " " + " ".join(r.errors)
    if r.status in ("error", "parse_error") and _ENUM_ERROR_RE.search(text):
        note = (
            f"TLC cannot list all states allowed by {tinv} (each variable needs a finite set of possible values): "
            + r.summary
        )
    else:
        note = f"Could not determine: {r.summary}"
    return InductivenessResult(inv, None, states_checked=starts, note=note)


def _inductive_findings(results: list[InductivenessResult], targets: list[tuple[str, bool]]) -> list[Finding]:
    from_proof = {n for n, p in targets if p}
    out: list[Finding] = []
    for r in results:
        proof = r.invariant in from_proof
        if r.inductive is False:
            out.append(
                Finding(
                    f"not-inductive:{r.invariant}",
                    "error" if proof else "info",
                    "proofs" if proof else "invariants",
                    (
                        f"The proof's invariant {r.invariant} is not inductive: the proof cannot succeed"
                        if proof
                        else f"{r.invariant} holds in the model but is not inductive"
                    ),
                    (
                        f"{r.note} A proof by induction over {{{{def:{r.invariant}}}}} needs every such state to stay "
                        "inside it; this counterexample shows one that does not."
                        if proof
                        else f"{r.note} That is normal for a property of reachable states; proving "
                        f"{{{{def:{r.invariant}}}}} would need a stronger (inductive) invariant."
                    ),
                    subjects=[r.invariant],
                    evidence={"cti_action": r.cti_action, "states_checked": r.states_checked},
                )
            )
        elif r.inductive is True:
            out.append(
                Finding(
                    f"inductive:{r.invariant}",
                    "ok" if proof else "info",
                    "proofs" if proof else "invariants",
                    f"{r.invariant} is inductive for this configuration",
                    r.note + " (checked by the model checker for these constants only).",
                    subjects=[r.invariant],
                    evidence={"states_checked": r.states_checked},
                )
            )
        elif proof:
            out.append(
                Finding(
                    f"inductive-unknown:{r.invariant}",
                    "info",
                    "proofs",
                    f"Could not check whether {r.invariant} is inductive",
                    r.note,
                    subjects=[r.invariant],
                )
            )
    return out


# ---------------------------------------------------------------------------- mutation testing

MAX_MUTANTS = 40


class _Mutant:
    def __init__(self, kind: str, action: str, edits: list[tuple[str, object, str, str]], description: Prose, tla: str):
        self.kind = kind
        self.action = action
        self.edits = edits  # (module name, Loc, expected verbatim text, replacement)
        self.description = description
        self.tla = tla

    def result(self, caught: bool | None, by: str | None = None, trace=None, note: str = "") -> MutationResult:
        return MutationResult(
            kind=self.kind,
            action=self.action,
            description=self.description,
            tla=self.tla,
            caught=caught,
            caught_by=by,
            trace=list(trace or []),
            note=note,
        )


def _plan_mutants(ctx: _Ctx, main: TLCResult, eng) -> tuple[list[_Mutant], str]:
    if ctx.ir is None:
        return [], "the specification could not be analysed"
    if main.status != "ok" or main.stats.left_on_queue not in (0, None):
        return [], "mutation tests need a model check that finished without errors"
    if (main.stats.duration_ms or 10**9) >= 30_000:
        return [], "the model check takes too long to repeat it for every planted bug"
    out: list[_Mutant] = []
    note = ""
    has_rules = bool(ctx.invariants) or bool(_tlc._cfg_names(_tlc._read_text(ctx.cfg), ("PROPERTY", "PROPERTIES")))
    if not has_rules:
        note = "no-rules"  # removing a condition cannot be noticed by a model that checks no rules
    if eng is not None and has_rules:
        try:
            summaries = eng.action_summaries(ctx.ir)
        except Exception:
            summaries = {}
        for name in sorted(summaries):
            for g in summaries[name].when:
                if g.loc is None or not g.tla.strip() or " ".join(g.tla.split()) == "TRUE":
                    continue  # e.g. PlusCal's `/\ TRUE`: removing it changes nothing
                out.append(
                    _Mutant(
                        "drop_guard",
                        name,
                        [(g.loc.file, g.loc, g.tla, "TRUE")],
                        Prose(f"Remove the condition `{' '.join(g.tla.split())}` from {{{{action:{name}}}}}", tla=g.tla),
                        g.tla,
                    )
                )
    disjuncts: dict[str, list] = {}
    if ctx.ir.next_tree is not None:
        _collect_disjuncts(ctx.ir.next_tree, disjuncts)
    for name in sorted(disjuncts):
        nodes = disjuncts[name]
        out.append(
            _Mutant(
                "drop_action",
                name,
                [(n.loc.file, n.loc, n.text, "FALSE") for n in nodes],
                Prose(f"Delete {{{{action:{name}}}}} from the model"),
                "\n".join(n.text for n in nodes),
            )
        )
    if len(out) > MAX_MUTANTS:
        note = f"only the first {MAX_MUTANTS} of {len(out)} possible planted bugs were tried"
        out = out[:MAX_MUTANTS]
    return out, note


def _disjunct_action(node) -> str | None:
    n = node
    while n.kind == "exists" and len(n.children) == 1:
        n = n.children[0]
    if n.kind == "call" and n.name:
        return n.name
    return None


def _collect_disjuncts(node, out: dict[str, list]) -> None:
    if node.kind == "or":
        for c in node.children:
            name = _disjunct_action(c)
            if name is not None and c.loc is not None and c.text.strip():
                out.setdefault(name, []).append(c)
    for c in node.children:
        _collect_disjuncts(c, out)


def _splice(text: str, loc, expected: str, replacement: str) -> str | None:
    """Replace the span ``loc`` (1-based, inclusive end column) by ``replacement``,
    padded with spaces so every other character keeps its line and column."""
    lines = text.split("\n")
    if loc.line < 1 or loc.end_line > len(lines):
        return None
    starts = [0]
    for ln in lines:
        starts.append(starts[-1] + len(ln) + 1)
    a = starts[loc.line - 1] + loc.col - 1
    b = starts[loc.end_line - 1] + loc.end_col  # inclusive end column
    if text[a:b] != expected:
        return None
    span = text[a:b]
    first_len = len(span.split("\n", 1)[0])
    rest = span[first_len:]
    new_first = replacement.ljust(first_len) if first_len >= len(replacement) else replacement
    new_rest = "".join(ch if ch == "\n" else " " for ch in rest)
    return text[:a] + new_first + new_rest + text[b:]


def _run_mutant(ctx: _Ctx, m: _Mutant, timeout: float | None, cancel_event) -> MutationResult:
    import shutil
    import tempfile

    spec_dir = os.path.dirname(ctx.spec)
    files: dict[str, str] = {}
    for mod_name, loc, expected, replacement in m.edits:
        mod = ctx.ir.modules.get(mod_name) if ctx.ir is not None else None
        if mod is None or not mod.path or os.path.dirname(os.path.abspath(mod.path)) != spec_dir:
            return m.result(None, note="The changed module is not in the spec's folder; mutant skipped.")
        base = os.path.basename(mod.path)
        text = files.get(base) or _tlc._read_text(mod.path)
        new = _splice(text, loc, expected, replacement)
        if new is None:
            return m.result(None, note="Could not locate the exact source text; mutant skipped.")
        files[base] = new
    work = tempfile.mkdtemp(prefix="tlaviz-mutant-")
    try:
        for name in os.listdir(spec_dir):
            if name.endswith(".tla"):
                src = os.path.join(spec_dir, name)
                if os.path.isfile(src):
                    shutil.copyfile(src, os.path.join(work, name))
        for base, text in files.items():
            Path(work, base).write_text(text, encoding="utf-8")
        cfg = os.path.join(work, "TLAVizMutant.cfg")
        shutil.copyfile(ctx.cfg, cfg)
        r = _tlc.run_tlc(
            os.path.join(work, os.path.basename(ctx.spec)), cfg, workers=1, timeout=timeout, coverage=False, cancel_event=cancel_event
        )
    finally:
        shutil.rmtree(work, ignore_errors=True)
    if ctx.flat is not None:
        _relabel_trace(r.trace, ctx.flat.labels)
    s = r.status
    if s == "invariant_violated":
        return m.result(True, r.violated, r.trace)
    if s == "property_violated":
        return m.result(True, r.violated or "a liveness property", r.trace)
    if s == "deadlock":
        return m.result(True, "deadlock", r.trace)
    if s == "assumption_failed":
        return m.result(True, "an assumption", r.trace)
    if s == "ok" and r.stats.left_on_queue in (0, None):
        return m.result(False, note=f"All checks still pass ({_plural(r.stats.distinct or 0, 'reachable state')}).")
    if s == "error":
        return m.result(True, "an evaluation error", r.trace, note=r.summary)
    return m.result(None, note=f"The check did not complete: {r.summary}")


def _mutation_findings(results: list[MutationResult], note: str, ctx: _Ctx) -> list[Finding]:
    out: list[Finding] = []
    if note == "no-rules":
        out.append(
            Finding(
                "mutation-no-rules",
                "info",
                "invariants",
                "This model checks no rules, so removing conditions from actions cannot be noticed",
                "The configuration lists no INVARIANT and no PROPERTY. Planted-bug tests that remove a condition from "
                "an action were therefore skipped: any such bug would go unnoticed.",
            )
        )
        note = ""
    if not results:
        if note:
            out.append(Finding("mutation-skipped", "info", "analysis", "No planted-bug tests were run", f"Reason: {note}."))
        return out
    has_liveness = bool(_tlc._cfg_names(_tlc._read_text(ctx.cfg), ("PROPERTY", "PROPERTIES")))
    no_invariants = not ctx.invariants
    why_guard = (
        " Note: this model checks no invariants (rules about every state) - only liveness properties - so it "
        "has almost no rules that could notice such a bug."
        if no_invariants
        else " Either the condition is unnecessary or the rules are too weak to notice the bug it prevents."
    )
    counters: dict[str, int] = {}
    for r in results:
        k = counters[r.action] = counters.get(r.action, 0) + 1
        if r.caught is not False:
            continue
        if r.kind == "drop_guard":
            out.append(
                Finding(
                    f"mutant-survived:{r.action}:{k}",
                    "warning",
                    "invariants",
                    f"Removing the condition `{' '.join(r.tla.split())}` from {r.action} is not noticed by any rule",
                    f"With that condition deleted from {{{{action:{r.action}}}}} every invariant and property still "
                    "passes." + why_guard,
                    subjects=[r.action],
                    evidence={"removed": r.tla},
                )
            )
        else:
            out.append(
                Finding(
                    f"mutant-survived-action:{r.action}",
                    "warning" if has_liveness else "info",
                    "liveness",
                    f"Deleting {r.action} from the model is not noticed by any check",
                    f"Without {{{{action:{r.action}}}}} every check still passes. Safety rules (invariants) only forbid "
                    "bad states - they cannot notice that something never happens. Only a liveness property "
                    "(\"eventually ...\") or a deadlock check can catch missing behavior.",
                    subjects=[r.action],
                )
            )
    decided = [r for r in results if r.caught is not None]
    caught = [r for r in decided if r.caught]
    if decided:
        out.append(
            Finding(
                "mutation-summary",
                "ok" if len(caught) == len(decided) else "info",
                "invariants",
                f"{len(caught)} of {len(decided)} planted bugs were caught by the model's checks",
                (f"Note: {note}." if note else "")
                + " Each planted bug removes one condition from an action or one action from the model.",
                evidence={"caught": len(caught), "tried": len(decided), "total": len(results)},
            )
        )
    return out


def _job_progress(key: str, antecedents, ind_targets, mutants) -> str:
    kind, _, rest = key.partition(":")
    if kind == "ref":
        return "Comparing the steps with the simpler spec it claims to behave like"
    if kind == "vacuity":
        return f"Checking whether invariant {antecedents[int(rest)][0]} is meaningful"
    if kind == "ind":
        return f"Checking whether {rest} is inductive"
    m = mutants[int(rest)]
    return f"Testing a planted bug in {m.action}"


# ---------------------------------------------------------------------------- proofs


def _proof_findings(ctx: _Ctx, reports, specs) -> list[Finding]:
    out: list[Finding] = []
    if not reports:
        return out
    try:
        import inspect

        from . import review_static

        if "proofs" not in inspect.signature(review_static.static_findings).parameters:
            from . import proofs as _proofs  # older static_findings: add the static proof findings here

            out += _proofs.proof_findings(ctx.ir, reports, specs)
    except Exception:
        pass
    seen: set[str] = set()
    for rep in reports:
        if rep.path in seen:
            continue
        seen.add(rep.path)
        mod = rep.module
        st = rep.tlapm_status
        n_obl = len([o for o in rep.obligations if o.id > 0])
        if st == "proved":
            out.append(
                Finding(
                    f"proof-checked:{mod}",
                    "ok",
                    "proofs",
                    f"The proof checker confirmed every step of {mod}",
                    f"tlapm reported: \"{rep.tlapm_summary}\" with nothing omitted or missing. A proof holds for "
                    "every value of the constants, not only the model-checked ones.",
                    evidence={"obligations": n_obl, "version": rep.tlapm_version},
                )
            )
        elif st == "failed":
            by_thm: dict[str, list] = {}
            for o in rep.obligations:
                if o.status == "failed":
                    by_thm.setdefault(_theorem_of(rep, o), []).append(o)
            for thm, obls in sorted(by_thm.items()):
                steps = sorted({o.step or thm for o in obls})
                out.append(
                    Finding(
                        f"proof-failed:{mod}:{thm}",
                        "error",
                        "proofs",
                        f"The proof checker could not confirm part of the proof of {thm}",
                        f"tlapm failed on {_plural(len(obls), 'obligation')} in step(s) {', '.join(steps)}. "
                        "An unconfirmed step means the theorem is NOT proved.",
                        subjects=[thm],
                        evidence={"obligations": [o.id for o in obls], "lines": [o.loc.line for o in obls if o.loc]},
                    )
                )
        elif st == "incomplete":
            gaps = [o for o in rep.obligations if o.status in ("omitted", "missing")]
            out.append(
                Finding(
                    f"proof-incomplete:{mod}",
                    "error",
                    "proofs",
                    f"The proof of {mod} is not complete",
                    f"tlapm reported \"{rep.tlapm_summary}\", but {_plural(len(gaps), 'step')} "
                    "are skipped (OMITTED) or have no proof at all - tlapm treats those as true without checking.",
                    evidence={"lines": [o.loc.line for o in gaps if o.loc]},
                )
            )
        elif st == "not_run":
            out.append(
                Finding(
                    f"proof-not-run:{mod}",
                    "warning",
                    "proofs",
                    "The proof could not be checked here",
                    f"{rep.tlapm_summary} Without running the proof checker, nothing is known about whether the "
                    f"proof in {mod} is correct.",
                )
            )
        elif st is not None:
            out.append(
                Finding(
                    f"proof-error:{mod}",
                    "error" if st == "error" else "warning",
                    "proofs",
                    f"The proof checker did not finish on {mod}",
                    f"Status: {st}. {rep.tlapm_summary}".strip(),
                )
            )
    return out


def _theorem_of(rep, o) -> str:
    for t in rep.theorems:
        if t.loc is not None and o.loc is not None and t.loc.line <= o.loc.line <= t.loc.end_line:
            return t.name or f"line {t.loc.line}"
    return "the module"


def _dedupe(findings: list[Finding]) -> list[Finding]:
    seen: set[str] = set()
    out = []
    for f in findings:
        if f.id not in seen:
            seen.add(f.id)
            out.append(f)
    return out


# ---------------------------------------------------------------------------- trust checklist

_QUESTIONS = {
    "claim": "What exactly was checked, and by which tool?",
    "finished": "Did the check actually finish?",
    "vacuity": "Does every part of the model actually get exercised?",
    "meaning": "Do the rules say what the design means?",
    "proof": "Is the proof real?",
    "model_vs_code": "Does the model match the code?",
    "fairness": "What does the model assume about progress (fairness)?",
}
_RANK = {"error": 0, "warning": 1, "unknown": 2, "info": 3, "ok": 4}
_PROOF_ERROR_IDS = (
    "proof-failed:",
    "proof-incomplete:",
    "proof-error:",
    "proof-omitted:",
    "proof-missing:",
    "assume-false:",
    "not-inductive:",
)
_PROOF_WARNING_IDS = ("proof-axioms:", "proof-other-spec:", "proof-other-invariant:", "proof-not-run:")


def _ids(findings: list[Finding], *prefixes: str, severities: tuple[str, ...] = ("error", "warning")) -> list[str]:
    return [f.id for f in findings if f.id.startswith(prefixes) and f.severity in severities]


def _trust_questions(ctx: _Ctx, report: ReviewReport, eng) -> list[TrustQuestion]:
    f = report.findings
    main = report.tlc
    st = main.stats if main is not None else None
    qs: dict[str, TrustQuestion] = {}

    # claim
    parts = []
    if main is not None and main.status not in ("parse_error",):
        n = st.distinct if st and st.distinct is not None else None
        parts.append(
            "The model checker (TLC) explored "
            + (f"{_plural(n, 'state')} of " if n is not None else "")
            + "this one configuration: its guarantees hold only for these constant values, not for bigger systems."
        )
    proved = [r for r in report.proofs if r.tlapm_status == "proved"]
    if proved:
        parts.append(
            "The proof checker (TLAPS) confirmed "
            + ", ".join(r.module for r in proved)
            + " - a proof holds for every value of the constants."
        )
    elif report.proofs:
        parts.append("There is a proof, but it was not fully confirmed (see the proof question).")
    else:
        parts.append("Nothing was proved: there is no TLAPS proof for this spec.")
    qs["claim"] = TrustQuestion("claim", _QUESTIONS["claim"], "info", " ".join(parts), _ids(f, "state-space", "tlc:", severities=("info", "ok")))

    # finished
    if main is None:
        qs["finished"] = TrustQuestion("finished", _QUESTIONS["finished"], "unknown", "The model checker did not run.")
    elif main.status == "ok" and st is not None and st.left_on_queue == 0:
        qs["finished"] = TrustQuestion(
            "finished",
            _QUESTIONS["finished"],
            "ok",
            f"Yes: TLC printed \"No error has been found\" with 0 states left to explore ({_plural(st.distinct or 0, 'state')}).",
            ["tlc:ok"],
        )
    elif main.status in ("invariant_violated", "property_violated", "deadlock", "assumption_failed"):
        qs["finished"] = TrustQuestion(
            "finished",
            _QUESTIONS["finished"],
            "error",
            "TLC stopped at the first problem it found (see the counterexample). Nothing beyond that point was checked.",
            [x.id for x in f if x.id.startswith("tlc:")],
        )
    else:
        qs["finished"] = TrustQuestion(
            "finished",
            _QUESTIONS["finished"],
            "error",
            "No - the result is UNCHECKED, not verified. " + (main.summary or ""),
            [x.id for x in f if x.id.startswith("tlc:")],
        )

    # vacuity
    vac_ids = _ids(f, "dead-action", "dead-actions", "vacuous:", "coverage-incomplete", severities=("error", "warning", "info"))
    bad = _ids(f, "dead-action", "dead-actions", "vacuous:")
    if bad:
        verdict, ans = "warning", "Some parts of the model are never exercised: see the actions that never happen and invariants whose situation never occurs."
        if _ids(f, "vacuous:", severities=("error",)):
            verdict = "error"
    elif report.action_coverage and all(v for v in report.action_coverage.values()):
        verdict, ans = "ok", f"Every action happens ({len(report.action_coverage)} actions) and every checked invariant condition occurs."
    else:
        verdict, ans = "unknown", "Could not determine for every action/invariant (the exploration did not finish)."
    qs["vacuity"] = TrustQuestion("vacuity", _QUESTIONS["vacuity"], verdict, ans, vac_ids)

    # meaning
    mean_ids = _ids(
        f,
        "mutant-survived",
        "candidate-holds",
        "unchecked-variable",
        "unchecked-invariant",
        "rarely:",
        "proof-other-invariant",
        severities=("error", "warning", "info"),
    )
    warn = [i for i in mean_ids if i.startswith(("mutant-survived:", "candidate-holds", "unchecked-variable"))]
    caught = next((x for x in f if x.id == "mutation-summary"), None)
    if warn:
        ans = "Some rules may not say what the design needs: planted bugs that go unnoticed, unchecked state, or predicates that look like rules but are not checked."
        verdict = "warning"
    else:
        ans = "No sign that the rules are weaker than they look" + (f" ({caught.title})." if caught else ".")
        verdict = "ok" if caught is not None else "unknown"
    ans += " Only you can judge whether each rule matches the English requirement - read the invariants in plain words."
    qs["meaning"] = TrustQuestion("meaning", _QUESTIONS["meaning"], verdict, ans, mean_ids + ([caught.id] if caught else []))

    # proof - verdict from an explicit list of finding kinds, so it does not depend on
    # how other modules grade purely informational findings (e.g. named ASSUMEs)
    if not report.proofs:
        qs["proof"] = TrustQuestion("proof", _QUESTIONS["proof"], "info", "There is no proof; only model checking was done.")
    else:
        proof_f = [x for x in f if x.category == "proofs"]
        errs = [x for x in proof_f if x.id.startswith(_PROOF_ERROR_IDS)]
        warns = [x for x in proof_f if x.id.startswith(_PROOF_WARNING_IDS)]
        infos = [x for x in proof_f if x.id.startswith("proof-assumptions:")]
        statuses = {r.tlapm_status for r in report.proofs}
        if errs:
            verdict = "error"
            ans = "The proof is NOT established: " + "; ".join(x.title for x in errs) + "."
        elif warns:
            verdict = "warning"
            ans = (
                ("tlapm confirmed every step, but check: " if statuses == {"proved"} else "Check: ")
                + "; ".join(x.title for x in warns)
                + "."
            )
        elif statuses == {"proved"}:
            verdict = "ok"
            ans = "tlapm confirmed every step, nothing is omitted or missing, and no axiom or contradictory assumption is used."
        else:
            verdict, ans = "unknown", "The proof was not (fully) checked here."
        if infos:
            ans += " It relies on stated assumptions about the constants (listed with the proof) - normal, but check they match reality."
        ids_ = [x.id for x in errs + warns] or [x.id for x in f if x.id.startswith("proof-checked")]
        qs["proof"] = TrustQuestion("proof", _QUESTIONS["proof"], verdict, ans, ids_ + [x.id for x in infos])

    # model vs code
    qs["model_vs_code"] = TrustQuestion(
        "model_vs_code",
        _QUESTIONS["model_vs_code"],
        "info",
        "Not checkable by a tool: the model is a simplified description of the design. Check that every action "
        "corresponds to something the code does (and nothing the code does is missing), and that the constants "
        "cover the situations that matter.",
    )

    # fairness
    fair: list[Prose] = []
    if eng is not None and ctx.ir is not None and hasattr(eng, "fairness_assumptions"):
        try:
            fair = list(eng.fairness_assumptions(ctx.ir))
        except Exception:
            fair = []
    props = _tlc._cfg_names(_tlc._read_text(ctx.cfg), ("PROPERTY", "PROPERTIES"))
    if props and not fair:
        qs["fairness"] = TrustQuestion(
            "fairness",
            _QUESTIONS["fairness"],
            "warning",
            "The model checks liveness properties but assumes no fairness - such properties usually fail or are "
            "checked against a model where the system may stop forever.",
            _ids(f, "liveness-without-fairness"),
        )
    elif fair:
        qs["fairness"] = TrustQuestion(
            "fairness",
            _QUESTIONS["fairness"],
            "info",
            "The model assumes: " + "; ".join(p.text.rstrip().rstrip(".") for p in fair) + ". Liveness results only hold if the real system guarantees these.",
        )
    else:
        qs["fairness"] = TrustQuestion(
            "fairness",
            _QUESTIONS["fairness"],
            "info",
            "No fairness is assumed and no liveness property is checked: nothing is claimed about progress.",
        )

    # merge the analyzer's static answers (worse verdict wins, answers joined)
    if eng is not None and ctx.ir is not None and hasattr(eng, "trust_questions_static"):
        try:
            for sq in eng.trust_questions_static(ctx.ir):
                q = qs.get(sq.id)
                if q is None:
                    qs[sq.id] = sq
                    continue
                if _RANK.get(sq.verdict, 9) < _RANK.get(q.verdict, 9):
                    q.verdict = sq.verdict
                if sq.id in ("model_vs_code", "fairness") and sq.answer:
                    q.answer = sq.answer  # the analyzer reads these straight from the spec
                elif sq.answer and sq.answer not in q.answer:
                    q.answer = q.answer + " " + sq.answer
                q.finding_ids += [i for i in sq.finding_ids if i not in q.finding_ids]
        except Exception:
            pass
    order = list(_QUESTIONS)
    return [qs[k] for k in order if k in qs] + [q for k, q in qs.items() if k not in _QUESTIONS]


# ---------------------------------------------------------------------------- refinement

ABS_MODULE = "TLAVizAbs"
ABS_INSTANCE = "TLAVIZ_AP"


class _AbsSide:
    """The abstract spec, prepared for use inside an implementation wrapper.

    A helper module ``TLAVizAbs`` EXTENDS the abstract module and defines - with
    verbatim abstract text - one operator per flattened abstract action
    (``TLAVIZ_AA_j``), the record of the abstract variables (``TLAVIZ_ARec``),
    their tuple (``TLAVIZ_AVars``) and "variable k changes" (``TLAVIZ_Chg_k``).
    The wrapper instantiates it with exactly the refinement's substitutions
    (``TLAVIZ_AP == INSTANCE TLAVizAbs WITH v <- expr, ...``), so every
    ``TLAVIZ_AP!X`` means what ``Inst!X`` means in the implementation."""

    def __init__(self, ref):
        from . import analyze as _an
        from .tlc_flatten import flatten_next

        if not ref.abstract_path or not os.path.isfile(ref.abstract_path):
            raise TLCError("The abstract module's file is not available.")
        self.path = os.path.abspath(ref.abstract_path)
        self.module = ref.abstract_module
        spec_name = ref.abstract_spec or "Spec"
        import tempfile

        tmp = tempfile.mkdtemp(prefix="tlaviz-abs-")
        try:
            cfg = os.path.join(tmp, "Abs.cfg")
            Path(cfg).write_text(f"SPECIFICATION {spec_name}\n", encoding="utf-8")
            ir = _an.analyze(self.path, cfg)
            sections = _tlc._cfg_sections(f"SPECIFICATION {spec_name}\n")
            next_name, next_def = _tlc._next_relation(self.path, sections, ir)
        finally:
            import shutil

            shutil.rmtree(tmp, ignore_errors=True)
        flat = flatten_next(ir, None if next_def else next_name, "Next" if next_def else next_name)
        self.variables = [v.name for v in ir.modules[ir.root].variables] if ir.root in ir.modules else []
        if not self.variables:
            raise TLCError("The abstract module declares no variables.")
        defs = flat.defs.replace("TLAVIZ_Act_", "TLAVIZ_AA_").replace("TLAVIZ_P_", "TLAVIZ_AH_").replace(
            "TLAVIZ_FlatNext", "TLAVIZ_ANext"
        )
        self.acts = [(a.replace("TLAVIZ_Act_", "TLAVIZ_AA_"), flat.labels[a]) for a in flat.acts]
        rec = "[" + ", ".join(f"{v} |-> {v}" for v in self.variables) + "]"
        extra = f"TLAVIZ_ARec == {rec}\nTLAVIZ_AVars == <<{', '.join(self.variables)}>>\n"
        extra += "".join(f"TLAVIZ_Chg_{k} == {v}' # {v}\n" for k, v in enumerate(self.variables))
        self.module_text = f"---- MODULE {ABS_MODULE} ----\nEXTENDS {self.module}\n{defs}{extra}====\n"
        subs = []
        for m in ref.mapping:
            if m.implicit:
                continue
            if "\n" in m.tla.strip():
                raise TLCError(f"The mapping of {m.abstract_name} spans several lines; not reused.")
            subs.append(f"{m.abstract_name} <- ({m.tla.strip()})")
        self.instance_def = f"{ABS_INSTANCE} == INSTANCE {ABS_MODULE}" + (" WITH " + ", ".join(subs) if subs else "") + "\n"
        self.lib_dirs = [os.path.dirname(self.path)]

    def run(self, ctx: _Ctx, body: str, cfg_text: str, **kw):
        return _tlc._run_wrapper(
            ctx.spec,
            self.instance_def + body,
            cfg_text,
            extra_modules={ABS_MODULE: self.module_text},
            lib_dirs=self.lib_dirs,
            **kw,
        )


def _claim_names(ref, cfg_text: str, ir) -> list[str]:
    """cfg PROPERTYs that state the refinement: the analyzer's claim definitions, or
    (fallback) a PROPERTY whose definition refers to both ``Inst!Init`` and ``Inst!Next``
    / ``Inst!Spec`` of this instance."""
    props = _tlc._cfg_names(cfg_text, ("PROPERTY", "PROPERTIES"))
    claims = [c for c in ref.claim_definitions if c in props]
    if claims or not ref.instance_name or ir is None:
        return claims
    inst = re.escape(ref.instance_name)
    for p in props:
        d = next((d for m in ir.modules.values() for d in m.definitions if d.name == p), None)
        body = d.body_source if d is not None else ""
        if re.search(rf"\b{inst}!Spec\b", body) or (
            re.search(rf"\b{inst}!Init\b", body) and re.search(rf"\b{inst}!Next\b", body)
        ):
            claims.append(p)
    return claims


def _claim_status(ref, cfg_text: str, main: TLCResult | None, ir=None) -> tuple[str, list[str]]:
    props = _tlc._cfg_names(cfg_text, ("PROPERTY", "PROPERTIES"))
    claims = _claim_names(ref, cfg_text, ir)
    notes: list[str] = []
    if claims and not any(c in ref.claim_definitions for c in claims):
        ref.claim_definitions = list(ref.claim_definitions) + [c for c in claims if c not in ref.claim_definitions]
        notes.append(f"{', '.join(claims)} is treated as the claim (it uses {ref.instance_name}!Init and {ref.instance_name}!Next).")
    if not claims:
        if ref.checked_by_cfg:
            notes.append("This model does not check the claim; it is checked by: " + ", ".join(ref.checked_by_cfg) + ".")
        return "unchecked", notes
    if main is None:
        return "unknown", notes
    if main.status == "ok" and main.stats.left_on_queue in (0, None):
        return "holds", notes
    if main.status == "property_violated":
        if main.violated in claims or (main.violated is None and len(props) == 1):
            return "violated", notes
        notes.append("A temporal property was violated, but TLC does not say which one.")
        return "unknown", notes
    notes.append(f"The model check did not establish the claim ({main.status}).")
    return "unknown", notes


def refinement_correspondence(
    spec_path: str,
    cfg_path: str | None,
    ref,
    *,
    timeout: float | None = 300,
    main: TLCResult | None = None,
    cancel_event: threading.Event | None = None,
    workers: int | None = None,
) -> object:
    """Fill ``ref``'s dynamic fields (status, step correspondence, never-matched
    abstract actions, never-changing abstract variables) for this model.

    Method (exact, one TLC run): the implementation's flattened next-state
    relation is extended with probe disjuncts ``I_i /\\ (IF A_j THEN TRUE ELSE
    FALSE)`` for every implementation action I_i and abstract action A_j (taken
    through the refinement mapping), ``I_i /\\ (IF UNCHANGED <<abstract vars>> ...)``
    (invisible steps) and ``Next /\\ (IF v' # v ...)`` per abstract variable.  A probe
    only re-generates successors of I_i, so the reachable states are unchanged;
    TLC's coverage ("found") of each probe counts the implementation transitions
    of I_i that are A_j steps.  Counts are only reported when the exploration
    finished; otherwise they are None with a note.  ``main`` (the model check of
    this cfg) decides ``status``; it is run when not given."""
    ctx = _Ctx(spec_path, cfg_path)
    cfg_text = _tlc._read_text(ctx.cfg)
    if main is None and _claim_names(ref, cfg_text, ctx.ir):
        main = _tlc.run_tlc(ctx.spec, ctx.cfg, timeout=timeout, coverage=False, cancel_event=cancel_event)
    ref.status, notes = _claim_status(ref, cfg_text, main, ctx.ir)
    ref.notes = list(ref.notes) + notes
    ref.correspondence = []
    ref.abstract_actions_never_matched = []
    ref.abstract_variables_never_changing = []
    if (
        ref.status == "violated"
        and main is not None
        and (
            not main.trace
            or "violated by the initial state" in " ".join([main.summary or ""] + list(main.errors or []))
        )
    ):
        ref.notes.append("Not computed: the claim is already broken at the very first state.")
        return ref
    variable_mappings = [m for m in ref.mapping if m.kind == "variable"]
    if variable_mappings and all(not m.impl_variables for m in variable_mappings):
        ref.notes.append(
            "Not computed: none of the simple spec's variables are computed from this model's state yet, "
            "so every step would trivially be 'no visible effect'."
        )
        return ref
    if ctx.flat is None:
        ref.notes.append("The implementation's actions could not be isolated; no step correspondence.")
        return ref
    try:
        side = _AbsSide(ref)
    except Exception as exc:
        ref.notes.append(f"Step correspondence not computed: {exc}")
        return ref
    flat = ctx.flat
    body = flat.defs
    probes: dict[str, tuple[str, str | None] | int] = {}
    for act in flat.acts:
        ilab = flat.labels[act]
        for aname, alab in side.acts:
            p = f"TLAVIZ_Q_{act[len('TLAVIZ_Act_'):]}_{aname[len('TLAVIZ_AA_'):]}"
            # a visible step (the abstract state changes) that is an A step: abstract
            # actions that may also stutter (e.g. a repeated Read) would otherwise
            # match every invisible step
            body += (
                f"{p} == {act} /\\ (IF ~UNCHANGED {ABS_INSTANCE}!TLAVIZ_AVars /\\ {ABS_INSTANCE}!{aname} "
                "THEN TRUE ELSE FALSE)\n"
            )
            probes[p] = (ilab, alab)
        p = f"TLAVIZ_Q_{act[len('TLAVIZ_Act_'):]}_S"
        body += f"{p} == {act} /\\ (IF UNCHANGED {ABS_INSTANCE}!TLAVIZ_AVars THEN TRUE ELSE FALSE)\n"
        probes[p] = (ilab, None)
    for k, _v in enumerate(side.variables):
        p = f"TLAVIZ_V_{k}"
        body += f"{p} == {_tlc.FLAT_NEXT} /\\ (IF {ABS_INSTANCE}!TLAVIZ_Chg_{k} THEN TRUE ELSE FALSE)\n"
        probes[p] = k
    body += "TLAVIZ_ProbeNext ==\n  \\/ " + _tlc.FLAT_NEXT + "\n" + "".join(f"  \\/ {p}\n" for p in probes)
    defs, lines = flat.behavior("TLAVIZ_ProbeNext")
    try:
        r, _ = side.run(
            ctx,
            body + defs,
            _tlc._wrapper_cfg(ctx.sections, keep_behavior=False, extra=lines),
            timeout=timeout,
            dump=False,
            extra_args=_COVERAGE_INTERVAL,
            cancel_event=cancel_event,
            workers=workers if workers is not None else max(1, min(4, (os.cpu_count() or 2) // 2)),
        )
    except TLCError as exc:
        ref.notes.append(f"The step correspondence could not be computed: {exc}")
        return ref
    found: dict[str, int] = {}
    for c in r.coverage:
        if c.kind == "action" and c.action in probes:
            found[c.action] = found.get(c.action, 0) + (c.found or 0)
    complete = r.status == "ok" and set(found) == set(probes)
    pairs: dict[tuple[str, str | None], int] = {}
    for p, key in probes.items():
        if isinstance(key, tuple):
            pairs[key] = pairs.get(key, 0) + found.get(p, 0)
    from .review_types import StepCorrespondence

    # counts are only meaningful when the exploration was exhaustive: never emit placeholders
    if complete:
        ref.correspondence = [
            StepCorrespondence(ilab, alab, n)
            for (ilab, alab), n in sorted(pairs.items(), key=lambda kv: (kv[0][0], kv[0][1] is None, kv[0][1] or ""))
            if n > 0
        ]
        matched = {alab for (_, alab), n in pairs.items() if alab is not None and n > 0}
        ref.abstract_actions_never_matched = sorted({alab for _, alab in side.acts} - matched)
        ref.abstract_variables_never_changing = [
            v for k, v in enumerate(side.variables) if found.get(f"TLAVIZ_V_{k}", 0) == 0
        ]
    elif _out_of_memory(r):
        ref.notes.append(
            "Not enough memory to compute the step correspondence: counting steps needs TLC's coverage "
            f"profiler, which ran out of memory after {_plural(r.stats.distinct or 0, 'state')} "
            f"(Java heap {next((a[4:] for a in (r.command or []) if a.startswith('-Xmx')), '?')}; set TLAVIZ_TLC_HEAP, e.g. 8g, to allow more). "
            "This says nothing about whether the claim holds."
        )
    else:
        ref.notes.append(
            "The step correspondence is unknown: " + (_incomplete_note(r) if r.status != "parse_error" else r.summary)
        )
    return ref


def abstract_trace(spec_path: str, cfg_path: str | None, ref, trace: list[TraceState], *, timeout: float | None = 120) -> list:
    """The abstract view of an implementation trace: for every trace state the
    values of the abstract variables under the refinement mapping, and for every
    step the abstract action(s) it performs (None = invisible: the abstract state
    does not change; ``"(no step of the simple spec)"`` when the abstract state
    changes in a way no abstract action allows - i.e. the claim is broken there).

    One TLC run: every trace state is an initial state of a wrapper (exactly
    those values), its next-state relation replays the trace's steps, an
    invariant prints the mapped values of each state and an ACTION_CONSTRAINT
    prints, for each replayed step, which abstract actions hold."""
    from .review_types import AbstractTraceState
    from .tlc_values import format_value_portable, model_values_in

    ctx = _Ctx(spec_path, cfg_path)
    side = _AbsSide(ref)
    states = [s for s in trace if s.values]
    if not states:
        return []
    variables = sorted(states[0].values)
    mv = sorted(set().union(*(model_values_in(v) for s in states for v in s.values.values())))
    mv_map = {n: f"TLAVIZ_MV_{n}" for n in mv}
    uniq: list[dict] = []
    ids: list[int] = []
    for s in states:
        cs = _tlc.canonical_state(s.values)
        if cs not in uniq:
            uniq.append(cs)
        ids.append(uniq.index(cs) + 1)
    body = ""
    if mv_map:
        body += "CONSTANTS " + ", ".join(mv_map.values()) + "\n"
    for i, st in enumerate(uniq, 1):
        conj = "\n".join(f"  /\\ {v} = {format_value_portable(st[v], mv_map)}" for v in variables)
        primed = "\n".join(f"  /\\ {v}' = {format_value_portable(st[v], mv_map)}" for v in variables)
        body += f"TLAVIZ_S_{i} ==\n{conj}\nTLAVIZ_N_{i} ==\n{primed}\n"
    steps = sorted({(ids[k], ids[k + 1]) for k in range(len(ids) - 1)})
    body += "TLAVIZ_Init == " + " \\/ ".join(f"TLAVIZ_S_{i}" for i in range(1, len(uniq) + 1)) + "\n"
    body += "TLAVIZ_Replay ==\n" + "\n".join(f"  \\/ (TLAVIZ_S_{a} /\\ TLAVIZ_N_{b})" for a, b in steps) + "\n" if steps else (
        # no steps (one-state trace): TLC rejects a constant next-state relation
        f"TLAVIZ_Replay == FALSE /\\ UNCHANGED <<{', '.join(variables)}>>\n"
    )
    body += "TLAVIZ_Ix == CASE " + " [] ".join(f"TLAVIZ_S_{i} -> {i}" for i in range(1, len(uniq) + 1)) + " [] OTHER -> 0\n"
    body += f'TLAVIZ_ShowState == TLAVIZ_TLC!PrintT(<<"TLAVIZ_ABS", TLAVIZ_Ix, {ABS_INSTANCE}!TLAVIZ_ARec>>)\n'
    tests = ", ".join(f"IF {ABS_INSTANCE}!{a} THEN 1 ELSE 0" for a, _ in side.acts) or ""
    body += (
        f'TLAVIZ_ShowStep == TLAVIZ_TLC!PrintT(<<"TLAVIZ_STEP", TLAVIZ_Ix, TLAVIZ_Ix\', <<{tests}>>, '
        f"IF UNCHANGED {ABS_INSTANCE}!TLAVIZ_AVars THEN 1 ELSE 0>>)\n"
    )
    cfg_text = _tlc._wrapper_cfg(
        ctx.sections,
        keep_behavior=False,
        constants_only=True,
        extra=("CONSTANTS\n" + "".join(f"  {c} = {n}\n" for n, c in mv_map.items()) if mv_map else "")
        + "INIT TLAVIZ_Init\nNEXT TLAVIZ_Replay\nINVARIANT TLAVIZ_ShowState\nACTION_CONSTRAINT TLAVIZ_ShowStep\n",
    )
    r, _ = side.run(ctx, body, cfg_text, timeout=timeout, dump=False)
    if r.status != "ok":
        raise TLCError(f"Could not compute the abstract view: {r.summary}", r)
    shown: dict[int, dict] = {}
    stepped: dict[tuple[int, int], tuple[list[int], int]] = {}
    for item in _printed_values(r.output, ("TLAVIZ_ABS", "TLAVIZ_STEP")):
        v = item["v"]
        tag = v[0]["v"]
        if tag == "TLAVIZ_ABS" and v[2]["t"] == "record":
            shown[v[1]["v"]] = {k: x for k, x in v[2]["v"]}
        elif tag == "TLAVIZ_STEP":
            stepped[(v[1]["v"], v[2]["v"])] = ([x["v"] for x in v[3]["v"]], v[4]["v"])
    out = []
    prev_vals = None
    for k, st in enumerate(states):
        vals = shown.get(ids[k])
        if vals is None:
            raise TLCError("Internal error: a trace state was not evaluated.", r)
        action = None
        if k > 0:
            tests_k, unchanged = stepped.get((ids[k - 1], ids[k]), (None, None))
            if tests_k is None:
                raise TLCError("Internal error: a trace step was not evaluated.", r)
            names = sorted({lab for (_, lab), t in zip(side.acts, tests_k) if t == 1})
            if unchanged == 1:
                action = None
            else:
                action = " / ".join(names) if names else "(no step of the simple spec)"
        changed = [] if prev_vals is None else [n for n in side.variables if vals.get(n) != prev_vals.get(n)]
        out.append(AbstractTraceState(index=st.index, values=vals, abstract_action=action, changed=changed))
        prev_vals = vals
    return out


def _printed_values(output: str, tags: tuple[str, ...]):
    """Values printed by PrintT whose first element is one of ``tags`` (they may
    span several lines when TLC pretty-prints long values)."""
    from .tlc_values import parse_value

    lines = output.split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        # TLC pretty-prints long values as `<< "TAG",` followed by indented lines
        head = line.replace(" ", "")
        if any(head.startswith(f'<<"{t}"') for t in tags):
            acc = line
            j = i
            while True:
                v = parse_value(acc)
                if v["t"] != "raw" or j + 1 >= len(lines) or j - i > 2000:
                    break
                j += 1
                acc += "\n" + lines[j]
            if v["t"] == "seq":
                yield v
            i = j + 1
        else:
            i += 1


def _refinement_findings(refs, main: TLCResult | None) -> list[Finding]:
    out: list[Finding] = []
    for ref in refs:
        a = ref.abstract_module
        key = f"{ref.instance_name or a}"
        claim = ", ".join(ref.claim_definitions) or f"{ref.instance_name}!Spec"
        if ref.status == "violated":
            out.append(
                Finding(
                    f"refinement-violated:{key}",
                    "error",
                    "refinement",
                    f"The implementation does NOT behave like {a}",
                    f"The model checker found a behavior that the simpler spec {{{{def:{a}}}}} does not allow "
                    f"(claim {claim}). Compare the detailed run with what the simple spec sees of it.",
                    subjects=list(ref.claim_definitions),
                    evidence={"abstract": a, "trace_length": len(main.trace) if main else None},
                )
            )
        elif ref.status == "holds":
            n = main.stats.distinct if main is not None else None
            out.append(
                Finding(
                    f"refinement-holds:{key}",
                    "ok",
                    "refinement",
                    f"The implementation behaves like {a} in this configuration",
                    f"Every behavior of the {_plural(n or 0, 'reachable state')} is a behavior of the simpler spec "
                    f"{{{{def:{a}}}}} under the mapping (claim {claim}). Reviewing {a} is therefore enough to know "
                    "what users can observe - for these constant values.",
                    subjects=list(ref.claim_definitions),
                )
            )
        elif ref.status == "unchecked":
            others = ref.checked_by_cfg
            out.append(
                Finding(
                    f"refinement-unchecked:{key}",
                    "info" if (others or ref.checked_by_theorem) else "warning",
                    "refinement",
                    f"This configuration does not check that the implementation behaves like {a}",
                    (
                        "It is checked by: " + ", ".join(others + ref.checked_by_theorem) + "."
                        if (others or ref.checked_by_theorem)
                        else f"Nothing checks the claim: add PROPERTY {claim} to a model configuration."
                    ),
                    subjects=list(ref.claim_definitions),
                )
            )
        if ref.status in ("holds", "violated", "unknown"):
            for act in ref.abstract_actions_never_matched:
                out.append(
                    Finding(
                        f"refinement-never-does:{key}:{act}",
                        "warning",
                        "refinement",
                        f"The implementation never does {act} - the claim says nothing about it",
                        f"No step of the implementation performs the simple spec's {{{{action:{act}}}}} in this "
                        "configuration. The refinement only shows that whatever the implementation does is allowed; "
                        f"it does not show that {act} can ever happen.",
                        subjects=[act],
                    )
                )
            for var in ref.abstract_variables_never_changing:
                out.append(
                    Finding(
                        f"refinement-frozen:{key}:{var}",
                        "error",
                        "refinement",
                        f"The simple spec's {var} never changes: the claim is (partly) vacuous",
                        f"Under the mapping, {{{{var:{var}}}}} of {a} keeps its initial value in every implementation "
                        "step, so the claim says nothing about it. Check the mapping "
                        f"({next((m.tla for m in ref.mapping if m.abstract_name == var), '?')}).",
                        subjects=[var],
                    )
                )
    return out

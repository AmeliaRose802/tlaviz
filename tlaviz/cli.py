"""``tlaviz`` command-line interface.

Exit codes: 0 ok · 1 spec/parse error or property violation · 2 usage/IO error ·
3 required tool (Java / tla2tools.jar) missing.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from typing import Any

EXIT_OK = 0
EXIT_SPEC = 1
EXIT_USAGE = 2
EXIT_TOOL = 3


class _CliError(Exception):
    def __init__(self, message: str, code: int) -> None:
        super().__init__(message)
        self.code = code


def _err(msg: str) -> None:
    print(f"tlaviz: {msg}", file=sys.stderr)


def _tool_error(exc: BaseException) -> bool:
    try:
        from tlaviz.tools import ToolNotFound
    except Exception:  # pragma: no cover
        return False
    return isinstance(exc, ToolNotFound)


def _check_spec_path(path: str) -> str:
    if not os.path.isfile(path):
        raise _CliError(f"no such file: {path}", EXIT_USAGE)
    if not path.endswith(".tla"):
        raise _CliError(f"expected a .tla file: {path}", EXIT_USAGE)
    return path


def _resolve_cfg(spec_path: str, cfg: str | None) -> str | None:
    if cfg is not None:
        if not os.path.isfile(cfg):
            raise _CliError(f"no such config file: {cfg}", EXIT_USAGE)
        return cfg
    candidate = os.path.splitext(spec_path)[0] + ".cfg"
    return candidate if os.path.isfile(candidate) else None


def _analyze(spec_path: str, cfg: str | None):
    try:
        from tlaviz.analyze import analyze
    except ImportError as exc:  # pragma: no cover - analyzer not installed
        raise _CliError(f"analyzer unavailable: {exc}", EXIT_USAGE) from exc
    try:
        return analyze(spec_path, cfg)
    except Exception as exc:
        if _tool_error(exc):
            raise _CliError(str(exc), EXIT_TOOL) from exc
        raise


def _report_diagnostics(spec) -> None:
    for d in spec.diagnostics:
        where = ""
        if d.file:
            where = os.path.basename(d.file)
            if d.line is not None:
                where += f":{d.line}" + (f":{d.col}" if d.col is not None else "")
            where += ": "
        first = d.message.strip().splitlines()[0] if d.message.strip() else ""
        print(f"{where}{d.severity}: {first}", file=sys.stderr)


def _write_text(out: str | None, text: str) -> None:
    if out is None or out == "-":
        sys.stdout.write(text)
        sys.stdout.flush()
        return
    parent = os.path.dirname(os.path.abspath(out))
    try:
        os.makedirs(parent, exist_ok=True)
        with open(out, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    except OSError as exc:
        raise _CliError(f"cannot write {out}: {exc}", EXIT_USAGE) from exc


def _tlc_module():
    try:
        from tlaviz import tlc
    except Exception as exc:
        raise _CliError(f"TLC integration unavailable: {exc}", EXIT_TOOL) from exc
    return tlc


_VIOLATION = {"invariant_violated", "property_violated", "deadlock", "assumption_failed", "error", "parse_error"}


# ---------------------------------------------------------------------------
# Subcommands
# ---------------------------------------------------------------------------


def cmd_render(args: argparse.Namespace) -> int:
    from tlaviz import render_md

    spec_path = _check_spec_path(args.spec)
    cfg = _resolve_cfg(spec_path, args.cfg)
    spec = _analyze(spec_path, cfg)
    _report_diagnostics(spec)
    tlc_result = None
    graph = None
    if args.check or args.graph:
        tlc = _tlc_module()
        try:
            if args.check:
                tlc_result = tlc.run_tlc(spec_path, cfg, workers=args.workers)
            if args.graph:
                graph = tlc.state_graph(spec_path, cfg, max_states=args.max_states)
        except Exception as exc:
            if _tool_error(exc):
                raise _CliError(str(exc), EXIT_TOOL) from exc
            raise
    kwargs: dict[str, Any] = {"tlc": tlc_result, "graph": graph, "unicode": args.unicode,
                              "max_graph_nodes": args.max_nodes}
    out = args.output
    if out and out != "-" and not out.endswith(".md"):
        try:
            written = render_md.render_site(spec, out, **kwargs)
        except OSError as exc:
            raise _CliError(f"cannot write {out}: {exc}", EXIT_USAGE) from exc
        for w in written:
            print(os.path.join(out, w), file=sys.stderr)
    else:
        _write_text(out, render_md.render_markdown(spec, **kwargs))
    if not spec.ok:
        return EXIT_SPEC
    if tlc_result is not None and tlc_result.status in _VIOLATION:
        return EXIT_SPEC
    return EXIT_OK


def cmd_json(args: argparse.Namespace) -> int:
    from tlaviz.ir import to_jsonable

    spec_path = _check_spec_path(args.spec)
    cfg = _resolve_cfg(spec_path, args.cfg)
    spec = _analyze(spec_path, cfg)
    _write_text(args.output, json.dumps(to_jsonable(spec), indent=2, sort_keys=False, ensure_ascii=False) + "\n")
    return EXIT_OK if spec.ok else EXIT_SPEC


def cmd_check(args: argparse.Namespace) -> int:
    from tlaviz import render_md

    spec_path = _check_spec_path(args.spec)
    cfg = _resolve_cfg(spec_path, args.cfg)
    tlc = _tlc_module()

    def stream(chunk: str) -> None:
        sys.stderr.write(chunk if chunk.endswith("\n") else chunk + "\n")
        sys.stderr.flush()

    try:
        result = tlc.run_tlc(
            spec_path,
            cfg,
            workers=args.workers,
            check_deadlock=False if args.no_deadlock else None,
            timeout=args.timeout,
            on_output=None if args.quiet else stream,
        )
    except Exception as exc:
        if _tool_error(exc):
            raise _CliError(str(exc), EXIT_TOOL) from exc
        raise
    if args.markdown:
        sys.stdout.write(render_md.render_trace_markdown(result))
    else:
        print(result.summary or result.status)
        if result.trace:
            print()
            sys.stdout.write(_plain_trace(result))
    return EXIT_SPEC if result.status in _VIOLATION or result.status in ("cancelled", "timeout") else EXIT_OK


def _plain_trace(result) -> str:
    from tlaviz.friendly import friendly_value

    lines = []
    for s in result.trace:
        if s.kind == "back_to_state":
            lines.append(f"-- back to state {s.back_to}")
            continue
        if s.kind == "stuttering":
            lines.append("-- stuttering")
            continue
        lines.append(f"State {s.index}: {s.action or '<Initial predicate>'}")
        for k, v in sorted(s.values.items()):
            mark = "*" if k in s.changed else " "
            lines.append(f"  {mark} {k} = {friendly_value(v)}")
    return "\n".join(lines) + "\n"


def cmd_graph(args: argparse.Namespace) -> int:
    from tlaviz import mermaid

    spec_path = _check_spec_path(args.spec)
    cfg = _resolve_cfg(spec_path, args.cfg)
    tlc = _tlc_module()
    try:
        graph = tlc.state_graph(spec_path, cfg, max_states=args.max_states)
    except Exception as exc:
        if _tool_error(exc):
            raise _CliError(str(exc), EXIT_TOOL) from exc
        raise
    if args.format == "json":
        from tlaviz.ir import to_jsonable

        _write_text(args.output, json.dumps(to_jsonable(graph), indent=2, ensure_ascii=False) + "\n")
    elif args.format == "dot":
        _write_text(args.output, _graph_dot(graph))
    else:
        src = mermaid.state_graph(graph, max_nodes=args.max_nodes)
        if src is None:
            raise _CliError(f"state graph has {len(graph.nodes)} states (> --max-nodes {args.max_nodes}); "
                            "use --format json/dot or raise --max-nodes", EXIT_SPEC)
        _write_text(args.output, src + "\n")
    if graph.result is not None and graph.result.status in _VIOLATION:
        return EXIT_SPEC
    return EXIT_OK


def _dot_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\l")


def _graph_dot(graph) -> str:
    from tlaviz.friendly import friendly_value

    lines = ["digraph states {", "  node [shape=box, fontname=monospace];"]
    for n in graph.nodes:
        label = "\n".join(f"{k} = {friendly_value(v)}" for k, v in sorted(n.values.items())) + "\n"
        extra = ", style=filled, fillcolor=\"#dcfce7\"" if n.initial else ""
        lines.append(f'  "{_dot_escape(n.id)}" [label="{_dot_escape(label)}"{extra}];')
    for e in graph.edges:
        lab = f' [label="{_dot_escape(e.action)}"]' if e.action else ""
        lines.append(f'  "{_dot_escape(e.source)}" -> "{_dot_escape(e.target)}"{lab};')
    lines.append("}")
    return "\n".join(lines) + "\n"


def _tlc_function(name: str):
    for mod_name in ("tlaviz.explore_viz", "tlaviz.review", "tlaviz.tlc"):
        try:
            mod = __import__(mod_name, fromlist=[name])
        except Exception:
            continue
        fn = getattr(mod, name, None)
        if fn is not None:
            return fn
    return None


def _design_extras(spec_path: str, cfg: str | None, report, args: argparse.Namespace):
    """An example run in which every action occurs (tour) and the lifecycles of up to 3
    key expressions, unless the report already carries them. Failures just omit them."""
    tour = getattr(report, "tour", None)
    lifecycles = getattr(report, "lifecycles", None)
    tour_fn = _tlc_function("tour")
    if tour is None and tour_fn is not None:
        if not args.quiet:
            sys.stderr.write("Finding a typical run…\n")
        try:
            tour = tour_fn(spec_path, cfg, timeout=min(args.timeout or 120, 120))
        except Exception:
            tour = None
    cand_fn, lc_fn = _tlc_function("lifecycle_candidates"), _tlc_function("lifecycle")
    if lifecycles is None and cand_fn is not None and lc_fn is not None:
        lifecycles = []
        try:
            candidates = list(cand_fn(spec_path, cfg))[:3]
        except Exception:
            candidates = []
        for expr in candidates:
            if not args.quiet:
                sys.stderr.write(f"Tracing how {expr} changes…\n")
            try:
                lifecycles.append(lc_fn(spec_path, cfg, expr, timeout=min(args.timeout or 120, 120)))
            except Exception:
                continue
    return tour, lifecycles


def model_cfgs(spec_path: str, spec) -> list[str]:
    """Every ``.cfg`` next to the spec that fits it: each name the cfg refers to (behavior,
    invariants, properties, constraints, constants, ``<-`` overrides) exists in the spec.
    Sorted file paths."""
    from tlaviz.cfg import parse_cfg

    folder = os.path.dirname(os.path.abspath(spec_path))
    names = {d.name for m in spec.modules.values() for d in m.definitions}
    consts = {c.name for m in spec.modules.values() for c in m.constants}
    out = []
    for f in sorted(os.listdir(folder)):
        if not f.endswith(".cfg"):
            continue
        path = os.path.join(folder, f)
        try:
            with open(path, encoding="utf-8") as fh:
                cfg = parse_cfg(fh.read(), path)
        except Exception:
            continue
        refs = [x for x in (cfg.init, cfg.next, cfg.specification, cfg.symmetry, cfg.view, cfg.alias) if x]
        refs += cfg.invariants + cfg.properties + cfg.constraints + cfg.action_constraints
        refs += list(cfg.overrides.values())
        # `<-` may replace a definition as well as a constant.
        if (all(r in names for r in refs) and all(c in consts for c in cfg.constants)
                and all(c in consts or c in names for c in cfg.overrides)):
            out.append(path)
    return out


def cmd_review(args: argparse.Namespace) -> int:
    from tlaviz import render_review

    spec_path = _check_spec_path(args.spec)
    cfg = _resolve_cfg(spec_path, args.cfg)
    spec = _analyze(spec_path, cfg)
    _report_diagnostics(spec)
    others: list[str] = []
    # A model is reviewed across all its setups (every .cfg that fits it) unless --cfg picks one.
    if args.all_models or args.cfg is None:
        others = [c for c in model_cfgs(spec_path, spec) if cfg is None or os.path.abspath(c) != os.path.abspath(cfg)]
        if cfg is None and others:
            cfg, others = others[0], others[1:]
            spec = _analyze(spec_path, cfg)
    report = None
    all_reports: dict | None = None
    if not args.static:
        try:
            from tlaviz import review
        except Exception as exc:
            raise _CliError(f"review (model checking) unavailable: {exc}; use --static", EXIT_TOOL) from exc

        def progress(msg: str) -> None:
            if not args.quiet:
                sys.stderr.write(msg if msg.endswith("\n") else msg + "\n")
                sys.stderr.flush()

        try:
            report = review.run_review(spec_path, cfg, timeout=args.timeout, on_progress=progress)
            if others:
                all_reports = {os.path.basename(cfg): report} if cfg else {}
                for other in others:
                    progress(f"Checking model {os.path.basename(other)}…")
                    all_reports[os.path.basename(other)] = review.run_review(
                        spec_path, other, timeout=args.timeout, on_progress=progress)
        except Exception as exc:
            if _tool_error(exc):
                raise _CliError(str(exc), EXIT_TOOL) from exc
            raise
    elif others:
        all_reports = {os.path.basename(c): None for c in ([cfg] if cfg else []) + others}
    tour, lifecycles = (None, None) if report is None else _design_extras(spec_path, cfg, report, args)
    _write_text(args.output, render_review.render_review_markdown(spec, report, reference_link=args.reference,
                                                                  tour=tour, lifecycles=lifecycles,
                                                                  all_reports=all_reports))
    if not spec.ok:
        return EXIT_SPEC
    errors = [f for f in render_review.review_findings(spec, report) if f.severity == "error"]
    for other_report in (all_reports or {}).values():
        if other_report is not None and other_report is not report:
            errors += [f for f in other_report.findings if f.severity == "error"]
    return EXIT_SPEC if errors else EXIT_OK


def cmd_serve(args: argparse.Namespace) -> int:
    if not os.path.isdir(args.root):
        raise _CliError(f"not a directory: {args.root}", EXIT_USAGE)
    try:
        from tlaviz import server
    except Exception as exc:
        raise _CliError(f"web server unavailable: {exc}", EXIT_USAGE) from exc
    try:
        server.serve(args.root, host=args.host, port=args.port, open_browser=not args.no_browser)
    except KeyboardInterrupt:
        return EXIT_OK
    except OSError as exc:
        raise _CliError(f"cannot serve on {args.host}:{args.port}: {exc}", EXIT_USAGE) from exc
    return EXIT_OK


def cmd_comments(args: argparse.Namespace) -> int:
    from tlaviz import comments as cm

    if args.action == "agent-instructions":
        sys.stdout.write(cm.AGENT_INSTRUCTIONS)
        return EXIT_OK
    if not args.spec or not os.path.isfile(args.spec) or not args.spec.endswith(".tla"):
        raise _CliError("expected an existing .tla file", EXIT_USAGE)
    spec = None
    if args.action in ("list", "add"):
        try:
            from tlaviz.analyze import analyze
            spec = analyze(args.spec)
        except Exception:  # listing still works from the stored text; anchors just can't be compared
            spec = None
    try:
        if args.action == "list":
            sys.stdout.write(cm.to_markdown(args.spec, spec, only_open=args.open))
        elif args.action == "add":
            if args.lines:
                start, _, end = args.lines.partition("-")
                anchor = {"kind": "lines", "file": os.path.basename(args.spec),
                          "start": int(start), "end": int(end or start)}
            elif args.on:
                kind, _, name = args.on.partition(":")
                anchor = {"kind": kind, "name": name}
            else:
                anchor = {"kind": "spec"}
            t = cm.add_thread(args.spec, spec, anchor, args.text, author=args.author)
            print(t["id"])
        elif args.action == "reply":
            cm.reply(args.spec, args.id, args.text, author=args.author)
        elif args.action in ("resolve", "reopen"):
            cm.set_status(args.spec, args.id, "resolved" if args.action == "resolve" else "open")
    except (KeyError, ValueError) as exc:
        raise _CliError(str(exc).strip("'\""), EXIT_USAGE) from exc
    return EXIT_OK


# ---------------------------------------------------------------------------
# Parser
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    from tlaviz import __version__

    p = argparse.ArgumentParser(
        prog="tlaviz",
        description="Deterministic TLA+ → Markdown/Mermaid documentation, model checking and exploration.",
    )
    p.add_argument("--version", action="version", version=f"tlaviz {__version__}")
    sub = p.add_subparsers(dest="command", metavar="COMMAND")

    def spec_args(sp: argparse.ArgumentParser) -> None:
        sp.add_argument("spec", metavar="SPEC.tla", help="TLA+ specification (root module)")
        sp.add_argument("--cfg", metavar="FILE.cfg", help="TLC model config (default: SPEC.cfg next to the spec, if present)")

    r = sub.add_parser("render", help="render a spec as Markdown with Mermaid diagrams")
    spec_args(r)
    r.add_argument("-o", "--output", metavar="OUT",
                   help="output .md file, or a directory for a multi-page site (default: stdout)")
    r.add_argument("--unicode", action="store_true", help="show TLA+ code with Unicode symbols (∧ ∨ ∈ ≜ ...)")
    r.add_argument("--check", action="store_true", help="also run TLC and include the results")
    r.add_argument("--graph", action="store_true", help="also compute and include the reachable state graph")
    r.add_argument("--max-states", type=int, default=2000, metavar="N", help="state limit for --graph (default 2000)")
    r.add_argument("--max-nodes", type=int, default=60, metavar="N",
                   help="largest state graph drawn as a diagram (default 60)")
    r.add_argument("--workers", type=int, default=1, metavar="N", help="TLC workers for --check")
    r.set_defaults(func=cmd_render)

    j = sub.add_parser("json", help="print the analyzed intermediate representation as JSON")
    spec_args(j)
    j.add_argument("-o", "--output", metavar="FILE", help="output file (default: stdout)")
    j.set_defaults(func=cmd_json)

    c = sub.add_parser("check", help="model-check with TLC (exit 1 on violation)")
    spec_args(c)
    c.add_argument("--workers", type=int, default=1, metavar="N", help="TLC worker threads (default 1)")
    c.add_argument("--no-deadlock", action="store_true", help="do not report deadlocks")
    c.add_argument("--timeout", type=float, default=None, metavar="SECONDS", help="stop TLC after this long")
    c.add_argument("--markdown", action="store_true", help="print the result as Markdown (with trace diagram)")
    c.add_argument("-q", "--quiet", action="store_true", help="do not stream TLC output to stderr")
    c.set_defaults(func=cmd_check)

    g = sub.add_parser("graph", help="compute the reachable state graph")
    spec_args(g)
    g.add_argument("--max-states", type=int, default=2000, metavar="N", help="exploration limit (default 2000)")
    g.add_argument("--max-nodes", type=int, default=200, metavar="N",
                   help="largest graph emitted as Mermaid (default 200)")
    g.add_argument("--format", choices=["mermaid", "json", "dot"], default="mermaid")
    g.add_argument("-o", "--output", metavar="FILE", help="output file (default: stdout)")
    g.set_defaults(func=cmd_graph)

    rv = sub.add_parser("review", help="plain-English reviewer's guide (for readers who do not know TLA+)")
    spec_args(rv)
    rv.add_argument("--static", action="store_true", help="do not run the model checker (fast; nothing is verified)")
    rv.add_argument("-o", "--output", metavar="OUT.md", help="output file (default: stdout)")
    rv.add_argument("--timeout", type=float, default=600, metavar="SECONDS", help="model-checking time limit (default 600)")
    rv.add_argument("--all-models", "--all-setups", dest="all_models", action="store_true",
                    help="also with --cfg: check every setup (.cfg next to the spec that fits it); "
                         "this is the default when --cfg is not given")
    rv.add_argument("--reference", metavar="LINK", help="link to the full technical reference (e.g. Spec.md)")
    rv.add_argument("-q", "--quiet", action="store_true", help="no progress messages on stderr")
    rv.set_defaults(func=cmd_review)

    cm = sub.add_parser("comments", help="review comment threads shared with the agent editing the spec")
    cmsub = cm.add_subparsers(dest="action", metavar="ACTION", required=True)
    cl = cmsub.add_parser("list", help="print threads (with the current source they are about) as Markdown")
    cl.add_argument("spec", metavar="SPEC.tla")
    cl.add_argument("--open", action="store_true", help="only threads waiting for an answer")
    ca = cmsub.add_parser("add", help="start a thread")
    ca.add_argument("spec", metavar="SPEC.tla")
    ca.add_argument("text")
    ca.add_argument("--on", metavar="KIND:NAME", help="anchor, e.g. rule:AtMostOnce, step:Issue, variable:replies")
    ca.add_argument("--lines", metavar="START-END", help="anchor to a line range of the spec file")
    ca.add_argument("--author", default="reviewer")
    cr = cmsub.add_parser("reply", help="reply to a thread (agents: use --author agent)")
    cr.add_argument("spec", metavar="SPEC.tla")
    cr.add_argument("id", metavar="THREAD_ID")
    cr.add_argument("text")
    cr.add_argument("--author", default="agent")
    for name, hlp in (("resolve", "mark a thread resolved (reviewer only)"), ("reopen", "re-open a thread")):
        cx = cmsub.add_parser(name, help=hlp)
        cx.add_argument("spec", metavar="SPEC.tla")
        cx.add_argument("id", metavar="THREAD_ID")
    cmsub.add_parser("agent-instructions", help="print instructions to paste into your agent's instructions file")
    cm.set_defaults(func=cmd_comments, spec=None)

    s = sub.add_parser("serve", help="start the interactive local web explorer")
    s.add_argument("root", nargs="?", default=".", metavar="ROOT", help="workspace directory (default: .)")
    s.add_argument("--host", default="127.0.0.1")
    s.add_argument("--port", type=int, default=8765)
    s.add_argument("--no-browser", action="store_true", help="do not open a browser window")
    s.set_defaults(func=cmd_serve)
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:  # argparse: --help → 0, usage error → 2
        return int(exc.code or 0)
    if not getattr(args, "func", None):
        parser.print_help(sys.stderr)
        return EXIT_USAGE
    try:
        return args.func(args)
    except _CliError as exc:
        _err(str(exc))
        return exc.code
    except BrokenPipeError:  # pragma: no cover - e.g. `tlaviz render X.tla | head`
        return EXIT_OK
    except KeyboardInterrupt:  # pragma: no cover
        return 130
    except Exception as exc:
        if _tool_error(exc):
            _err(str(exc))
            return EXIT_TOOL
        raise


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())

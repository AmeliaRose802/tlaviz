"""Run the SANY front-end (``tla2sany.xml.XMLExporter``) and load its XML.

SANY parses *and semantically resolves* a specification (all ``EXTENDS`` /
``INSTANCE`` modules, operator references, levels).  We never re-implement any
of that: the analyzer works on the resolved tree exported here.

Public API
----------
* :func:`run_sany(path) <run_sany>` -> :class:`SanyResult`
  (``tree`` is ``None`` when SANY could not produce XML).
* :func:`parse_sany_messages(text) <parse_sany_messages>` -> ``list[Diagnostic]``
* :class:`SanyTree` - node table keyed by UID plus small accessors.

Exporter invocation (verified against TLC 2.19's ``tla2tools.jar``)::

    java -cp tla2tools.jar tla2sany.xml.XMLExporter -o -I <specdir> <abs path>.tla

``-o`` is "offline mode" (do not fetch the XSD to validate the output) and
``-I`` adds the spec directory to the module search path (without it, the
exporter only searches ``/`` and the jar's standard modules when given a path).
The XML goes to stdout; progress and error messages go to stderr.  When parsing
fails the exporter only prints a terse "Could not parse module" message, so we
then re-run ``tla2sany.SANY`` to obtain the detailed parse error locations.

Location semantics: lines and columns are 1-based and inclusive; columns count
UTF-16 code units, with TAB characters advancing to the next multiple of 8
(JavaCC's ``SimpleCharStream`` default).  :class:`SourceFile` maps them back to
Python string offsets.
"""

from __future__ import annotations

import os
import re
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path

from .ir import Diagnostic, Loc
from .tools import ToolNotFound, java_cmd, run

# OpDeclNode <kind> values (see sany.xsd).
CONSTANT_KIND = 2
VARIABLE_KIND = 3
BOUND_SYMBOL_KIND = 4

BUILTINS_FILENAME = "--TLA+ BUILTINS--"


# --------------------------------------------------------------------------
# Source files and SANY locations
# --------------------------------------------------------------------------


_LINE_SPLIT = re.compile(r"\r\n|\r|\n")


class SourceFile:
    """A source file with SANY-column -> string-offset mapping."""

    def __init__(self, path: str | None, text: str):
        self.path = path
        self.text = text
        self.lines = _LINE_SPLIT.split(text)
        self._colmaps: dict[int, list[int]] = {}

    @classmethod
    def read(cls, path: str) -> SourceFile:
        with open(path, encoding="utf-8", errors="replace", newline="") as fh:
            return cls(path, fh.read())

    def line(self, lineno: int) -> str:
        if 1 <= lineno <= len(self.lines):
            return self.lines[lineno - 1]
        return ""

    def _colmap(self, lineno: int) -> list[int]:
        """``colmap[i]`` = SANY column of character ``i`` of the line."""
        cm = self._colmaps.get(lineno)
        if cm is None:
            cm = []
            col = 1
            for ch in self.line(lineno):
                cm.append(col)
                if ch == "\t":
                    col = ((col - 1) // 8 + 1) * 8 + 1
                elif ord(ch) > 0xFFFF:
                    col += 2
                else:
                    col += 1
            cm.append(col)  # one past the end
            self._colmaps[lineno] = cm
        return cm

    def index(self, lineno: int, col: int) -> int:
        """String index (within the line) of the character at SANY column ``col``."""
        cm = self._colmap(lineno)
        # Columns are increasing: binary search for the last char with column <= col.
        lo, hi = 0, len(cm) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if cm[mid] <= col:
                lo = mid
            else:
                hi = mid - 1
        return lo

    def column(self, lineno: int, index: int) -> int:
        """SANY column of the character at string ``index`` within the line."""
        cm = self._colmap(lineno)
        index = max(0, min(index, len(cm) - 1))
        return cm[index]

    def slice(self, line: int, col: int, end_line: int, end_col: int) -> str:
        """Verbatim text between two inclusive SANY positions (newlines normalized to ``\\n``)."""
        if line < 1 or end_line < line or line > len(self.lines):
            return ""
        end_line = min(end_line, len(self.lines))
        start = self.index(line, col)
        end = self.index(end_line, end_col) + 1
        if line == end_line:
            return self.line(line)[start:end]
        parts = [self.line(line)[start:]]
        for ln in range(line + 1, end_line):
            parts.append(self.line(ln))
        parts.append(self.line(end_line)[:end])
        return "\n".join(parts)

    def slice_loc(self, loc: Loc) -> str:
        return self.slice(loc.line, loc.col, loc.end_line, loc.end_col)


# --------------------------------------------------------------------------
# XML tree
# --------------------------------------------------------------------------


def _text(elem: ET.Element | None) -> str | None:
    if elem is None:
        return None
    return (elem.text or "").strip()


def _int(elem: ET.Element | None) -> int | None:
    t = _text(elem)
    if t is None or t == "":
        return None
    try:
        return int(t)
    except ValueError:
        return None


def loc_of(elem: ET.Element) -> Loc | None:
    """``Loc`` of an XML node (``None`` when it has no location, e.g. builtins)."""
    loc = elem.find("location")
    if loc is None:
        return None
    fname = _text(loc.find("filename")) or ""
    if fname == BUILTINS_FILENAME:
        return None
    try:
        return Loc(
            file=fname,
            line=int(loc.find("line/begin").text),  # type: ignore[union-attr,arg-type]
            col=int(loc.find("column/begin").text),  # type: ignore[union-attr,arg-type]
            end_line=int(loc.find("line/end").text),  # type: ignore[union-attr,arg-type]
            end_col=int(loc.find("column/end").text),  # type: ignore[union-attr,arg-type]
        )
    except (AttributeError, TypeError, ValueError):
        return None


def level_of(elem: ET.Element) -> int | None:
    return _int(elem.find("level"))


def ref_uid(ref: ET.Element) -> int | None:
    """UID of a ``*Ref`` element (``<XRef><UID>n</UID></XRef>``)."""
    return _int(ref.find("UID"))


def first_child(elem: ET.Element | None) -> ET.Element | None:
    if elem is None:
        return None
    for ch in elem:
        return ch
    return None


def operator_ref(appl: ET.Element) -> ET.Element | None:
    """The ``*Ref`` element inside ``<operator>`` of an ``OpApplNode``."""
    return first_child(appl.find("operator"))


def operands(appl: ET.Element) -> list[ET.Element]:
    ops = appl.find("operands")
    return list(ops) if ops is not None else []


@dataclass
class BoundGroup:
    """One group of bound symbols of a quantifier/constructor (``x, y \\in S``)."""

    symbols: list[int]  # FormalParamNode UIDs
    tuple: bool = False
    domain: ET.Element | None = None  # None for unbounded


def bound_groups(appl: ET.Element) -> list[BoundGroup]:
    bs = appl.find("boundSymbols")
    if bs is None:
        return []
    groups: list[BoundGroup] = []
    for g in bs:
        syms = [ref_uid(r) for r in g.findall("FormalParamNodeRef")]
        is_tuple = g.find("tuple") is not None
        domain = None
        if g.tag == "bound":
            for ch in g:
                if ch.tag not in ("FormalParamNodeRef", "tuple"):
                    domain = ch
        groups.append(BoundGroup([s for s in syms if s is not None], is_tuple, domain))
    return groups


class SanyTree:
    """Node table of a SANY XML export, keyed by UID."""

    def __init__(self, root: ET.Element):
        self.xml = root
        self.root_module: str = _text(root.find("RootModule")) or ""
        self.entries: dict[int, ET.Element] = {}
        ctx = root.find("context")
        if ctx is not None:
            for entry in ctx.findall("entry"):
                uid = _int(entry.find("UID"))
                node = None
                for ch in entry:
                    if ch.tag != "UID":
                        node = ch
                        break
                if uid is not None and node is not None:
                    self.entries[uid] = node
        self.modules: dict[str, int] = {}  # module name -> ModuleNode UID
        self.module_order: list[str] = []  # order of <ModuleNodeRef> (dependency order)
        for ch in root:
            if ch.tag in ("ModuleNode", "ModuleNodeRef"):
                uid = ref_uid(ch) if ch.tag == "ModuleNodeRef" else None
                if uid is None:
                    continue
                node = self.entries.get(uid)
                if node is None:
                    continue
                name = _text(node.find("uniquename")) or ""
                if name and name not in self.modules:
                    self.modules[name] = uid
                    self.module_order.append(name)
        for uid, node in self.entries.items():  # nested/extra modules not listed at top level
            if node.tag == "ModuleNode":
                name = _text(node.find("uniquename")) or ""
                if name and name not in self.modules:
                    self.modules[name] = uid
                    self.module_order.append(name)

    # -- accessors ---------------------------------------------------------
    def node(self, uid: int | None) -> ET.Element | None:
        if uid is None:
            return None
        return self.entries.get(uid)

    def tag(self, uid: int | None) -> str | None:
        n = self.node(uid)
        return n.tag if n is not None else None

    def name(self, uid: int | None) -> str | None:
        n = self.node(uid)
        if n is None:
            return None
        return _text(n.find("uniquename"))

    def arity(self, uid: int | None) -> int:
        n = self.node(uid)
        if n is None:
            return 0
        return _int(n.find("arity")) or 0

    def level(self, uid: int | None) -> int | None:
        n = self.node(uid)
        return level_of(n) if n is not None else None

    def loc(self, uid: int | None) -> Loc | None:
        n = self.node(uid)
        return loc_of(n) if n is not None else None

    def decl_kind(self, uid: int | None) -> int | None:
        n = self.node(uid)
        if n is None or n.tag != "OpDeclNode":
            return None
        return _int(n.find("kind"))

    def params(self, uid: int | None) -> list[int]:
        """FormalParamNode UIDs of a user-defined operator's parameters."""
        n = self.node(uid)
        if n is None:
            return []
        ps = n.find("params")
        if ps is None:
            return []
        out = []
        for lp in ps.findall("leibnizparam"):
            r = lp.find("FormalParamNodeRef")
            u = ref_uid(r) if r is not None else None
            if u is not None:
                out.append(u)
        return out

    def body(self, uid: int | None) -> ET.Element | None:
        n = self.node(uid)
        if n is None:
            return None
        return first_child(n.find("body"))

    def is_recursive(self, uid: int | None) -> bool:
        n = self.node(uid)
        return n is not None and n.find("recursive") is not None

    def module_members(self, module: str) -> list[tuple[str, int | None, ET.Element]]:
        """``(tag, uid, element)`` for each member listed in a ModuleNode."""
        uid = self.modules.get(module)
        node = self.node(uid)
        if node is None:
            return []
        out = []
        for ch in node:
            if ch.tag in ("location", "level", "uniquename"):
                continue
            out.append((ch.tag, ref_uid(ch) if ch.tag.endswith("Ref") else None, ch))
        return out


# --------------------------------------------------------------------------
# SANY messages -> diagnostics
# --------------------------------------------------------------------------

_RANGE_RE = re.compile(
    r"^line (\d+), col (\d+) to line (\d+), col (\d+) of module (\S+)\s*$"
)
_AT_LINE_RE = re.compile(r"at line (\d+), column (\d+)")
_PARSING_FILE_RE = re.compile(r"^Parsing file (.+)$")
_SEMANTIC_PROC_RE = re.compile(r"^Semantic processing of module (\S+)")


def _module_of_path(p: str) -> str:
    return Path(p.strip()).stem


def parse_sany_messages(text: str) -> list[Diagnostic]:
    """Convert SANY's textual output (stdout+stderr) into diagnostics.

    Handles ``***Parse Error***`` blocks, lexical errors, ``Semantic errors:`` /
    ``Semantic warnings:`` blocks (``line X, col Y to line .., of module M``
    followed by the message), abort messages and missing-module errors.
    """
    lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    diags: list[Diagnostic] = []
    current_file: str | None = None
    i = 0
    n = len(lines)
    seen_parse_error = False

    def block(start: int) -> tuple[list[str], int]:
        """Lines until the next blank line."""
        out = []
        j = start
        while j < n and lines[j].strip() != "":
            out.append(lines[j].rstrip())
            j += 1
        return out, j

    while i < n:
        line = lines[i].rstrip()
        s = line.strip()
        m = _PARSING_FILE_RE.match(s)
        if m:
            current_file = _module_of_path(m.group(1))
            i += 1
            continue
        m = _SEMANTIC_PROC_RE.match(s)
        if m:
            current_file = m.group(1)
            i += 1
            continue
        if s == "***Parse Error***":
            j0 = i + 1
            while j0 < n and lines[j0].strip() == "":
                j0 += 1
            msg_lines, j = block(j0)
            # Include the "Residual stack trace" context block if present.
            if j + 1 < n and lines[j + 1].strip().startswith("Residual stack trace"):
                more, j = block(j + 1)
                msg_lines += more
            msg = "\n".join(msg_lines).strip() or "Parse error"
            first = msg.split("\n", 1)[0]
            lm = _AT_LINE_RE.search(first) or re.search(r"line (\d+), col (\d+)", first) or _AT_LINE_RE.search(msg)
            diags.append(
                Diagnostic(
                    "error",
                    "Parse error: " + msg,
                    current_file,
                    int(lm.group(1)) if lm else None,
                    int(lm.group(2)) if lm else None,
                )
            )
            seen_parse_error = True
            i = j
            continue
        if s.startswith("Lexical error"):
            lm = re.search(r"at line (\d+), column (\d+)", s)
            diags.append(
                Diagnostic(
                    "error",
                    s,
                    current_file,
                    int(lm.group(1)) if lm else None,
                    int(lm.group(2)) if lm else None,
                )
            )
            seen_parse_error = True
            i += 1
            continue
        if s in ("Semantic errors:", "Semantic warnings:"):
            severity = "error" if s.startswith("Semantic errors") else "warning"
            i += 1
            while i < n:
                t = lines[i].strip()
                if t.startswith("*** Errors") or t.startswith("*** Warnings") or t == "":
                    i += 1
                    continue
                rm = _RANGE_RE.match(t)
                if rm:
                    # Message follows after a blank line, until the next blank line.
                    j = i + 1
                    while j < n and lines[j].strip() == "":
                        j += 1
                    msg_lines, j = block(j)
                    diags.append(
                        Diagnostic(
                            severity,
                            "\n".join(msg_lines).strip() or t,
                            rm.group(5),
                            int(rm.group(1)),
                            int(rm.group(2)),
                        )
                    )
                    i = j
                    continue
                if t.startswith("Semantic errors") or t.startswith("Semantic warnings"):
                    break
                if t.startswith(("Fatal errors", "Exception", "*** Abort", "failed for node", "at ")):
                    break
                # Unlocated message ("Unknown location" etc.)
                msg_lines, j = block(i)
                msg = "\n".join(msg_lines).strip()
                if msg.lower() != "unknown location":
                    diags.append(Diagnostic(severity, msg, current_file))
                i = j
            continue
        if s.startswith("*** Abort messages"):
            i += 1
            location_module: str | None = None
            loc_line = loc_col = None
            while i < n:
                t = lines[i].strip()
                if t == "":
                    i += 1
                    continue
                if t.startswith("Exception in thread") or t.startswith("****** SANY") or t.startswith("Fatal errors"):
                    break
                rm = _RANGE_RE.match(t)
                if rm:
                    location_module = rm.group(5)
                    loc_line, loc_col = int(rm.group(1)), int(rm.group(2))
                    i += 1
                    continue
                if t.startswith("In module "):
                    location_module = t[len("In module "):].strip()
                    i += 1
                    continue
                if t == "Unknown location":
                    i += 1
                    continue
                msg_lines, j = block(i)
                msg = "\n".join(msg_lines).strip()
                # "Could not parse module X" just repeats an already reported parse error.
                if not (seen_parse_error and msg.startswith("Could not parse module")):
                    diags.append(Diagnostic("error", msg, location_module or current_file, loc_line, loc_col))
                i = j
            continue
        if s.startswith("File does not exist:") or s.startswith("Cannot find source file"):
            diags.append(Diagnostic("error", s, current_file))
            i += 1
            continue
        i += 1
    # Deduplicate (same message reported twice by different stages).
    out: list[Diagnostic] = []
    seen = set()
    for d in diags:
        key = (d.severity, d.message, d.file, d.line, d.col)
        if key not in seen:
            seen.add(key)
            out.append(d)
    return out


# --------------------------------------------------------------------------
# Running SANY
# --------------------------------------------------------------------------


@dataclass
class SanyResult:
    tree: SanyTree | None
    diagnostics: list[Diagnostic] = field(default_factory=list)
    ok: bool = False  # True iff XML was produced and no errors were reported
    output: str = ""  # raw (non-XML) SANY output


def _split_xml(stdout: str) -> tuple[str | None, str]:
    """Separate the XML document from messages printed on stdout."""
    idx = stdout.find("<?xml")
    if idx < 0:
        return None, stdout
    end_tag = "</modules>"
    end = stdout.find(end_tag, idx)
    if end < 0:
        return None, stdout
    end += len(end_tag)
    return stdout[idx:end], stdout[:idx] + stdout[end:]


def tlaps_library_dir() -> str | None:
    """Directory holding TLAPS.tla (tlapm's standard library), if tlapm is installed.

    ``$TLAVIZ_TLAPS_LIB`` overrides; otherwise ``<tlapm>/../lib/tlapm/stdlib``.
    """
    env = os.environ.get("TLAVIZ_TLAPS_LIB")
    if env:
        return os.path.abspath(env) if os.path.isfile(os.path.join(env, "TLAPS.tla")) else None
    import shutil

    exe = shutil.which("tlapm") or os.path.expanduser("~/.local/bin/tlapm")
    if not os.path.exists(exe):
        return None
    base = Path(os.path.realpath(exe)).parent.parent
    cand = base / "lib" / "tlapm" / "stdlib"
    return str(cand) if (cand / "TLAPS.tla").is_file() else None


def run_sany(path: str, *, timeout: float | None = 120, search_path: list[str] | None = None) -> SanyResult:
    """Run the SANY XML exporter on ``path`` (never raises for spec errors)."""
    spec = os.path.abspath(path)
    spec_dir = os.path.dirname(spec)
    if not os.path.isfile(spec):
        return SanyResult(None, [Diagnostic("error", f"File not found: {path}", path, source="tlaviz")])
    dirs = [spec_dir] + [os.path.abspath(d) for d in (search_path or [])]
    tlaps = tlaps_library_dir()
    if tlaps is not None and tlaps not in dirs:
        dirs.append(tlaps)  # TLAPS.tla & friends for proof modules (after the user's dirs)
    args = ["-o"]
    for d in dirs:
        args += ["-I", d]
    args.append(spec)
    try:
        cmd = java_cmd("tla2sany.xml.XMLExporter", args)
    except ToolNotFound as exc:
        return SanyResult(None, [Diagnostic("error", str(exc), path, source="tlaviz")])
    for attempt in range(2):
        res = run(cmd, cwd=spec_dir, timeout=timeout)
        if res.timed_out:
            return SanyResult(None, [Diagnostic("error", "SANY timed out", path, source="tlaviz")])
        xml_text, rest = _split_xml(res.stdout)
        messages = (rest + "\n" + res.stderr).strip()
        diags = parse_sany_messages(messages)
        # No XML and no reported spec error: the JVM failed (e.g. under memory pressure); try once more.
        if xml_text is not None or any(d.severity == "error" for d in diags):
            break
    tree: SanyTree | None = None
    if xml_text is not None:
        try:
            tree = SanyTree(ET.fromstring(xml_text))
        except ET.ParseError as exc:
            diags.append(Diagnostic("error", f"Could not read SANY XML output: {exc}", path, source="tlaviz"))
    if tree is None:
        # The exporter hides parse error details; ask SANY itself.
        try:
            res2 = run(java_cmd("tla2sany.SANY", [spec]), cwd=spec_dir, timeout=timeout)
            more = parse_sany_messages(res2.stdout + "\n" + res2.stderr)
            if any(d.severity == "error" for d in more):
                messages = (res2.stdout + "\n" + res2.stderr).strip()
                diags = more
        except ToolNotFound:
            pass
        if not any(d.severity == "error" for d in diags):
            tail = messages.strip().splitlines()[-1:] or ["SANY failed without a message"]
            diags.append(Diagnostic("error", tail[0], _module_of_path(spec)))
    ok = tree is not None and not any(d.severity == "error" for d in diags)
    return SanyResult(tree, diags, ok, messages)

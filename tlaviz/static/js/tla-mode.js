// CodeMirror 5 modes for TLA+ (with nested comments and PlusCal blocks) and TLC .cfg files.
/* global CodeMirror */

const KEYWORDS = new Set(
  ("MODULE EXTENDS CONSTANT CONSTANTS VARIABLE VARIABLES ASSUME ASSUMPTION AXIOM THEOREM LEMMA PROPOSITION COROLLARY " +
    "INSTANCE WITH LOCAL LET IN IF THEN ELSE CASE OTHER CHOOSE EXCEPT DOMAIN SUBSET UNION ENABLED UNCHANGED " +
    "RECURSIVE LAMBDA PROOF BY QED OBVIOUS OMITTED DEF DEFS USE HIDE HAVE TAKE WITNESS PICK SUFFICES NEW ACTION " +
    "STATE TEMPORAL ONLY PROVE DEFINE CONSTANT").split(" "),
);
const ATOMS = new Set(["TRUE", "FALSE", "BOOLEAN", "STRING", "Nat", "Int", "Real", "@"]);
const BUILTINS = new Set(
  ("Len Append Head Tail SubSeq Seq SelectSeq Cardinality IsFiniteSet Print PrintT Assert JavaTime TLCGet TLCSet " +
    "Permutations SortSeq ToString TLCEval RandomElement Any ToSet Max Min").split(" "),
);
const PCAL_KEYWORDS = new Set(
  ("algorithm fair process procedure macro define variables variable begin end while do if then else elsif either or " +
    "with await when skip goto call return assert print").split(" "),
);
const BACKSLASH_OPS = /^\\(in|notin|A|AA|E|EE|X|times|union|cup|cap|intersect|subseteq|subset|supseteq|supset|div|o|circ|cdot|leq|geq|ll|gg|prec|succ|preceq|succeq|sim|simeq|approx|cong|asymp|doteq|propto|wr|star|bullet|bigcirc|uplus|sqcap|sqcup|oplus|ominus|otimes|oslash|odot|lnot|neg|land|lor|equiv|sqsubset|sqsupset|sqsubseteq|sqsupseteq|models|vdash|dashv|in)\b/;

function startState() {
  return { depth: 0, pcal: false, pcalDepth: 0, inString: false, afterPcalEnd: false };
}

function tokenComment(stream, state) {
  while (!stream.eol()) {
    if (stream.match("(*")) {
      state.depth++;
    } else if (stream.match("*)")) {
      state.depth--;
      if (state.depth === 0) break;
    } else {
      stream.next();
    }
  }
  return "comment";
}

function tokenBase(stream, state) {
  // Inside a (non-PlusCal) block comment.
  if (state.depth > 0) {
    // A PlusCal algorithm: "(* --algorithm" or "(*--fair algorithm"
    return tokenComment(stream, state);
  }
  if (stream.sol() && stream.match(/^\s*-{4,}/)) {
    stream.skipToEnd();
    return "header";
  }
  if (stream.sol() && stream.match(/^\s*={4,}/)) {
    stream.skipToEnd();
    return "header";
  }
  if (stream.eatSpace()) return null;
  if (stream.match("\\*")) {
    stream.skipToEnd();
    return "comment";
  }
  if (stream.match(/^\(\*\s*--(fair\s+)?algorithm\b/)) {
    state.pcal = true;
    state.pcalDepth = 1;
    return "meta";
  }
  if (state.pcal && stream.match("(*")) {
    state.depth = 1;
    return tokenComment(stream, state);
  }
  if (state.pcal && stream.match("*)")) {
    state.pcalDepth--;
    if (state.pcalDepth <= 0) state.pcal = false;
    return "meta";
  }
  if (stream.match("(*")) {
    state.depth = 1;
    return tokenComment(stream, state);
  }
  if (stream.peek() === '"') {
    stream.next();
    let escaped = false, ch;
    while ((ch = stream.next()) != null) {
      if (ch === '"' && !escaped) break;
      escaped = !escaped && ch === "\\";
    }
    return "string";
  }
  if (stream.match(/^\\[bB][01]+/) || stream.match(/^\\[oO][0-7]+/) || stream.match(/^\\[hH][0-9a-fA-F]+/)) return "number";
  if (stream.match(/^\d+(\.\d+)?\b/)) return "number";
  if (stream.match(/^(WF|SF)_/)) return "keyword";
  if (stream.match(BACKSLASH_OPS)) return "operator";
  if (stream.match(/^(\/\\|\\\/|=>|<=>|==|\|->|->|<-|~>|\[\]|<>|\/=|#|<=|>=|=<|:=|::=|\|\||\.\.|@@|:>|\+\+|--|\*\*|\\\\|\^|'|~|=|<|>|\+|-|\*|\/|%|\||&|\$)/)) {
    return "operator";
  }
  if (stream.match(/^(<<|>>)/)) return "bracket";
  if (stream.match(/^[A-Za-z_][A-Za-z0-9_]*/)) {
    const word = stream.current();
    if (state.pcal) {
      if (stream.sol() || /^\s*$/.test(stream.string.slice(0, stream.start))) {
        if (stream.match(/^\s*:(?!=)/, false)) return "tag";
      }
      if (PCAL_KEYWORDS.has(word)) return "meta";
      if (word === "self") return "builtin";
    }
    if (KEYWORDS.has(word)) return "keyword";
    if (ATOMS.has(word)) return "atom";
    if (BUILTINS.has(word)) return "builtin";
    if (stream.peek() === "'") return "variable-2";
    // Definition at the start of a line:  Name(..) ==  /  f[x \in S] ==  /  a ++ b ==
    if (stream.start === stream.indentation() || /^\s*(LOCAL\s+)?$/.test(stream.string.slice(0, stream.start))) {
      if (stream.match(/^\s*(\([^)]*\)|\[[^\]]*\])?\s*==/, false)) return "def";
    }
    return "variable";
  }
  stream.next();
  return null;
}

CodeMirror.defineMode("tlaplus", () => ({
  startState,
  copyState: (s) => ({ ...s }),
  token(stream, state) {
    const style = tokenBase(stream, state);
    if (state.pcal && style !== "meta") return style ? `${style} pcal` : "pcal";
    return style;
  },
  blockCommentStart: "(*",
  blockCommentEnd: "*)",
  lineComment: "\\*",
}));
CodeMirror.defineMIME("text/x-tlaplus", "tlaplus");

const CFG_KEYWORDS = new Set(
  ("INIT NEXT SPECIFICATION INVARIANT INVARIANTS PROPERTY PROPERTIES CONSTANT CONSTANTS CONSTRAINT CONSTRAINTS " +
    "ACTION_CONSTRAINT ACTION_CONSTRAINTS SYMMETRY VIEW CHECK_DEADLOCK ALIAS POSTCONDITION").split(" "),
);

CodeMirror.defineMode("tlacfg", () => ({
  startState: () => ({ depth: 0 }),
  token(stream, state) {
    if (state.depth > 0) return tokenComment(stream, state);
    if (stream.eatSpace()) return null;
    if (stream.match("\\*")) { stream.skipToEnd(); return "comment"; }
    if (stream.match("(*")) { state.depth = 1; return tokenComment(stream, state); }
    if (stream.peek() === '"') {
      stream.next();
      let ch;
      while ((ch = stream.next()) != null && ch !== '"');
      return "string";
    }
    if (stream.match(/^\d+/)) return "number";
    if (stream.match(/^(<-|=|\{|\}|,|\.\.)/)) return "operator";
    if (stream.match(/^[A-Za-z_][A-Za-z0-9_]*/)) {
      const w = stream.current();
      if (CFG_KEYWORDS.has(w)) return "keyword";
      if (w === "TRUE" || w === "FALSE") return "atom";
      return "variable";
    }
    stream.next();
    return null;
  },
  blockCommentStart: "(*",
  blockCommentEnd: "*)",
  lineComment: "\\*",
}));
CodeMirror.defineMIME("text/x-tlacfg", "tlacfg");

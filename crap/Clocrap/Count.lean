import Clocrap.Bytes
import Clocrap.Lang

/-!
# Line classification

One pass over the bytes of a file decides, for every line, whether it is blank, comment or code.
Comment and string state carries from line to line, so a `//` inside a string is code and a `/*`
that opens on one line stays open until its `*/`.
-/

namespace Clocrap

/-- What one line holds. -/
inductive LineKind where
  /-- Only whitespace. -/
  | blank
  /-- Only comment text. -/
  | comment
  /-- Code, possibly with a trailing comment. -/
  | code
  deriving DecidableEq, Repr, Inhabited

instance : BEq LineKind := ⟨fun a b => decide (a = b)⟩

/-- Line totals for one file or a sum of files. -/
structure LineCounts where
  blank : Nat := 0
  comment : Nat := 0
  code : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace LineCounts

/-- Every line, of any kind. -/
def total (c : LineCounts) : Nat := c.blank + c.comment + c.code

/-- Adds one line of the given kind. -/
def record (c : LineCounts) : LineKind → LineCounts
  | .blank => { c with blank := c.blank + 1 }
  | .comment => { c with comment := c.comment + 1 }
  | .code => { c with code := c.code + 1 }

/-- Adds another set of totals to this one. -/
def add (c d : LineCounts) : LineCounts :=
  ⟨c.blank + d.blank, c.comment + d.comment, c.code + d.code⟩

end LineCounts

/-- Where the lexer is when a line begins. -/
inductive LexState where
  | code
  /-- Inside a block comment, with the nesting depth (1 when not nested). -/
  | block (depth : Nat)
  /-- Inside the string at this index in the syntax's `strings`. -/
  | str (index : Nat)
  deriving DecidableEq, Inhabited

/-- Whether `marker` starts at `USize` byte `i` of the line as its own token. -/
@[inline] def startsTokenU (s : @& ByteArray) (lineStart i : USize) (marker : @& ByteArray) : Bool :=
  hasAtU s i marker &&
    let first := byteAtU marker 0
    if first == 35 then i == lineStart || isWs (byteAtU s (i - 1))
    else if isAlpha first then
      if i == lineStart then true
      else let b := byteAtU s (i - 1); !(isAlnum b || b == 95)
    else true

/-- Whether `marker` starts at byte `i` of the line as its own token. A marker that begins with a
letter must not follow another identifier character, so `bar"` is not a raw string opener. A `#`
comment must follow whitespace or the start of the line, so `$#` in a shell script is not a
comment. -/
def startsToken (s : @& ByteArray) (lineStart i : Nat) (marker : @& ByteArray) : Bool :=
  startsTokenU s lineStart.toUSize i.toUSize marker

/-- The length of the character literal at `USize` byte `i`, if it is one, within a line ending at
`stop`. `'a'` and `'\n'` are literals; `'a` followed by anything else is a lifetime. -/
@[inline] def charLiteralLenU (s : @& ByteArray) (i stop : USize) : Option USize := Id.run do
  if stop ≤ i then return none
  let len := stop - i
  if len ≥ 3 && byteAtU s (i + 1) == 92 then
    let lim := i + 12
    let upto := if stop < lim then stop else lim
    let mut k : USize := i + 2
    while k < upto do
      if byteAtU s k == 39 then return some (k - i + 1)
      k := k + 1
    return none
  if len ≥ 3 && byteAtU s (i + 1) != 39 && byteAtU s (i + 2) == 39 then return some 3
  return none

def charLiteralLen (s : @& ByteArray) (i stop : Nat) : Option Nat :=
  (charLiteralLenU s i.toUSize stop.toUSize).map USize.toNat

/-- For each byte value, whether a comment, string or character literal can start with it. Code
bytes that cannot are skipped without trying every marker. -/
def markerStarts (syn : Syntax) : ByteArray := Id.run do
  let mut out := ByteArray.mk (Array.replicate 256 0)
  let mut firsts := syn.lineComments.map (byteAtU · 0) ++ syn.strings.map (byteAtU ·.opener 0)
  if let some block := syn.block then firsts := firsts.push (byteAtU block.opener 0)
  if syn.charLiterals then firsts := firsts.push 39
  for b in firsts do out := out.set! b.toNat 1
  return out

/-- Classifies the line `[start, stop)` (`USize`) of borrowed `s`, carrying the lexer state across
lines with a `USize` cursor (`0` `Std.Legacy.Range` allocations). `starts` is `markerStarts syn`. -/
def classifyLineU (s : @& ByteArray) (start stop : USize) (syn : @& Syntax) (starts : @& ByteArray)
    (state : LexState) : LineKind × LexState := Id.run do
  if allWsU s start stop then return (.blank, state)
  let mut state := state
  let mut hasCode := false
  let mut i : USize := start
  while i < stop do
    match state with
    | .block depth =>
      match syn.block with
      | none => state := .code
      | some block =>
        if hasAtU s i block.closer then
          i := i + block.closer.usize
          state := if depth ≤ 1 then .code else .block (depth - 1)
        else if block.nests && hasAtU s i block.opener then
          i := i + block.opener.usize
          state := .block (depth + 1)
        else i := i + 1
    | .str index =>
      hasCode := true
      let string := syn.strings[index]!
      let close := byteAtU string.closer 0
      while i < stop && byteAtU s i != close && byteAtU s i != 92 do i := i + 1
      if i ≥ stop then break
      if string.escapes && byteAtU s i == 92 then i := i + 2
      else if hasAtU s i string.closer then
        i := i + string.closer.usize
        state := .code
      else i := i + 1
    | .code =>
      let b := byteAtU s i
      if isWs b then
        i := i + 1
        continue
      if byteAtU starts b.toUSize == 0 then
        hasCode := true
        i := i + 1
        continue
      if syn.lineComments.any (startsTokenU s start i ·) then break
      if let some block := syn.block then
        if hasAtU s i block.opener then
          i := i + block.opener.usize
          state := .block 1
          continue
      hasCode := true
      if syn.charLiterals && b == 39 then
        if let some len := charLiteralLenU s i stop then
          i := i + len
          continue
      match syn.strings.findIdx? (fun st => startsTokenU s start i st.opener) with
      | some index =>
        i := i + syn.strings[index]!.opener.usize
        state := .str index
      | none => i := i + 1
  -- A string that cannot span lines ends with its line, even if it never closed.
  if let .str index := state then
    if !syn.strings[index]!.multiline then state := .code
  return (if hasCode then .code else .comment, state)

/-- Classifies the line `[start, stop)` of `s`, carrying the lexer state across lines. `starts`
is `markerStarts syn`. -/
def classifyLine (s : @& ByteArray) (start stop : Nat) (syn : @& Syntax) (starts : @& ByteArray)
    (state : LexState) : LineKind × LexState :=
  classifyLineU s start.toUSize stop.toUSize syn starts state

/-- The kind of every line of `s`, in order. A final line without a newline is a line, so the
number of lines matches `wc -l` for files that end in a newline and is one more for files that do
not. A file that is empty has no lines. -/
def lineKinds (s : @& ByteArray) (syn : Syntax) : Array LineKind := Id.run do
  let mut state := LexState.code
  let mut out := #[]
  let starts := markerStarts syn
  for (start, stop) in lineRangesU s do
    let (kind, next) := classifyLineU s start stop syn starts state
    out := out.push kind
    state := next
  return out

end Clocrap

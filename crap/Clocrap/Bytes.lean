import Init.Data.ByteSpan
import Clocrap.Str
/-!
# Bytes

Source files are read as bytes and scanned by `USize` index over borrowed `(@& ByteArray)` spans,
so a file that is not UTF-8 still counts and nothing is copied while scanning.
-/

namespace Clocrap

/-- The byte at `USize` offset `i`, or `0` past the end (0 allocations, borrowed `ByteArray`). -/
@[inline] def byteAtU (s : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < s.usize then
    s.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (ByteSpan.usize_toNat_le_size s))
  else 0

/-- The byte at `i`, or 0 past the end. -/
@[inline] def byteAt (s : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < s.size then s[i] else 0

/-- ASCII whitespace as Rust's `u8::is_ascii_whitespace` has it: space, tab, LF, FF and CR. -/
@[inline] def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 12 || b == 13

@[inline] def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

@[inline] def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

@[inline] def isAlnum (b : UInt8) : Bool := isAlpha b || isDigit b

/-- A letter, digit or `_`. -/
@[inline] def isWord (b : UInt8) : Bool := isAlnum b || b == 95

/-- Whether `pat` occurs in borrowed `s` at `USize` byte offset `i` (0-alloc scalarized `while` loop). -/
@[inline] def hasAtU (s : @& ByteArray) (i : USize) (pat : @& ByteArray) : Bool :=
  let psz := pat.usize
  let ssz := s.usize
  if psz > ssz || i > ssz - psz then false
  else
    Id.run do
      let mut k : USize := 0
      let mut same : Bool := true
      while k < psz && same do
        if byteAtU s (i + k) == byteAtU pat k then
          k := k + 1
        else
          same := false
      return same

/-- Whether `pat` occurs in `s` at byte `i`. -/
@[inline] def hasAt (s : @& ByteArray) (i : Nat) (pat : @& ByteArray) : Bool :=
  if i + pat.size > s.size then false
  else hasAtU s i.toUSize pat

/-- Whether bytes `[start, stop)` (`USize`) are all whitespace (0-alloc scalarized `while` loop). -/
@[inline] def allWsU (s : @& ByteArray) (start stop : USize) : Bool := Id.run do
  let mut k : USize := start
  let mut ok : Bool := true
  while k < stop && ok do
    if isWs (byteAtU s k) then
      k := k + 1
    else
      ok := false
  return ok

/-- Whether bytes `start` to `stop` (exclusive) are all whitespace. -/
@[inline] def allWs (s : @& ByteArray) (start stop : Nat) : Bool :=
  if stop ≤ start then true
  else allWsU s start.toUSize stop.toUSize

/-- The `[start, stop)` `USize` byte ranges of the lines of `s`, without their `\n`. -/
def lineRangesU (s : @& ByteArray) : Array (USize × USize) := Id.run do
  let mut out : Array (USize × USize) := #[]
  let mut start : USize := 0
  let n := s.usize
  let mut k : USize := 0
  while k < n do
    if byteAtU s k == 10 then
      out := out.push (start, k)
      start := k + 1
    k := k + 1
  if start < n then out := out.push (start, n)
  return out

/-- The `[start, stop)` byte ranges of the lines of `s`, without their `\n`. A final line with no
newline is a line; an empty file has none. -/
def lineRanges (s : @& ByteArray) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut start : USize := 0
  let n := s.usize
  let mut k : USize := 0
  while k < n do
    if byteAtU s k == 10 then
      out := out.push (start.toNat, k.toNat)
      start := k + 1
    k := k + 1
  if start < n then out := out.push (start.toNat, n.toNat)
  return out

private def ascii1Strings : Array String :=
  (Array.range 128).map fun c => String.singleton (Char.ofNat c)

/-- Decodes borrowed span `sp` in `s` via `ByteSpan.fromUTF8?`, replacing invalid UTF-8 bytes
without an intermediate `s.extract` or `List` allocation. -/
def textOfSpan (s : @& ByteArray) (sp : ByteSpan) : String :=
  if sp.len == 0 then ""
  else if sp.len == 1 then
    let b := ByteSpan.getU8 s sp 0
    if b < 128 then ascii1Strings[b.toNat]! else "\uFFFD"
  else
    match ByteSpan.fromUTF8? s sp with
    | some t => t
    | none =>
      Id.run do
        let mut out := ""
        let mut k : USize := 0
        while k < sp.len do
          let c := ByteSpan.getU8 s sp k
          out := out.push (if c < 128 then Char.ofNat c.toNat else '\uFFFD')
          k := k + 1
        return out

/-- The bytes `[start, stop)` (`USize`) as a `String`, replacing invalid UTF-8 via `ByteSpan.fromUTF8?`. -/
@[inline] def textOfU (s : @& ByteArray) (start stop : USize) : String :=
  if stop ≤ start then ""
  else textOfSpan s (ByteSpan.ofOffLen s start (stop - start))

/-- The bytes `start` to `stop` as a string, replacing invalid UTF-8. -/
@[inline] def textOf (s : @& ByteArray) (start stop : Nat) : String :=
  if stop ≤ start then ""
  else textOfU s start.toUSize stop.toUSize

/-- The Unicode scalar starting at `USize` byte offset `i` and its length in bytes (`UInt32 × USize`,
unboxed into 2 registers by `compiler.unboxScalars`); an invalid lead sequence reads as U+FFFD of
length 1. -/
def decodeAt (s : @& ByteArray) (i : USize) : UInt32 × USize :=
  let b0 := byteAtU s i
  if b0 < 0x80 then
    (b0.toUInt32, 1)
  else if b0 &&& 0xE0 == 0xC0 then
    let b1 := byteAtU s (i + 1)
    if b1 &&& 0xC0 == 0x80 then
      (((b0 &&& 0x1F).toUInt32 <<< 6) ||| (b1 &&& 0x3F).toUInt32, 2)
    else
      (0xFFFD, 1)
  else if b0 &&& 0xF0 == 0xE0 then
    let b1 := byteAtU s (i + 1)
    let b2 := byteAtU s (i + 2)
    if (b1 &&& 0xC0 == 0x80) && (b2 &&& 0xC0 == 0x80) then
      (((b0 &&& 0x0F).toUInt32 <<< 12) ||| ((b1 &&& 0x3F).toUInt32 <<< 6) ||| (b2 &&& 0x3F).toUInt32, 3)
    else
      (0xFFFD, 1)
  else if b0 &&& 0xF8 == 0xF0 then
    let b1 := byteAtU s (i + 1)
    let b2 := byteAtU s (i + 2)
    let b3 := byteAtU s (i + 3)
    if (b1 &&& 0xC0 == 0x80) && (b2 &&& 0xC0 == 0x80) && (b3 &&& 0xC0 == 0x80) then
      (((b0 &&& 0x07).toUInt32 <<< 18) ||| ((b1 &&& 0x3F).toUInt32 <<< 12) |||
       ((b2 &&& 0x3F).toUInt32 <<< 6) ||| (b3 &&& 0x3F).toUInt32, 4)
    else
      (0xFFFD, 1)
  else
    (0xFFFD, 1)

/-- A string whose order is path order as Rust's `PathBuf` has it: component by component, each
compared as bytes, so `a/b` sorts before `a-b/c`. Sorting by the key splits each path once instead
of at every comparison. -/
def pathKey (p : String) : String := Id.run do
  -- An absolute path's root component sorts before any name, and each separator below any byte
  -- of a name, so a component sorts before the longer names it is a prefix of.
  let mut out := if p.startsWith "/" then "\x00" else ""
  let mut pending := false
  for c in p.toList do
    if c == '/' then
      pending := true
    else
      if pending && !(out.isEmpty || out == "\x00") then out := out.push '\x01'
      pending := false
      out := out.push c
  return out

/-- Path order: see `pathKey`. -/
def pathLt (a b : String) : Bool := pathKey a < pathKey b

/-- `s` without `pre` in front, or `none` when it does not start with it. -/
def stripPrefix? (s pre : String) : Option String :=
  if s.startsWith pre then some (s.drop pre.length).toString else none

/-- `s` without `suf` at the end, or `none` when it does not end with it. -/
def stripSuffix? (s suf : String) : Option String :=
  if s.endsWith suf then some (s.dropEnd suf.length).toString else none

/-- The text before and after the first `sep`. -/
def splitOnce? (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | first :: rest@(_ :: _) => some (first, sep.intercalate rest)
  | _ => none

/-- The text before and after the last `sep`. -/
def rsplitOnce? (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | parts@(_ :: _ :: _) => some (sep.intercalate parts.dropLast, parts.getLast!)
  | _ => none

/-- `s` without trailing whitespace. -/
def trimEnd (s : String) : String := (s.trimAsciiEnd).toString

end Clocrap

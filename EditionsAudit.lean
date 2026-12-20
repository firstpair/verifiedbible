import Editions.Maritime

/-! Read the complete source tables back from the compiled objects.
Keep every empty position visible in the chapter length. Independent
tokenization makes drift between the pointed text and word lists fatal. -/
open Bible.Canon Bible.Editions

namespace EditionAudit

private def putWord (cs : List Char) (words : List String) :=
  if cs.isEmpty then words else String.ofList cs.reverse :: words

def normalized (s : String) : List String := Id.run do
  let mut seen := []
  let mut words := []
  for c in s.toList do
    if c.isWhitespace || c = '־' || c = '\u00a0' then
      words := putWord seen words
      seen := []
    else if 'א' ≤ c && c ≤ 'ת' then seen := c :: seen
  return (putWord seen words).reverse

def display (lang : Language) (b : Book) (t : Text) : IO Unit := do
  if t.isEmpty then return
  let sizes := String.intercalate " " (t.toList.map fun a => toString a.size)
  IO.println s!"B\t{lang.code}\t{b.code}\t{sizes}"
  for (r, l) in lines texts lang b do
    let tokens := if lang = .he then normalized l.text else l.text.splitOn " "
    if tokens != l.words then
      throw (IO.userError ("Word mismatch in " ++ r.code))
    let words := String.intercalate " " tokens
    let refs := String.intercalate " " ((l.douay b).map Ref.code)
    IO.println s!"V\t{r.code}\t{l.text}\t{words}\t{refs}"

end EditionAudit

def main : IO Unit := do
  for lang in Language.all do
    for b in Book.all do EditionAudit.display lang b (texts lang b)
    for (s,r,t) in waterIndex lang do
      IO.println s!"T\t{lang.code}\t{s.code}\t{r.code}\t{t.label}"
      if t = .«Story passages» then
        for (d, passage) in stories lang s do
          if d = r then
            let some start := passage.head? | throw (IO.userError "Empty episode")
            IO.println s!"S\t{lang.code}\t{s.code}\t{r.code}\t{start.code}"

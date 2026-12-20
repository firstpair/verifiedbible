import Variants

/-! Stream the actual local keys, printed forms, proof names and
maritime annotations. The independent reader comparison checks the
same relations using its own verse, name and parallel lookups. -/
open Bible.Canon Bible.Editions Bible.Versions Bible.Variants

private def emit (fields : List String) : IO Unit :=
  IO.println (String.intercalate "\t" fields)

private def itemKeys (item : Bible.Register.Reading) :=
  String.intercalate " " (item.keys.map Key.id)

private def checkLine (lang : Version) (r : Ref) (l : Line) : IO Unit := do
  let note := reader.note lang r
  for item in Bible.Variants.supplement lang r do
    emit ["S",lang.code,r.code,item.name.toString,itemKeys item]
  let mut before := l.wording.opening
  for (f,gap) in l.wording.rest do
    let some key := f.spelling | throw (IO.userError ("Unnamed form at " ++ r.code))
    unless key ∈ note.names do throw (IO.userError ("Missing local name at " ++ r.code))
    emit ["F",lang.code,r.code,key.id,before,f.word]
    before := before ++ f.word ++ gap
  unless before == l.text do throw (IO.userError ("Wording mismatch at " ++ r.code))
  for k in note.names do
    if !k.isSubject then
      unless k == .lord do throw (IO.userError ("Unexpected key " ++ k.id))
      continue
    let hits := direct reader lang k r
    if hits.isEmpty then throw (IO.userError s!"No proof at {lang.code} {r.code} for {k.id}")
    for t in note.waters do
      if (wet reader lang k t r).isEmpty then throw (IO.userError s!"Missing topic at {r.code}")
    for a in note.anchors r.book do
      if (inStory reader lang k a r).isEmpty then throw (IO.userError s!"Missing story at {r.code}")
    emit ["K",lang.code,r.code,k.id,String.intercalate " " (hits.map (·.name.toString)),
          String.intercalate "|" (note.waters.map Topic.label),
          String.intercalate " " ((note.anchors r.book).map Ref.code)]

def main : IO Unit := do
  for (_,item) in Bible.Versions.supplement do
    emit ["R",item.name.toString,itemKeys item]
  for lang in Version.all do
    for b in Book.all do
      for (r,k) in extra lang b do emit ["D",lang.code,r.code,k.id]
      for (r,l) in lines reader.texts lang b do checkLine lang r l

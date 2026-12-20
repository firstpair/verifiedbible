import Versions

/-! Read the actual compiled tables. Print one record per verse with
its native indexes. Keep empty positions in the chapter length. -/
open Bible.Canon Bible.Editions Bible.Versions

namespace VersionAudit

def join (rs : List Ref) := String.intercalate " " (rs.map Ref.code)

def emit (fields : List String) : IO Unit := IO.println (String.intercalate "\t" fields)

def display (lang : Version) (b : Book) : IO Unit := do
  let text := reader.texts lang b
  let notes := reader.indexes lang b
  unless text.map Array.size == notes.map Array.size do
    throw (IO.userError s!"Index dimensions differ at {lang.code} {b.code}")
  if text.isEmpty then return
  emit ["B",lang.code,b.code,String.intercalate " " (text.toList.map fun p => toString p.size)]
  for (r, l) in lines reader.texts lang b do
    let n := reader.note lang r
    unless (find reader.texts lang r).map Line.text == some l.text do
      throw (IO.userError s!"Verse lookup differs at {lang.code} {r.code}")
    if lang != .he && String.intercalate " " l.words != l.text then
      throw (IO.userError s!"Tokens differ at {lang.code} {r.code}")
    if (reader.proofs lang r).isEmpty then
      throw (IO.userError s!"No reading at {lang.code} {r.code}")
    let mut changes := #[]
    for other in Version.all do
      if other == lang || (reader.texts other b).isEmpty then continue
      let targets := reader.parallels lang other r
      if targets != [r] then
        changes := changes.push (other.code ++ ":" ++ join targets)
    emit ["V",r.code,l.text,join (toDouay reader.texts lang r),
      String.intercalate " " (n.names.map Key.id),String.intercalate "|" (n.waters.map Topic.label),
      join (n.anchors b),String.intercalate "|" changes.toList]

end VersionAudit

open VersionAudit

def main : IO Unit := do
  for lang in Version.all do
    for b in Book.all do display lang b
  for b in Book.all do
    for (c,loc) in placed b do
      emit ["Q",c.text.name.toString,join (Places b loc .la),join (Places b loc .it),
        join (Places b loc .ru)]
  for (r, item) in supplement do
    emit ["R",r.code,item.name.toString,String.intercalate " " (item.keys.map Key.id)]

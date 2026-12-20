import Maritime

/-! Compare actual verse, theorem and catalog identifiers. Keep overlapping
episodes separate and retain every part of a split local verse. -/
open Bible.Canon Bible.Register Bible.Versions Bible.Maritime

private def emit (fields : List String) := IO.println (String.intercalate "\t" fields)
private def refs (xs : List Ref) := String.intercalate " " (xs.map Ref.code)

private def subjects (edition : Edition) (r : Ref) :=
  match edition with
  | .douay => ((lookup library r).map Verse.names).getD [] |>.filter Key.isSubject
  | .other lang => (reader.note lang r).names.filter Key.isSubject

private def names (items : List Reading) :=
  String.intercalate " " (items.map (fun m => m.name.toString)).eraseDups

private def scan (e : Selection) (edition : Edition) : IO Unit := do
  let rr := e.passage edition
  let selected := e.selected edition
  unless rr.isEmpty == selected.isEmpty do
    throw (IO.userError s!"Focus mismatch {edition.code} {e.anchor.code}")
  if rr.isEmpty then return
  let loc := [e.anchor.code, edition.code]
  emit (["P"] ++ loc ++ [refs rr, refs selected])
  for r in rr do
    let models := edition.models r
    if r ∈ selected then
      unless models.any (·.name == e.model) do throw (IO.userError s!"Missing proof at {r.code}")
    let quotations := (edition.quotations r).map fun c => c.text.name.toString
    emit (["V"] ++ loc ++ [r.code, names models, String.intercalate " " quotations])
    for k in subjects edition r do
      let hits := edition.direct k r
      if hits.isEmpty then throw (IO.userError s!"Missing subject {k.id} at {r.code}")
      emit (["K"] ++ loc ++ [r.code, k.id, names hits])

def main : IO Unit := do
  for (e, story) in questions.zip Bible.Concordance.stories do
    unless e.refs == story.refs do throw (IO.userError s!"Wrong passage for {story.title}")
    emit ["Q",e.anchor.code,story.title,e.focus.code,e.model.toString]
    for edition in Edition.all do scan e edition

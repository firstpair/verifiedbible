import Concordance
import Std.Data.HashMap

open Bible.Canon Bible.Concordance

private def identity : Key → String × String
  | .person _ p => ("person", p.slug)
  | .entry e =>
    match e.kind with
    | .place => ("place", "")
    | .people => ("people", "")
    | .spelling => ("spelling", "")
    | .other => ("other", "")

-- Emit the actual evaluated fields and relationship targets. The Python
-- checker rejects tabs and newlines in source strings and rebuilds the files.
def main : IO Unit := do
  let out ← IO.getStdout
  for profile in directory do
    let (group, slug) := identity profile.key
    let key := profile.key.id
    out.putStrLn (String.intercalate "\t"
      (["P", key, group, slug, profile.english, profile.hebrew, profile.greek,
        profile.strong, profile.kind, profile.era, profile.summary, profile.detail] ++
        profile.aliases))
    for (label, keys) in profile.relations do
      out.putStrLn (String.intercalate "\t" (["R", key, label] ++ keys.map Key.id))
  for (key, note) in lexicalNotes do
    out.putStrLn (String.intercalate "\t" ["L", key.id, note])
  for (key, entries) in exclusions do
    for (r, targets) in entries do
      let some line := lookup library r | throw (IO.userError r.code)
      unless key ∈ line.names ∧ targets.all (fun k => decide (k ∈ line.names)) do
        throw (IO.userError s!"No co-occurrence for {key.id} at {r.code}")
      out.putStrLn (String.intercalate "\t" (["X", key.id, r.code] ++ targets.map Key.id))
  let profiles := Std.HashMap.ofList (directory.map fun p => (p.key.id, p))
  for (r, line) in rows library do
    for key in line.names do
      let .entry e := key | continue
      unless e.kind = .spelling do continue
      let some p := profiles[key.id]? | throw (IO.userError key.id)
      let forms := line.wording.formsFor key
      unless !forms.isEmpty && forms.all (fun f => f.word == p.english && f.spelling == some key) do
        throw (IO.userError s!"Spelling disagrees with {p.english} at {r.code}")
      let hits := bearersAt p r
      unless hits.isEmpty == (lexicalAt p r).isSome do
        throw (IO.userError s!"Missing or redundant explanation for {key.id} at {r.code}")
      let proofs := (bearerProofs p r).map Prod.fst
      unless hits.all (fun k => decide (k ∈ proofs)) do
        throw (IO.userError s!"Missing direct proof for {key.id} at {r.code}")
      out.putStrLn (String.intercalate "\t" (["B", r.code, key.id] ++ hits.map Key.id))
  for story in stories do
    out.putStrLn (String.intercalate "\t" (["E", story.title] ++ story.refs.map Ref.code))

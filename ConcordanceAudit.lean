import Concordance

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
  for story in stories do
    out.putStrLn (String.intercalate "\t" (["E", story.title] ++ story.refs.map Ref.code))

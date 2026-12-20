import Canon

open Bible.Canon

-- Tab-separated output keeps the exact English spelling and punctuation.
-- The verifier also checks that addresses are in canonical order and unique.
def main : IO Unit := do
  let out ← IO.getStdout
  for (r, line) in rows library do
    let keys := String.intercalate "," (line.names.map Key.id)
    let topics := String.intercalate "," (line.waters.map Topic.label)
    let tokens := line.wording.rest.map fun (f, _) => f.word ++ "=" ++ (f.spelling.map Key.id).getD ""
    out.putStrLn (String.intercalate "\t" [r.code, line.text, keys, topics,
      String.intercalate "," tokens, toString line.wording.sourceTitle])
  for group in episodes do
    out.putStrLn ("@\t" ++ String.intercalate "," (group.map Ref.code))
  for note in greekSubscriptions do
    let forms := note.forms.map fun (key, word) => key.id ++ "=" ++ word
    out.putStrLn (String.intercalate "\t" ["el", note.greek.code, note.douay.code,
      note.text, String.intercalate "," forms])
  for form in septuagintForms do
    out.putStrLn (String.intercalate "\t" ["lxx", form.key.id, form.source.code ++ form.part,
      form.douay.code, form.word])

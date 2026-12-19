import Canon

open Bible.Canon

-- Tab-separated output keeps the exact English spelling and punctuation.
-- The verifier also checks that addresses are in canonical order and unique.
def main : IO Unit := do
  let out ← IO.getStdout
  for (r, line) in rows library do
    let keys := String.intercalate "," (line.names.map Key.id)
    let topics := String.intercalate "," (line.waters.map Topic.label)
    out.putStrLn (String.intercalate "\t" [r.code, line.text, keys, topics])
  for group in episodes do
    out.putStrLn ("@\t" ++ String.intercalate "," (group.map Ref.code))

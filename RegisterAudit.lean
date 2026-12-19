import Register

open Bible.Canon Bible.Register

def main : IO Unit := do
  let stream ← IO.getStdout
  for (r, _) in rows library do
    let citations := (arguments r).map fun item =>
      item.name.toString ++ "=" ++ String.intercalate "+" ((item.keys.map Key.id).mergeSort)
    stream.putStrLn (r.code ++ "\t" ++ String.intercalate "," citations)

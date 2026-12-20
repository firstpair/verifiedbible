import Citations

open Bible.Canon Bible.Register Bible.Citations

def main : IO Unit := do
  let stream ← IO.getStdout
  for c in directory do
    let e := c.text
    unless e.words == e.sourceWords do throw (IO.userError s!"Word lists differ for {e.name}")
    stream.putStrLn (String.intercalate "\t" [
      e.name.toString, c.page, e.hebrew.code, toString e.offset,
      String.intercalate " " e.words, String.intercalate " " (c.refs.map Ref.code),
      String.intercalate " " ((e.imports.map fun k => k.toString).mergeSort),
      String.intercalate " " ((companions c).map fun a => a.name.toString),
      toString e.abbreviated])

import Psalter

open Bible.Canon Bible.Psalter

private def refs (rs : List Ref) := String.intercalate " " (rs.map Ref.code)

def main : IO Unit := do
  let out ← IO.getStdout
  for l in verses book do
    out.putStrLn (String.intercalate "\t"
      ["H", l.ref.code, String.intercalate " " l.words, toString l.cut])
  for row in Bible.Psalter.rows do
    out.putStrLn (String.intercalate "\t" ("C" :: editions.map fun e =>
      ((row.address e).map Ref.code).getD "-"))
  for a in images do
    out.putStrLn (String.intercalate "\t" ("W" :: editions.map fun e => refs (a.span e)))
  for c in Bible.Citations.citationsPsa do
    out.putStrLn (String.intercalate "\t" ("Q" :: toString c.text.name ::
      editions.map fun e => refs ((locations c.text e).getD [])))
  for (r,v) in Bible.Canon.rows library do
    if r.book == .Psa then
      out.putStrLn (String.intercalate "\t"
        ["D", r.code, String.intercalate " " (v.names.map Key.id), toString (v.waters.contains waterTopic)])

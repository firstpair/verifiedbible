import Concordance

/-! Exact lookups in the local compiled Bible. Run with lean --run Lookup.lean. -/
open Bible.Canon Bible.Concordance Bible.Register

private def usage := String.intercalate "\n" [
  "lean --run Lookup.lean verse Act.27.27",
  "lean --run Lookup.lean name Jonas",
  "lean --run Lookup.lean key jonah",
  "lean --run Lookup.lean bearers tobias Tob.4.1",
  "lean --run Lookup.lean proofs jonah",
  "lean --run Lookup.lean proofs jonah \"Ships & boats\"",
  "lean --run Lookup.lean talmud king-david",
  "lean --run Lookup.lean water \"Ships & boats\" jonah",
  "lean --run Lookup.lean story \"Four anchors in the dark\"",
  "lean --run Lookup.lean stories",
  "lean --run Lookup.lean topics"
]

private def parseAddress (s : String) : Option Ref := do
  let [b, c, v] := s.splitOn "." | none
  let book ← Book.all.find? (fun k => k.code == b)
  let r : Ref := ⟨book, ← c.toNat?, ← v.toNat?⟩
  if r.code == s then some r else none

private def line (label : String) (values : List String) : IO Unit := do
  if !values.isEmpty then IO.println (label ++ " · " ++ String.intercalate ", " values)

private def displayVerse (r : Ref) : IO Unit := do
  let some v := lookup library r | throw (IO.userError ("Unknown verse " ++ r.code))
  IO.println (r.code ++ "  " ++ v.text)
  line "Names" (v.names.map Key.id)
  line "Water" (v.waters.map Topic.label)
  line "Episodes" ((atAddress stories r).map Episode.title)
  line "Arguments" ((arguments r).map (fun item => item.name.toString))
  for f in septuagintForms do
    if f.douay == r then IO.println s!"STEP LXX {f.source.code}{f.part} · {f.word} · {f.key.id}"
  for n in greekSubscriptions do
    if n.douay == r then IO.println s!"Greek closing note {n.greek.code} · {n.text}"

private def displayName (p : Profile) : IO Unit := do
  IO.println s!"{p.english}  [{p.key.id}]"
  IO.println p.summary
  line "Forms" (([p.hebrew,p.greek,p.strong] ++ p.aliases).filter (· != ""))
  if let some k := p.shared? then IO.println s!"Verified Talmud · {k.slug}"
  for (label, keys) in p.relations do line label (keys.map Key.id)
  let refs := byName library p.key
  line s!"Verses ({refs.length})" (refs.map Ref.code)
  for f in septuagintByName p.key do
    IO.println s!"STEP LXX {f.source.code}{f.part} · {f.word} · parallel {f.douay.code}"
  for n in subscriptionsByName p.key do
    for (key, word) in n.forms do
      if key == p.key then IO.println s!"Greek closing note {n.greek.code} · {word}"
  line "Episodes" ((byKey p.key).map Episode.title)

private def displayProfiles (pp : List Profile) : IO Unit := do
  if pp.isEmpty then throw (IO.userError "No matching name")
  for p in pp do displayName p

private def selectProofs (id : String) (label : Option String) : IO Unit := do
  let some p := directory.find? (fun entry => entry.key.id == id)
    | throw (IO.userError ("Unknown key " ++ id))
  let hits ← match label with
    | none => pure (directNamed p.key)
    | some value => do
      let some topic := Topic.all.find? (fun t => t.label == value)
        | throw (IO.userError ("Unknown water topic " ++ value))
      pure (directAtWater p.key topic)
  IO.println s!"{hits.length} direct proof links for {p.key.id}"
  for (r, item) in hits do IO.println s!"{r.code}  {item.name}"

private def selectWater (label : String) (id : Option String) : IO Unit := do
  let some topic := Topic.all.find? (fun t => t.label == label)
    | throw (IO.userError ("Unknown water topic " ++ label))
  let refs ← match id with
    | none => pure (byWater library topic)
    | some k => do
      let some p := directory.find? (fun entry => entry.key.id == k)
        | throw (IO.userError ("Unknown key " ++ k))
      pure (atWater library p.key topic)
  IO.println s!"{refs.length} matching verses"
  for r in refs do IO.println r.code

def main (args : List String) : IO Unit := do
  match args with
  | ["verse", address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayVerse r
  | ["name", term] => displayProfiles (matching directory term)
  | ["key", id] => displayProfiles (directory.filter (fun p => p.key.id == id))
  | ["bearers", id, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    let some _ := lookup library r | throw (IO.userError ("Unknown verse " ++ address))
    let some p := directory.find? (fun entry => entry.key.id == id)
      | throw (IO.userError ("Unknown key " ++ id))
    let keys := bearersAt p r
    IO.println s!"{keys.length} indexed bearers of {p.english} at {address}"
    for key in keys do
      IO.println key.id
      line "Direct proofs" ((directAt key r).map (fun item => item.name.toString))
  | ["talmud", slug] => displayProfiles (byIdentity directory ⟨slug⟩)
  | ["proofs", id] => selectProofs id none
  | ["proofs", id, label] => selectProofs id (some label)
  | ["water", label] => selectWater label none
  | ["water", label, id] => selectWater label (some id)
  | ["stories"] =>
    for s in stories do line s.title (s.refs.map Ref.code)
  | ["topics"] =>
    for t in Topic.all do IO.println t.label
  | ["story", title] =>
    let some s := stories.find? (fun e => e.title == title)
      | throw (IO.userError ("Unknown episode " ++ title))
    for r in s.refs do displayVerse r
  | [] | ["--help"] => IO.println usage
  | _ => throw (IO.userError usage)

import Concordance
import Psalter
import Editions

/-! Exact lookups in the local compiled Bible. Run with lean --run Lookup.lean. -/
open Bible.Canon Bible.Concordance Bible.Register
open Bible.Citations (Citation)

private def usage := String.intercalate "\n" [
  "lean --run Lookup.lean verse Act.27.27",
  "lean --run Lookup.lean edition he Jon.1.3",
  "lean --run Lookup.lean edition el Act.27.27",
  "lean --run Lookup.lean parallels Psa.103.26",
  "lean --run Lookup.lean waters he \"Ships & boats\" jonah",
  "lean --run Lookup.lean name Jonas",
  "lean --run Lookup.lean key jonah",
  "lean --run Lookup.lean bearers tobias Tob.4.1",
  "lean --run Lookup.lean printed god Jon.1.6",
  "lean --run Lookup.lean printed lord Job.37.23",
  "lean --run Lookup.lean proofs jonah",
  "lean --run Lookup.lean proofs jonah \"Ships & boats\"",
  "lean --run Lookup.lean talmud king-david",
  "lean --run Lookup.lean quotations Psa.5.5",
  "lean --run Lookup.lean hebrew Psa.5.4",
  "lean --run Lookup.lean psalm he Psa.104.26",
  "lean --run Lookup.lean source Talmud.VigilanceInEveningAndMorning.consequence",
  "lean --run Lookup.lean quotations name noah",
  "lean --run Lookup.lean quotations water \"Ships & boats\" noah",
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

private def displayQuotation (c : Citation) (models : List Reading) : IO Unit := do
  let e := c.text
  let lead := if e.abbreviated then " after the abbreviated name" else ""
  IO.println s!"Hebrew {e.hebrew.code} · {c.page} · {e.length} words{lead}"
  IO.println (String.intercalate " " e.words)
  line "Douay" (c.refs.map Ref.code)
  IO.println s!"Wording · {e.name}"
  for m in models do
    let links := m.imports.filter fun k => decide (k ∈ e.imports)
    line m.name.toString (links.map fun k => k.toString)

private def quotations (items : List Citation) : IO Unit := do
  IO.println (if items.length == 1 then "1 quotation check" else s!"{items.length} quotation checks")
  for c in items do displayQuotation c (Bible.Citations.companions c)

private def quotationHits (hits : List (Citation × Ref)) : IO Unit := do
  IO.println (if hits.length == 1 then "1 quotation link" else s!"{hits.length} quotation links")
  for (c,r) in hits do
    IO.println s!"At {r.code}"
    displayQuotation c (Bible.Citations.companions c)

private def fromSource (s : String) : IO Unit := do
  let ["Talmud", m, d] := s.splitOn "." | throw (IO.userError "Use Talmud.Module.theorem")
  let k := Lean.Name.str (.str `Talmud m) d
  let hits := Bible.Citations.fromTalmud k
  let count := if hits.length == 1 then "1 reading" else s!"{hits.length} readings"
  IO.println s!"{count} using {s}"
  for (c,a) in hits do displayQuotation c [a]

private def findProfile (id : String) : IO Profile := do
  let some p := directory.find? (fun entry => entry.key.id == id)
    | throw (IO.userError ("Unknown key " ++ id))
  return p

private def findTopic (label : String) : IO Topic := do
  let some topic := Topic.all.find? (fun t => t.label == label)
    | throw (IO.userError ("Unknown water topic " ++ label))
  return topic

private def displayVerse (r : Ref) : IO Unit := do
  let some v := lookup library r | throw (IO.userError ("Unknown verse " ++ r.code))
  IO.println (r.code ++ "  " ++ v.text)
  line "Names" (v.names.map Key.id)
  line "Water" (v.waters.map Topic.label)
  line "Episodes" ((atAddress stories r).map Episode.title)
  line "Arguments" ((arguments r).map (fun item => item.name.toString))
  line "Quotations" ((Bible.Citations.atDouay r).map fun c => c.text.hebrew.code ++ " · " ++ c.page)
  for f in septuagintForms do
    if f.douay == r then IO.println s!"STEP LXX {f.source.code}{f.part} · {f.word} · {f.key.id}"
  for n in greekSubscriptions do
    if n.douay == r then IO.println s!"Greek closing note {n.greek.code} · {n.text}"

private def displayPrinted (p : Profile) (r : Ref) : IO Unit := do
  let some v := lookup library r | throw (IO.userError ("Unknown verse " ++ r.code))
  if p.key.isSubject then throw (IO.userError ("Use proofs for " ++ p.key.id))
  unless p.key ∈ v.names do throw (IO.userError ("No entry for " ++ p.key.id ++ " at " ++ r.code))
  IO.println (r.code ++ "  " ++ v.text)
  let words := v.wording.formsFor p.key
  line s!"Printed ({words.length})" (words.map Form.word)
  if p.key == Key.lord then
    for t in titleSources r.book do
      if t.douay == r then
        IO.println s!"Source · {t.language} {t.source.code} · {String.intercalate " " t.words}"
        IO.println t.note
  else
    if let some note := lexicalAt p r then IO.println note
    line "Bearers" ((bearersAt p r).map Key.id)
  line "Water" (v.waters.map Topic.label)
  line "Episodes" ((atAddress stories r).map Episode.title)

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
  let p ← findProfile id
  let hits ← match label with
    | none => pure (directNamed p.key)
    | some value => pure (directAtWater p.key (← findTopic value))
  IO.println s!"{hits.length} direct proof links for {p.key.id}"
  for (r, item) in hits do IO.println s!"{r.code}  {item.name}"

private def selectWater (label : String) (id : Option String) : IO Unit := do
  let topic ← findTopic label
  let refs ← match id with
    | none => pure (byWater library topic)
    | some k => pure (atWater library (← findProfile k).key topic)
  IO.println s!"{refs.length} matching verses"
  for r in refs do IO.println r.code

private def editionName : Bible.Psalter.Edition → String
  | .en => "en"
  | .he => "he"
  | .la => "la"
  | .ru => "ru"
  | .it => "it"

open Bible.Psalter in
private def displayPsalm (lang : String) (r : Ref) : IO Unit := do
  let some src := editions.find? (fun e => editionName e == lang)
    | throw (IO.userError ("Unknown Psalm edition " ++ lang))
  let localRows := Bible.Psalter.rows.filter (fun row => decide (row.address src = some r))
  if localRows.isEmpty then throw (IO.userError ("No parallel for " ++ lang ++ " " ++ r.code))
  for dst in editions do
    let refs := places localRows dst
    line (editionName dst) (refs.map Ref.code)
    if dst == .he then
      for a in refs do IO.println (a.code ++ "  " ++ String.intercalate " " (wordsAt a))
  let wet := images.filter (fun a => decide (r ∈ a.span src))
  line "Water in the Psalms · Douay" (wet.map fun a => a.douay.code)
  for a in places localRows .en do
    if let some v := lookup library a then
      IO.println (a.code ++ "  " ++ v.text)
      line "Douay index" (v.names.map Key.id)
      line "Episodes" ((atAddress stories a).map Episode.title)
  quotations (quotationsAt src r)

private def findLanguage (label : String) : IO Bible.Editions.Language := do
  let some lang := Bible.Editions.Language.all.find? (·.code == label)
    | throw (IO.userError ("Unknown edition " ++ label))
  return lang

private def sourceLine (lang : Bible.Editions.Language) (s : Ref) : IO Unit := do
  let some l := Bible.Editions.find Bible.Editions.texts lang s
    | throw (IO.userError ("Missing verse in " ++ lang.code ++ " " ++ s.code))
  IO.println s!"{lang.code} {s.code}  {l.text}"
  if lang = .he then IO.println (String.intercalate " " l.words)

private def displayEdition (lang : Bible.Editions.Language) (s : Ref) : IO Unit := do
  sourceLine lang s
  for r in Bible.Editions.toDouay Bible.Editions.texts lang s do
    if let some v := lookup library r then
      IO.println s!"Douay {r.code}  {v.text}"
      line "Douay index" (v.names.map Key.id)
      line "Water" ((Bible.Editions.topics lang s r).map Topic.label)
      line "Episodes" ((atAddress stories r).map Episode.title)
      line "Arguments" ((arguments r).map fun a => a.name.toString)
  for (r,item) in Bible.Editions.contextual lang s do
    IO.println s!"Context only · {r.code} · {item.name}"
  if lang = .he then quotations (Bible.Citations.atHebrew s)

private def editionWaters (lang : Bible.Editions.Language) (label : String) (id : Option String) :
    IO Unit := do
  let topic ← findTopic label
  let key ← match id with
    | some k => do pure (some (← findProfile k).key)
    | none => pure none
  for (s,r,t) in Bible.Editions.waterIndex lang do
    if t = topic then
      let hits := match key with
        | none => arguments r
        | some k => directAt k r
      if !hits.isEmpty then
        line s!"{lang.code} {s.code} · Douay {r.code}" (hits.map fun m => m.name.toString)

def main (args : List String) : IO Unit := do
  match args with
  | ["edition", lang, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayEdition (← findLanguage lang) r
  | ["parallels", address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayVerse r
    for lang in Bible.Editions.Language.all do
      for s in Bible.Editions.fromDouay Bible.Editions.texts lang r do sourceLine lang s
  | ["waters", lang, topic] => editionWaters (← findLanguage lang) topic none
  | ["waters", lang, topic, id] => editionWaters (← findLanguage lang) topic (some id)
  | ["verse", address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayVerse r
  | ["name", term] => displayProfiles (matching directory term)
  | ["key", id] => displayProfiles (directory.filter (fun p => p.key.id == id))
  | ["printed", id, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayPrinted (← findProfile id) r
  | ["bearers", id, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    let some _ := lookup library r | throw (IO.userError ("Unknown verse " ++ address))
    let p ← findProfile id
    let keys := bearersAt p r
    IO.println s!"{keys.length} indexed bearers of {p.english} at {address}"
    if let some note := lexicalAt p r then IO.println note
    for key in keys do
      IO.println key.id
      line "Direct proofs" ((directAt key r).map (fun item => item.name.toString))
  | ["talmud", slug] => displayProfiles (byIdentity directory ⟨slug⟩)
  | ["quotations", address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    let some _ := lookup library r | throw (IO.userError ("Unknown verse " ++ address))
    quotations (Bible.Citations.atDouay r)
  | ["psalm", lang, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayPsalm lang r
  | ["hebrew", address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    quotations (Bible.Citations.atHebrew r)
  | ["source", decl] => fromSource decl
  | ["quotations", "name", id] =>
    quotationHits (Bible.Citations.forName (← findProfile id).key)
  | ["quotations", "water", label] =>
    quotationHits (Bible.Citations.forWater (← findTopic label))
  | ["quotations", "water", label, id] =>
    quotationHits (Bible.Citations.atWater (← findProfile id).key (← findTopic label))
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

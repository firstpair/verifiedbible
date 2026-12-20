import Concordance
import Psalter
import Maritime

/-! Exact lookups in the local compiled Bible. Run with lean --run Lookup.lean. -/
open Bible.Canon Bible.Concordance Bible.Register
open Bible.Citations (Citation)

private def usage := String.intercalate "\n" [
  "lean --run Lookup.lean verse Act.27.27",
  "lean --run Lookup.lean edition he Jon.1.3",
  "lean --run Lookup.lean edition el Act.27.27",
  "lean --run Lookup.lean edition ru Psa.151.1",
  "lean --run Lookup.lean parallels Psa.103.26",
  "lean --run Lookup.lean parallel ru la Tob.6.2",
  "lean --run Lookup.lean names ru tigris",
  "lean --run Lookup.lean names ru holofernes Jdt.12.6",
  "lean --run Lookup.lean story it \"Four anchors in the dark\"",
  "lean --run Lookup.lean stories ru paul",
  "lean --run Lookup.lean episode el Act.27.28",
  "lean --run Lookup.lean question he \"A river from the threshold\"",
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

open Bible.Versions (Version)
private abbrev shelf := Bible.Versions.reader

private def findLanguage (label : String) : IO Version := do
  let some lang := Version.all.find? (·.code == label)
    | throw (IO.userError ("Unknown edition " ++ label))
  return lang

private def sourceLine (lang : Version) (s : Ref) : IO Unit := do
  let some l := Bible.Editions.find shelf.texts lang s
    | throw (IO.userError ("Missing verse in " ++ lang.code ++ " " ++ s.code))
  IO.println s!"{lang.code} {s.code}  {l.text}"
  if lang = .he then IO.println (String.intercalate " " l.words)

private def displayEdition (lang : Version) (s : Ref) : IO Unit := do
  sourceLine lang s
  let note := shelf.note lang s
  line "Names" (note.names.map Key.id)
  line "Water" (note.waters.map Topic.label)
  let episodes := (note.anchors s.book).filterMap fun anchor =>
    stories.find? (fun e => e.refs.head? == some anchor)
  line "Episodes" (episodes.map Episode.title)
  for r in Bible.Editions.toDouay shelf.texts lang s do
    if let some v := lookup library r then
      IO.println s!"Douay {r.code}  {v.text}"
      line "Douay index" (v.names.map Key.id)
      line "Arguments" ((arguments r).map fun a => a.name.toString)
  line "Local arguments" ((Bible.Versions.additional lang s).map fun a => a.name.toString)
  if let some l := Bible.Editions.find shelf.texts lang s then
    line "Marked forms" (l.wording.rest.map fun f => f.1.word)
  line "Edition readings" ((Bible.Variants.supplement lang s).map fun a => a.name.toString)
  match lang with
  | .he =>
    for (r,item) in Bible.Editions.contextual .he s do
      IO.println s!"Context only · {r.code} · {item.name}"
    quotations (Bible.Citations.atHebrew s)
  | .la => quotations (Bible.Versions.atTranslation .la s)
  | .it => quotations (Bible.Versions.atTranslation .it s)
  | .ru => quotations (Bible.Versions.atTranslation .ru s)
  | .el => pure ()

private def displaySubject (lang : Version) (key : Key) (s : Ref) : IO Unit := do
  unless key ∈ (shelf.note lang s).names do
    throw (IO.userError s!"No entry for {key.id} at {lang.code} {s.code}")
  sourceLine lang s
  if let some l := Bible.Editions.find shelf.texts lang s then
    line "Marked forms" ((l.wording.formsFor key).map Form.word)
  if key.isSubject then
    let hits := Bible.Variants.direct shelf lang key s
    line "Direct arguments" (hits.map fun a => a.name.toString)
  else IO.println "Title index"
  let note := shelf.note lang s
  line "Water" (note.waters.map Topic.label)
  let episodes := (note.anchors s.book).filterMap fun anchor =>
    stories.find? (fun e => e.refs.head? == some anchor)
  line "Episodes" (episodes.map Episode.title)

private def parallelLines (src dst : String) (r : Ref) : IO Unit := do
  if src == "en" then
    displayVerse r
    let langs ← if dst == "all" then pure Version.all else do pure [← findLanguage dst]
    for lang in langs do
      for s in Bible.Editions.fromDouay shelf.texts lang r do sourceLine lang s
  else
    let lang ← findLanguage src
    sourceLine lang r
    if dst == "en" then
      for s in Bible.Editions.toDouay shelf.texts lang r do displayVerse s
    else
      let other ← findLanguage dst
      for s in shelf.parallels lang other r do sourceLine other s

private def editionWaters (lang : Version) (label : String) (id : Option String) :
    IO Unit := do
  let topic ← findTopic label
  let key ← match id with
    | some k => do pure (some (← findProfile k).key)
    | none => pure none
  let refs := match key with
    | none => shelf.waters lang topic
    | some k => shelf.together lang k topic
  for s in refs do
    let lead := s!"{lang.code} {s.code}"
    let mut listed := false
    for r in Bible.Editions.toDouay shelf.texts lang s do
      let some v := lookup library r | continue
      if topic ∉ v.waters then continue
      let hits := match key with
        | none => arguments r
        | some k => directAt k r
      if !hits.isEmpty then
        line s!"{lead} · Douay {r.code}" (hits.map fun m => m.name.toString)
        listed := true
    -- The local topic or subject may be absent from the Douay index.
    -- Preserve the source of each argument and avoid duplicate results.
    let localItems := Bible.Variants.supplement lang s ++ Bible.Versions.additional lang s
    let extra := match key with
      | none => localItems
      | some k => localItems.filter fun item => decide (k ∈ item.keys)
    if !extra.isEmpty then
      line s!"{lead} · Local arguments" (extra.map fun m => m.name.toString)
    else unless listed do
      let hits := match key with
        | none => Bible.Variants.readings shelf lang s
        | some k => Bible.Variants.wet shelf lang k topic s
      if hits.isEmpty then IO.println s!"{lead} · Local index"
      else line s!"{lead} · Passage arguments" (hits.map fun m => m.name.toString)

private def findStory (title : String) : IO Episode := do
  let some s := stories.find? (fun e => e.title == title)
    | throw (IO.userError ("Unknown episode " ++ title))
  return s

private def episodeEdition (lang : String) : IO Bible.Maritime.Edition := do
  if lang == "en" then return .douay
  return .other (← findLanguage lang)

private def showQuestion (edition : Bible.Maritime.Edition) (e : Bible.Maritime.Selection)
    (title : String) : IO Unit := do
  let refs := e.passage edition
  if refs.isEmpty then
    IO.println s!"No {edition.code} passage for {title}"
    return
  line title (refs.map Ref.code)
  IO.println s!"Question · {e.model} · Douay {e.focus.code}"
  for r in e.selected edition do
    match edition with
    | .douay =>
      if let some v := lookup library r then IO.println s!"en {r.code}  {v.text}"
    | .other lang => sourceLine lang r
  for (r,c) in e.excerpts edition do
    IO.println s!"Quotation · {r.code} · {c.text.name} · {c.page}"

private def editionStories (edition : Bible.Maritime.Edition) (key : Option Key) : IO Unit := do
  for (e,story) in Bible.Maritime.questions.zip stories do
    match key with
    | none => line story.title ((e.passage edition).map Ref.code)
    | some k =>
      for (r,proof) in e.witnesses edition k do
        IO.println s!"{story.title} · {edition.code} {r.code} · {proof.name}"

private def runQuery (args : List String) : IO Unit := do
  match args with
  | ["edition", lang, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displayEdition (← findLanguage lang) r
  | ["parallels", address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    parallelLines "en" "all" r
  | ["parallel", src, dst, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    parallelLines src dst r
  | ["names", label, id, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    displaySubject (← findLanguage label) (← findProfile id).key r
  | ["names", label, id] =>
    let lang ← findLanguage label
    let key := (← findProfile id).key
    let refs := shelf.names lang key
    IO.println s!"{refs.length} matching verses for {key.id} in {label}"
    for r in refs do IO.println r.code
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
  | ["stories", label] => editionStories (← episodeEdition label) none
  | ["stories", label, id] =>
    let key := (← findProfile id).key
    unless key.isSubject do throw (IO.userError "Use a specific subject for episode proofs")
    editionStories (← episodeEdition label) (some key)
  | ["episode", label, address] =>
    let some r := parseAddress address | throw (IO.userError ("Invalid address " ++ address))
    let edition ← episodeEdition label
    let mut found := false
    for (e,story) in Bible.Maritime.questions.zip stories do
      if e.anchor.book == r.book && r ∈ e.passage edition then
        showQuestion edition e story.title
        found := true
    unless found do IO.println s!"No episode at {label} {address}"
  | ["question", label, title] =>
    let story ← findStory title
    let some e := Bible.Maritime.questions.find? (·.refs == story.refs)
      | throw (IO.userError "Missing episode question")
    showQuestion (← episodeEdition label) e title
  | ["stories"] =>
    for s in stories do line s.title (s.refs.map Ref.code)
  | ["topics"] =>
    for t in Topic.all do IO.println t.label
  | ["story", title] =>
    for r in (← findStory title).refs do displayVerse r
  | ["story", label, title] =>
    let lang ← findLanguage label
    let some anchor := (← findStory title).refs.head? | throw (IO.userError "Empty episode")
    for r in shelf.story lang anchor do sourceLine lang r
  | [] | ["--help"] => IO.println usage
  | _ => throw (IO.userError usage)

/-- In batch mode each tab-separated line is one query. Reuse the loaded
libraries and delimit each response for interactive or scripted use. -/
def main (args : List String) : IO Unit := do
  if args != ["--batch"] then return ← runQuery args
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let request ← input.getLine
    if request.isEmpty then break
    runQuery (request.trimAsciiEnd.toString.splitOn "\t")
    output.putStrLn "-- end of lookup --"
    output.flush

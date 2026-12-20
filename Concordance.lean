import Concordance.Directory
import Concordance.Uses
import Concordance.Stories
import Register

/-!
Use `(matching directory "Jonas").map (·.key.id)` to find catalog keys.
`namedStories` pairs a matching profile with readings in the water index.
`argumentsFor` returns the proofs for the cited verses, keeping the profile.
The associations, translations and descriptions are editorial data.
-/
namespace Bible.Concordance
open Canon Register

def argumentsFor (term : String) : List (Profile × Ref × Reading) :=
  (matching directory term).flatMap fun p => (named p.key).map fun m => (p, m)

theorem mem_argumentsFor (term : String) (p : Profile) (r : Ref) (item : Reading) :
    (p, r, item) ∈ argumentsFor term ↔
      p ∈ directory ∧ term ∈ p.terms ∧ r ∈ byName library p.key ∧ item ∈ arguments r := by
  simp only [argumentsFor, List.mem_flatMap, List.mem_map, mem_matching, Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq, tq⟩, m, hm, rfl, rfl⟩
    exact ⟨hq, tq, (named_iff ..).mp hm⟩
  · rintro ⟨hp, tp, addr, proof⟩
    exact ⟨p, ⟨hp, tp⟩, (r, item), (named_iff ..).mpr ⟨addr, proof⟩, rfl, rfl⟩

theorem argumentsFor_iff (term : String) (p : Profile) (r : Ref) :
    (∃ item, (p, r, item) ∈ argumentsFor term ∧ item.claim) ↔
      (p, r) ∈ occurrences library directory term := by
  rw [mem_occurrences, ← mem_byName]
  constructor
  · rintro ⟨item, hi, _⟩
    obtain ⟨hp, ht, hr, _⟩ := (mem_argumentsFor ..).mp hi
    exact ⟨hp, ht, hr⟩
  · rintro ⟨hp, ht, hr⟩
    obtain ⟨item, link, hc⟩ := (named_coverage p.key r).mpr hr
    exact ⟨item, (mem_argumentsFor ..).mpr ⟨hp, ht, (named_iff ..).mp link⟩, hc⟩

/-- Keep a profile only for a reading that uses its own key in the claim. -/
def directArgumentsFor (term : String) : List (Profile × Ref × Reading) :=
  (argumentsFor term).filter fun hit => decide (hit.1.key ∈ hit.2.2.keys)

theorem mem_directArgumentsFor (term : String) (p : Profile) (r : Ref) (item : Reading) :
    (p, r, item) ∈ directArgumentsFor term ↔
      p ∈ directory ∧ term ∈ p.terms ∧ item ∈ directAt p.key r := by
  simp only [directArgumentsFor, List.mem_filter, decide_eq_true_eq, mem_argumentsFor,
    directAt_iff, directNamed_iff, and_assoc]

/-- Searching by any recorded term, including a Talmud slug or a source
identifier, preserves direct coverage for all specific subjects. -/
theorem subjectArgumentsFor_iff (term : String) (p : Profile)
    (hk : p.key.isSubject = true) (r : Ref) :
    (∃ item, (p, r, item) ∈ directArgumentsFor term ∧ item.claim) ↔
      (p, r) ∈ occurrences library directory term := by
  rw [mem_occurrences, ← mem_byName, subject_coverage hk]
  simp only [mem_directArgumentsFor, directAt_iff]
  constructor
  · rintro ⟨item, ⟨hp, ht, hi⟩, hc⟩
    exact ⟨hp, ht, item, hi, hc⟩
  · rintro ⟨hp, ht, item, hi, hc⟩
    exact ⟨item, ⟨hp, ht, hi⟩, hc⟩

theorem directArgumentsFor_iff (term : String) (p : Profile)
    (hk : geographicOrPersonal p.key = true) (r : Ref) :
    (∃ item, (p, r, item) ∈ directArgumentsFor term ∧ item.claim) ↔
      (p, r) ∈ occurrences library directory term :=
  subjectArgumentsFor_iff term p (personal_is_subject hk) r

/-- A co-occurring key can belong to another word in the verse. For
example, the Simon named in the question at Acts 10:17 is the tanner. -/
def excludedAt (p : Profile) (r : Ref) : List Key :=
  ((exclusions.lookup p.key).getD [] |>.lookup r).getD []

/-- Keep a bearer only where the word and the bearer have independent
verse tags and no more specific reading rules out that assignment. -/
def bearersAt (spelling : Profile) (r : Ref) : List Key :=
  match lookup library r with
  | none => []
  | some line => (spelling.targets "Bearers").filter fun k =>
      decide (spelling.key ∈ line.names ∧ k ∈ line.names ∧ k ∉ excludedAt spelling r)

theorem mem_bearersAt (p : Profile) (r : Ref) (k : Key) :
    k ∈ bearersAt p r ↔
      k ∈ p.targets "Bearers" ∧ r ∈ byName library p.key ∧ r ∈ byName library k ∧
        k ∉ excludedAt p r := by
  rw [mem_byName, mem_byName]
  cases h : lookup library r <;> simp [bearersAt, h]

theorem bearer_coverage (p : Profile) (r : Ref) {k : Key}
    (hk : geographicOrPersonal k = true) :
    k ∈ bearersAt p r ↔ k ∈ p.targets "Bearers" ∧ r ∈ byName library p.key ∧
      (∃ item, (r, item) ∈ directNamed k ∧ item.claim) ∧ k ∉ excludedAt p r := by
  rw [mem_bearersAt, direct_coverage hk]

/-- General titles, ordinary words and uncertain referents retain their own
explanation. Never transfer that explanation to a verse with a bearer. -/
def lexicalAt (p : Profile) (r : Ref) : Option String :=
  match lookup library r with
  | none => none
  | some line =>
    if p.key ∈ line.names ∧ bearersAt p r = [] then lexicalNotes.lookup p.key else none

theorem lexicalAt_iff (p : Profile) (r : Ref) (note : String) :
    lexicalAt p r = some note ↔ r ∈ byName library p.key ∧ bearersAt p r = [] ∧
      lexicalNotes.lookup p.key = some note := by
  rw [mem_byName]
  cases h : lookup library r with
  | none => simp [lexicalAt, h]
  | some v =>
    simp only [lexicalAt, h]
    split <;> simp_all

/-- Follow a spelling into the proofs that actually use its resolved key. -/
def bearerProofs (p : Profile) (r : Ref) : List (Key × Reading) :=
  (bearersAt p r).flatMap fun k => (directAt k r).map fun item => (k, item)

theorem mem_bearerProofs (p : Profile) (r : Ref) (k : Key) (item : Reading) :
    (k, item) ∈ bearerProofs p r ↔ k ∈ bearersAt p r ∧ item ∈ directAt k r := by
  simp [bearerProofs]

/-- Every registered bearer link has a direct proof without a restriction to
personal or geographical names. For example, Pentecost is a festival. -/
theorem registered_bearer_iff {p : Profile} (hp : p ∈ directory) (r : Ref) (k : Key) :
    k ∈ bearersAt p r ↔ ∃ item, (k, item) ∈ bearerProofs p r ∧ item.claim := by
  constructor
  · intro h
    obtain ⟨edge, _, indexed, _⟩ := (mem_bearersAt ..).mp h
    have checked : (p.targets "Bearers").all Key.isSubject = true :=
      List.all_eq_true.mp directory_subjects p hp
    have subject := List.all_eq_true.mp checked k edge
    obtain ⟨item, hi, hc⟩ := (subject_coverage subject r).mp indexed
    exact ⟨item, (mem_bearerProofs ..).mpr ⟨h, (directAt_iff ..).mpr hi⟩, hc⟩
  · rintro ⟨item, hi, _⟩
    exact ((mem_bearerProofs ..).mp hi).1

theorem bearer_proof_at_verse (p : Profile) (r : Ref) {k : Key} {item : Reading}
    (hit : (k, item) ∈ bearerProofs p r) :
    k ∈ p.targets "Bearers" ∧ k ∉ excludedAt p r ∧
    r ∈ byName library p.key ∧ r ∈ byName library k ∧
    item ∈ arguments r ∧ k ∈ item.keys ∧ item.claim := by
  obtain ⟨link, h⟩ := (mem_bearerProofs ..).mp hit
  obtain ⟨edge, spelling, key, keep⟩ := (mem_bearersAt ..).mp link
  obtain ⟨_, proof, used⟩ := (directNamed_iff ..).mp ((directAt_iff ..).mp h)
  exact ⟨edge, keep, spelling, key, proof, used, item.proof⟩

theorem story_iff (episode : Episode) (r : Ref) :
    episode ∈ atAddress stories r ↔ episode ∈ stories ∧ episode.refs ∈ episodesAt r := by
  rw [mem_atAddress, mem_episodesAt, ← passages]
  exact ⟨fun ⟨he, hr⟩ => ⟨he, List.mem_map_of_mem he, hr⟩,
         fun ⟨he, _, hr⟩ => ⟨he, hr⟩⟩

def byKey (key : Key) : List Episode :=
  stories.filter fun s => decide (key ∈ namesIn library s.refs)

theorem mem_byKey (key : Key) (s : Episode) :
    s ∈ byKey key ↔ s ∈ stories ∧ s.refs ∈ episodesFor key := by
  simp only [byKey, List.mem_filter, decide_eq_true_eq, mem_namesIn, mem_episodesFor]
  rw [← passages]
  exact ⟨fun ⟨hs, hit⟩ => ⟨hs, List.mem_map_of_mem hs, hit⟩,
         fun ⟨hs, _, hit⟩ => ⟨hs, hit⟩⟩

def namedStories (term : String) : List (Profile × Episode) :=
  (matching directory term).flatMap fun p => (byKey p.key).map fun s => (p, s)

theorem mem_namedStories (term : String) (p : Profile) (s : Episode) :
    (p, s) ∈ namedStories term ↔ p ∈ directory ∧ term ∈ p.terms ∧ s ∈ stories ∧
      ∃ r ∈ s.refs, ∃ item, (r, item) ∈ namedAtWater p.key .«Story passages» ∧ item.claim := by
  simp only [namedStories, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
    mem_matching, mem_byKey, episode_coverage]
  constructor
  · rintro ⟨q, ⟨hq, ht⟩, e, ⟨hs, _, hit⟩, rfl, rfl⟩
    exact ⟨hq, ht, hs, hit⟩
  · rintro ⟨hp, ht, hs, hit⟩
    exact ⟨p, ⟨hp, ht⟩, s, ⟨hs, by rw [← passages]; exact List.mem_map_of_mem hs, hit⟩, rfl, rfl⟩

/-- A matching story contains a proof whose claim uses this particular
bearer's catalog constant at a verse tagged with the same name. -/
theorem subjectStories_direct (term : String) (p : Profile)
    (hk : p.key.isSubject = true) (s : Episode) :
    (p, s) ∈ namedStories term ↔ p ∈ directory ∧ term ∈ p.terms ∧ s ∈ stories ∧
      ∃ r ∈ s.refs, ∃ item, (r, item) ∈ directAtWater p.key .«Story passages» ∧ item.claim := by
  rw [mem_namedStories]
  constructor
  · rintro ⟨hp, ht, hs, r, hr, item, hi, _⟩
    exact ⟨hp, ht, hs, r, hr, (subject_water_coverage hk _ r).mp ((mem_onPassages ..).mp hi).1⟩
  · rintro ⟨hp, ht, hs, r, hr, item, hi, hc⟩
    exact ⟨hp, ht, hs, r, hr, item, (List.mem_filter.mp hi).1, hc⟩

theorem namedStories_direct (term : String) (p : Profile)
    (hk : geographicOrPersonal p.key = true) (s : Episode) :
    (p, s) ∈ namedStories term ↔ p ∈ directory ∧ term ∈ p.terms ∧ s ∈ stories ∧
      ∃ r ∈ s.refs, ∃ item, (r, item) ∈ directAtWater p.key .«Story passages» ∧ item.claim :=
  subjectStories_direct term p (personal_is_subject hk) s

theorem jonas_forms :
    "Jonas" ∈ Profiles.jonah.terms ∧ "יוֹנָה" ∈ Profiles.jonah.terms ∧
    "Ἰωνᾶς" ∈ Profiles.jonah.terms ∧ "H3124" ∈ Profiles.jonah.terms ∧
    Profiles.jonah.shared? = some Talmud.Catalog.jonah ∧
    Profiles.jonah.targets "Parents" = [.amittai] ∧
    Profiles.amittai.targets "Children" = [.jonah] := by
  decide

/-- The two uses of Jonas return different catalog keys. The first verse of
    the prophet's book and the lakeside conversation each select one. -/
theorem two_jonas :
    "Jonas" ∈ Profiles.jonah.terms ∧ "Jonas" ∈ Profiles.«john-g2491k».terms ∧
    Profiles.jonah.key ≠ Profiles.«john-g2491k».key ∧
    (lookup library ⟨.Jon,1,1⟩).map (fun line =>
      line.names.filter (fun k => [Profiles.jonah.key, Profiles.«john-g2491k».key].contains k)) =
        some [.jonah] ∧
    (lookup library ⟨.Jhn,21,15⟩).map (fun line =>
      line.names.filter (fun k => [Profiles.jonah.key, Profiles.«john-g2491k».key].contains k)) =
        some [.«john-g2491k»] := by
  decide

/-- The same Strong number and Hebrew form are shared by the river
and the spring. The two keys have different verse memberships. -/
theorem two_gihons :
    let river := Profiles.gihon
    let spring := Profiles.«gihon-spring»
    "H1521" ∈ river.terms ∧ "H1521" ∈ spring.terms ∧
    river.hebrew = spring.hebrew ∧ river.key ≠ spring.key ∧
    let sites := [river.key, spring.key]
    let here := fun r => (lookup library r).map fun line =>
      line.names.filter (fun k => sites.contains k)
    here ⟨.Gen,2,13⟩ = some [river.key] ∧ here ⟨.Sir,24,37⟩ = some [river.key] ∧
    here ⟨.«1Ki»,1,33⟩ = some [spring.key] ∧
    here ⟨.«2Ch»,32,30⟩ = some [spring.key] := by
  decide

/-- A father and son can share the same spelling even at one address.
The other four bearers do not enter that result. -/
theorem six_bearers :
    (Profiles.tobias.targets "Bearers").length = 6 ∧
    bearersAt Profiles.tobias ⟨.Tob,4,1⟩ = [.«tobias-elder»,.«tobias-younger»] ∧
    bearersAt Profiles.tobias ⟨.«2Ch»,17,8⟩ = [.«tobijah-h2900g»] ∧
    bearersAt Profiles.tobias ⟨.Neh,2,10⟩ = [.tobiah] ∧
    bearersAt Profiles.tobias ⟨.Zec,6,10⟩ = [.tobijah] ∧
    bearersAt Profiles.tobias ⟨.«2Ma»,3,11⟩ = [.«tobias-hircanus»] := by
  decide

theorem return_names :
    bearersAt Profiles.calita ⟨.Ezr,10,23⟩ = [.kelaiah] ∧
    bearersAt Profiles.celaia ⟨.Ezr,10,23⟩ = [.kelaiah] ∧
    bearersAt Profiles.melchia ⟨.Ezr,10,25⟩ = [.«malchijah-h4441j»,.«malchijah-h4441k»] ∧
    bearersAt Profiles.bonni ⟨.Neh,9,4⟩ = [.«bunni-h1138g»] ∧
    bearersAt Profiles.bonni ⟨.Neh,9,5⟩ = [.bani] := by
  decide

theorem reports_and_camps :
    bearersAt Profiles.gabaa ⟨.«1Sa»,26,1⟩ = [.gibeah] ∧
    bearersAt Profiles.gabaa ⟨.«1Sa»,26,3⟩ = [.hachilah] ∧
    bearersAt Profiles.nephtali ⟨.Tob,1,1⟩ = [.«tribe-naphtali»,.«nephtali-city»] := by
  decide

theorem sea_and_house :
    bearersAt Profiles.«simon-douay» ⟨.Act,10,17⟩ = [.«simon-g4613n»] ∧
    bearersAt Profiles.«simon-douay» ⟨.Act,10,32⟩ = [.peter, .«simon-g4613n»] ∧
    bearersAt Profiles.caesar ⟨.Act,27,24⟩ = [] ∧
    (lexicalAt Profiles.caesar ⟨.Act,27,24⟩).isSome = true ∧
    lexicalAt Profiles.caesar ⟨.Luk,2,1⟩ = none ∧
    lexicalAt Profiles.caesar ⟨.Act,27,0⟩ = none := by
  decide

theorem david_identity :
    Profiles.david.key.id = "david" ∧
    Profiles.david.shared? = some Talmud.Catalog.«king-david» ∧
    "king-david" ∈ Profiles.david.terms ∧ Profiles.paul.shared? = none := by
  decide

theorem two_ships :
    Profiles.«ship-wrecked».targets "Home port" = [.alexandria] ∧
    Profiles.«ship-wrecked».targets "Next vessel" = [.«ship-castors»] ∧
    Profiles.«ship-wrecked».key ≠ Profiles.«ship-castors».key := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem anchors :
    (atAddress stories ⟨.Act,27,27⟩).map Episode.title =
      ["Four anchors in the dark","An island without a name"] := by
  decide

end Bible.Concordance

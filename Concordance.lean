import Concordance.Directory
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

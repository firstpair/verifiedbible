import Editions.Library
import Register

/-! An edition address and a Douay address travel together. In a
split verse the topic, the key, and the proof must use the same part. -/
namespace Bible.Editions
open Canon Register

def addresses (lang : Language) : List (Ref × Ref) :=
  Book.all.flatMap fun b =>
    (lines texts lang b).flatMap fun p => (p.2.douay b).map fun r => (p.1,r)

theorem mem_addresses (lang : Language) (s r : Ref) :
    (s,r) ∈ addresses lang ↔ r ∈ toDouay texts lang s := by
  rw [mem_toDouay]
  constructor
  · intro h
    obtain ⟨b, _, pairs⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,l⟩, hl, pair⟩ := List.mem_flatMap.mp pairs
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, found⟩ := (mem_lines ..).mp hl
    exact ⟨l, found, ht⟩
  · rintro ⟨l, found, contains⟩
    exact List.mem_flatMap.mpr ⟨s.book, book_complete _, List.mem_flatMap.mpr
      ⟨(s,l), (mem_lines ..).mpr ⟨rfl, found⟩, List.mem_map.mpr ⟨r, contains, rfl⟩⟩⟩

def selected (lang : Language) (test : Verse → Bool) :=
  (addresses lang).filter fun hit => (lookup library hit.2).any test

theorem mem_selected (lang : Language) (test : Verse → Bool) (s r : Ref) :
    (s,r) ∈ selected lang test ↔ s ∈ fromDouay texts lang r ∧ r ∈ select library test := by
  rw [selected, List.mem_filter, mem_addresses, parallel_iff, mem_select]
  simp [Option.any_eq_true]

def forName (lang : Language) (key : Key) :=
  selected lang fun v => decide (key ∈ v.names)

def forWater (lang : Language) (topic : Topic) :=
  selected lang fun v => decide (topic ∈ v.waters)

def together (lang : Language) (key : Key) (topic : Topic) :=
  selected lang fun v => decide (key ∈ v.names ∧ topic ∈ v.waters)

theorem same_passage (lang : Language) (key : Key) (topic : Topic) (s r : Ref) :
    (s,r) ∈ together lang key topic ↔
      (s,r) ∈ forName lang key ∧ (s,r) ∈ forWater lang topic := by
  rw [together, forName, forWater, mem_selected, mem_selected, mem_selected]
  change (_ ∧ r ∈ atWater library key topic) ↔
    (_ ∧ r ∈ byName library key) ∧ (_ ∧ r ∈ byWater library topic)
  rw [same_verse]
  exact ⟨fun ⟨h, a, b⟩ => ⟨⟨h, a⟩, h, b⟩, fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, a, b⟩⟩

theorem subject_water (lang : Language) {key : Key} (hk : key.isSubject = true)
    (topic : Topic) (s r : Ref) :
    (s,r) ∈ together lang key topic ↔
      r ∈ toDouay texts lang s ∧ ∃ item, (r,item) ∈ directAtWater key topic ∧ item.claim := by
  rw [together, mem_selected, parallel_iff, ← subject_water_coverage hk]
  rfl

def stories (lang : Language) (s : Ref) :=
  (toDouay texts lang s).flatMap fun r => (episodesAt r).map fun passage => (r,passage)

theorem mem_stories (lang : Language) (s r : Ref) (passage : List Ref) :
    (r,passage) ∈ stories lang s ↔
      r ∈ toDouay texts lang s ∧ passage ∈ episodes ∧ r ∈ passage := by
  rw [← mem_episodesAt]
  constructor
  · intro h
    obtain ⟨a, ha, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hit
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨ha, hp⟩
  · rintro ⟨ha, hp⟩
    exact List.mem_flatMap.mpr ⟨r, ha, List.mem_map.mpr ⟨passage, hp, rfl⟩⟩

theorem story_subject (lang : Language) (s r : Ref) (passage : List Ref)
    (hp : (r,passage) ∈ stories lang s) {key : Key} (hk : key.isSubject = true) :
    (s,r) ∈ forName lang key ↔
      ∃ item, (r,item) ∈ directAtWater key .«Story passages» ∧ item.claim := by
  obtain ⟨ha, story, member⟩ := (mem_stories ..).mp hp
  have wet := (episode_tag passage story).2 r member
  rw [forName, mem_selected, parallel_iff, ← subject_water_coverage hk, same_verse]
  exact ⟨fun h => ⟨h.2, wet⟩, fun h => ⟨ha,h.1⟩⟩

/-- The crossing of the verse boundary in the Greek account of the
rich man does not collapse the two Douay numbers. -/
theorem rich_man :
    toDouay texts .el ⟨.Luk,16,23⟩ = [⟨.Luk,16,22⟩,⟨.Luk,16,23⟩] ∧
    Key.sheol ∈ namesIn library [⟨.Luk,16,22⟩] ∧
    Key.sheol ∉ namesIn library [⟨.Luk,16,23⟩] := by
  decide

theorem hebrew_departure :
    (⟨.Jon,1,3⟩,⟨.Jon,1,3⟩) ∈ together .he .jonah .«Ships & boats» := by
  rw [together, mem_selected, parallel_iff]
  exact ⟨by decide, embarkation⟩

theorem greek_soundings :
    ((stories .el ⟨.Act,27,27⟩).map fun pair => pair.2.head?) =
      [some ⟨.Act,27,27⟩, some ⟨.Act,27,26⟩] := by
  have h : toDouay texts .el ⟨.Act,27,27⟩ = [⟨.Act,27,27⟩] := by decide
  simp only [stories, h, List.flatMap_singleton, List.map_map]
  exact soundings.1

end Bible.Editions

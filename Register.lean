import Register.Library
import Canon

/-! Look up the checked readings at an English address or on a list of passages. -/
namespace Bible.Register
open Canon

def arguments (r : Ref) : List Reading := readings table r

def onPassages (refs : List Ref) : List (Ref × Reading) :=
  refs.flatMap fun r => (arguments r).map (fun item => (r, item))

def named (key : Key) := onPassages (byName library key)

def maritime (topic : Topic) := onPassages (byWater library topic)

def namedAtWater (key : Key) (topic : Topic) := onPassages (atWater library key topic)

/-- The domain of the proof register is exactly the domain of the Douay text. -/
theorem argument_iff (r : Ref) :
    (∃ item ∈ arguments r, item.claim) ↔ ∃ verse, lookup library r = some verse := by
  simp only [arguments, readings_iff aligned, mem_rows]

theorem mem_onPassages (refs : List Ref) (r : Ref) (item : Reading) :
    (r, item) ∈ onPassages refs ↔ r ∈ refs ∧ item ∈ arguments r := by
  simp [onPassages]

theorem named_iff (key : Key) (r : Ref) (item : Reading) :
    (r, item) ∈ named key ↔ r ∈ byName library key ∧ item ∈ arguments r :=
  mem_onPassages _ _ _

theorem maritime_iff (topic : Topic) (r : Ref) (item : Reading) :
    (r, item) ∈ maritime topic ↔ r ∈ byWater library topic ∧ item ∈ arguments r :=
  mem_onPassages _ _ _

/-- Intersect at the same address, retaining the proof from that address. -/
theorem same_argument (key : Key) (topic : Topic) (r : Ref) (item : Reading) :
    (r, item) ∈ namedAtWater key topic ↔
    (r, item) ∈ named key ∧ (r, item) ∈ maritime topic := by
  rw [namedAtWater, mem_onPassages, same_verse, named_iff, maritime_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b, c⟩, fun ⟨⟨a, c⟩, b, _⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem named_coverage (key : Key) (r : Ref) :
    (∃ item, (r, item) ∈ named key ∧ item.claim) ↔ r ∈ byName library key := by
  constructor
  · rintro ⟨item, h, _⟩
    exact ((named_iff key r item).mp h).1
  · intro h
    obtain ⟨line, eq, _⟩ := (mem_byName library key r).mp h
    obtain ⟨item, hi, hp⟩ := (argument_iff r).mpr ⟨line, eq⟩
    exact ⟨item, (named_iff key r item).mpr ⟨h, hi⟩, hp⟩

theorem maritime_coverage (topic : Topic) (r : Ref) :
    (∃ item, (r, item) ∈ maritime topic ∧ item.claim) ↔ r ∈ byWater library topic := by
  constructor
  · rintro ⟨item, h, _⟩
    exact ((maritime_iff topic r item).mp h).1
  · intro h
    obtain ⟨line, eq, _⟩ := (mem_byWater library topic r).mp h
    obtain ⟨item, hi, hp⟩ := (argument_iff r).mpr ⟨line, eq⟩
    exact ⟨item, (maritime_iff topic r item).mpr ⟨h, hi⟩, hp⟩

/-- Every named episode has a verse at which the same name, the story tag
and a checked argument occur together. -/
theorem episode_coverage (key : Key) (passage : List Ref) :
    passage ∈ episodesFor key ↔ passage ∈ episodes ∧
    ∃ r ∈ passage, ∃ item, (r, item) ∈ namedAtWater key .«Story passages» ∧ item.claim := by
  rw [name_in_story]
  constructor
  · rintro ⟨hp, r, hr, ha⟩
    have hn := ((same_verse ..).mp ha).1
    obtain ⟨item, hi, hc⟩ := (named_coverage key r).mpr hn
    have hm := (named_iff ..).mp hi
    exact ⟨hp, r, hr, item, (mem_onPassages ..).mpr ⟨ha, hm.2⟩, hc⟩
  · rintro ⟨hp, r, hr, item, hi, _⟩
    exact ⟨hp, r, hr, ((mem_onPassages ..).mp hi).1⟩

/-- The fare appears on the voyage from Joppe and the verse carries the Jonah key. -/
theorem fare_on_board :
    (⟨.Jon, 1, 3⟩, reading% Bible.Fleets.fare) ∈ namedAtWater .jonah .«Ships & boats» := by
  rw [namedAtWater, mem_onPassages]
  exact ⟨embarkation, List.mem_cons_self⟩

end Bible.Register

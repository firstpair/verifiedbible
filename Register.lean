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

/-- Require both a verse tag and a use of that catalog constant in the claim.
This excludes names that occur only in commentary or on another verse. -/
def directAt (key : Key) (r : Ref) : List Reading :=
  match lookup library r with
  | none => []
  | some v => if key ∈ v.names then (arguments r).filter (fun x => decide (key ∈ x.keys)) else []

def directNamed (key : Key) : List (Ref × Reading) :=
  (named key).filter fun hit => decide (key ∈ hit.2.keys)

def directAtWater (key : Key) (topic : Topic) : List (Ref × Reading) :=
  (namedAtWater key topic).filter fun hit => decide (key ∈ hit.2.keys)

theorem directNamed_iff (key : Key) (r : Ref) (item : Reading) :
    (r, item) ∈ directNamed key ↔
    r ∈ byName library key ∧ item ∈ arguments r ∧ key ∈ item.keys := by
  simp only [directNamed, List.mem_filter, decide_eq_true_eq, named_iff, and_assoc]

theorem directAt_iff (key : Key) (r : Ref) (item : Reading) :
    item ∈ directAt key r ↔ (r, item) ∈ directNamed key := by
  rw [directNamed_iff, mem_byName]
  cases h : lookup library r with
  | none => simp [directAt, h]
  | some v =>
    by_cases hkey : key ∈ v.names <;> simp [directAt, h, hkey]

theorem same_direct_argument (key : Key) (topic : Topic) (r : Ref) (item : Reading) :
    (r, item) ∈ directAtWater key topic ↔
    (r, item) ∈ directNamed key ∧ (r, item) ∈ maritime topic := by
  simp only [directAtWater, directNamed, List.mem_filter, decide_eq_true_eq, same_argument]
  exact ⟨fun ⟨⟨n, t⟩, d⟩ => ⟨⟨n, d⟩, t⟩, fun ⟨⟨n, d⟩, t⟩ => ⟨⟨n, t⟩, d⟩⟩

/-- At the same address the destination proof uses Jonah's constant.
The fare argument quantifies over propositions about the circumstances. -/
theorem destination_on_board :
    (⟨.Jon, 1, 3⟩, reading% Bible.ShipNames.destination) ∈
      directAtWater .jonah .«Ships & boats» ∧
    (⟨.Jon, 1, 3⟩, reading% Bible.Fleets.fare) ∉
      directAtWater .jonah .«Ships & boats» := by
  constructor
  · rw [directAtWater, List.mem_filter, decide_eq_true_eq, namedAtWater, mem_onPassages]
    refine ⟨⟨embarkation, ?_⟩, by decide⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro h
    have k := (directNamed_iff ..).mp ((same_direct_argument ..).mp h).1
    exact (by decide : Key.jonah ∉ (reading% Bible.Fleets.fare).keys) k.2.2

def namedProofsAt (r : Ref) : Bool :=
  match lookup library r with
  | none => false
  | some v => namesCovered v (arguments r)

theorem namedProofsAt_iff (r : Ref) :
    namedProofsAt r = true ↔ ∃ v, lookup library r = some v := by
  cases h : lookup library r with
  | none => simp [namedProofsAt, h]
  | some v =>
    rw [namedProofsAt, h]
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => covers_lookup aligned covered h⟩

theorem subject_at_indexed (r : Ref) (h : namedProofsAt r = true)
    {key : Key} (hk : key.isSubject = true) (hn : r ∈ byName library key) :
    ∃ item, item ∈ directAt key r ∧ item.claim := by
  obtain ⟨v, hv, member⟩ := (mem_byName ..).mp hn
  rw [namedProofsAt, hv] at h
  change namesCovered v (arguments r) = true at h
  have ha := List.all_eq_true.mp h key member
  simp only [hk, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at ha
  obtain ⟨item, hi, used⟩ := ha
  exact ⟨item, (directAt_iff ..).mpr ((directNamed_iff ..).mpr ⟨hn, hi, used⟩), item.proof⟩

/-- Every specific subject indexed at an address occurs in the
proposition of a checked theorem at precisely that address. -/
theorem subject_coverage {key : Key} (hk : key.isSubject = true) (r : Ref) :
    r ∈ byName library key ↔ ∃ item, (r, item) ∈ directNamed key ∧ item.claim := by
  constructor
  · intro hn
    obtain ⟨v, hv, _⟩ := (mem_byName ..).mp hn
    obtain ⟨item, hi, hc⟩ := subject_at_indexed r ((namedProofsAt_iff r).mpr ⟨v, hv⟩) hk hn
    exact ⟨item, (directAt_iff ..).mp hi, hc⟩
  · rintro ⟨item, hi, _⟩
    exact ((directNamed_iff ..).mp hi).1

/-- Classify every name in the Douay register. Subject entries use an
actual theorem at the same address. Lexical entries have a printed token
or a separate source note. Some titles have a direct theorem as well. -/
theorem name_witness (key : Key) (r : Ref) :
    r ∈ byName library key ↔ (∃ item, (r, item) ∈ directNamed key ∧ item.claim) ∨
      PrintedAt key r ∨ TitleAt key r := by
  constructor
  · intro h
    cases hk : key.isSubject with
    | true => exact Or.inl ((subject_coverage hk r).mp h)
    | false => exact Or.inr ((lexical_iff ..).mp ⟨h,hk⟩)
  · rintro (⟨item,hi,_⟩ | other)
    · exact ((directNamed_iff ..).mp hi).1
    · exact ((lexical_iff ..).mpr other).1

theorem water_name_witness (key : Key) (topic : Topic) (r : Ref) :
    r ∈ atWater library key topic ↔ r ∈ byWater library topic ∧
      ((∃ item, (r, item) ∈ directAtWater key topic ∧ item.claim) ∨
       PrintedAt key r ∨ TitleAt key r) := by
  rw [same_verse, name_witness]
  constructor
  · rintro ⟨(⟨item,hi,hc⟩ | other), hw⟩
    · have hm := (maritime_iff topic r item).mpr ⟨hw, ((directNamed_iff ..).mp hi).2.1⟩
      exact ⟨hw, Or.inl ⟨item, (same_direct_argument ..).mpr ⟨hi,hm⟩, hc⟩⟩
    · exact ⟨hw, Or.inr other⟩
  · rintro ⟨hw, (⟨item,hi,hc⟩ | other)⟩
    · exact ⟨Or.inl ⟨item, ((same_direct_argument ..).mp hi).1, hc⟩, hw⟩
    · exact ⟨Or.inr other, hw⟩

/-- The same guarantee holds after filtering to any water topic. -/
theorem subject_water_coverage {key : Key} (hk : key.isSubject = true)
    (topic : Topic) (r : Ref) :
    r ∈ atWater library key topic ↔
    ∃ item, (r, item) ∈ directAtWater key topic ∧ item.claim := by
  rw [same_verse]
  constructor
  · rintro ⟨hn, hw⟩
    obtain ⟨item, hi, hc⟩ := (subject_coverage hk r).mp hn
    have hm := (maritime_iff topic r item).mpr ⟨hw, ((directNamed_iff ..).mp hi).2.1⟩
    exact ⟨item, (same_direct_argument ..).mpr ⟨hi, hm⟩, hc⟩
  · rintro ⟨item, hi, _⟩
    obtain ⟨hn, hw⟩ := (same_direct_argument ..).mp hi
    exact ⟨((directNamed_iff ..).mp hn).1, ((maritime_iff ..).mp hw).1⟩

theorem episodes_have_named_proofs :
    episodes.all (fun passage => passage.all namedProofsAt) = true := by
  refine List.all_eq_true.mpr fun passage hp => List.all_eq_true.mpr fun r hr => ?_
  obtain ⟨v, h, _⟩ := (mem_byWater ..).mp ((episode_tag passage hp).2 r hr)
  exact (namedProofsAt_iff r).mpr ⟨v, h⟩

/-- For every specific subject in an episode, each tagged
verse has a proof using that very key. The use may be in a premise. -/
theorem episode_subject_coverage {key : Key} (hk : key.isSubject = true)
    {passage : List Ref} (hp : passage ∈ episodes) {r : Ref} (hr : r ∈ passage) :
    r ∈ byName library key ↔
    ∃ item, (r, item) ∈ directAtWater key .«Story passages» ∧ item.claim := by
  rw [← subject_water_coverage hk, same_verse, and_iff_left ((episode_tag passage hp).2 r hr)]

/-- The original statements for individuals, peoples and places follow by
restriction. They remain available to proofs using the narrower hypothesis. -/
theorem direct_at_indexed (r : Ref) (h : namedProofsAt r = true)
    {key : Key} (hk : geographicOrPersonal key = true) (hn : r ∈ byName library key) :
    ∃ item, item ∈ directAt key r ∧ item.claim :=
  subject_at_indexed r h (personal_is_subject hk) hn

theorem direct_coverage {key : Key} (hk : geographicOrPersonal key = true) (r : Ref) :
    r ∈ byName library key ↔ ∃ item, (r, item) ∈ directNamed key ∧ item.claim :=
  subject_coverage (personal_is_subject hk) r

theorem direct_water_coverage {key : Key} (hk : geographicOrPersonal key = true)
    (topic : Topic) (r : Ref) :
    r ∈ atWater library key topic ↔
    ∃ item, (r, item) ∈ directAtWater key topic ∧ item.claim :=
  subject_water_coverage (personal_is_subject hk) topic r

theorem episode_named_coverage {key : Key} (hk : geographicOrPersonal key = true)
    {passage : List Ref} (hp : passage ∈ episodes) {r : Ref} (hr : r ∈ passage) :
    r ∈ byName library key ↔
    ∃ item, (r, item) ∈ directAtWater key .«Story passages» ∧ item.claim :=
  episode_subject_coverage (personal_is_subject hk) hp hr

end Bible.Register

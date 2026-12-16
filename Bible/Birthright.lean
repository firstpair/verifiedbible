namespace Bible.Birthright

def portions (others unit : Nat) (extra : Bool) : Nat × Nat :=
  (if extra then 2 * unit else unit, others * unit)

/-! Deu.21.1 Deu.21.2 Deu.21.3 |  | Can two different towns each be strictly nearer than every other town?
For an unsolved death the elders compare distances. If each of two candidates were strictly closer than every other town, each would be closer than the other. The uniqueness result leaves an exact tie unresolved. -/
theorem nearest (Town : Type) (distance : Town → Nat) (a b : Town)
    (first : ∀ t, t ≠ a → distance a < distance t)
    (second : ∀ t, t ≠ b → distance b < distance t) : a = b := by
  apply Classical.byContradiction
  intro diff
  exact Nat.lt_asymm (first b (Ne.symm diff)) (second a diff)

/-! Deu.21.3 Deu.21.4 |  | Can the history of the animal establish the history of the valley?
The text describes prior work of the animal and prior cultivation of the valley separately. Even if the animal meets its condition, a previously cultivated valley fails the combined test. -/
theorem valley (animalUnused landUnused : Bool) :
    (animalUnused = true ∧ ¬(animalUnused = true ∧ landUnused = true)) ↔
    (animalUnused = true ∧ landUnused = false) := by
  cases animalUnused <;> cases landUnused <;> decide

/-! Deu.21.5 Deu.21.6 Deu.21.7 Deu.21.8 Deu.21.9 |  | What two denials do the elders make?
After the priests approach and the elders wash their hands, the declaration denies both participation and eyewitness knowledge. The prayer for the people follows. The proof isolates the declaration from the separate request for forgiveness. -/
theorem testimony (participated saw : Prop) :
    (¬participated ∧ ¬saw) ↔ ¬(participated ∨ saw) := by
  exact not_or.symm

/-! Deu.21.10 Deu.21.11 Deu.21.12 Deu.21.13 Deu.21.14 |  | Can the captive’s release be treated as permission to sell her?
The passage describes captivity, a month of mourning and a subsequent change of mind. In that last case it expressly requires release and excludes sale and coercion. The implication below keeps the captive’s freedom distinct from any supposed right of disposal. -/
theorem release (rejected free sold coerced : Prop) (change : rejected)
    (rule : rejected → free ∧ ¬sold ∧ ¬coerced) : free ∧ ¬(sold ∨ coerced) := by
  obtain ⟨out,noSale,noForce⟩ := rule change
  exact ⟨out,fun h => h.elim noSale noForce⟩

/-! Deu.21.15 Deu.21.16 Deu.21.17 |  | Why can preference for one household conflict with birth order?
Assume the firstborn belongs to the less favoured household and a different son belongs to the favoured one. A selection that must recognize the firstborn cannot also select that other son. -/
theorem preference (Son : Type) (first preferred selected : Son)
    (different : first ≠ preferred) (recognition : selected = first) :
    selected ≠ preferred := by
  exact recognition ▸ different

/-! Deu.21.16 Deu.21.17 |  | How many equal units make a double portion?
Reserve two ordinary shares for the firstborn and one for each other son. With one firstborn and n other sons this requires n plus two units. If the extra portion is absent, it requires n plus one. The model assumes equal ordinary shares. -/
theorem division (others unit : Nat) (extra : Bool) :
    (portions others unit extra).1 + (portions others unit extra).2 =
    (others + if extra then 2 else 1) * unit := by
  cases extra <;> simp [portions,Nat.add_mul,Nat.add_comm]

/-! Deu.21.17 |  | Does a double portion always amount to half the estate?
Use positive equal units. The firstborn’s two units equal the other sons’ combined shares exactly when there are two other sons. With two sons in all, the firstborn instead receives two thirds. -/
theorem half (others unit : Nat) (positive : 0 < unit) :
    2 * unit = others * unit ↔ others = 2 := by
  constructor
  · intro equal
    exact Nat.eq_of_mul_eq_mul_right positive equal.symm
  · rintro rfl
    rfl

/-! Deu.21.15 Deu.21.16 Deu.21.17 Gen.48.5 1Ch.5.1 1Ch.5.2 | reuben joseph ephraim manasseh israel | What distinction does Chronicles draw about Reuben?
Chronicles calls Reuben firstborn while assigning the birthright to Joseph’s sons. Genesis counts Ephraim and Manasseh alongside Reuben and Simeon. The example separates birth order from receipt of the privilege. It supplies no general licence to prefer another son. -/
theorem reuben (Son : Type) (oldest recipient : Son → Prop) (r : Son)
    (birth : oldest r) (transfer : ¬recipient r) :
    ¬ (∀ s, oldest s ↔ recipient s) := by
  exact fun rule => transfer ((rule r).mp birth)

/-! Deu.21.18 Deu.21.19 Deu.21.20 Deu.21.21 |  | Does the parents’ complaint alone contain every premise of the passage?
The text distinguishes continued refusal after correction from the later complaint to the elders. A report by itself does not supply a missing premise about prior correction. The proof concerns the sequence of claims in the ancient text. -/
theorem complaint (corrected persisted reported : Bool) :
    (reported = true ∧ ¬(corrected = true ∧ persisted = true ∧ reported = true)) ↔
    (reported = true ∧ (corrected = false ∨ persisted = false)) := by
  cases corrected <;> cases persisted <;> cases reported <;> decide

/-! Deu.21.22 Deu.21.23 Jos.8.29 Jos.10.26 Jos.10.27 Jhn.19.31 |  | Which time boundary recurs in the later narratives?
Deuteronomy sets a same-day limit. Joshua names sunset, and John describes concern about bodies remaining into the Sabbath. If removal precedes the night boundary, an overnight stay contradicts the ordering. This compares the time clauses alone. -/
theorem sunset (removed night : Nat) (before : removed < night) :
    ¬night ≤ removed := by
  omega

end Bible.Birthright

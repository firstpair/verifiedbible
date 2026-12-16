namespace Bible.Unwitting

inductive Case where
  | priest | assembly | prince | goat | ewe
  deriving DecidableEq
open Case

inductive Victim where
  | calf | buck | sheGoat | lamb
  deriving DecidableEq
open Victim

-- Each field records what is expressly stated in the corresponding unit.
structure Reading where
  animal : Victim
  elders : Bool
  veilCount : Option Nat
  innerAltar : Bool
  outside : Bool
  learned : Bool
  pardon : Bool

def read : Case → Reading
  | priest   => ⟨calf, false, some 7, true, true, false, false⟩
  | assembly => ⟨calf, true, some 7, true, true, true, true⟩
  | prince   => ⟨buck, false, none, false, false, true, true⟩
  | goat     => ⟨sheGoat, false, none, false, false, true, true⟩
  | ewe      => ⟨lamb, false, none, false, false, false, true⟩

/-! Lev.4.1 Lev.4.2 Lev.4.13 Lev.4.22 Lev.4.27 | moses | Which part of the opening instruction survives every change of subject?
Moses receives a rule about doing what was forbidden through ignorance. The assembly, prince and ordinary person all repeat the same pair of conditions. Changing the subject can select a different offering while leaving the opening test intact. -/
theorem opening (ignorance breach group ruler : Prop) :
    ((ignorance ∧ breach ∧ group) ∨ (ignorance ∧ breach ∧ ruler) ∨
      (ignorance ∧ breach ∧ ¬group ∧ ¬ruler)) ↔ ignorance ∧ breach := by
  grind

/-! Lev.4.3 Lev.4.4 Lev.4.14 Lev.4.15 Lev.4.23 Lev.4.24 Lev.4.28 Lev.4.29 Lev.4.32 Lev.4.33 |  | Which cases can be identified from the animal alone?
The priest and the assembly both bring a calf. Among the five cases only that pair can share an animal while belonging to different branches. -/
theorem sameAnimal (a b : Case) :
    ((read a).animal = (read b).animal ∧ a ≠ b) ↔
    ((a = priest ∧ b = assembly) ∨ (a = assembly ∧ b = priest)) := by
  cases a <;> cases b <;> decide

/-! Lev.4.4 Lev.4.14 Lev.4.15 |  | What resolves the ambiguity between the two calves?
The elders represent the assembly. With a calf already identified, their collective gesture distinguishes the assembly from the priest acting for himself. -/
theorem representatives (c : Case) (animal : (read c).animal = calf) :
    (read c).elders = true ↔ c = assembly := by
  cases c <;> simp_all [read]

/-! Lev.4.5 Lev.4.6 Lev.4.7 Lev.4.16 Lev.4.17 Lev.4.18 Lev.4.25 Lev.4.30 Lev.4.34 |  | Where does the sevenfold action recur?
Both calf accounts specify seven sprinklings before the veil and then mention the altar inside. Within the five descriptions each detail predicts the other. A missing count records silence in that account. -/
theorem veil (c : Case) :
    (read c).veilCount = some 7 ↔ (read c).innerAltar = true := by
  cases c <;> decide

/-! Lev.4.8 Lev.4.9 Lev.4.10 Lev.4.11 Lev.4.12 Lev.4.19 Lev.4.20 Lev.4.21 |  | How does “as he did” carry a detailed list into a shorter account?
The first account names the portions and distinguishes the remainder. The second refers back to the earlier calf. Assuming each corresponding portion follows the same rule, any exhaustive division established for the first carries to the second. -/
theorem transfer (Part : Type) (first second outsidePart : Part → Prop)
    (patternRule : ∀ p, second p ↔ first p)
    (division : ∀ p, outsidePart p ↔ ¬first p) :
    ∀ p, outsidePart p ↔ ¬second p := by
  intro p
  rw [patternRule, division]

/-! Lev.4.5 Lev.4.12 Lev.4.16 Lev.4.21 Lev.4.25 Lev.4.30 Lev.4.34 Heb.13.11 Heb.13.12 Heb.13.13 |  | Which paired locations does Hebrews recall?
Hebrews recalls blood taken inside and bodies carried outside before speaking of Jesus outside the gate. This checks the paired locations in the five Leviticus accounts. The exhortation in Hebrews is a further interpretive step. -/
theorem locations (c : Case) :
    ((read c).innerAltar = true ∧ (read c).outside = true) ↔ (read c).animal = calf := by
  cases c <;> decide

/-! Lev.4.13 Lev.4.14 Lev.4.22 Lev.4.23 Lev.4.27 Lev.4.28 Lev.4.32 |  | Which units explicitly introduce a moment of discovery?
The community, prince and individual each move from ignorance to awareness. The ewe continues the individual case without restating that transition. This counts explicit introductions only. -/
theorem discovery (c : Case) :
    (read c).learned = true ↔ (c = assembly ∨ c = prince ∨ c = goat) := by
  cases c <;> decide

/-! Lev.4.20 Lev.4.26 Lev.4.31 Lev.4.35 |  | Where does the closing promise of mercy appear?
The community and all three later units close with mercy or forgiveness. The first calf account lacks this explicit formula. Its silence alone implies nothing about the priest’s forgiveness. -/
theorem closing (c : Case) :
    (read c).pardon = true ↔ c ≠ priest := by
  cases c <;> decide

/-! Lev.4.27 Lev.4.28 Lev.4.29 Lev.4.30 Lev.4.31 Lev.4.32 Lev.4.33 Lev.4.34 Lev.4.35 |  | Which details survive the choice between a goat and an ewe?
The animal changes. Both passages specify the outer altar and end with forgiveness. Neither gives a count at the veil. -/
theorem alternatives :
    (read goat).animal ≠ (read ewe).animal ∧
    (read goat).innerAltar = (read ewe).innerAltar ∧
    (read goat).pardon = (read ewe).pardon ∧
    (read goat).veilCount = (read ewe).veilCount := by
  decide

end Bible.Unwitting

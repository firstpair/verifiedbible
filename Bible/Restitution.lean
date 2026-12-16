namespace Bible.Restitution

/-! Lev.6.1 Lev.6.2 Lev.6.3 Lev.6.4 Deu.22.2 Deu.22.3 | moses | Does finding a lost item put the finder in the same position as one who denies it?
Deuteronomy describes keeping property for its owner. Leviticus addresses denial accompanied by a false oath. In the lost-property example, finding alone leaves the second condition open. -/
theorem found (denied sworn : Bool) :
    ¬ (denied = true ∧ sworn = true) ↔ (denied = false ∨ sworn = false) := by
  cases denied <;> cases sworn <;> decide

/-! Lev.5.16 Lev.6.4 Lev.6.5 Num.5.7 Num.5.8 |  | What stays the same when the recipient changes?
Leviticus distinguishes damage to sacred property from a neighbour’s loss. Numbers supplies a fallback when nobody can receive restitution. With the same fifth in each case, comparing totals is equivalent to comparing the original losses. Values are taken in multiples of five. -/
theorem totals (a b : Nat) :
    5*a + a = 5*b + b ↔ 5*a = 5*b := by
  omega

/-! Lev.6.4 Lev.6.5 Lev.6.6 Lev.6.7 |  | Can either payment or the priestly offering replace the other?
The injured owner receives restitution and the priest separately receives the offering. Within this case, completing only one of those obligations leaves the combined requirement unsatisfied. The model does not decide forgiveness. -/
theorem separate (paid offered : Bool) :
    ((paid = true ∨ offered = true) ∧ ¬(paid = true ∧ offered = true)) ↔
    paid ≠ offered := by
  cases paid <;> cases offered <;> decide

/-! Lev.6.5 Luk.19.8 | zacchaeus | How does the promise of Zacchaeus compare with principal plus a fifth?
For the same positive loss of five shares, principal plus a fifth is six shares. The fourfold pledge in Luke is twenty. The comparison concerns the repayment pledge alone, apart from the separate gift to the poor. -/
theorem fourfold (share : Nat) (positive : 0 < share) :
    4 * (5 * share) > 5 * share + share ∧
    4 * (5 * share) - (5 * share + share) = 14 * share := by
  omega

/-! Lev.6.1 Lev.6.8 Lev.6.9 Lev.6.19 Lev.6.24 Lev.6.25 | moses aaron | Where does a new address introduce a new unit?
In the Douay numbering the speech formula occurs at verses 1, 8, 19 and 24. Hebrew carries the opening restitution unit in chapter 5. Subtracting seven from the three later addresses places them at 1, 12 and 17 in Hebrew chapter 6. -/
theorem addresses (v : Nat) (later : 8 ≤ v) :
    (v = 8 ∨ v = 19 ∨ v = 24) ↔ (v-7 = 1 ∨ v-7 = 12 ∨ v-7 = 17) := by
  omega

/-! Lev.6.9 Lev.6.10 Lev.6.11 | aaron | Is taking up the ashes the same stage as carrying them outside?
The priest first sets them beside the altar. The intervening change of clothing places the journey outside later than that first action. -/
theorem ashes (beside change outside : Nat) (first : beside < change)
    (second : change < outside) : beside < outside ∧ beside ≠ outside := by
  omega

/-! Lev.6.9 Lev.6.12 Lev.6.13 |  | Can a series of daily acts alone establish continuity?
The morning duty and the continuing fire are distinct claims. Assume a gap between two mornings. Even if the fire is present every morning, the gap contradicts continuity over all times. -/
theorem continuous (Time : Type) (morning burning : Time → Prop)
    (daily : ∀ t, morning t → burning t) (gap : ∃ t, ¬ burning t) :
    (∃ t, ¬morning t) ∧ ¬ (∀ t, burning t) := by
  obtain ⟨t,h⟩ := gap
  exact ⟨⟨t,fun m => h (daily t m)⟩,fun all => h (all t)⟩

/-! Lev.6.14 Lev.6.15 Lev.6.16 Lev.6.17 Lev.6.18 | aaron | Which part remains for the priestly household?
The handful is set apart before the rest is eaten. For a measured amount of flour, assuming the handful does not exceed the total, a positive remainder exists exactly when the handful is smaller than the total. The separate rules on place, leaven and participants still apply. -/
theorem remainder (flour handful : Nat) (bounded : handful ≤ flour) :
    handful + (flour - handful) = flour ∧ (0 < flour - handful ↔ handful < flour) := by
  omega

/-! Lev.6.19 Lev.6.20 Lev.6.21 Lev.6.22 | moses aaron | How do the two equal portions determine a day’s measure?
One tenth of an ephah equals ten hundredths. The halves offered morning and evening add to that daily measure. Equality of the two portions determines each uniquely. -/
theorem halves (morning evening : Nat) :
    (morning + evening = 10 ∧ morning = evening) ↔
    (morning = 5 ∧ evening = 5) := by
  omega

/-! Lev.6.16 Lev.6.18 Lev.6.22 Lev.6.23 | aaron | How can a priest eat the remainder yet have no part of his own offering to eat?
Distinguish a priest as recipient from a priest as offerer. The whole offering rule excludes the latter case even when a priest would otherwise be eligible to receive a portion. -/
theorem recipient (eligible own : Bool) :
    (eligible = true ∧ ¬ (eligible = true ∧ own = false)) ↔
    (eligible = true ∧ own = true) := by
  cases eligible <;> cases own <;> decide

/-! Lev.6.24 Lev.6.25 Lev.6.26 Lev.6.29 Lev.6.30 Lev.16.27 Heb.13.11 | moses aaron | Which sin offering is excluded from the eating rule?
The chapter closes by excluding an offering whose blood goes inside for atonement. Leviticus 16 and Hebrews describe bodies taken outside in this case. Holding other conditions fixed, this exception separates an otherwise eligible portion from one that may be eaten. -/
theorem inside (carried atonement : Bool) :
    ¬ (carried = true ∧ atonement = true) ↔ (carried = false ∨ atonement = false) := by
  cases carried <;> cases atonement <;> decide

/-! Lev.6.27 Lev.6.28 |  | Why is a single rule for cleansing every object inadequate?
The text distinguishes a stained garment, an earthen vessel and a metal vessel. The garment and the metal vessel have washing clauses. The earthen vessel is treated separately. A universal washing rule would erase that distinction. -/
theorem cleansing (Object : Type) (wash : Object → Prop) (cloth clay metal : Object)
    (garment : wash cloth) (earthen : ¬wash clay) (brass : wash metal) :
    cloth ≠ clay ∧ metal ≠ clay ∧ ¬ (∀ item, wash item) := by
  exact ⟨fun h => earthen (h ▸ garment),fun h => earthen (h ▸ brass),fun all => earthen (all clay)⟩

end Bible.Restitution

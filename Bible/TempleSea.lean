import Bible.BasinAgreements

namespace Bible.TempleSea

structure Description where
  width : Nat
  height : Nat
  cord : Nat
  rows : Nat
  oxen : Nat
  units : Nat
  deriving DecidableEq

def kings : Description := ⟨10, 5, 30, 2, 12, 2000⟩
def chronicles : Description := ⟨10, 5, 30, 2, 12, 3000⟩

/-! 1Ki.7.23 1Ki.7.24 1Ki.7.25 1Ki.7.26 2Ch.4.2 2Ch.4.3 2Ch.4.4 2Ch.4.5 | molten-sea solomon hiram-h2438h | Which of the six recorded numbers differ?
Compare width, height, cord, decorative rows, supports and the numerical capacity. Replacing only the last entry makes the two numerical records identical. This does not equate their units. -/
theorem records (n : Nat) : { kings with units := n } = chronicles ↔ n = 3000 := by
  constructor
  · exact fun h => congrArg Description.units h
  · rintro rfl
    rfl

/-! 1Ki.7.26 2Ch.4.5 | molten-sea | Can one exact reading in the same units give both figures?
The Douay texts say two thousand bates and three thousand measures. With one common scale and one exact quantity the two equations are inconsistent. The model does not impose those assumptions on the texts. -/
theorem singleReading : ¬ ∃ n, n = kings.units ∧ n = chronicles.units := by
  rintro ⟨n, k, c⟩
  exact (by decide : kings.units ≠ chronicles.units) (k.symm.trans c)

/-! 1Ki.7.26 2Ch.4.5 | molten-sea | What conversion would make the totals equal?
Give each account an unknown unit size on a common integer scale. Equality of the represented totals requires a three-to-two ratio between unit sizes. This conditional calculation supplies no historical conversion. -/
theorem scales (k c : Nat) : kings.units * k = chronicles.units * c ↔ 2 * k = 3 * c := by
  change 2000 * k = 3000 * c ↔ _
  omega

/-! 1Ki.7.26 2Ch.4.5 | molten-sea | What changes if the larger number is read as an upper bound?
The Russian Chronicles text uses “up to”. Assuming a common scale just for comparison, the Kings number satisfies that bound and leaves a difference of a thousand. -/
theorem bound (n : Nat) (readKings : n = kings.units) :
    n ≤ chronicles.units ∧ chronicles.units - n = 1000 := by
  subst n
  decide

/-! 1Ki.7.25 2Ch.4.4 1Ki.7.44 2Ch.4.15 | molten-sea solomon | Can the east and west counts differ if north, west and south each have three?
Invoke the shared eastern-count equivalence with the inventory total. Its result also determines how many supports face either east or west. -/
theorem sides (east : Nat)
    (inventory : Talmud.SolomonAndTheFourGroupsBelowTheSea.count 3 3 3 east = kings.oxen) :
    east = 3 ∧ east + 3 = chronicles.oxen / 2 := by
  have h := (BasinAgreements.east east).mp inventory
  subst east
  decide

/-! 1Ki.7.38 1Ki.7.39 1Ki.7.43 2Ch.4.6 2Ch.4.10 | molten-sea temple-lavers | Do the two groups of five include the Sea?
Kings assigns one laver to each of ten bases. Chronicles gives the two groups and assigns the Sea a different use. Counting it separately yields eleven basins, with one more on the right. -/
theorem lavers (right left sea : Nat) (r : right = 5) (l : left = 5) (s : sea = 1) :
    right + left + sea = 11 ∧ right + sea = left + 1 := by omega

/-! 1Ki.7.25 2Ki.16.17 | molten-sea ahaz | How can the Sea rest on oxen and later on stone?
Treat the two descriptions as reports at different times. If the supports are distinct, a single unchanging support cannot explain both reports. -/
theorem moved {Time Base : Type} (rests : Time → Base) (early late : Time) (oxen stone : Base)
    (distinct : oxen ≠ stone) (first : rests early = oxen) (later : rests late = stone) :
    early ≠ late ∧ ¬ ∃ base, ∀ t, rests t = base := by
  have changeOfBase : rests early ≠ rests late := by rw [first,later]; exact distinct
  constructor
  · exact fun eq => changeOfBase (congrArg rests eq)
  · rintro ⟨_, same⟩
    exact changeOfBase ((same early).trans (same late).symm)

/-! Jer.27.19 Jer.27.20 Jer.27.21 Jer.27.22 2Ki.25.13 Jer.52.17 | molten-sea jeremiah babylon nebuchadnezzar | Does being left in Jerusalem rule out a later removal?
The first inventory lists what remained. The later report concerns the metal of the broken vessels. Distinguish the two occasions and the state of the object. -/
theorem removal (intactHere metalAway : Nat → Prop) (first later : Nat)
    (order : first < later) (remains : intactHere first) (taken : metalAway later) :
    ¬ ∀ i j, i < j → intactHere i → ¬ metalAway j :=
  fun permanent => permanent first later order remains taken

/-! 2Ki.25.16 Jer.52.20 | molten-sea solomon | Is an unrecorded weight the same as zero?
Both lists count two pillars and one Sea. Jeremiah also names twelve oxen. Even a count of those fifteen items permits distinct positive total weights when the weights are unspecified. -/
theorem inventory : let items := 2 + 1 + 12
    items = 15 ∧ ∃ a b : Nat, 0 < a ∧ 0 < b ∧ items * a ≠ items * b := by
  exact ⟨rfl, 1, 2, by decide, by decide, by decide⟩

end Bible.TempleSea

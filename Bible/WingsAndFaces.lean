import Bible.Catalog
import VerifiedTalmud.FourWingsAndSixInTheTwoVisions

namespace Bible.WingsAndFaces

def countWings (who : Catalog.Entry) (n : Nat) :=
    Talmud.FourWingsAndSixInTheTwoVisions.wings (who = Catalog.seraph) n

/-! Isa.6.2 Isa.6.6 Ezk.1.6 Ezk.10.20 Ezk.10.21 | seraph cherubim | How many four-winged figures give the same total as the six-winged figures in Isaias?
Isaias assigns a pair each to face, feet and flight. One of the seraphim flies to the speaker. Ezechiel identifies the creatures at the river as cherubim with four wings each. The Talmud’s comparison shows that equal totals for positive groups have to come in multiples of two and three. -/
theorem equalTotals (s c : Nat) :
    0 < s ∧ countWings Catalog.seraph s = countWings Catalog.cherubim c ↔
      ∃ k, 0 < k ∧ s = 2*k ∧ c = 3*k := by
  change 0 < s ∧ Talmud.FourWingsAndSixInTheTwoVisions.wings true s =
      Talmud.FourWingsAndSixInTheTwoVisions.wings false c ↔ _
  rw [(Talmud.FourWingsAndSixInTheTwoVisions.consequence s c).2]
  constructor
  · rintro ⟨_,k,hs,hc⟩
    exact ⟨k,by omega,hs,hc⟩
  · rintro ⟨k,_,hs,hc⟩
    exact ⟨by omega,k,hs,hc⟩

/-! Isa.6.2 Isa.6.6 Ezk.1.6 | seraph cherubim | What fraction of the wings is assigned to flight in the vision of the live coal?
The face and feet each take two. This leaves a pair per figure. For the same number of figures the imported difference of the two wing counts also equals a pair per figure. This is an arithmetic comparison only. -/
theorem onePair (n flight : Nat) :
    flight = countWings Catalog.seraph n - 2*n - 2*n ↔
      flight = countWings Catalog.seraph n - countWings Catalog.cherubim n ∧
        3 * flight = countWings Catalog.seraph n := by
  have diff : countWings Catalog.seraph n - countWings Catalog.cherubim n = 2*n :=
    (Talmud.FourWingsAndSixInTheTwoVisions.textualCase n).2.1
  rw [diff]
  have wings : countWings Catalog.seraph n = 6*n := rfl
  omega

end Bible.WingsAndFaces

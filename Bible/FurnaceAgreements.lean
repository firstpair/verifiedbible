import VerifiedTalmud.SixMiraclesOnThatDay
import VerifiedTalmud.FourInTheFurnace

namespace Bible.FurnaceAgreements
open Talmud

/-! Dan.3.1 Dan.3.2 Dan.3.3 | dura nebuchadnezzar | How many of the six events in the discussion of Dura come from tradition?
The discussion distinguishes what is counted from a verse from what is transmitted by tradition. Fix the first count at one. The imported implications give both directions of the remaining count. -/
theorem sources (tradition : Nat) : SixMiraclesOnThatDay.miracles tradition 1 = 6 ↔ tradition = 5 := by
  exact ⟨fun h => (SixMiraclesOnThatDay.textualCase tradition 1).2 h rfl,
    (SixMiraclesOnThatDay.consequence tradition).2⟩

/-! Dan.3.23 Dan.3.24 Dan.3.49 Dan.3.51 Dan.3.91 Dan.3.92 Dan.3.93 | nebuchadnezzar hananiah mishael azariah | How many figures beyond the three are needed for the king’s count?
The king first confirms three and then reports four. The addition describes the angel descending. The imported reading supplies the forward count. Subtraction recovers the number of additional figures without identifying a figure by arithmetic. -/
theorem fourth (men extra : Nat) (h : men = 3) : men + extra = 4 ↔ extra = 1 := by
  exact ⟨fun total => by omega, (FourInTheFurnace.textualCase men extra).2 h⟩

/-! Dan.3.12 Dan.3.13 Dan.3.14 Dan.3.15 Dan.3.16 Dan.3.17 Dan.3.18 Dan.3.92 Dan.3.95 | hananiah mishael azariah | What distinguishes the three from the people reproached in the discussion?
Fix the premise about having such a God. In the imported rebuke the remaining condition is bowing to the image. The three explicitly refuse that act. -/
theorem reproach (bows : Bool) : FourInTheFurnace.rebuked true bows = true ↔ bows = true := by
  rw [(FourInTheFurnace.consequence true bows).2]; simp

end Bible.FurnaceAgreements

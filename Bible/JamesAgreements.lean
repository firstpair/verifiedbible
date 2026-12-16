import VerifiedTalmud.ComingToDefileOrToPurify
import VerifiedTalmud.LedOnThePathHeWants
import VerifiedTalmud.OpenedForTheImpureHelpedForThePure
import VerifiedTalmud.RainAfterAnIdolsDemand
import VerifiedTalmud.SameDayWagesAndTheResidentAlien
import VerifiedTalmud.WithheldWagesFivePlusOne

namespace Bible.JamesAgreements
open Talmud

/-! Pro.3.34 Jas.4.6 Jas.4.8 |  | When does the commentary describe help rather than mere permission?
James cites the proverb about grace to the humble. In the Talmudic application, with an intention to defile excluded, a response of help corresponds exactly to coming for purification. -/
theorem response (purify : Bool) :
    ComingToDefileOrToPurify.heavenResponse purify false = "helped" ↔ purify = true := by
  rw [(ComingToDefileOrToPurify.textualCase purify).2.2.2]
  cases purify <;> decide

/-! Pro.3.34 Jas.4.6 |  | How many divisions of Scripture supply the parallel teaching?
The Talmudic discussion of being led along a chosen path cites the proverb in the Writings alongside the Torah and Prophets. Removing the Writings leaves two other divisions. -/
theorem divisions (others : Nat) :
    others + 1 = LedOnThePathHeWants.sources.length ↔ others = 2 := by
  rw [LedOnThePathHeWants.textualCase.2]
  omega

/-! Pro.3.34 Jas.4.6 Jas.4.8 |  | Which two conditions enter the account of assistance?
This reading of the proverb distinguishes the approach itself from the intention to purify. Neither alone suffices in its Boolean model. -/
theorem assistance (comes pure : Bool) :
    OpenedForTheImpureHelpedForThePure.assisted comes pure = true ↔
      comes = true ∧ pure = true := by
  obtain ⟨both,absent,other⟩ := (OpenedForTheImpureHelpedForThePure.consequence comes pure).2
  cases comes <;> cases pure <;> simp_all

/-! Pro.3.34 Jas.4.6 |  | Which approach receives the greater measure of help?
The discussion of rain ends with a contrast drawn from Proverbs. Compare the two levels of help in that interpretation without drawing a conclusion about what caused the rain. -/
theorem greaterHelp (pure : Bool) :
    RainAfterAnIdolsDemand.help false < RainAfterAnIdolsDemand.help pure ↔ pure = true := by
  cases pure
  · simp
  · exact ⟨fun _ => rfl, fun _ => RainAfterAnIdolsDemand.consequence.2⟩

/-! Deu.24.15 Jas.5.4 | sabaoth | Which payment conditions enter the discussion of timely wages?
James describes wages withheld. The separate rule in the Talmud discussion of Deuteronomy asks whether payment was demanded and whether the worker was referred to a shopkeeper. -/
theorem demand (asked referred : Bool) :
    SameDayWagesAndTheResidentAlien.transgresses asked referred = true ↔
      asked = true ∧ referred = false := by
  obtain ⟨direct,quiet,transfer⟩ := (SameDayWagesAndTheResidentAlien.textualCase referred asked).2
  cases asked <;> cases referred <;> simp_all

/-! Deu.24.15 Jas.5.4 | sabaoth | How many duties are counted in the wage discussion?
The Talmud register counts five prohibitions and one positive commandment as a category. The count does not assert that every violation occurs in a single instance. -/
theorem count (positive : Nat) :
    WithheldWagesFivePlusOne.violations 5 1 = 5 + positive ↔ positive = 1 := by
  rw [WithheldWagesFivePlusOne.textualCase.2]
  omega

end Bible.JamesAgreements

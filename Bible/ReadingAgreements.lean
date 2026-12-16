import VerifiedTalmud.AbrahamRepaidMeasureForMeasure
import VerifiedTalmud.MordecaiIdentifiedAndHonored
import VerifiedTalmud.FourWingsAndSixInTheTwoVisions
import VerifiedTalmud.DeedOfGiftAndSale
import VerifiedTalmud.ScholarsAgreeableInHalakha

namespace Bible.ReadingAgreements
open Talmud

/-! Gen.18.4 Gen.18.7 Gen.18.8 | abraham | Which service receives a direct response in the comparison?
The commentary pairs Abraham’s own service with a direct response and distinguishes water brought through another. Fix personal participation and vary delegation in its model. -/
theorem hospitality (delegated : Bool) :
    AbrahamRepaidMeasureForMeasure.repaidDirectly true delegated = true ↔ delegated = false := by
  have h := (AbrahamRepaidMeasureForMeasure.textualCase true).2
  cases delegated <;> simp [h.1, h.2]

/-! Est.6.10 Est.6.11 | haman mordecai | Which clues identify the man Haman must honor?
The commentary treats the two qualifications, Jewish identity and the king’s gate, as jointly identifying Mordecai. The order of the tests makes no difference. -/
theorem honor (jew gate : Bool) :
    MordecaiIdentifiedAndHonored.identified jew gate = true ↔ gate = true ∧ jew = true :=
  (MordecaiIdentifiedAndHonored.textualCase jew gate).2.trans and_comm

/-! Isa.6.2 | isaiah | When is the difference between the two visions positive?
The commentary compares Isaiah’s six wings with Ezekiel’s four for equal numbers of beings. Its difference of two per being is positive precisely for a nonempty group. -/
theorem wings (n : Nat) : FourWingsAndSixInTheTwoVisions.wings false n <
    FourWingsAndSixInTheTwoVisions.wings true n ↔ 0 < n := by
  have h := (FourWingsAndSixInTheTwoVisions.textualCase n).2.1
  omega

/-! Jer.32.9 Jer.32.10 Jer.32.11 | jeremiah | What happens to acquisition by deed if payment is missing?
Jeremiah weighs the money and takes the deed. For an ordinary sale in the commentary’s model, failure of acquisition by deed corresponds exactly to missing payment. -/
theorem purchase (paid : Bool) :
    DeedOfGiftAndSale.acquiredByDeed false paid = false ↔ paid = false := by
  rw [(DeedOfGiftAndSale.textualCase paid).2]

/-! Mal.3.16 |  | What distinguishes the two conversations in the commentary?
Malachi describes neighbors speaking and God listening. The commentary applies this to scholars discussing law. With the topic fixed, agreement distinguishes the two cases. -/
theorem listening (agree : Bool) :
    ScholarsAgreeableInHalakha.heavenListens agree true = true ↔ agree = true := by
  have h := ScholarsAgreeableInHalakha.textualCase.2
  cases agree
  · rw [h.2]
  · rw [h.1]

end Bible.ReadingAgreements

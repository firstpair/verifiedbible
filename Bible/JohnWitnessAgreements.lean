import Bible.Catalog
import VerifiedTalmud.LadderWideAsFourAngels
import VerifiedTalmud.LookingUpwardInBattleAndInTheWilderness
import VerifiedTalmud.SeventhMonthIngathering
import VerifiedTalmud.RabbiEliezerOnTheEighthDay
import VerifiedTalmud.DrawingOrImportantCelebration
import VerifiedTalmud.TwoLibationsWaterAndWine
import VerifiedTalmud.RiverFromTheHolyOfHolies
import VerifiedTalmud.BothOfThemOrTheManAlone
import VerifiedTalmud.StrangulationAndTheExcludedMinor
import VerifiedTalmud.HandsOfTheWitnessesSevered
import VerifiedTalmud.OneWitnessInference
import VerifiedTalmud.TorahAndAngelOfDeath
import VerifiedTalmud.ShmuelPovertyAndRule
import VerifiedTalmud.RepentanceTearsTheDecree

namespace Bible.JohnWitnessAgreements

open Talmud

/-! Jhn.1.47 Jhn.1.48 Jhn.1.49 Jhn.1.50 Jhn.1.51 Gen.28.12 | israel jesus nathanael | Which number comes from the discussion of Jacob’s ladder?
Genesis and John both have angels ascending and descending. The discussion in Chullin takes two in each direction at the meeting. The calculation gives the same threshold as four for the number that can fit side by side. John supplies the two directions without fixing either the count or a width. -/
theorem angels (room : Nat) : LadderWideAsFourAngels.angelsMeeting 2 2 ≤ room ↔ 4 ≤ room := by
  rw [LadderWideAsFourAngels.textualCase.2]

/-! Jhn.3.14 Jhn.3.15 Num.21.8 Num.21.9 | moses jesus | Whose survival is sensitive to the upward look in the wilderness model?
John compares a lifting up with the serpent raised by Moses. Rosh Hashanah asks whether the serpent itself could give life. Its model represents the response of one who looks upward with the heart directed to heaven. Changing that response changes the outcome precisely in the case of someone bitten. The comparison does not identify the physical bite with belief. -/
theorem serpent (bitten : Bool) :
    LookingUpwardInBattleAndInTheWilderness.lived bitten true ≠ LookingUpwardInBattleAndInTheWilderness.lived bitten false ↔ bitten = true := by
  have yes := (LookingUpwardInBattleAndInTheWilderness.consequence true).2
  have no := (LookingUpwardInBattleAndInTheWilderness.consequence false).2
  cases bitten
  · rw [yes.2.2,no.2.2]; decide
  · rw [yes.1,no.2.1]; decide

/-! Jhn.7.2 Jhn.7.14 Jhn.7.37 Lev.23.39 | judah jesus | What calendar coordinate can be attached to the feast without assigning a year to the address?
John places the teaching at the feast of tabernacles. Leviticus places ingathering in month seven. The discussion in Rosh Hashanah counts back six months. With that numbering, a proposed first month is six positions before ingathering precisely when it is month one. This calculation does not select a year or a day of the speech. -/
theorem ingathering (first : Nat) : first + 6 = 7 ↔ first = 1 := by
  exact ⟨(SeventhMonthIngathering.consequence 7 first).2 rfl,fun h => by rw [h]⟩

/-! Jhn.7.21 Jhn.7.22 Jhn.7.23 Jhn.7.24 Lev.12.3 | moses jesus | Which restriction in the Sabbath argument is supplied by the eighth-day discussion?
John appeals to circumcision on the Sabbath in a question about healing a whole person. Shabbat treats the command concerning the eighth day as applying on the Sabbath. Holding Sabbath fixed makes the imported permission equivalent to the eighth-day condition. Extending it to another act would be a separate argument. -/
theorem sabbath (onTime : Bool) : RabbiEliezerOnTheEighthDay.overrides onTime true = true ↔ onTime = true := by
  cases onTime
  · decide
  · exact ⟨fun _ => rfl,fun _ => (RabbiEliezerOnTheEighthDay.textualCase true).2⟩

/-! Jhn.7.2 Jhn.7.37 Jhn.7.38 Jhn.7.39 Isa.12.3 | jesus isaiah | How does drawing water enter the name of the festival celebration?
The invitation to drink is given at the feast. In Sukkah one reading of the celebration’s name appeals to drawing water with joy in Isaiah. A second reading appeals to the importance of the command. Either is accepted. Calling a reading mistaken thus requires both grounds to be absent. This comparison does not identify the Isaiah verse as John’s unnamed quotation. -/
theorem drawing (drawing importance : Bool) :
    DrawingOrImportantCelebration.notMistaken drawing importance = false ↔ drawing = false ∧ importance = false := by
  cases drawing
  · cases importance
    · decide
    · rw [(DrawingOrImportantCelebration.consequence false).2]; decide
  · rw [(DrawingOrImportantCelebration.textualCase importance).2]; simp

/-! Jhn.7.2 Jhn.7.37 Jhn.7.38 Jhn.7.39 Num.28.7 | jesus | Why should the day of an extra expression and the number of libations be kept apart?
The discussion in Taanit distinguishes the sixth day from the count derived from the doubled expression about libation. The latter gives two, water and wine. The invitation in John is assigned to the last great day and addresses those who thirst. Counting libations does not date that invitation. -/
theorem libations (day count : Nat) :
    day = TwoLibationsWaterAndWine.extraDay ∧ count = TwoLibationsWaterAndWine.libationCount ↔ day = 6 ∧ count = 2 := by
  exact ⟨fun h => ⟨(TwoLibationsWaterAndWine.textualCase day).2 h.1,(TwoLibationsWaterAndWine.consequence count).2 h.2⟩,fun h => h⟩

/-! Jhn.7.37 Jhn.7.38 Jhn.7.39 Ezk.47.12 | jesus | What is still required for the imported account of the river once the verse has been cited?
John explains the rivers of living water by reference to the Spirit. The discussion of Ezekiel’s river appeals both to a verse about the sanctuary water and to a sage’s statement. With the verse supplied, support in that particular model varies with the sage’s agreement. The comparison concerns the kinds of support given for an interpretation. It leaves the two rivers in their own settings. -/
theorem river (agrees : Bool) : RiverFromTheHolyOfHolies.supported true agrees = false ↔ agrees = false := by
  rw [(RiverFromTheHolyOfHolies.textualCase agrees).2]

/-! Jhn.8.3 Jhn.8.4 Jhn.8.5 Jhn.8.6 Deu.22.22 | woman-in-temple moses | Which condition separates the two readings concerning the man in the paired case?
The temple question presents a woman. The discussion of Deuteronomy compares a requirement that both parties be adults with Rabbi Yonatan’s reading concerning the man alone. The models agree about the man exactly when both are adults. The Gospel question does not itself provide a record sufficient for applying either test to both parties. -/
theorem bothAdults (adults : Bool) :
    BothOfThemOrTheManAlone.manExecuted false adults = BothOfThemOrTheManAlone.manExecuted true adults ↔ adults = true := by
  rw [(BothOfThemOrTheManAlone.textualCase adults).2,(BothOfThemOrTheManAlone.consequence adults).2]

/-! Jhn.8.3 Jhn.8.4 Jhn.8.5 Jhn.8.6 Lev.20.10 | jesus moses woman-in-temple | What does the narrow test for the man in the Leviticus discussion require?
John reports the accusers’ appeal to Moses. Sanhedrin’s reading of the Leviticus wording tests the man’s adulthood and whether the woman is married to an adult. Failure of either defeats this particular test. These two flags alone cannot adjudicate the temple episode, where the speakers are also testing Jesus. -/
theorem conditions (man husband : Bool) :
    StrangulationAndTheExcludedMinor.liableForAdultery man husband ≠ true ↔ man = false ∨ husband = false := by
  rw [Ne,(StrangulationAndTheExcludedMinor.consequence man husband).2]
  cases man <;> cases husband <;> decide

/-! Jhn.8.7 Jhn.8.8 Jhn.8.9 Deu.17.7 | woman-in-temple jesus | Why does a reference to the first hand in Deuteronomy raise a question of timing?
John records a challenge to the person who would cast first. Deuteronomy singles out the witnesses’ hands. The imported interpretation distinguishes losing a hand after testimony from having lacked it at the outset. Only the former flag gives different results when the initial condition changes. No injury is asserted in the temple account. -/
theorem firstHand (laterLoss : Bool) :
    HandsOfTheWitnessesSevered.exempt laterLoss false ≠ HandsOfTheWitnessesSevered.exempt laterLoss true ↔ laterLoss = true := by
  rw [(HandsOfTheWitnessesSevered.textualCase laterLoss).2,(HandsOfTheWitnessesSevered.consequence laterLoss).2]
  cases laterLoss <;> decide

/-! Jhn.8.17 Jhn.8.18 Deu.19.15 | jesus | What if the number two is carried over without changing it?
Jesus names himself and the sender in the appeal to two witnesses. In Sotah a numerical analogy transfers two from the witness rule. With at most two under consideration, exceeding one then coincides with retaining that number. This is a numerical comparison. It gives no general rule that all cases of testimony have the same requirements. -/
theorem pair (n : Nat)
    (bound : n ≤ 2) : 1 < n ↔ n = 2 := by
  exact ⟨fun _ => by omega,(OneWitnessInference.consequence 2 n).2 rfl⟩

/-! Jhn.10.34 Jhn.10.35 Jhn.10.36 Psa.81.6 Psa.81.7 | jesus | Which further contrast in the psalm enters the discussion of mortality?
John’s reply appeals to the title given to those who received the word. The next verse of the psalm speaks of dying. The discussion in Avodah Zarah connects the greatest good with death no longer holding sway. The imported test therefore fails precisely when death remains. This result concerns the discussion of mortality and leaves the charge concerning the title separate. -/
theorem mortality (deathRemains : Bool) :
    TorahAndAngelOfDeath.greatestGood deathRemains ≠ true ↔ deathRemains = true := by
  rw [Ne,(TorahAndAngelOfDeath.textualCase deathRemains).2]
  cases deathRemains <;> decide

/-! Jhn.12.3 Jhn.12.4 Jhn.12.5 Jhn.12.6 Jhn.12.7 Jhn.12.8 Deu.15.11 | judas jesus mary-g3137j | What persists in Shmuel’s comparison even while political circumstances change?
The saying at Bethany concerns the continued presence of the poor. Deuteronomy joins that observation to a command to give. Shmuel’s comparison permits a change of subjection and preserves the poverty coordinate. Beginning with poverty present, a changed pair with the second coordinate unchanged requires continued poverty. This claim is independent of Judas’s motives. -/
theorem poverty (later : Bool) :
    ShmuelPovertyAndRule.profile true true ≠ ShmuelPovertyAndRule.profile false later ∧ (ShmuelPovertyAndRule.profile true true).2 = (ShmuelPovertyAndRule.profile false later).2 ↔ later = true := by
  refine ⟨fun h => (ShmuelPovertyAndRule.consequence later).2.mp h.2,?_⟩
  intro h
  rw [h]
  exact (ShmuelPovertyAndRule.textualCase true).2

/-! Jhn.12.38 Jhn.12.39 Jhn.12.40 Jhn.12.41 Isa.6.10 | isaiah | Does the appeal to healing in Isaiah limit repentance to the time before a decree?
John uses Isaiah’s sequence of seeing, understanding, turning and healing in the discussion of unbelief. Rosh Hashanah asks what already needs healing and argues that a decree can already have been passed. In the imported rule repentance remains effective on either side of the decree. This proves a condition on the model without claiming that the audience turned. -/
theorem healing (repented before : Bool) :
    RepentanceTearsTheDecree.decreeTorn repented before = true ∧ RepentanceTearsTheDecree.decreeTorn repented (!before) = true ↔ repented = true := by
  cases repented
  · cases before <;> decide
  · exact ⟨fun _ => rfl,fun _ => ⟨(RepentanceTearsTheDecree.textualCase before).2,(RepentanceTearsTheDecree.textualCase (!before)).2⟩⟩

end Bible.JohnWitnessAgreements

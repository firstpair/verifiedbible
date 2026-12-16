import VerifiedTalmud.CyrusAndTheAscentFromExile
import VerifiedTalmud.GentileValuationHidden
import VerifiedTalmud.NameOfAhasuerus
import VerifiedTalmud.CharityForMySons
import VerifiedTalmud.EzraWorthyToGiveTorah
import VerifiedTalmud.TaxesTheScholarNeedNotPay
import VerifiedTalmud.FastDayMorningAndAfternoon
import VerifiedTalmud.LittleSamuelAttributionChain
import VerifiedTalmud.BarakFourHundredShofarotAndThreeDays
import VerifiedTalmud.RamForTheEspousedMaidservant
import VerifiedTalmud.GentileKingsCountFromTishrei
import VerifiedTalmud.KislevBeforeNisanInTheTwentiethYear
import VerifiedTalmud.ShegalAndTheWine
import VerifiedTalmud.SanballatAndTobiahEvidence
import VerifiedTalmud.FestivalJourneyFirstAndSecondTemple
import VerifiedTalmud.PortionsForOneWithNothingPrepared
import VerifiedTalmud.WoeWoeTheInclinationForIdolatry
import VerifiedTalmud.BlastsAndAmenOnFastDays
import VerifiedTalmud.GreatMightyAndAwesomeRestored
import VerifiedTalmud.ThirdOfAShekelYearly
import VerifiedTalmud.WoodAsAnOffering
import VerifiedTalmud.WoodOfferingEvenWithAFullChamber

namespace Bible.ReturnAgreements
open Talmud

/-! Ezr.1.3 | cyrus | Does permission to return settle the expectation about Cyrus?
The proclamation invites the exiles to go up. The discussion asks for both building and gathering. Grant the building work and compare the outstanding expectation with the complaint. -/
theorem gathering (gathers : Bool) :
    CyrusAndTheAscentFromExile.fulfilled true gathers ≠ true ↔ CyrusAndTheAscentFromExile.complaint true gathers = true := by
  rw [Ne, (CyrusAndTheAscentFromExile.textualCase true gathers).2, (CyrusAndTheAscentFromExile.consequence gathers).2]
  cases gathers <;> decide

/-! Ezr.4.4 | cyrus | Which objection concerns an attempt to weaken the builders?
The account describes interference. In the discussion the objection to accepting a contribution turns on that interference, while hiding the contribution bears on misuse. -/
theorem interference (weakens : Bool) :
    GentileValuationHidden.refused weakens = false ↔ weakens = false := by
  exact (iff_of_eq (Bool.not_eq_true _)).symm.trans ((not_congr (GentileValuationHidden.consequence weakens).2).trans (iff_of_eq (Bool.not_eq_true _)))

/-! Ezr.4.6 | jerusalem | Does the accusation alone establish the comparison of kings?
The interpretation compares two destructive intentions with two earlier acts. Grant the intention to destroy and ask which further intention the comparison needs. -/
theorem accusation (soughtToKill : Bool) :
    NameOfAhasuerus.sameCharacter true soughtToKill true true = true ↔ soughtToKill = true := by
  rw [(NameOfAhasuerus.textualCase soughtToKill true).2]
  simp

/-! Ezr.6.9 Ezr.6.10 | jerusalem | Why does the teaching about a gift for a son leave room for the objection?
The king requests prayers for his family. The discussion distinguishes two classes of giver. Test whether changing the class preserves the verdict within that argument. -/
theorem gift (sameClass : Bool) :
    CharityForMySons.fullyRighteous sameClass = CharityForMySons.fullyRighteous true ↔ sameClass = true := by
  exact ⟨fun h => Classical.byContradiction fun hn => (CharityForMySons.consequence sameClass true).2.mpr hn h,
    fun h => congrArg CharityForMySons.fullyRighteous h⟩

/-! Ezr.7.10 Ezr.7.6 Exo.19.3 Deu.4.14 | ezra moses | Do the parallels with Moses imply Ezra gives the Torah?
Ascent and teaching supply two parallels. Even if Ezra is worthy, the discussion gives priority to Moses. -/
theorem precedence (preceded : Bool) :
    (EzraWorthyToGiveTorah.parallels 1 1 = 2 ∧ EzraWorthyToGiveTorah.givesTorah true preceded = true) ↔ preceded = false := by
  rw [(EzraWorthyToGiveTorah.consequence 1 1).2 rfl rfl, (EzraWorthyToGiveTorah.textualCase preceded).2.1]
  simp

/-! Ezr.7.24 | ezra | Does the extension to scholars cover an unlisted tax?
The decree names exempt workers and levies. In the later application to a scholar the levy still has to be on the list. -/
theorem levy (listed : Bool) :
    TaxesTheScholarNeedNotPay.exempt true listed = true ↔ listed = true := by
  rw [(TaxesTheScholarNeedNotPay.consequence true listed).2]
  simp

/-! Ezr.9.4 Ezr.9.5 Neh.9.3 | ezra nehemiah | Does the division of the fast settle the order?
Nehemiah gives two quarter days. The model gives the town’s business the remaining half. Reversing the order preserves the sum but loses the afternoon prayer inferred from Ezra’s evening offering. -/
theorem fast (q : Nat) (reversed : Bool) :
    (2*q + q + q = 4*q ∧ FastDayMorningAndAfternoon.prayerInAfternoon reversed = true) ↔ reversed = false := by
  rw [(FastDayMorningAndAfternoon.consequence reversed).2, (FastDayMorningAndAfternoon.textualCase (4*q) q (2*q)).2 rfl rfl]
  simp

/-! Ezr.10.2 | ezra | Where does the chain of teachers end?
The example passes through Samuel the Small to Shecaniah. Ezra is the person Shecaniah addresses. Distinguishing the two relations identifies the intermediate teacher. -/
theorem address (x : LittleSamuelAttributionChain.Link) :
    (((LittleSamuelAttributionChain.learned x).bind LittleSamuelAttributionChain.addressed = some .ezra) ∧ LittleSamuelAttributionChain.learned .shecaniah = none) ↔ x = .samuel := by
  rw [(LittleSamuelAttributionChain.consequence x).2, LittleSamuelAttributionChain.textualCase.2.2.1]
  simp

/-! Ezr.10.8 Jdg.5.20 | ezra | Does the deadline by itself trigger forfeiture?
The discussion moves from Barak’s summons to the Jerusalem assembly. At three days compare someone summoned with someone outside the summons. -/
theorem deadline (summoned : Bool) :
    BarakFourHundredShofarotAndThreeDays.forfeits 3 summoned = true ↔ summoned = true := by
  cases summoned
  · rw [BarakFourHundredShofarotAndThreeDays.consequence.2.2.2]
  · rw [BarakFourHundredShofarotAndThreeDays.consequence.2.1]

/-! Ezr.10.19 | ezra | What does the proposed explanation of the ram require?
The verse records a guilt offering. The specific legal interpretation requires both the status of the woman and the act. This tests the interpretation without claiming the verse states both facts. -/
theorem ram (espoused act : Bool) :
    RamForTheEspousedMaidservant.guiltRam espoused act = true ↔ espoused = true ∧ act = true := by
  cases espoused
  · rw [(RamForTheEspousedMaidservant.consequence act).2]; simp
  · rw [(RamForTheEspousedMaidservant.textualCase act).2]; simp

/-! Neh.1.1 Neh.2.1 | nehemiah | Can Kislev precede the next Nisan in one royal year?
Both dates bear the number twenty. For the two proposed starting months, counting boundaries and ordering months give the same answer. The autumn start keeps both dates in one year. -/
theorem royalYear (autumn : Bool) :
    GentileKingsCountFromTishrei.crosses (if autumn then 7 else 1) 9 13 = false ↔
    KislevBeforeNisanInTheTwentiethYear.pos (if autumn then 7 else 1) 9 < KislevBeforeNisanInTheTwentiethYear.pos (if autumn then 7 else 1) 1 := by
  cases autumn
  · simp only [Bool.false_eq_true, ↓reduceIte, GentileKingsCountFromTishrei.textualCase.2.2]
    exact iff_of_false (by decide) (Nat.not_lt_of_ge (Nat.le_of_lt KislevBeforeNisanInTheTwentiethYear.consequence.2))
  · exact iff_of_true GentileKingsCountFromTishrei.textualCase.2.1 KislevBeforeNisanInTheTwentiethYear.textualCase.2

/-! Neh.2.6 Dan.5.23 | nehemiah | What answers the objection about wine?
Nehemiah places the shegal beside the king. Daniel supplies the wine objection to an unusual interpretation of the word. Under that interpretation training removes the inconsistency. -/
theorem wine (trained : Bool) :
    ShegalAndTheWine.consistent true trained = false ↔ trained = false := by
  rw [(ShegalAndTheWine.textualCase true trained).2]
  simp

/-! Neh.6.18 | nehemiah | Does knowing Tobiah’s status suffice?
With the status report fixed, the discussion separately tests the marriage testimony and the legal premise. Each becomes decisive when the other is granted. -/
theorem testimony (fact : Bool) :
    SanballatAndTobiahEvidence.argument true fact true = true ↔ SanballatAndTobiahEvidence.argument true true fact = true := by
  rw [(SanballatAndTobiahEvidence.textualCase fact).2, (SanballatAndTobiahEvidence.consequence fact).2]

/-! Neh.7.73 | nehemiah | Which period has the longer festival journey?
The settlement list enters a debate about travel after the festival. Keep the initial assignment of periods and test where the fifteen days belong. -/
theorem journey (firstTemple : Bool) :
    FestivalJourneyFirstAndSecondTemple.travelDays false firstTemple = 15 ↔ firstTemple = true := by
  exact (FestivalJourneyFirstAndSecondTemple.textualCase firstTemple).2

/-! Neh.8.10 | ezra nehemiah | To whom should a portion go?
The instruction to celebrate includes a provision for the person with nothing prepared. The model checks the day and the recipient separately. -/
theorem portion (holy prepared : Bool) :
    PortionsForOneWithNothingPrepared.sendPortion holy prepared = true ↔ holy = true ∧ prepared = false := by
  cases holy
  · rw [(PortionsForOneWithNothingPrepared.textualCase prepared).2.2]; simp
  · rw [(PortionsForOneWithNothingPrepared.textualCase prepared).2.1]; simp

/-! Neh.9.4 | nehemiah | Can a reward for resisting outweigh continuing harm?
The interpretation of the cry refuses even the reward while the inclination continues to do harm. -/
theorem harm (reward : Bool) :
    WoeWoeTheInclinationForIdolatry.keepInclination reward true = true ↔ False := by
  rw [(WoeWoeTheInclinationForIdolatry.textualCase reward true).2.1]
  decide

/-! Neh.9.5 | nehemiah | Where does the assembly answer Amen?
The discussion about fast blessings, including the remembrance of the Red Sea, distinguishes the Temple response from the response elsewhere. -/
theorem answer (temple : Bool) :
    BlastsAndAmenOnFastDays.answersAmen temple true = true ↔ temple = false := by
  exact (BlastsAndAmenOnFastDays.consequence temple).2

/-! Neh.9.32 | nehemiah | Which three titles return together?
The prayer reunites great, mighty and awesome. Give the first two titles one place each and test the contribution of the third. -/
theorem titles (awesome : Nat) :
    GreatMightyAndAwesomeRestored.appellations 1 1 awesome = 3 ↔ awesome = 1 := by
  constructor
  · unfold GreatMightyAndAwesomeRestored.appellations
    omega
  · exact (GreatMightyAndAwesomeRestored.consequence 1 1 awesome).2 rfl rfl

/-! Neh.10.32 | nehemiah | How many whole shekels cover a term of years?
The covenant counts in thirds. The later minimum for charity uses that unit. Convert a total in whole shekels to thirds to test the cumulative amount. -/
theorem yearly (shekels years : Nat) :
    ThirdOfAShekelYearly.enough (3 * shekels) years ↔ years ≤ 3 * shekels := by
  constructor
  · intro h
    have := (ThirdOfAShekelYearly.textualCase (3 * shekels) years).2.2 h
    omega
  · intro h
    exact h

/-! Neh.10.34 | nehemiah | Does the wood contribution settle its ritual classification?
One discussion derives two requirements from treating wood as an offering. Another explains why families continue to bring wood even when the chamber is full. With the stipulation in force, only the classification controls the extra requirements. -/
theorem wood (empty offering : Bool) :
    (WoodOfferingEvenWithAFullChamber.donate empty true = true ∧ WoodAsAnOffering.requirements offering = 2) ↔ offering = true := by
  rw [(WoodOfferingEvenWithAFullChamber.consequence empty).2]
  cases offering
  · rw [WoodAsAnOffering.consequence.2.2]; decide
  · rw [WoodAsAnOffering.consequence.2.1]; decide

end Bible.ReturnAgreements

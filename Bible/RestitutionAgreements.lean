import VerifiedTalmud.FalseOathOnlyForMoneyClaims
import VerifiedTalmud.PledgeNotRepeatedInTheVerse
import VerifiedTalmud.ChangeAcquiresAndTheFathersRobbery
import VerifiedTalmud.ChangedStolenProperty
import VerifiedTalmud.JudahCorrectiveCommand
import VerifiedTalmud.NoLashesWhenPaying
import VerifiedTalmud.ThatWhichIsYoursIsBeforeYou
import VerifiedTalmud.MisappropriatingADepositAndTheBathAttendant
import VerifiedTalmud.HeiferByDayAndOmerByNight
import VerifiedTalmud.GarmentsForRemovingTheAshes
import VerifiedTalmud.HeadPhylacteriesBetweenFrontplateAndMitre
import VerifiedTalmud.ScatteredIncense
import VerifiedTalmud.LeftoverFatsAndTheFestival
import VerifiedTalmud.HandfulForAnotherOffering
import VerifiedTalmud.MealOfferingAtTheSouthwestHorn
import VerifiedTalmud.RecognizableIntentAndTheMealOffering
import VerifiedTalmud.AfterLeavening
import VerifiedTalmud.NotBakedAsLeavenButSemiLeavened
import VerifiedTalmud.HalfFromAWholeTenthOfTheGriddleCake
import VerifiedTalmud.RavaReportedBothWays
import VerifiedTalmud.ShowbreadBakedFreshOnShabbat
import VerifiedTalmud.KingSonOfKingNotAnointed
import VerifiedTalmud.GiftsGivenToAPriestess
import VerifiedTalmud.PriestMealOfferingEaten
import VerifiedTalmud.OneLawForSinOfferings
import VerifiedTalmud.ScouringAfterTheTimeOfEating

namespace Bible.RestitutionAgreements
open Talmud

/-! Lev.6.2 Lev.6.3 Lev.6.6 |  | Which claims does the false-oath argument group together?
The discussion groups deposits, loans, robbery, oppression and lost property by their monetary character. Rabbi Shimon excludes a claim for a fine in this comparison. The remaining conditions for the offering are held fixed. -/
theorem monetary (moneyClaim : Bool) :
    FalseOathOnlyForMoneyClaims.offering moneyClaim = true ↔ moneyClaim = true := by
  rw [(FalseOathOnlyForMoneyClaims.textualCase moneyClaim).2.2.2]

/-! Lev.6.2 Lev.6.4 |  | Why does the pledge drop out of the repeated list?
Reish Lakish’s example concerns a vessel set aside for a loan. If the vessel was never drawn into the borrower’s possession, payment alone leaves this specific object outside the return list. The proof isolates that comparison. -/
theorem pledge (moneyOnly : Bool) :
    PledgeNotRepeatedInTheVerse.itemReturned moneyOnly false = false ↔ moneyOnly = true := by
  obtain ⟨no,yes⟩ := (PledgeNotRepeatedInTheVerse.textualCase false).2
  cases moneyOnly
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.6.4 |  | When does returning the object give way to paying its value?
For an object worth five units Rabbi Yonatan’s example charges its value after a change. Compare this with the rabbinic level of the second discussion. Both readings agree on which cases call for payment instead of return. The second discussion also reports a different Torah-level reading. -/
theorem changed (altered : Bool) :
    ChangeAcquiresAndTheFathersRobbery.owes altered 5 = 5 ↔ ChangedStolenProperty.returnsItself altered false = false := by
  obtain ⟨value,object⟩ := ChangeAcquiresAndTheFathersRobbery.textualCase.2
  obtain ⟨_,pay,restore⟩ := (ChangedStolenProperty.textualCase false).2
  cases altered
  · rw [object,restore]
    decide
  · rw [value,pay]
    decide

/-! Lev.6.4 Lev.6.5 |  | Whose taking triggers the added fifth in the ten-unit example?
The discussion contrasts the person who took the property with an heir returning it for a parent. With a principal of ten, the imported example adds two for the person’s own act. It adds nothing for the parent’s act. This distinction concerns the supplement alone. -/
theorem supplement (own : Bool) :
    ChangeAcquiresAndTheFathersRobbery.addsFifth own 10 = 2 ↔ own = true := by
  obtain ⟨inherited,personal⟩ := ChangeAcquiresAndTheFathersRobbery.consequence.2
  cases own
  · rw [inherited]
    decide
  · rw [personal]
    decide

/-! Lev.6.4 |  | Can the corrective command alone establish a general principle?
In the argument attributed to Rabbi Yehuda, a prior command could explain the first case on its own. Add a second example without that alternative. Explaining both then requires the general principle, within the two proposed explanations. -/
theorem correction (general prior : Bool) :
    (JudahCorrectiveCommand.explains general prior ∧ JudahCorrectiveCommand.explains general false) ↔
    general = true := by
  exact (JudahCorrectiveCommand.consequence general prior).2

/-! Lev.6.4 Deu.24.10 |  | Why does the pledge discussion ask whether there is anyone to repay?
For a violation already assumed, the proposed exception concerns the estate of a convert without heirs. Comparing the two formulations identifies precisely when the historical model finds no payment obligation. -/
theorem payee (convert heirs : Bool) :
    NoLashesWhenPaying.owes convert heirs = false ↔ (convert = true ∧ heirs = false) := by
  rw [← (NoLashesWhenPaying.consequence convert heirs).2, (NoLashesWhenPaying.textualCase true _).2]
  simp

/-! Lev.6.4 |  | Does handing back the same object always discharge the obligation?
The discussion tests the claim “what is yours is before you” against an ox already under sentence. In this account identity of the object is necessary and the exceptional status must also be absent. -/
theorem identity (same sentenced : Bool) :
    ThatWhichIsYoursIsBeforeYou.discharged same sentenced = true ↔
    (same = true ∧ sentenced = false) := by
  cases same
  · rw [(ThatWhichIsYoursIsBeforeYou.textualCase sentenced).2.2]
    simp
  · obtain ⟨yes,no⟩ := ThatWhichIsYoursIsBeforeYou.consequence.2
    cases sentenced
    · rw [yes]
      decide
    · rw [no]
      decide

/-! Lev.6.2 Lev.6.5 |  | Which part of the deposit argument depends on physical acquisition?
Rav Nahman transmits a teaching through Rabba bar Avuh in Rav’s name. The discussion compares misappropriation of a deposit with the example of a bath attendant. In the model of Rav’s argument, the requirement of drawing an object into possession matters only if the act is absent. -/
theorem deposit (pulled : Bool) :
    (MisappropriatingADepositAndTheBathAttendant.meilah Catalog.«rav» false pulled = true ∧
      ¬ MisappropriatingADepositAndTheBathAttendant.meilah Catalog.«rav» true pulled = true) ↔
    pulled = false := by
  rw [(MisappropriatingADepositAndTheBathAttendant.consequence false pulled).2, (MisappropriatingADepositAndTheBathAttendant.consequence true pulled).2]
  cases pulled <;> decide

/-! Lev.6.9 Lev.14.2 Lev.23.10 Lev.23.11 Lev.23.15 |  | Which part of the omer sequence does the discussion assign to daytime?
The discussion distinguishes the times of offerings from other acts. Number reaping, counting and bringing as one, two and three. In this list only bringing the omer receives the daytime classification. -/
theorem daylight (step : Nat) (listed : step = 1 ∨ step = 2 ∨ step = 3) :
    HeiferByDayAndOmerByNight.omerStep step = true ↔ step = 3 := by
  obtain ⟨bring,reap,count⟩ := HeiferByDayAndOmerByNight.consequence.2
  rcases listed with h|h|h <;> subst step
  · rw [reap]
    decide
  · rw [count]
    decide
  · rw [bring]
    decide

/-! Lev.6.10 Lev.6.11 |  | How many garments does the reading add to the two named ones?
The verse names the tunic and trousers. Rabbi Yohanan includes the mitre and belt. Relative to the reading that counts just the two named garments, that adds exactly two. -/
theorem clothing (extra : Nat) :
    GarmentsForRemovingTheAshes.garmentsWorn true 2 = GarmentsForRemovingTheAshes.garmentsWorn false 2 + extra ↔ extra = 2 := by
  rw [GarmentsForRemovingTheAshes.textualCase.2, GarmentsForRemovingTheAshes.consequence.2.1]
  omega

/-! Lev.6.10 Exo.29.6 | aaron | When is the space between the frontplate and mitre relevant?
Direct contact between vestment and body raises a question about phylacteries. In the comparison only those on the head with room between the two pieces avoid interposition. -/
theorem space (arm gap : Bool) :
    HeadPhylacteriesBetweenFrontplateAndMitre.interposes arm gap = false ↔ (arm = false ∧ gap = true) := by
  cases arm
  · obtain ⟨yes,no⟩ := HeadPhylacteriesBetweenFrontplateAndMitre.consequence.2
    cases gap
    · rw [no]
      decide
    · rw [yes]
      decide
  · rw [(HeadPhylacteriesBetweenFrontplateAndMitre.textualCase gap).2]
    simp

/-! Lev.6.10 |  | Does the phrase about the burnt offering also include scattered incense?
The discussion identifies what the verse describes as consumed by the fire. For this return rule the remains of a burnt offering qualify while scattered incense falls outside the description. -/
theorem remains (burnt : Bool) :
    ScatteredIncense.returned burnt = false ↔ burnt = false := by
  exact (ScatteredIncense.textualCase burnt).2

/-! Lev.6.9 Lev.6.12 Lev.6.13 |  | What limits the overnight exception in the discussion?
The text describes an altar fire continuing through the night. The discussion separately asks which portions may be left until then. It requires both a remainder and a lack of time during the day. -/
theorem overnight (left noTime : Bool) :
    LeftoverFatsAndTheFestival.mayBurnAtNight left noTime = true ↔
    (left = true ∧ noTime = true) := by
  obtain ⟨yes,no⟩ := (LeftoverFatsAndTheFestival.textualCase noTime).2
  cases left
  · rw [no]
    simp
  · cases noTime
    · decide
    · rw [yes]
      decide

/-! Lev.6.14 Lev.6.15 Lev.6.25 | aaron | How far does “one law” extend across offerings?
Rava considers a handful intended for another grain offering. The parallel discussion considers a sin offering intended for another of its kind. Compare the two category tests when each target either stays within the original class or leaves it. -/
theorem classTest (same : Bool) :
    HandfulForAnotherOffering.oneLaw true same = true ↔ OneLawForSinOfferings.valid same = true := by
  rw [(HandfulForAnotherOffering.consequence same true).2.1, (OneLawForSinOfferings.textualCase same).2]

/-! Lev.6.14 | aaron | Which location satisfies both descriptions?
The discussion associates “before the Lord” with the west and “before the altar” with the south. Among west, south and their shared corner, only the corner satisfies both descriptions. The codes are zero, one and two respectively. -/
theorem corner (site : Nat) (listed : site = 0 ∨ site = 1 ∨ site = 2) :
    MealOfferingAtTheSouthwestHorn.fits site = true ↔ (MealOfferingAtTheSouthwestHorn.west site = true ∧ MealOfferingAtTheSouthwestHorn.south site = true) := by
  obtain ⟨corner,west,south⟩ := MealOfferingAtTheSouthwestHorn.textualCase.2
  obtain ⟨a,b,c,d⟩ := MealOfferingAtTheSouthwestHorn.consequence.2
  rcases listed with h|h|h <;> subst site
  · rw [west,c]
    decide
  · rw [south,d]
    decide
  · rw [corner,a,b]
    decide

/-! Lev.6.14 Lev.6.15 |  | When does a mistaken intention affect validity in Rabbi Shimon’s example?
The discussion asks whether the visible action reveals the mismatch. With the mistaken intention assumed, this reading disqualifies only when the mismatch cannot be recognized from the act. -/
theorem intent (recognizable : Bool) :
    RecognizableIntentAndTheMealOffering.disqualifies true recognizable = true ↔ recognizable = false := by
  obtain ⟨yes,no⟩ := (RecognizableIntentAndTheMealOffering.textualCase true).2
  cases recognizable
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.6.17 Lev.2.11 |  | What changes between the two Hebrew clauses about leaven?
Rabbi Hiyya bar Abba reports Rabbi Yohanan’s teaching on successive acts of leavening. The cited clauses share the final term for leaven while their verbs differ, baking in one and making in the other. The proof checks the common final word in the two citations. -/
theorem leaven (word : String) :
    AfterLeavening.principle[13]? = some word ↔ AfterLeavening.principle[19]? = some word := by
  rw [AfterLeavening.citations.2.2.2.2]

/-! Lev.6.16 Lev.6.17 | aaron | Where do the readings of partially leavened dough diverge?
Keep partial leavening in the comparison. Fully leavened dough fails either way. Rav Hisda and the stricter reading differ when the dough is only partially leavened. -/
theorem dough (fully : Bool) :
    NotBakedAsLeavenButSemiLeavened.invalid fully true false ≠ NotBakedAsLeavenButSemiLeavened.invalid fully true true ↔ fully = false := by
  obtain ⟨partly,strict⟩ := (NotBakedAsLeavenButSemiLeavened.textualCase true false).2
  obtain ⟨allow,full⟩ := (NotBakedAsLeavenButSemiLeavened.consequence true).2
  cases fully
  · rw [partly,allow]
    decide
  · rw [strict,full]
    decide

/-! Lev.6.20 Lev.6.21 | aaron | Can the two halves come separately from home?
The discussion measures the daily tenth of an ephah in ten small units. Each half is five. It distinguishes bringing a whole measure before division from bringing one portion at a time. -/
theorem whole (separate : Bool) :
    HalfFromAWholeTenthOfTheGriddleCake.fromWhole
      (if separate then HalfFromAWholeTenthOfTheGriddleCake.offeredHalf 1 else HalfFromAWholeTenthOfTheGriddleCake.offeredHalf 1 + HalfFromAWholeTenthOfTheGriddleCake.offeredHalf 1) = true ↔
    separate = false := by
  obtain ⟨half,both⟩ := HalfFromAWholeTenthOfTheGriddleCake.textualCase.2
  obtain ⟨yes,no⟩ := HalfFromAWholeTenthOfTheGriddleCake.consequence.2
  cases separate
  · rw [ite_eq_right (by decide), both,yes]
    decide
  · rw [ite_eq_left rfl,half,no]
    decide

/-! Lev.6.20 |  | Why does a favourable statement alone fail to settle the reporting question?
The discussion about the daily offering raises a question of transmission. For a statement favourable to the speaker, the model predicts a report only under a practice of reporting everything. It leaves the historical fact of transmission open. -/
theorem report (always : Bool) :
    RavaReportedBothWays.reported true always = true ↔ always = true := by
  exact (RavaReportedBothWays.consequence always).2

/-! Lev.6.20 Lev.24.5 Lev.24.8 |  | Does a regular Sabbath offering by itself imply same-day baking?
The discussion distinguishes presenting a regular offering from baking fresh bread. Assume freshness matters. Rav Yosef’s alternative of preserving freshness blocks the inference to baking that day without changing the presentation rule. -/
theorem freshness (preserved : Bool) :
    (ShowbreadBakedFreshOnShabbat.offeredOnShabbat true true = true ∧ ShowbreadBakedFreshOnShabbat.bakedOnShabbat true preserved = false) ↔
    preserved = true := by
  rw [(ShowbreadBakedFreshOnShabbat.consequence true).2.1]
  obtain ⟨fresh,kept,_⟩ := (ShowbreadBakedFreshOnShabbat.textualCase preserved).2
  cases preserved
  · rw [fresh]
    decide
  · rw [kept]
    decide

/-! Lev.6.22 Deu.17.20 | aaron | When do priestly and royal succession give different answers about anointing?
The text expressly refers to the anointed son who succeeds a priest. The discussion contrasts ordinary royal succession. The two tests differ when the father already held the office. -/
theorem succession (father : Bool) :
    KingSonOfKingNotAnointed.needsAnointing false father ≠ KingSonOfKingNotAnointed.needsAnointing true father ↔
    father = true := by
  rw [(KingSonOfKingNotAnointed.textualCase father).2, (KingSonOfKingNotAnointed.consequence father).2]
  cases father <;> decide

/-! Lev.6.18 Lev.6.23 |  | Does eligibility for priestly gifts settle the rule for a grain offering?
Ulla considers priestly family membership sufficient for the gifts in his example. Rava points to a difference regarding the person’s own grain offering. The model compares a priest with a priest’s daughter while keeping family membership fixed. -/
theorem gifts (daughter : Bool) :
    (GiftsGivenToAPriestess.mayReceive true daughter = true ∧ GiftsGivenToAPriestess.mealEaten true daughter = true) ↔
    daughter = true := by
  rw [(GiftsGivenToAPriestess.textualCase daughter).2.1, (GiftsGivenToAPriestess.consequence daughter).2.1]
  simp

/-! Lev.6.22 Lev.6.23 |  | Is the priest’s own offering eaten when it is obligatory?
The discussion tests a proposed distinction between obligatory and voluntary offerings. Its final comparison treats both alike. Only the obligatory case separates the proposal from that conclusion. -/
theorem eaten (required : Bool) :
    (PriestMealOfferingEaten.proposed required = true ∧ PriestMealOfferingEaten.eaten required = false) ↔ required = true := by
  rw [(PriestMealOfferingEaten.textualCase required).2, (PriestMealOfferingEaten.consequence required false).2.2]
  simp

/-! Lev.6.28 Lev.6.29 | aaron | How does the discussion relate washing a vessel to the time for eating?
The two verses are read together. For the metal vessel used to cook the sacred food, the discussion places scouring at the end of the time allowed for eating. -/
theorem vessel (over : Bool) :
    ScouringAfterTheTimeOfEating.scourNow over true = true ↔ over = true := by
  rw [(ScouringAfterTheTimeOfEating.textualCase over true).2]
  simp

/-! Lev.6.4 Lev.6.5 Num.5.7 |  | How does the ten-unit example scale to other whole fifths?
Use the imported model’s convention of taking a fifth of the principal. Compare a principal divisible by five with the ten-unit example by cross multiplication. The new supplement must bear the same ratio to its principal as two bears to ten. -/
theorem exactFifth (principal share proposed : Nat) (whole : principal = 5 * share) :
    proposed = ChangeAcquiresAndTheFathersRobbery.addsFifth true principal ↔
    10 * proposed = principal * ChangeAcquiresAndTheFathersRobbery.addsFifth true 10 := by
  rw [ChangeAcquiresAndTheFathersRobbery.consequence.2.2]
  simp only [ChangeAcquiresAndTheFathersRobbery.addsFifth, ite_true]
  omega

end Bible.RestitutionAgreements

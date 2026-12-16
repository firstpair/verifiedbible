import VerifiedTalmud.UpperChambersAndTheDeep
import VerifiedTalmud.CasualTalkOfScholars
import VerifiedTalmud.FruitInSeasonLeaf
import VerifiedTalmud.GodGivesAndDoesNotTake
import VerifiedTalmud.LionBearAndWickedRulerOverPurim
import VerifiedTalmud.EggsAndShavingInADream
import VerifiedTalmud.AnointingLikeDrinking
import VerifiedTalmud.HallelujahChapterHeads
import VerifiedTalmud.TwoWaysToMarkTheHallelBoundary
import VerifiedTalmud.SweetenedInTheClouds
import VerifiedTalmud.LeprosyWeeks
import VerifiedTalmud.ManAndBeastTogether
import VerifiedTalmud.YohananTwoSightings
import VerifiedTalmud.DavidAndTheRepeatedChainOfTransmission
import VerifiedTalmud.WomanAndRainExpressions
import VerifiedTalmud.FirstRainForABlessing
import VerifiedTalmud.RainFiveBenefits
import VerifiedTalmud.KerumBirdColours
import VerifiedTalmud.LenderWhoTroublesTheBorrower
import VerifiedTalmud.BlessingEldersQuorum
import VerifiedTalmud.FetusesSawThroughTheWomb
import VerifiedTalmud.NorthWindSouthWind
import VerifiedTalmud.HandsOfTheRighteous

namespace Bible.PsalmAgreements
open Talmud

/-! Psa.1.3 |  | How does the unfading leaf enter a discussion of ordinary speech?
The cited teaching extends study to a scholar’s casual conversation. The flag describes the speaker. The two transmission chains are alternatives. -/
theorem study (scholar : Bool) : CasualTalkOfScholars.needsStudy scholar = true ↔ scholar = true :=
  (CasualTalkOfScholars.consequence scholar).2

/-! Psa.1.3 |  | What does Rava make conditional about the planted tree?
In this reading the persistence of the leaf tracks fruit in its season. The equivalence belongs to Rava’s interpretation of the tree image. -/
theorem season (season : Bool) : FruitInSeasonLeaf.leafLasts season = true ↔ season = true :=
  (FruitInSeasonLeaf.textualCase season).2

/-! Psa.103.3 |  | What contrast accompanies the verse about clouds in the account of a gift?
The cloud verse occurs in a narrative about a gift. Hold the fact that something was given fixed. In this model the identity of the giver determines whether the gift is taken back. -/
theorem clouds (divine : Bool) : GodGivesAndDoesNotTake.takesBack divine true = false ↔ divine = true := by
  cases divine <;> simp [(GodGivesAndDoesNotTake.consequence true).2.1, (GodGivesAndDoesNotTake.consequence true).2.2]

/-! Psa.103.3 |  | Does a cloud image by itself explain the Purim interpretation?
The Psalm supplies imagery in the cited discussion. Its separate interpretation of poverty depends on two conditions, idleness and neglect of Torah. Both conditions belong to that reading. -/
theorem purim (idle neglect : Bool) : LionBearAndWickedRulerOverPurim.godMadePoor idle neglect = true ↔ idle = true ∧ neglect = true :=
  (LionBearAndWickedRulerOverPurim.consequence idle neglect).2

/-! Psa.106.30 |  | How does the desired haven enter a discussion of requests?
The haven verse is quoted in a discussion of dreams. Given the reported dream of eggs, the model distinguishes a request still pending from one granted by whether the eggs broke. -/
theorem haven (broken : Bool) : EggsAndShavingInADream.requestGranted true broken = true ↔ broken = true := by
  cases broken <;> simp [(EggsAndShavingInADream.textualCase false).2.2.1]

/-! Psa.108.18 |  | How can a verse pairing water and oil bear on anointing?
Mar Zutra uses the parallel between inward water and oil to include anointing in the discussion of consecrated oil. Avoiding both acts is exactly the negative case. -/
theorem oil (drink anoint : Bool) : AnointingLikeDrinking.profanes drink anoint = false ↔ drink = false ∧ anoint = false :=
  (AnointingLikeDrinking.textualCase drink anoint).2

/-! Psa.109.7 |  | How many further citations complete the list about chapter openings?
The line about drinking from a torrent closes a psalm. The discussion of chapter boundaries adds two examples to three already counted. Subtraction recovers the second count. -/
theorem heads (added : Nat) : 3 + added = 5 ↔ added = 2 := by
  have h := (HallelujahChapterHeads.consequence 3 2).2 rfl rfl
  exact ⟨fun eq => Nat.add_left_cancel (eq.trans h.symm),fun eq => eq ▸ h⟩

/-! Psa.113.8 |  | Can different quotations mark the same end of Hallel?
One report includes the closing verse about rock and water. Another excludes the next opening. Within each school both count the same completed psalms, so either report gives the same test for a proposed total. -/
theorem boundary (school : Bool) (count : Nat) :
    TwoWaysToMarkTheHallelBoundary.lastPsalm school true = count ↔ TwoWaysToMarkTheHallelBoundary.lastPsalm school false = count := by
  rw [(TwoWaysToMarkTheHallelBoundary.textualCase school).2.1]

/-! Psa.17.12 |  | Which reading places the sweetening of sea water in the clouds?
Fix the premise that the rain is drawn from the ocean. The Talmud model then singles out the view attributed to Rabbi Eliezer. This is an interpretation of the cloud passage. -/
theorem mist (view : Bool) : SweetenedInTheClouds.sweetInClouds view true = true ↔ view = true := by
  cases view <;> simp [(SweetenedInTheClouds.textualCase true).2.2]

/-! Psa.35.7 |  | Why do mountains and the deep appear in a discussion of weeks?
Rav Pappa associates the two clauses with the limits of two waiting periods. Counting only whole weeks, the interval of one to three weeks is equivalent to seven through twenty-one days. -/
theorem weeks (weeks : Nat) : LeprosyWeeks.within weeks ↔ 7 ≤ 7 * weeks ∧ 7 * weeks ≤ 21 := by
  refine ⟨(LeprosyWeeks.textualCase weeks).2, ?_⟩
  unfold LeprosyWeeks.within
  omega

/-! Psa.35.7 |  | Which pair makes the last clause distinctive?
The passage distinguishes a phrase mentioning humanity alone from a phrase naming both human and beast. Only the joint mention meets the modeled test. -/
theorem together (human beast : Bool) : ManAndBeastTogether.praise human beast = true ↔ human = true ∧ beast = true :=
  (ManAndBeastTogether.textualCase human beast).2

/-! Psa.35.7 |  | Which observation precedes the other in the reading of judgments and justice?
The report attaches the bird to judgments and the ant to righteousness. Read the two objects in order, normalizing the spelling as in the Talmud module. A proposed sequence matches the report precisely when it matches that ordered pair. -/
theorem sightings (objects : List (List Char)) : YohananTwoSightings.seen = objects ↔
    ["שלך","נמלה"].map YohananTwoSightings.letters = objects := by
  rw [YohananTwoSightings.textualCase.2]

/-! Psa.6.7 | david | What is repeated in the account attached to David’s tears?
The full opening formula occurs once. The shorter chain without the introductory conjunction occurs twice, and the next words differ. The proposed pair of starting positions can thus be checked exactly. -/
theorem remember (positions : List Nat) :
    ((List.range DavidAndTheRepeatedChainOfTransmission.words.length).filter fun i => (DavidAndTheRepeatedChainOfTransmission.words.drop i).take 4 == (DavidAndTheRepeatedChainOfTransmission.words.drop 1).take 4) = positions ↔
    positions = [1,28] := by
  rw [DavidAndTheRepeatedChainOfTransmission.consequence.2.1, eq_comm]

/-! Psa.64.10 | sarah | How are the visitation of the earth and the remembrance of Sarah compared?
The discussion groups expressions applied to a woman and to rainfall. To qualify as a shared expression the wording has to be attested on both sides. -/
theorem visited (woman rain : Bool) : WomanAndRainExpressions.shared woman rain = true ↔ woman = true ∧ rain = true :=
  (WomanAndRainExpressions.textualCase woman rain).2

/-! Psa.64.11 |  | What carries the blessing from the last rain to the first?
When considering the first rain, the model depends on accepting the comparison with the last rain. The Psalm speaks of the blessing of growth. -/
theorem rain (analogy : Bool) : FirstRainForABlessing.blessed true analogy = true ↔ analogy = true := by
  rw [(FirstRainForABlessing.consequence analogy).2]

/-! Psa.64.11 |  | How does the count of benefits compare with the clauses of the rain verse?
Five benefits are enumerated and four clauses are cited. Counting each benefit once leaves one more benefit than clauses. This arithmetic assigns no particular benefit to a clause. -/
theorem benefits (extra : Nat) : 4 + extra = 1 + 1 + 1 + 1 + 1 ↔ extra = 1 := by
  have h := (RainFiveBenefits.textualCase 1 1 1 1 1).2 rfl rfl rfl rfl rfl
  rw [h]
  omega

/-! Psa.65.12 |  | How many images remain after counting fire?
The cited interpretation counts fire and water once apiece. If fire occupies one place, the second place is exactly the remaining unit. -/
theorem ordeals (water : Nat) : 1 + water = 2 ↔ water = 1 := by
  have h := (KerumBirdColours.consequence 1 1).2 rfl rfl
  exact ⟨fun eq => Nat.add_left_cancel (eq.trans h.symm),fun eq => eq ▸ h⟩

/-! Psa.65.12 |  | What does it mean to pass through both fire and water?
The discussion of a creditor cites both ordeals. The binary model distinguishes their conjunction from either ordeal alone. -/
theorem both (fire water : Bool) : LenderWhoTroublesTheBorrower.throughBoth fire water = true ↔ fire = true ∧ water = true := by
  have h := (LenderWhoTroublesTheBorrower.consequence fire water).2
  cases fire <;> cases water <;> simp_all

/-! Psa.67.27 |  | What addition suffices for the blessing in the assembly?
The Talmud discussion compares assemblies and uses ten eligible participants. The shortfall exactly characterizes every sufficient addition, including zero when the count is already met. -/
theorem quorum (present added : Nat) : 10 ≤ present + added ↔ BlessingEldersQuorum.need present ≤ added :=
  (BlessingEldersQuorum.textualCase present added).2

/-! Psa.67.27 | israel | Who is included by the expression about the source of Israel?
The cited interpretation includes those still in the womb. Under that reading, the model ties seeing from within to the additional premise that sight was possible. -/
theorem source (canSee : Bool) : FetusesSawThroughTheWomb.sees true canSee = true ↔ canSee = true := by
  rw [(FetusesSawThroughTheWomb.consequence canSee).2.1]

/-! Psa.88.13 | hermon-mount tabor-mount | Which distinction accompanies the verse about the north and the sea?
The Talmudic discussion contrasts the winds. In its statement about southern rain the decisive flag marks the period after the destruction of the Temple. -/
theorem south (after : Bool) : NorthWindSouthWind.southRain after = false ↔ after = true :=
  (NorthWindSouthWind.consequence after).2

/-! Psa.94.5 |  | Why can the hands that formed dry land be raised as an objection?
A comparison counts one hand in creation and two in the sanctuary. The plural in this psalm challenges that count only if it is read as hands. The reply reads it as fingers. -/
theorem hands (plural fingers : Bool) : HandsOfTheRighteous.objection plural fingers = true ↔ plural = true ∧ fingers = false :=
  (HandsOfTheRighteous.consequence plural fingers).2

/-! Psa.103.13 |  | Does the discussion give the same source of rain to both teachers?
Taanit 9b reads the upper chambers with Rabbi Yehoshua and the deep with Rabbi Eliezer. Check the assignments in both directions using the imported codes, 2 for the waters above and 1 for the deep. The passage records a disagreement. -/
theorem rainSources (above deep : Nat) :
    (above = UpperChambersAndTheDeep.rainSource Catalog.«rabbi-yehoshua-b-hananyah» ∧
     deep = UpperChambersAndTheDeep.rainSource Catalog.«rabbi-eliezer-b-hyrcanus») ↔
    above = 2 ∧ deep = 1 := by
  rw [UpperChambersAndTheDeep.textualCase.2, UpperChambersAndTheDeep.consequence.2.1]

end Bible.PsalmAgreements

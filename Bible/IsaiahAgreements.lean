import Bible.Catalog
import VerifiedTalmud.ImportantPersonAndForgivenDebt
import VerifiedTalmud.WidowsDwellingByLocalWording
import VerifiedTalmud.VainOathFromHimAndTheWorld
import VerifiedTalmud.MitzvaPrecedesTransgressionBinds
import VerifiedTalmud.PrinceOfTheSeaRefuses
import VerifiedTalmud.DrawingOrImportantCelebration
import VerifiedTalmud.DustOfBabylon
import VerifiedTalmud.WordsLearnedFromTheMaidservant
import VerifiedTalmud.FiveCreatedBeforeTheWorld
import VerifiedTalmud.SevenNamesOfGehenna
import VerifiedTalmud.BirdReleaseMethods
import VerifiedTalmud.SowSixAndReleaseTheSeventh
import VerifiedTalmud.HowTheCampWasStruck
import VerifiedTalmud.EggOfAnImpureBird
import VerifiedTalmud.ThreeExposuresNamed
import VerifiedTalmud.BlessingsOfTheWaiterAndTheDemons
import VerifiedTalmud.ProvesFromBreadAndWaterAndBile
import VerifiedTalmud.SixtyRunnersAndTheMorningMeal
import VerifiedTalmud.JudgedByWaterOnOneNation
import VerifiedTalmud.SharedPhraseAndInstruction
import VerifiedTalmud.ThornReplacedByCypress
import VerifiedTalmud.DespisingTheWatersOfShiloah

namespace Bible.IsaiahAgreements
open Talmud

/-! Isa.11.9 | isaiah | Why does the account of the prince of the sea emphasize covering?
Isaiah compares the spread of knowledge to waters covering the sea. Rabbi Yitzḥak applies the final phrase to the prince of the sea. The flag records whether the waters cover him. -/
theorem covered (covered : Bool) : PrinceOfTheSeaRefuses.unbearable covered = true ↔ covered = false :=
  (PrinceOfTheSeaRefuses.consequence covered).2

/-! Isa.12.3 | isaiah | Can both names for the celebration be defended?
One wording emphasizes drawing water with joy, the other the importance of the celebration. Each has a rationale in the discussion. Either suffices for acceptance. -/
theorem drawing (drawing important : Bool) :
    DrawingOrImportantCelebration.notMistaken drawing important = true ↔ drawing = true ∨ important = true := by
  constructor
  · cases drawing <;> cases important <;> decide
  · rintro (rfl|rfl)
    · exact (DrawingOrImportantCelebration.textualCase important).2
    · exact (DrawingOrImportantCelebration.consequence drawing).2

/-! Isa.14.23 | babylon isaiah | Which sight does Rava connect with the sweeping of Babylon?
The verse describes pools and sweeping. Rava reads the removal of earth from the city as fulfilment of the latter image. The flag records that particular sight. -/
theorem dust (carriedOut : Bool) : DustOfBabylon.doesWill carriedOut = true ↔ carriedOut = true :=
  (DustOfBabylon.textualCase carriedOut).2

/-! Isa.14.23 | babylon | Which word for sweeping was explained by the maidservant?
The broom in Isaiah is the third expression in the report, indexed from zero. The fourth has a different source. Restricted to these two entries the source identifies the expression. -/
theorem broom (i : Nat) (pair : i = 2 ∨ i = 3) : WordsLearnedFromTheMaidservant.source i = 0 ↔ i = 2 := by
  rcases pair with rfl | rfl
  · rw [WordsLearnedFromTheMaidservant.textualCase.2.2.2]; simp
  · rw [WordsLearnedFromTheMaidservant.consequence.2]; decide

/-! Isa.30.33 | topheth | Where does Topheth enter the argument about prior creation?
The discussion cites the preparation of Topheth as evidence for Gehenna in a list of five. Counting the other entries gives four. This checks the list within that reading. -/
theorem prepared (others : Nat) :
    ("גיהנם" ∈ FiveCreatedBeforeTheWorld.createdFirst ∧ FiveCreatedBeforeTheWorld.createdFirst.length = others + 1) ↔ others = 4 := by
  rw [FiveCreatedBeforeTheWorld.textualCase.2.1]
  exact ⟨fun h => by omega, fun eq => ⟨FiveCreatedBeforeTheWorld.consequence.2.2,by omega⟩⟩

/-! Isa.30.33 | topheth | How does counting descriptions as names affect the total?
The discussion distinguishes seven names from two descriptions, including the reference to Topheth. The higher count results precisely when the descriptions are included. -/
theorem names (descriptions : Bool) : SevenNamesOfGehenna.countNames descriptions = 9 ↔ descriptions = true := by
  cases descriptions
  · rw [SevenNamesOfGehenna.consequence.2.1]; decide
  · rw [SevenNamesOfGehenna.consequence.2.2]; decide

/-! Isa.32.20 | isaiah | Which occurrences of the speaker’s name accompany the repeated wording?
The discussion cites the sending forth in Isaiah. Rav Yehuda is named three times. Removing the initial mention leaves exactly the two positions of the repeated attribution. Positions count words from zero. -/
theorem release (positions : List Nat) :
    (BirdReleaseMethods.witness Talmud.Catalog.«rav-yehudah-b-yechezkel»).drop 1 = positions ↔
    BirdReleaseMethods.atWords ["רב","יהודה","אמר","באגפיה"] = positions := by
  rw [BirdReleaseMethods.premise.1,BirdReleaseMethods.analysis.2.2.2]; rfl

/-! Isa.40.12 | isaiah | Why is the measure of water quoted in the discussion of immersion?
The question about the hollow of the hand is cited in an exchange about immersion. The imported model gives two alternatives. Excluding fire leaves the water condition decisive within that exchange. -/
theorem measure (water : Bool) : SowSixAndReleaseTheSeventh.purifies false water = true ↔ water = true := by
  rw [(SowSixAndReleaseTheSeventh.consequence water).2.2]

/-! Isa.40.24 | isaiah | Are the two attributions in the discussion of the passing wind interchangeable?
The verse is quoted in a discussion with several attributed explanations. In the first pair the two reports use different words. A proposed pair matches the recorded attribution exactly in the given order. -/
theorem reports (first second : String) :
    (HowTheCampWasStruck.meansOf Talmud.Catalog.«rabbi-eliezer-b-hyrcanus» = some first ∧
     HowTheCampWasStruck.meansOf Talmud.Catalog.«rabbi-yehoshua-b-hananyah» = some second) ↔
    first = "יד" ∧ second = "אצבע" := by
  rw [HowTheCampWasStruck.textualCase.2.1,HowTheCampWasStruck.textualCase.2.2]; simp [eq_comm]

/-! Isa.43.20 | isaiah | What does the two-word spelling contribute to the ostrich discussion?
The bird in Isaiah is cited in a lexical argument. The Talmud model combines the classification of the bird with a condition on the spelling. Neither condition alone completes that argument. -/
theorem ostrich (impure twoWords : Bool) :
    EggOfAnImpureBird.eggForbidden impure twoWords = true ↔ impure = true ∧ twoWords = true :=
  (EggOfAnImpureBird.textualCase impure twoWords).2

/-! Isa.47.2 | isaiah | How many verses does the first speaker join?
Rav Ḥisda joins the river crossing in Isaiah 47:2 to the next verse. The two later speakers cite one verse each. Recovering the first count from four citations gives two. -/
theorem citations (first : Nat) : first + 1 + 1 = 4 ↔ first = 2 := by
  have total := (ThreeExposuresNamed.consequence 2 1 1).2 rfl rfl rfl
  rw [← total]; omega

/-! Isa.48.18 | isaiah | How does the discussion apply the promise of peace like a river?
The blessing is applied to a person who waits for a companion after prayer. The model checks both waiting and refraining from an early departure. -/
theorem wait (waited leftEarly : Bool) : BlessingsOfTheWaiterAndTheDemons.blessed waited leftEarly = true ↔
    waited = true ∧ leftEarly = false :=
  (BlessingsOfTheWaiterAndTheDemons.textualCase waited leftEarly).2

/-! Isa.49.10 | isaiah | What accompanies the jug of water in the cited interpretation?
The discussion pairs bread with salt and a jug of water. With the jug fixed, the bread condition determines the outcome of the textual model. The claim here concerns the reading of the passage. -/
theorem meal (bread : Bool) : ProvesFromBreadAndWaterAndBile.illnessRemoved bread true = true ↔ bread = true := by
  cases bread
  · rw [(ProvesFromBreadAndWaterAndBile.textualCase true).2.2]
  · rw [(ProvesFromBreadAndWaterAndBile.textualCase true).2.1]

/-! Isa.49.10 | isaiah | How does the morning meal figure in the seasonal interpretation?
The discussion reads the paired references to heat and sun in terms of two seasons. In the model protection in both named seasons is equivalent to the morning meal condition. -/
theorem seasons (ate : Bool) :
    (SixtyRunnersAndTheMorningMeal.protectedFrom ate 1 = true ∧ SixtyRunnersAndTheMorningMeal.protectedFrom ate 2 = true) ↔ ate = true := by
  cases ate
  · rw [SixtyRunnersAndTheMorningMeal.textualCase.2.2.2]; simp
  · exact ⟨fun _ => rfl,fun _ => ⟨SixtyRunnersAndTheMorningMeal.textualCase.2.1,SixtyRunnersAndTheMorningMeal.textualCase.2.2.1⟩⟩

/-! Isa.54.9 | noah isaiah | Why distinguish the world from one nation in discussing Noah’s oath?
The rabbinic reading limits the exclusion to a flood of the whole world. The local case in this model requires a single nation and excludes worldwide scope. This is a claim about the interpretation of the oath. -/
theorem oath (world nation : Bool) : JudgedByWaterOnOneNation.floodPossible world nation = true ↔
    world = false ∧ nation = true := by
  cases world
  · cases nation
    · rw [(JudgedByWaterOnOneNation.consequence false).2.2.2]; decide
    · rw [(JudgedByWaterOnOneNation.consequence true).2.2.1]; decide
  · rw [(JudgedByWaterOnOneNation.consequence nation).2.1]; simp

/-! Isa.57.5 | isaiah | What evidence does the comparison of two passages require?
The discussion compares the language of two passages. The verbal parallel requires an occurrence on each side. A single occurrence cannot establish the comparison. -/
theorem phrase (left right : Bool) : SharedPhraseAndInstruction.sharedPhrase left right = true ↔ left = true ∧ right = true :=
  (SharedPhraseAndInstruction.textualCase left right).2

/-! Isa.7.19 | haman mordecai | Who replaces the thorn in the Purim interpretation?
The discussion uses the thorn of Isaiah 7 alongside the cypress in Isaiah 55. On the reading that identifies the thorn with Haman, the replacement is Mordecai. -/
theorem thorn (person : Person) : ThornReplacedByCypress.replacedBy Catalog.haman = some person ↔ person = Catalog.mordecai := by
  unfold Catalog.haman Catalog.mordecai
  rw [ThornReplacedByCypress.textualCase.2]; simp [eq_comm]

/-! Isa.8.6 | shelah-h7975a rezin pekah remaliah | Does rejecting the gentle water alone complete the comparison?
This reading pairs contempt for Shiloah with preference for Rezin and the son of Remaliah. The two premises together are equivalent to the condition in the Talmud model. -/
theorem shiloah (despised preferred : Bool) : DespisingTheWatersOfShiloah.invited despised preferred = true ↔
    despised = true ∧ preferred = true := by
  cases despised
  · rw [(DespisingTheWatersOfShiloah.textualCase preferred).2.2]; simp
  · cases preferred
    · rw [(DespisingTheWatersOfShiloah.consequence true).2]; decide
    · rw [(DespisingTheWatersOfShiloah.textualCase true).2.1]; decide

/-! Isa.58.7 | isaiah | Do the two discussions of helping relatives give the same test?
Both invoke the phrase about one’s own flesh. With kinship fixed, each account distinguishes an important person from an ordinary adviser. The two imported decisions agree for either status. -/
theorem relatives (important : Bool) :
    ImportantPersonAndForgivenDebt.advises true important = true ↔
    WidowsDwellingByLocalWording.mayAdvise true important = true := by
  exact (ImportantPersonAndForgivenDebt.textualCase important).2.trans
    (WidowsDwellingByLocalWording.textualCase important).2.symm

/-! Isa.58.7 | isaiah | Which case extends beyond the individual in the oath discussion?
The phrase about one’s own flesh is cited when the discussion reaches the family. The scale runs from the individual to family to world. Reaching at least the family level distinguishes the false oath case in this model. -/
theorem family (falseOath : Bool) :
    2 ≤ VainOathFromHimAndTheWorld.reach falseOath ↔ falseOath = true := by
  cases falseOath
  · rw [VainOathFromHimAndTheWorld.consequence.2.2]; decide
  · rw [VainOathFromHimAndTheWorld.consequence.2.1]; decide

/-! Isa.58.8 | isaiah | Which deed is said to go ahead of the person?
The image of righteousness preceding the traveller supplies the first case. The two readings differ about a transgression, but both reserve the first outcome for a good deed. -/
theorem precedes (view transgression : Bool) :
    MitzvaPrecedesTransgressionBinds.escort view transgression = 0 ↔
    transgression = false := by
  cases transgression
  · rw [(MitzvaPrecedesTransgressionBinds.textualCase view).2.1]; decide
  · cases view
    · rw [(MitzvaPrecedesTransgressionBinds.textualCase false).2.2]; decide
    · rw [MitzvaPrecedesTransgressionBinds.consequence.2]; decide

end Bible.IsaiahAgreements

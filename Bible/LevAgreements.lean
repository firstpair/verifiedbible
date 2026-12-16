import VerifiedTalmud.FingerOrPriesthoodRightHand
import VerifiedTalmud.AttachedPartsAscend
import VerifiedTalmud.EveryOfferingToHeavenAlike
import VerifiedTalmud.MuchOrLittleWithIntent
import VerifiedTalmud.RemovingOrOfferingTheSciaticNerve
import VerifiedTalmud.FilteredGnats
import VerifiedTalmud.WormsInFishAndInAnimals
import VerifiedTalmud.ImmersedVesselTouchingTeruma
import VerifiedTalmud.BloodPouredLikeWaterNotForImmersion
import VerifiedTalmud.PassedThroughSusceptibleLeaves
import VerifiedTalmud.PerforatedPotDetachedExceptForImpurity
import VerifiedTalmud.SeedInItsShellAndADistinctEntity
import VerifiedTalmud.SeedsAndCarcassPreparation
import VerifiedTalmud.SowingWithHusks
import VerifiedTalmud.BirdLawFoundInAVerse
import VerifiedTalmud.PureFromTheOutset
import VerifiedTalmud.WashableLeather
import VerifiedTalmud.CombBeforeImmersing
import VerifiedTalmud.PoleInTheFoldOfAZav
import VerifiedTalmud.TongueRevealedOrConcealed
import VerifiedTalmud.HiddenPlaceByDecree
import VerifiedTalmud.EightGarmentsTrousersFirst
import VerifiedTalmud.LotteryTrousersFirst
import VerifiedTalmud.WhenTheDispatcherIsImpure
import VerifiedTalmud.UllaOnTheInitialStageFromTheTorah
import VerifiedTalmud.ImpureAndPureInOneDish
import VerifiedTalmud.ImpureTitheWithinYourGates
import VerifiedTalmud.ThreeStagesOfPurity
import VerifiedTalmud.RainUpToTheKeranOfelAndModerateRain

namespace Bible.LevAgreements
open Talmud

/-! Lev.1.13 |  | When are both textual cues missing?
In the first reading the mention of either a finger or a priest suffices to invoke the right-hand rule. Its absence requires both cues to be missing. -/
theorem hand (finger priest : Bool) :
    FingerOrPriesthoodRightHand.rightHandNeeded finger priest = false ↔ finger = false ∧ priest = false :=
  (FingerOrPriesthoodRightHand.textualCase finger priest).2

/-! Lev.1.9 |  | What qualifies an accompanying part in this reading of the whole?
The commentary treats attachment as the decisive relation between an accompanying part and the offering. -/
theorem attached (a : Bool) :
    AttachedPartsAscend.ascends a = true ↔ a = true :=
  (AttachedPartsAscend.consequence a).2

/-! Lev.1.9 |  | Does the hundredfold difference decide acceptance?
Compare the one-unit offering with a hundred units brought with the stated intention. The shared result for small and large offerings combines with the result for an offering lacking that intention. -/
theorem amount (intent : Bool) :
    EveryOfferingToHeavenAlike.pleasing 1 intent = EveryOfferingToHeavenAlike.pleasing 100 true ↔ intent = true := by
  obtain ⟨same, absent⟩ := (EveryOfferingToHeavenAlike.textualCase 0).2
  cases intent
  · rw [absent]
    decide
  · exact iff_of_true same rfl

/-! Lev.1.9 |  | What stays decisive across large and small gifts?
The model takes the orientation of the heart as decisive for either amount. A change in quantity alone therefore cannot change the result. -/
theorem intent (much heart : Bool) :
    MuchOrLittleWithIntent.pleasing much heart = true ↔ heart = true := by
  obtain ⟨yes, no⟩ := (MuchOrLittleWithIntent.textualCase much).2
  cases heart
  · rw [no]
  · rw [yes]

/-! Lev.1.9 |  | Why distinguish removal from offering?
The discussion separates two actions before comparing the rulings about them. The prohibition modeled here applies to removal considered apart from offering. -/
theorem acts (remove offer : Bool) :
    RemovingOrOfferingTheSciaticNerve.forbiddenToRemove remove offer = true ↔ remove = true ∧ offer = false :=
  (RemovingOrOfferingTheSciaticNerve.consequence remove offer).2

/-! Lev.11.9 |  | Which two changes matter for a creature in its own water?
This reading distinguishes remaining in the original water from leaving it or being filtered out. The negative case requires both changes to be absent. -/
theorem habitat (filtered left : Bool) :
    FilteredGnats.forbiddenCreature filtered left = false ↔ filtered = false ∧ left = false :=
  (FilteredGnats.consequence filtered left).2.2

/-! Lev.11.11 |  | Why does a distinction about the host matter?
The discussion distinguishes fish from hosts that require ritual slaughter. When the host falls into the second category, the decision depends on whether its status extends to the organisms within it. -/
theorem host (extendsToContents : Bool) :
    WormsInFishAndInAnimals.wormsPermitted true extendsToContents = true ↔ extendsToContents = true :=
  (WormsInFishAndInAnimals.textualCase extendsToContents).2.2

/-! Lev.11.32 |  | Why is sunset relevant after a vessel has been immersed?
The commentary distinguishes touching a priestly portion from ordinary contact. In the former case its permission after immersion follows sunset exactly. -/
theorem contact (sunset : Bool) :
    ImmersedVesselTouchingTeruma.permittedTouch true sunset = true ↔ sunset = true := by
  rw [(ImmersedVesselTouchingTeruma.consequence sunset).2.2]

/-! Lev.11.36 |  | Can a comparison with water settle the identity of the liquid?
Two exclusions in the discussion limit the analogy. Under those premises calling something water cannot make it count as water for immersion. -/
theorem simile (water named : Bool) :
    BloodPouredLikeWaterNotForImmersion.purifies water named 2 = true ↔ water = true := by
  cases water
  · rw [(BloodPouredLikeWaterNotForImmersion.consequence named).2]
  · simp [BloodPouredLikeWaterNotForImmersion.purifies]

/-! Lev.11.36 |  | Does the mere presence of leaves disqualify the water?
The ruling considers both passage through an object and the object’s susceptibility to impurity. Neither premise alone suffices. -/
theorem leaves (through susceptible : Bool) :
    PassedThroughSusceptibleLeaves.waterFit through susceptible = false ↔ through = true ∧ susceptible = true :=
  (PassedThroughSusceptibleLeaves.consequence through susceptible).2

/-! Lev.11.37 |  | Does the detached classification extend to every context?
The position attributed to Rabbi Shimon treats the perforated pot as detached outside the stated exception for impurity. -/
theorem pot (shimon impurity : Bool) :
    PerforatedPotDetachedExceptForImpurity.asDetached shimon impurity = true ↔ shimon = true ∧ impurity = false :=
  (PerforatedPotDetachedExceptForImpurity.textualCase shimon impurity).2

/-! Lev.11.37 |  | When does the shell remain part of the seed?
For seed normally sown with the shell, the model reduces the question of inclusion to whether the shell is still attached. -/
theorem shell (attached : Bool) :
    SeedInItsShellAndADistinctEntity.includesShell true attached = true ↔ attached = true := by
  rw [(SeedInItsShellAndADistinctEntity.textualCase attached).2.1]

/-! Lev.11.37 |  | Why compare the later status of two items?
The discussion tests the need for prior preparation against the capacity to convey a more severe impurity later. Different results require different classifications on that criterion. -/
theorem preparation (a b : Bool) :
    SeedsAndCarcassPreparation.needsPreparation a ≠ SeedsAndCarcassPreparation.needsPreparation b ↔ a ≠ b :=
  (SeedsAndCarcassPreparation.consequence a b).2

/-! Lev.11.37 |  | Where do the three examples occur relative to the sowing rule?
The register locates the phrase about ordinary sowing at word offset 15. Wheat, barley and lentils in their husks follow at offsets 20, 22 and 24. The comparison uses the imported Hebrew word positions. -/
theorem husks (offset : Nat) :
    (SowingWithHusks.atWords ["כדרך", "שבני", "אדם", "מוציאין", "לזריעה"] = [offset] ∧
     SowingWithHusks.atWords ["חטה","בקליפתה"] = [offset + 5] ∧
     SowingWithHusks.atWords ["ושעורה","בקליפתה"] = [offset + 7] ∧
     SowingWithHusks.atWords ["ועדשים","בקליפתן"] = [offset + 9]) ↔ offset = 15 := by
  obtain ⟨_, wheat, barley, lentils⟩ := SowingWithHusks.analysis
  rw [SowingWithHusks.premise.2.2, wheat, barley, lentils]
  constructor
  · intro h
    exact (List.cons.inj h.1).1.symm
  · rintro rfl
    decide

/-! Lev.11.46 |  | Which explanation counts as finding the bird law in the text?
The discussion distinguishes finding an explicit verse from relying on an inference by comparison. Consider the two alternatives separately. -/
theorem bird (verse : Bool) :
    BirdLawFoundInAVerse.fromVerse verse (!verse) = true ↔ verse = true := by
  obtain ⟨_, yes, no⟩ := BirdLawFoundInAVerse.textualCase.2
  cases verse
  · exact iff_of_false (by rw [show (!false) = true from rfl, no]; decide) (by decide)
  · exact iff_of_true yes rfl

/-! Lev.13.6 |  | Does the later observation change the earlier status?
The discussion treats a new observation differently depending on whether a declaration of purity has intervened. The shared test distinguishes prospective from retroactive status. -/
theorem retroactive (released : Bool) :
    PureFromTheOutset.defilesRetroactively released true = true ↔ released = false := by
  obtain ⟨no, yes⟩ := PureFromTheOutset.consequence.2
  cases released
  · exact iff_of_true yes rfl
  · rw [no]
    decide

/-! Lev.13.58 |  | How does Rava distinguish the two leather cases?
The verse and the later dispute concern different textures of leather. Rava’s two terms identify the two contexts uniquely in the imported text. -/
theorem leather (x y : Bool) :
    WashableLeather.topic Catalog.«rava» x = WashableLeather.topic Catalog.«rava» y ↔ x = y :=
  WashableLeather.identify x y

/-! Lev.14.9 |  | Why distinguish hair from the body in this discussion?
The shared model treats the two requirements as independent. Meeting just one leaves the conjunction unsatisfied. -/
theorem hair (f h : Bool) :
    CombBeforeImmersing.valid f h = true ↔ f = true ∧ h = true :=
  (CombBeforeImmersing.textualCase f h).2

/-! Lev.15.11 |  | What role does the comparison with hands play?
Given contact or movement, the discussion still distinguishes an exterior surface from a concealed one. The imported comparison supplies both outcomes. -/
theorem hands (outside : Bool) :
    PoleInTheFoldOfAZav.impartsLikeHands true outside = true ↔ outside = true := by
  obtain ⟨yes, no⟩ := (PoleInTheFoldOfAZav.consequence true).2
  cases outside
  · rw [no]
  · rw [yes]

/-! Lev.15.13 |  | Can the classification of the tongue depend on context?
The discussion distinguishes impurity, immersion and sprinkling. In the third case the classification as exposed tracks the opinion attributed to Rabbi. -/
theorem tongue (rabbi : Bool) :
    TongueRevealedOrConcealed.treatedAsRevealed false false rabbi = true ↔ rabbi = true :=
  (TongueRevealedOrConcealed.consequence rabbi).2

/-! Lev.15.18 |  | What supplies the rule for a concealed place?
The commentary distinguishes the ordinary rule from a special decree. In the concealed case the result follows the decree alone. -/
theorem decree (d : Bool) :
    HiddenPlaceByDecree.defiles true d = true ↔ d = true :=
  (HiddenPlaceByDecree.consequence d).2

/-! Lev.16.4 |  | Does reversing the two garments preserve the interpreted order?
The text lists garments. The commentary distinguishes listing from precedence and compares two possible orders of dressing. -/
theorem garments (first : Bool) :
    EightGarmentsTrousersFirst.orderKept (if first then 1 else 2) (if first then 2 else 1) = true ↔ first = true := by
  obtain ⟨yes, no⟩ := EightGarmentsTrousersFirst.consequence.2
  cases first
  · simp only [Bool.false_eq_true, ite_false, no]
  · exact iff_of_true yes rfl

/-! Lev.16.4 |  | Does the precedence rule require adjacent positions?
The argument requires a strict ordering of two positions. It permits other garments between them. -/
theorem precedence (a b : Nat) : LotteryTrousersFirst.validOrder a b = true ↔ a < b :=
  (LotteryTrousersFirst.consequence a b).2

/-! Lev.16.26 |  | How do the competing thresholds for the dispatcher relate?
The stages are numbered in narrative order. Reaching the latest threshold implies both earlier ones. Consequently all three opinions agree that the threshold has been reached exactly from the last stage onward. -/
theorem threshold (k : Nat) :
    (WhenTheDispatcherIsImpure.garmentsImpure k WhenTheDispatcherIsImpure.yehudaStage ∧
     WhenTheDispatcherIsImpure.garmentsImpure k WhenTheDispatcherIsImpure.yoseStage ∧
     WhenTheDispatcherIsImpure.garmentsImpure k WhenTheDispatcherIsImpure.shimonStage) ↔ k ≥ 4 := by
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  obtain ⟨yose, yehuda⟩ := (WhenTheDispatcherIsImpure.consequence k).2 h
  exact ⟨yehuda, yose, h⟩

/-! Lev.20.18 |  | Which two textual cases are included in Ulla’s argument?
The model places the verse’s metaphor of a fountain in a discussion of two legal categories. Inclusion in either category suffices for the shared conclusion. -/
theorem categories (n b : Bool) :
    UllaOnTheInitialStageFromTheTorah.initialCounts n b = true ↔ n = true ∨ b = true := by
  obtain ⟨left, right, neither⟩ := (UllaOnTheInitialStageFromTheTorah.textualCase n b).2
  cases n
  · cases b
    · rw [neither]
      decide
    · exact iff_of_true right (Or.inr rfl)
  · exact iff_of_true left (Or.inl rfl)

/-! Lev.22.6 |  | What distinguishes the second tithe in this comparison?
Holding the person’s status fixed, the discussion contrasts the second tithe with the other category of food. Its two cases come from separate parts of the imported argument. -/
theorem dish (tithe : Bool) :
    ImpureAndPureInOneDish.mayEat true tithe = true ↔ tithe = false := by
  cases tithe
  · exact iff_of_true ImpureAndPureInOneDish.consequence.2.2 rfl
  · rw [ImpureAndPureInOneDish.textualCase.2.1]
    decide

/-! Lev.22.6 |  | When does the personal restriction remain?
The shared model combines washing and the passage of sunset in its second flag. It separates the status of the person from that of the tithe. -/
theorem barred (impure complete : Bool) :
    ImpureTitheWithinYourGates.bodyBarred impure complete = true ↔ impure = true ∧ complete = false :=
  (ImpureTitheWithinYourGates.textualCase impure complete).2

/-! Lev.22.6 Lev.22.7 |  | How does sunset change the stage after washing?
The commentary distinguishes second tithe, the priestly portion and sacrificial food. After immersion and before atonement, sunset separates the first two stages. -/
theorem sunset (down : Bool) :
    ThreeStagesOfPurity.stage true down false = 2 ↔ down = true := by
  obtain ⟨one, two, _⟩ := ThreeStagesOfPurity.textualCase.2
  cases down
  · rw [one]
    decide
  · exact iff_of_true two rfl

/-! Lev.26.3 Lev.26.4 |  | Why does the commentary qualify the amount of rain?
The verse speaks of rain in season and fruit. Hold scarcity absent. In the shared model excess still defeats fruitfulness, while moderate rain allows it. -/
theorem rain (excess : Bool) :
    RainUpToTheKeranOfelAndModerateRain.fruitful excess false = true ↔ excess = false := by
  obtain ⟨no, yes⟩ := (RainUpToTheKeranOfelAndModerateRain.consequence false).2
  cases excess
  · exact iff_of_true yes rfl
  · rw [no]
    decide

end Bible.LevAgreements

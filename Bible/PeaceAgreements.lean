import VerifiedTalmud.DeepPanAndFlatPan
import VerifiedTalmud.ThanksOfferingAndLeperIndispensable
import VerifiedTalmud.ThanksOfferingSlaughteredForAnother
import VerifiedTalmud.EatingByTheAltar
import VerifiedTalmud.IntentForTheRemainderAndPortions
import VerifiedTalmud.IntentFromHumanToAltarConsumption
import VerifiedTalmud.SprinklingThatPermitsTheMeat
import VerifiedTalmud.ThirdDayVerseRedundant
import VerifiedTalmud.DoubtInferredBothWays
import VerifiedTalmud.ImpureMeatAFortiori
import VerifiedTalmud.ImpureWhoAteTheImpurePesach
import VerifiedTalmud.LiquidsSelfImpurity
import VerifiedTalmud.TwoMeatExtensions
import VerifiedTalmud.TempleUpkeepAndMarriedWomanExcluded
import VerifiedTalmud.FatCommonToAllThree
import VerifiedTalmud.FatCommonToOxSheepAndGoat
import VerifiedTalmud.FatOfACarcassForAnyWork
import VerifiedTalmud.TereifaWordIncludes
import VerifiedTalmud.YehudaAndTheTwoVerbsOfPlacement
import VerifiedTalmud.BurningEatingAtonement
import VerifiedTalmud.ImpureBetweenSprinklingAndBurning

namespace Bible.PeaceAgreements
open Talmud

/-! Lev.7.9 Lev.2.5 Lev.2.7 Psa.44.2 |  | Can the deep pan replace a flat pan named in a vow?
The discussion considers a wordplay on the heart stirring in the Psalm and then compares the vessels themselves. Under Rabbi Hanina’s account the depth distinguishes them. With a flat pan promised, the matching vessel is exactly the one that lacks the deep-pan feature. -/
theorem pan (deep : Bool) :
    DeepPanAndFlatPan.mayBring false deep = true ↔ DeepPanAndFlatPan.deep deep true = false := by
  obtain ⟨no,yes⟩ := DeepPanAndFlatPan.textualCase.2
  obtain ⟨high,low⟩ := DeepPanAndFlatPan.consequence.2
  cases deep
  · rw [yes,low]
    decide
  · rw [no,high]
    decide

/-! Lev.7.12 Lev.7.13 Lev.14.2 Num.6.15 |  | Can two different textual grounds make an item indispensable?
The discussion compares thanksgiving bread with the Nazirite’s offering. In the separate purification example, “this shall be the law” carries the force of a statute. Under this reading either ground suffices. -/
theorem required (statute comparison : Bool) :
    ThanksOfferingAndLeperIndispensable.indispensable statute comparison = true ↔
    (statute = true ∨ comparison = true) := by
  cases comparison
  · cases statute
    · decide
    · rw [(ThanksOfferingAndLeperIndispensable.consequence false).2]
      decide
  · rw [(ThanksOfferingAndLeperIndispensable.textualCase statute).2]
    simp

/-! Lev.7.11 Lev.7.12 Lev.7.15 Lev.7.16 |  | Does the name “peace offering” imply thanksgiving in both directions?
The passage introduces the broad category before naming thanksgiving. The discussion accepts the wider designation for thanksgiving but rejects a thanksgiving designation for an ordinary peace offering. The one failed direction identifies the narrower category. -/
theorem designation (thanks intendedThanks : Bool) :
    ThanksOfferingSlaughteredForAnother.fitCross thanks intendedThanks = false ↔
    (thanks = false ∧ intendedThanks = true) := by
  obtain ⟨yes,no,ordinary⟩ := (ThanksOfferingSlaughteredForAnother.consequence intendedThanks).2
  cases thanks
  · cases intendedThanks
    · rw [ordinary]
      decide
    · rw [no]
      decide
  · rw [yes]
    simp

/-! Lev.7.15 |  | What if the intended thanksgiving offering belongs to someone else?
Rabba accepts the common designation in this case. Rav Hisda requires the owner’s own offering. Keep the thanksgiving designation fixed to isolate the effect of that requirement. -/
theorem owner (ownRequired : Bool) :
    ThanksOfferingSlaughteredForAnother.fitForAnother true ownRequired = true ↔ ownRequired = false := by
  obtain ⟨yes,no⟩ := (ThanksOfferingSlaughteredForAnother.textualCase true).2
  cases ownRequired
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.7.18 |  | What does counting the altar’s consumption as eating change?
Consider a case fit for the altar but outside human consumption. Its classification then depends entirely on whether the term “eating” extends to the altar. -/
theorem altar (counts : Bool) :
    EatingByTheAltar.countsAsEatable false true counts = true ↔ counts = true := by
  cases counts
  · rw [(EatingByTheAltar.textualCase true).2]
  · rw [(EatingByTheAltar.consequence false).2]

/-! Lev.7.18 |  | Why does the moment of intention matter for the remainder?
Fix the intention as concerning the remainder. In this discussion the particular disqualification applies when that intention arises during the application of blood. -/
theorem remainder (during : Bool) :
    IntentForTheRemainderAndPortions.piggulByIntent during true = true ↔ during = true := by
  obtain ⟨no,yes⟩ := (IntentForTheRemainderAndPortions.textualCase true).2
  cases during
  · rw [no]
  · rw [yes]

/-! Lev.7.18 |  | When does Rabbi Eliezer differ over the intended use of a portion?
The comparison concerns an intention to exchange the uses of the portion for people and the portion for the altar. Rabbi Eliezer and the opposing reading differ exactly when the intention crosses those categories. -/
theorem exchange (cross : Bool) :
    IntentFromHumanToAltarConsumption.piggulByIntent true cross ≠ IntentFromHumanToAltarConsumption.piggulByIntent false cross ↔
    cross = true := by
  rw [(IntentFromHumanToAltarConsumption.textualCase cross).2]
  obtain ⟨no,yes⟩ := IntentFromHumanToAltarConsumption.consequence.2
  cases cross
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.7.18 |  | Does every intention to eat later have the same effect?
The Talmud examines an intention about eating beyond the permitted time. In this example the act at which the intention occurs must itself permit the meat. Both premises are required for the particular disqualification called piggul. -/
theorem intention (permits late : Bool) :
    SprinklingThatPermitsTheMeat.piggul permits late = true ↔
    (permits = true ∧ late = true) := by
  obtain ⟨yes,no⟩ := (SprinklingThatPermitsTheMeat.textualCase late).2
  cases permits
  · rw [no]
    simp
  · cases late
    · rw [(SprinklingThatPermitsTheMeat.consequence true).2]
      decide
    · rw [yes]
      decide

/-! Lev.7.17 Lev.7.18 Lev.19.6 Lev.19.7 |  | What does a repeated third-day rule make available?
Abaye reports a reading in which a rule stated elsewhere need not be supplied a second time. Under that premise the repeated wording becomes available for a further inference. -/
theorem repetition (elsewhere : Bool) :
    ThirdDayVerseRedundant.needed elsewhere = false ↔ elsewhere = true := by
  exact (ThirdDayVerseRedundant.textualCase elsewhere).2

/-! Lev.7.19 |  | Why do the two clauses seem to give opposite answers in doubt?
Starting from the exclusion of definite impurity appears to allow the doubtful case. Starting from the permission for the definitely pure appears to exclude it. The proof compares those initial inferences. Rav’s further distinction asks whether the person can be questioned. -/
theorem doubtful (first : Bool) :
    DoubtInferredBothWays.doubtEaten first = true ↔ first = true := by
  cases first
  · have different := (DoubtInferredBothWays.consequence true false).2 rfl rfl
    have allowed := ((DoubtInferredBothWays.textualCase true).2).mpr rfl
    exact iff_of_false (fun h => different (allowed.trans h.symm)) (by decide)
  · exact (DoubtInferredBothWays.textualCase true).2

/-! Lev.7.19 |  | When does the inference from a less stringent case leave the phrase available?
A prohibition might follow from a less stringent case while the wording still supplies a separate negative command. Under the proposed alternatives only the need for that command without another source prevents reuse of the phrase. -/
theorem available (needed source : Bool) :
    ImpureMeatAFortiori.freeForDerivation needed source = false ↔
    (needed = true ∧ source = false) := by
  obtain ⟨specific,free⟩ := (ImpureMeatAFortiori.textualCase source).2
  cases needed
  · rw [free]
    simp
  · rw [specific]
    simp

/-! Lev.7.19 Lev.7.20 |  | How does the exceptional Passover case affect the eater’s liability?
The discussion considers a Passover offering brought in impurity. Hold the eater’s impurity fixed. The specific liability in this comparison depends on whether the offering is reserved for those who are pure. -/
theorem passover (restricted : Bool) :
    ImpureWhoAteTheImpurePesach.liable restricted true = true ↔ restricted = true := by
  cases restricted
  · rw [ImpureWhoAteTheImpurePesach.textualCase.2]
  · rw [(ImpureWhoAteTheImpurePesach.consequence true).2]

/-! Lev.7.19 |  | Does a liquid’s own impurity imply it transmits impurity?
The discussion distinguishes the status of the liquid itself from its effect on another item. The model recognizes the first claim alone. Switching from one question to the other changes its answer. -/
theorem liquid (self : Bool) :
    LiquidsSelfImpurity.impureFor self = true ↔ self = true := by
  exact (LiquidsSelfImpurity.textualCase self).2

/-! Lev.7.19 Lev.7.20 |  | When can a second source replace the closing clause?
The opening clause covers wood and frankincense in this reading. For the altar portions the discussion offers a second source in the next verse. Removing the closing clause preserves the same three results exactly when that second source is used. -/
theorem extensions (opening other : Bool) :
    TwoMeatExtensions.included opening true other = TwoMeatExtensions.included opening false other ↔
    other = true := by
  exact (TwoMeatExtensions.consequence opening other).2

/-! Lev.7.20 Lev.7.21 |  | What limits the comparison with peace offerings?
The discussion distinguishes items dedicated to the altar from property dedicated to Temple maintenance. In this model only the former enter the particular liability rule. -/
theorem upkeep (altarItem maintenance : Bool) :
    TempleUpkeepAndMarriedWomanExcluded.liableImpure altarItem maintenance = true ↔
    (altarItem = true ∧ maintenance = false) := by
  obtain ⟨no,yes⟩ := (TempleUpkeepAndMarriedWomanExcluded.textualCase altarItem).2
  cases maintenance
  · cases altarItem
    · decide
    · rw [yes]
      decide
  · rw [no]
    simp

/-! Lev.7.3 Lev.7.23 |  | Do the two discussions agree about a feature found only in sheep?
Rav Zevid’s answer to Rav Mari tests whether the same feature occurs in oxen, sheep and goats. Both accounts exclude the sheep-only example and include the shared example. The switch changes the ox and goat together while keeping sheep present. -/
theorem common (shared : Bool) :
    FatCommonToAllThree.forbiddenFat shared true shared = true ↔
    FatCommonToOxSheepAndGoat.forbiddenFat shared true shared = true := by
  obtain ⟨_,_,onlySheep,allThree⟩ := FatCommonToAllThree.textualCase.2
  obtain ⟨allAgain,sheepAgain⟩ := FatCommonToOxSheepAndGoat.consequence.2
  cases shared
  · rw [onlySheep,sheepAgain]
  · rw [allThree,allAgain]

/-! Lev.7.23 Lev.7.24 Lev.7.25 |  | What does “for any work” add beyond Temple use?
The comparison fixes the use as ordinary work. The inclusive expression extends permission to that case. The distinction between using the fat for work and eating it remains in force. -/
theorem work (inclusive : Bool) :
    FatOfACarcassForAnyWork.permitted false inclusive = true ↔ inclusive = true := by
  obtain ⟨_,no,yes⟩ := FatOfACarcassForAnyWork.textualCase.2
  cases inclusive
  · rw [no]
  · rw [yes]

/-! Lev.7.24 Lev.11.39 |  | Which case distinguishes the two readings of impurity?
The discussion asks whether a mortally injured animal subsequently slaughtered falls under the impurity rule. For that case the affirmative answer depends on adopting Rabbi Yehuda’s reading. -/
theorem injured (yehuda : Bool) :
    TereifaWordIncludes.impure yehuda true = true ↔ yehuda = true := by
  exact (TereifaWordIncludes.textualCase yehuda).2

/-! Lev.7.30 Deu.26.4 Deu.26.10 |  | Why does one reading assign a separate role to the first verb?
Rabbi Yehuda’s argument about first fruits assigns placement to one expression and waving to the other. The alternative inference uses the word “hand” shared with the peace offering. If placement is already taken and the two acts must be accounted for, the first route agrees with the analogy exactly when the analogy gives waving. -/
theorem placement (wave analogy : Bool) (accounted : YehudaAndTheTwoVerbsOfPlacement.accounts false wave = true) :
    (YehudaAndTheTwoVerbsOfPlacement.accounts false wave && wave) = analogy ↔ analogy = true := by
  have h := (YehudaAndTheTwoVerbsOfPlacement.textualCase false wave).2 accounted rfl
  rw [accounted,h]
  cases analogy <;> decide

/-! Lev.7.30 Lev.7.31 | aaron | Which two stages does the discussion require for atonement?
In the ordinary case, the altar portion comes before the priestly meal. The discussion connects both acts with atonement. This test leaves aside the later qualification about portions that have been lost. -/
theorem stages (burned eaten : Bool) :
    BurningEatingAtonement.atoned burned eaten = true ↔ (burned = true ∧ eaten = true) := by
  exact (BurningEatingAtonement.consequence burned eaten).2

/-! Lev.7.32 Lev.7.33 | aaron | At which moment must the priest be pure to receive a share?
The inference from the Mishnah checks the first moment alone. Abba Shaul checks both the application of blood and the later altar service. They differ when the priest was pure at the first stage and impure at the second. -/
theorem share (first second : Bool) :
    (ImpureBetweenSprinklingAndBurning.sharesMishna first second = true ∧ ¬ ImpureBetweenSprinklingAndBurning.sharesAbbaShaul first second = true) ↔
    (first = true ∧ second = false) := by
  rw [(ImpureBetweenSprinklingAndBurning.consequence first second).2]
  obtain ⟨yes,no⟩ := (ImpureBetweenSprinklingAndBurning.textualCase second).2
  cases first
  · rw [no]
    simp
  · rw [yes]
    cases second <;> decide

end Bible.PeaceAgreements

import Bible.Catalog
import VerifiedTalmud.BarleyBreadAndJacobsStrength
import VerifiedTalmud.TevelMatzaAndProhibitionUponProhibition
import VerifiedTalmud.JewishIdolFromItsMaking
import VerifiedTalmud.OralWordsNotInWriting
import VerifiedTalmud.OneFrogFilledEgypt
import VerifiedTalmud.RawPaschalMeat
import VerifiedTalmud.ThreeVersesForLeaven
import VerifiedTalmud.WineForMournersAndTheWicked

namespace Bible.ExodusAgreements
open Talmud

/-! Exo.8.2 Exo.8.6 | aaron | What can the frogs covering Egypt tell us about how they came?
The warning and the account of fulfillment describe the extent of the plague. The discussion of the Hebrew singular in Exodus 8:2 (Douay 8:6) considers spawning and calling others. With a single frog at the outset, success by either account is equivalent to at least one of the two proposed actions. The result alone leaves the choice open. -/
theorem frogs (spawn call : Bool) :
    (OneFrogFilledEgypt.filledByOne true spawn = true ∨
     OneFrogFilledEgypt.summonedByOne true call = true) ↔ spawn = true ∨ call = true := by
  rw [(OneFrogFilledEgypt.textualCase spawn).2, (OneFrogFilledEgypt.consequence call).2]

/-! Exo.12.8 Exo.12.9 |  | Does escaping the specific penalty give permission to eat?
The Talmud distinguishes partly roasted meat from completely raw meat. Read the positive requirement of roasting alongside the two grounds for liability. The case with all three flags off escapes that liability while failing the permission test. -/
theorem roast (roasted partialCook boiled : Bool) :
    (RawPaschalMeat.allowed roasted = false ∧ RawPaschalMeat.liableRaw partialCook boiled = false) ↔
    roasted = false ∧ partialCook = false ∧ boiled = false :=
  (RawPaschalMeat.consequence roasted partialCook boiled).2

/-! Exo.13.7 Deu.16.3 |  | To which observance does the seven-day rule belong?
The discussion distinguishes the first Passover in Egypt from the rule for subsequent generations. In this two-case model the seven-day duration uniquely selects the latter. The territorial term in Exodus includes the whole district. -/
theorem duration (egypt : Bool) :
    ThreeVersesForLeaven.leavenDays egypt = 7 ↔ egypt = false := by
  cases egypt
  · decide
  · rw [ThreeVersesForLeaven.consequence.2]
    decide

/-! Exo.23.25 |  | Why does the discussion read wine in the blessing of bread and water?
The discussion asks which of two drinks, like bread, can be bought with second-tithe money. With the imported codes for bread, wine and plain water, matching bread selects wine uniquely among the two candidates. This represents the interpreter’s additional criterion. -/
theorem drink (item : Nat) (choices : item = 1 ∨ item = 2) :
    WineForMournersAndTheWicked.titheBuys item true =
      WineForMournersAndTheWicked.titheBuys 0 true ↔ item = 1 := by
  obtain ⟨bread,wine,water⟩ := WineForMournersAndTheWicked.consequence.2
  rcases choices with rfl | rfl
  · rw [bread,wine]
    decide
  · rw [bread,water]
    decide

/-! Gen.49.3 Gen.49.4 | israel reuben | Can Jacob’s description of the firstborn be generalized?
The discussion reads “the first of my strength” as evidence about Jacob’s own history. The additional premise that someone is like Jacob matters. Even when the second condition holds, the imported test singles out precisely those who satisfy the likeness condition. -/
theorem strength (likeJacob : Bool) :
    BarleyBreadAndJacobsStrength.firstFruits likeJacob true = true ↔
    BarleyBreadAndJacobsStrength.inPassage Bible.Catalog.israel = true ∧ likeJacob = true := by
  obtain ⟨names,yes,no⟩ := BarleyBreadAndJacobsStrength.consequence true
  have named : BarleyBreadAndJacobsStrength.inPassage Bible.Catalog.israel = true := names.2.2.1
  simp only [named, true_and]
  cases likeJacob
  · rw [no]
  · rw [yes]

/-! Exo.13.7 Deu.16.3 |  | Does unleavened bread from untithed grain qualify?
The interpretation distinguishes grain subject only to the leaven restriction from produce with an independent prohibition. Both conditions enter the eligibility test. -/
theorem grain (leavenOnly untithed : Bool) :
    TevelMatzaAndProhibitionUponProhibition.fulfills leavenOnly untithed = true ↔
    leavenOnly = true ∧ untithed = false :=
  (TevelMatzaAndProhibitionUponProhibition.textualCase leavenOnly untithed).2

/-! Exo.32.20 Deu.9.21 | moses | Does the judgment on the calf have to wait for worship?
The retrospective account calls the calf their sin and mentions its making. For the Israelite case the discussion locates the prohibition at manufacture. The two tests therefore agree regardless of whether worship has occurred. -/
theorem calf (worship : Bool) :
    JewishIdolFromItsMaking.forbiddenIdol true worship = true ↔
    JewishIdolFromItsMaking.sinFrom true worship = true :=
  ⟨fun _ => (JewishIdolFromItsMaking.consequence worship).2.1,
    fun _ => (JewishIdolFromItsMaking.textualCase worship).2.1⟩

/-! Exo.34.27 Exo.34.28 | moses | Does the direction to write extend to every spoken teaching?
The discussion distinguishes oral teaching from the words assigned to writing. The first flag marks oral material and the second marks delivery in writing. The permitted combinations have opposite flags. -/
theorem words (oral written : Bool) :
    OralWordsNotInWriting.permitted oral written = true ↔ oral ≠ written :=
  (OralWordsNotInWriting.consequence oral written).2

end Bible.ExodusAgreements

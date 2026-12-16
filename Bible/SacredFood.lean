import VerifiedTalmud.ImpureServiceDeath
import VerifiedTalmud.ProtrudingLowerJawOfTheFirstborn
import VerifiedTalmud.YehudaOnTheCarcassOfAnImpureBird
import VerifiedTalmud.FirstTitheLikeTeruma
import VerifiedTalmud.ImpurePriestAndImpureTeruma
import VerifiedTalmud.RavIsATannaAndDisputes
import VerifiedTalmud.YourTerumaIsYours
import VerifiedTalmud.BetrothedAndTerumah
import VerifiedTalmud.CanopyAcquiresByAFortiori
import VerifiedTalmud.GentileParamourAndTheWarning
import VerifiedTalmud.PriestsDaughterAndTheStranger
import VerifiedTalmud.BondToTheYavamAndTheFetus
import VerifiedTalmud.DisqualifiedByUnion
import VerifiedTalmud.UnfitOffspringAndTeruma
import VerifiedTalmud.FifthLikeThePrincipal
import VerifiedTalmud.AnointingLikeDrinking
import VerifiedTalmud.TerumaToTheIgnorantPriest

namespace Bible.SacredFood
open Talmud

/-! Lev.22.1 Lev.22.2 Lev.22.3 | moses aaron | Does ritual impurity by itself establish the consequence for service?
The chapter opens with a charge to Aaron and his sons. The cited discussion applies its consequence to service performed in impurity. A person who abstains and a person who serves while pure each fall outside that conjunction. -/
theorem service (impure serves : Bool) :
    ¬ ImpureServiceDeath.death impure serves = true ↔
    (impure = false ∨ serves = false) := by
  rw [(ImpureServiceDeath.textualCase impure serves).2]
  cases impure <;> cases serves <;> decide

/-! Lev.22.4 | aaron | Where does Rav Pappa distinguish the two cases in the comparison?
The discussion quotes the reference to Aaron’s descendants to question whether a classification concerning a person can carry over to an animal. Rav Pappa distinguishes a protrusion involving bone from one involving only soft tissue. In the example the two classifications differ exactly in the latter case. -/
theorem comparison (bone : Bool) :
    ProtrudingLowerJawOfTheFirstborn.jawBlemish bone false ≠
    ProtrudingLowerJawOfTheFirstborn.jawBlemish bone true ↔ bone = false := by
  cases bone
  · rw [(ProtrudingLowerJawOfTheFirstborn.consequence false).2,
        (ProtrudingLowerJawOfTheFirstborn.consequence true).2]
    decide
  · rw [(ProtrudingLowerJawOfTheFirstborn.textualCase false).2,
        (ProtrudingLowerJawOfTheFirstborn.textualCase true).2]
    decide

/-! Lev.22.8 |  | Which prohibition supplies the reason in Rabbi Yehuda’s bird example?
The discussion distinguishes a species already excluded from food from a bird otherwise permitted whose status changes because it died of itself. Rabbi Yehuda’s reading requires both an eligible species and the particular ground named by the verse. -/
theorem bird (speciesEligible carcassGround : Bool) :
    YehudaOnTheCarcassOfAnImpureBird.swallowImpure speciesEligible carcassGround = true ↔
    (speciesEligible = true ∧ carcassGround = true) := by
  cases speciesEligible
  · rw [(YehudaOnTheCarcassOfAnImpureBird.textualCase carcassGround).2.2]
    simp
  · obtain ⟨no,yes⟩ := (YehudaOnTheCarcassOfAnImpureBird.consequence true).2
    cases carcassGround
    · rw [no]
      decide
    · rw [yes]
      decide

/-! Lev.22.9 Lev.22.10 Lev.22.14 Num.18.24 |  | How far does the comparison of first tithe with teruma extend?
Numbers calls the first tithe an offering. Rabbi Meir’s reading carries across the restriction on who may eat it. The discussion separately limits the penalty and the additional fifth to teruma itself. Compare those conclusions for a non-priest and first tithe. -/
theorem tithe (meir : Bool) :
    (FirstTitheLikeTeruma.forbiddenToNonPriest true meir = true ∧
     FirstTitheLikeTeruma.deathAndFifth false true = false) ↔ meir = true := by
  rw [(FirstTitheLikeTeruma.textualCase meir).2, (FirstTitheLikeTeruma.consequence true).2]
  simp

/-! Lev.22.9 |  | Does the condition of the food matter as well as the condition of the priest?
The exposition takes the phrase about profaning the food to concern something still capable of being profaned. For a priest in impurity it therefore distinguishes food already impure from food still pure. The result concerns this particular consequence only. -/
theorem priorState (alreadyImpure : Bool) :
    ImpurePriestAndImpureTeruma.deathPenalty true alreadyImpure = true ↔
    alreadyImpure = false := by
  cases alreadyImpure
  · decide
  · rw [(ImpurePriestAndImpureTeruma.textualCase true).2]
    decide

/-! Lev.22.9 Lev.22.10 |  | Does the final phrase of verse nine interrupt the connection to verse ten?
Rav takes the declaration of sanctification as an interruption. The model codes two possible penalties as one and two. With the verses adjacent, the second classification applies just when the intervening words do not break the inference. -/
theorem interruption (breaksLink : Bool) :
    RavIsATannaAndDisputes.penalty true breaksLink = 2 ↔ breaksLink = false := by
  have first := (RavIsATannaAndDisputes.textualCase breaksLink).2
  cases breaksLink
  · decide
  · rw [first.mpr rfl]
    decide

/-! Lev.22.10 |  | Does inability to eat a food prevent its use for an eruv?
For an eruv, a food used to establish a shared Sabbath arrangement, the discussion considers whether somebody else can eat it. Hold fixed that the person making the arrangement cannot eat this food. Its fitness for others now decides this particular test. -/
theorem eruv (fitForOthers : Bool) :
    YourTerumaIsYours.eruvValid true fitForOthers = true ↔ fitForOthers = true := by
  obtain ⟨yes,no,_⟩ := (YourTerumaIsYours.textualCase fitForOthers).2
  cases fitForOthers
  · rw [no]
  · rw [yes]

/-! Lev.22.11 |  | Do the betrothal discussion and the argument about the wedding canopy use the same permission?
Both accounts consider the case of a woman betrothed to a priest. They distinguish the initial permission from the effect of a further decree. Applying the same decree in both accounts yields equivalent answers without settling the separate argument about the canopy. -/
theorem betrothal (decree : Bool) :
    BetrothedAndTerumah.eats true decree = true ↔
    CanopyAcquiresByAFortiori.eatsByTorah true decree = true := by
  refine Iff.trans (BetrothedAndTerumah.textualCase decree).2 ?_
  obtain ⟨yes,no,_⟩ := (CanopyAcquiresByAFortiori.consequence decree).2
  cases decree
  · exact ⟨fun _ => yes,fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => (no.symm.trans h).symm⟩

/-! Lev.22.11 |  | Which premises are needed for the proposed stronger inference?
The argument compares two means of establishing a marital relationship. It grants that money is effective despite lacking a food permission, then points to the permission associated with the canopy. Both premises are needed in this proposed comparison. -/
theorem canopy (permitsFood moneyEffective : Bool) :
    CanopyAcquiresByAFortiori.acquires permitsFood moneyEffective = true ↔
    (permitsFood = true ∧ moneyEffective = true) := by
  obtain ⟨yes,no,absent⟩ := (CanopyAcquiresByAFortiori.textualCase moneyEffective).2
  cases permitsFood
  · rw [absent]
    simp
  · cases moneyEffective
    · rw [no]
      decide
    · rw [yes]
      decide

/-! Lev.22.12 |  | In Rav’s reading is the classification of the partner alone sufficient?
The discussion considers an extension of the passage about a priest’s daughter. Under Rav’s reading the status of the partner and the occurrence of the union are separate premises. Omission of either defeats this specific argument for exclusion. -/
theorem partner (unfit unionOccurred : Bool) :
    ¬ PriestsDaughterAndTheStranger.disqualified unfit unionOccurred = true ↔
    (unfit = false ∨ unionOccurred = false) := by
  rw [(PriestsDaughterAndTheStranger.textualCase unfit unionOccurred).2]
  cases unfit <;> cases unionOccurred <;> decide

/-! Lev.22.12 Lev.22.13 |  | Why is an additional interpretation needed where marriage cannot take effect?
The discussion distinguishes what follows from the marriage clause alone from a separate derivation attributed to Rabbi Yishmael. In the case of the non-Jewish partner in the parallel discussion, the broader result is recovered exactly when that extra premise is admitted. These are the historical legal classifications used by the passages. -/
theorem additionalRule (extra : Bool) :
    (DisqualifiedByUnion.fromVerse false = false ∧
      (DisqualifiedByUnion.disqualifies false extra = true ↔
       GentileParamourAndTheWarning.disqualifies false true = true)) ↔ extra = true := by
  rw [(DisqualifiedByUnion.textualCase false).2.mpr rfl,
      (DisqualifiedByUnion.consequence extra).2,
      (GentileParamourAndTheWarning.consequence false).2]
  simp

/-! Lev.22.13 |  | Which of the two household tests remains open when there is no child?
The question concerns returning to the father’s house. The discussion tests the daughter’s status and whether a continuing bond to another household still intervenes. With the other conditions held fixed, both tests must be satisfied. -/
theorem household (daughter bond : Bool) :
    BondToTheYavamAndTheFetus.eats daughter bond = true ↔
    (daughter = true ∧ bond = false) := by
  cases bond
  · cases daughter
    · rw [(BondToTheYavamAndTheFetus.textualCase false).2]
      decide
    · decide
  · rw [(BondToTheYavamAndTheFetus.consequence daughter).2]
    simp

/-! Lev.22.13 |  | Can the child’s further classification change the meaning of having no child?
The interpretation takes the absence of offspring literally. In this model the bar arising from offspring applies regardless of a child’s separate eligibility. The second flag never substitutes for the first. -/
theorem offspring (child eligible : Bool) :
    UnfitOffspringAndTeruma.disqualifies child eligible = true ↔ child = true := by
  cases child
  · cases eligible <;> decide
  · rw [(UnfitOffspringAndTeruma.textualCase eligible).2]

/-! Lev.22.14 Deu.14.25 |  | Can a means of repayment rejected for the principal be accepted for the fifth?
The discussion compares the fifth with the principal in several settings, including teruma and second tithe. Under the rule treating them alike, a proposed means fails for the supplement exactly when it fails for the original obligation. -/
theorem fifth (principalValid : Bool) :
    FifthLikeThePrincipal.fifthValid principalValid true = false ↔ principalValid = false := by
  rw [(FifthLikeThePrincipal.consequence principalValid).2]

/-! Lev.22.15 |  | Why does the discussion extend the verse to anointing?
Drinking is already counted with eating. Mar Zutra uses the phrase to include anointing with the oil. Either use then meets the model’s test, with the same result if both occur. -/
theorem oil (drink anoint : Bool) :
    AnointingLikeDrinking.profanes drink anoint = true ↔
    (drink = true ∨ anoint = true) := by
  have rule := (AnointingLikeDrinking.textualCase drink anoint).2
  cases drink <;> cases anoint <;> simp_all

/-! Lev.22.9 Lev.22.16 |  | Can the argument about the giver replace the one about the eater?
The warning about causing guilt gives rise to two tests. The first concerns entrusting teruma to a priest described as ignorant of the requirements. The second concerns eating sacred food while impure. Comparing the two tests exposes the separate facts each needs. -/
theorem responsibility (gave ignorant ateImpure sacred : Bool) :
    (TerumaToTheIgnorantPriest.causesDeath gave ignorant = true ∧
     TerumaToTheIgnorantPriest.bringsGuilt ateImpure sacred = true) ↔
    (gave = true ∧ ignorant = true ∧ ateImpure = true ∧ sacred = true) := by
  rw [(TerumaToTheIgnorantPriest.textualCase gave ignorant).2,
      (TerumaToTheIgnorantPriest.consequence ateImpure sacred).2]
  simp only [and_assoc]

end Bible.SacredFood

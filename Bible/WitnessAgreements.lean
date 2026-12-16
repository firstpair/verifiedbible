import VerifiedTalmud.RefugeSignAtTheCrossroads
import VerifiedTalmud.BlindKillerAndExile
import VerifiedTalmud.BlindKillerAndTheForest
import VerifiedTalmud.StonerNotStoned
import VerifiedTalmud.NineIsraelitesAndOneFixedGentile
import VerifiedTalmud.RefugeThreeOutcomes
import VerifiedTalmud.FalsehoodInTheBodyOfTheTestimony
import VerifiedTalmud.TheTwoMenAreWitnesses
import VerifiedTalmud.YannaiStandsForJudgment
import VerifiedTalmud.ChoicestAmongYourBrothers
import VerifiedTalmud.ActionByDecreeOfTheMercifulOne
import VerifiedTalmud.BrotherhoodAndRemoval
import VerifiedTalmud.ConspiringWitnessesAndTheMajority
import VerifiedTalmud.FloggedOneDoesNotPayExceptWhereIncluded
import VerifiedTalmud.LashesAndPaymentForPlotters
import VerifiedTalmud.ProphetTurnedFalse
import VerifiedTalmud.ThreeSetsOfConspiringWitnesses
import VerifiedTalmud.VineyardPlanterReturnsFromWar
import VerifiedTalmud.WhoReturnsFromTheBattleLines
import VerifiedTalmud.AnotherManNotTheLevir
import VerifiedTalmud.VisibleFearConcession
import VerifiedTalmud.PermissionOrObligationToKeepSlaves
import VerifiedTalmud.TorahOnPlasterAndRepentance
import VerifiedTalmud.FigTreeCutBeforeItsTime

namespace Bible.WitnessAgreements
open Talmud

/-! Deu.19.3 |  | What does preparing the way mean for someone who has never traveled it?
In this reading a sign at the fork supplies the direction that a stranger lacks. The comparison holds prior knowledge fixed as absent. -/
theorem crossroads (s : Bool) : RefugeSignAtTheCrossroads.reachesRefuge s false = true ↔ s = true := by
  cases s
  · rw [RefugeSignAtTheCrossroads.consequence.2]
  · rw [(RefugeSignAtTheCrossroads.textualCase false).2]

/-! Deu.19.5 |  | What happens under the single restriction reading?
The discussion counts restrictive phrases. A single restriction excludes a blind person from exile in the case under discussion. -/
theorem restriction (b : Bool) : BlindKillerAndExile.exiled b 1 = true ↔ b = false :=
  (BlindKillerAndExile.textualCase b).2

/-! Deu.19.5 |  | Does Rabbi Yehuda’s forest reading agree with the single restriction?
Compare the forest argument with the first reading in the discussion of restrictive phrases. The two give matching results for either value of the blindness condition. -/
theorem forest (b : Bool) : BlindKillerAndTheForest.exiled Talmud.Catalog.«rabbi-yehudah-b-ilai» b = true ↔ BlindKillerAndExile.exiled b 1 = true := by
  refine Iff.trans ?_ (BlindKillerAndExile.textualCase b).2.symm
  obtain ⟨a,c⟩ := BlindKillerAndTheForest.textualCase.2
  cases b
  · exact ⟨fun _ => rfl, fun _ => c⟩
  · rw [a]
    decide

/-! Deu.19.5 |  | Does the rule of exile extend to the false witnesses?
The discussion distinguishes the person responsible for an accidental death from witnesses who plotted to have someone exiled. It excludes the latter from this particular sanction. -/
theorem exile (c : Bool) : StonerNotStoned.exiled c = true ↔ c = false :=
  (StonerNotStoned.consequence c).2

/-! Deu.19.11 |  | Why does a nine-to-one count fail to decide the fixed case?
The discussion compares the same numbers under two legal classifications. When the minority is fixed in place, the court treats the uncertainty as evenly divided. -/
theorem fixedCase (f : Bool) : NineIsraelitesAndOneFixedGentile.exempt 9 1 f = true ↔ f = true := by
  obtain ⟨a,b⟩ := NineIsraelitesAndOneFixedGentile.consequence.2
  cases f
  · rw [b]
  · rw [a]

/-! Deu.19.12 |  | How many outcomes does the discussion distinguish after flight?
Both cases begin with flight. Numbering the subsequent outcomes from zero gives three possibilities, with no fourth value below the bound. -/
theorem flight (v : Nat) : v < 3 ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  exact ⟨(RefugeThreeOutcomes.consequence v).2, by omega⟩

/-! Deu.19.16 Deu.19.18 |  | What distinguishes an alibi for the witnesses from a denial of the event?
A second pair can dispute the event or place the first witnesses elsewhere. In this test it is the claim about the witnesses’ own whereabouts that matters. -/
theorem elsewhere (a d : Bool) : FalsehoodInTheBodyOfTheTestimony.conspiring a d = true ↔ a = true := by
  cases a
  · rw [(FalsehoodInTheBodyOfTheTestimony.consequence d).2]
  · rw [(FalsehoodInTheBodyOfTheTestimony.textualCase d).2]

/-! Deu.19.17 |  | Why read the two men as witnesses?
The discussion observes that the litigants are named separately. With that premise fixed, the reference to two men supplies its remaining condition. -/
theorem twoMen (t : Bool) : TheTwoMenAreWitnesses.twoMenAreWitnesses true t = true ↔ t = true := by
  rw [(TheTwoMenAreWitnesses.textualCase t).2]

/-! Deu.19.17 |  | How narrowly does the discussion state the royal exception?
The story of Yannai leads to a distinction between kings of David’s house and other kings. The exception requires both royal status and absence of Davidic descent. -/
theorem king (k d : Bool) : YannaiStandsForJudgment.judged k d = false ↔ k = true ∧ d = false :=
  (YannaiStandsForJudgment.textualCase k d).2

/-! Deu.19.18 |  | Is calling someone a brother enough for testimony?
The comparison with eligibility for kingship distinguishes kinship from other qualifications. A brother can testify here unless a separate ground disqualifies him. -/
theorem brother (d : Bool) : ChoicestAmongYourBrothers.fitWitness true d = true ↔ d = false := by
  obtain ⟨a,b⟩ := (ChoicestAmongYourBrothers.consequence true).2
  cases d
  · rw [a]
    decide
  · rw [b]
    decide

/-! Deu.19.19 |  | How can spoken testimony count as a deed?
The discussion allows two grounds. The speech may involve an act, or Scripture may expressly treat the words as an act. The second ground explains the case of the witnesses. -/
theorem deed (d c : Bool) : ActionByDecreeOfTheMercifulOne.countsAsAction d c = true ↔ d = true ∨ c = true :=
  (ActionByDecreeOfTheMercifulOne.textualCase d c).2

/-! Deu.19.19 |  | When does an independent ground change the result?
The second ground makes a difference precisely when the first fails and the second succeeds. Other requirements remain fixed. -/
theorem independent (a b : Bool) : BrotherhoodAndRemoval.included a b ≠ a ↔ a = false ∧ b = true :=
  (BrotherhoodAndRemoval.textualCase a b).2

/-! Deu.19.19 |  | What assumption lets the court rely on the majority?
Assume the majority are healthy. The argument from the witnesses still needs permission to set the minority aside. -/
theorem majority (m : Bool) : ConspiringWitnessesAndTheMajority.followMajority m true = true ↔ m = true := by
  obtain ⟨a,b⟩ := (ConspiringWitnessesAndTheMajority.textualCase true).2
  cases m
  · rw [b]
  · rw [a]

/-! Deu.19.19 |  | Which payment rule applies to the witnesses?
Rabbi Ile’a reads the express provision for witnesses as an exception to the ordinary rule about combined penalties. Compare the witness case with the ordinary case. -/
theorem payment (w : Bool) : FloggedOneDoesNotPayExceptWhereIncluded.paysMoney true (FloggedOneDoesNotPayExceptWhereIncluded.included (if w then 0 else 2)) = true ↔ w = true := by
  obtain ⟨_,a,b⟩ := FloggedOneDoesNotPayExceptWhereIncluded.textualCase.2
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, b]
  · simp only [↓reduceIte, a]

/-! Deu.19.19 |  | Which opinion permits both penalties when payment is due?
The Sages treat payment as excluding the other penalty. Rabbi Meir allows both in this comparison. -/
theorem combined (m : Bool) : LashesAndPaymentForPlotters.floggedAndPays m true = true ↔ m = true := by
  obtain ⟨a,b⟩ := (LashesAndPaymentForPlotters.textualCase true).2
  cases m
  · rw [a]
    decide
  · rw [b]

/-! Deu.19.19 |  | What makes a speaker formerly truthful and now false?
The passage considers a prophet whose later speech departs from an earlier record. The comparison requires evidence about both times. -/
theorem change (f l : Bool) : ProphetTurnedFalse.trueThenFalse f l = true ↔ f = true ∧ l = false :=
  (ProphetTurnedFalse.textualCase f l).2

/-! Deu.19.19 |  | Does the status of the ox survive the loss of one testimony?
Three independent sets initially establish the status. If one is discredited, only two remain and the threshold fails. -/
theorem threePairs (r : Bool) : ThreeSetsOfConspiringWitnesses.forewarned 3 (if r then 1 else 0) = true ↔ r = false := by
  cases r
  · simp [ThreeSetsOfConspiringWitnesses.textualCase.2.2]
  · simp [ThreeSetsOfConspiringWitnesses.consequence.2.2.1]

/-! Deu.20.6 |  | Must the owner have planted the vineyard personally?
The discussion includes someone who acquired the vineyard another way. With personal planting excluded, acquisition supplies the claim to return home. -/
theorem planter (a : Bool) : VineyardPlanterReturnsFromWar.returns false a = true ↔ a = true := by
  rw [(VineyardPlanterReturnsFromWar.textualCase a).2]

/-! Deu.20.6 Deu.20.7 |  | Where is the threshold between four and five fruit trees?
The comparison counts fruit trees even when they belong to different species. Among the two counts considered here, only five satisfy the requirement. -/
theorem trees (f : Bool) : WhoReturnsFromTheBattleLines.returnsForTrees (if f then 5 else 4) = true ↔ f = true := by
  obtain ⟨a,b⟩ := WhoReturnsFromTheBattleLines.textualCase.2
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte, b]
  · simp only [↓reduceIte, a]

/-! Deu.20.7 |  | Who is the other man in the marriage argument?
The proposed proof of release depends on whether the term could refer to the brother of a deceased husband. That reading would defeat this proof. -/
theorem another (l : Bool) : AnotherManNotTheLevir.provesRelease l = true ↔ l = false :=
  (AnotherManNotTheLevir.textualCase l).2

/-! Deu.20.8 |  | Which case remains disputed?
The discussion agrees about manifest fear because of its effect on others. Its disagreement concerns fear without outward signs. -/
theorem fear (a : Bool) : VisibleFearConcession.disputed a = true ↔ a = false :=
  (VisibleFearConcession.consequence a).2

/-! Deu.20.16 |  | What would justify repeating a passage?
The debate over permission and obligation invokes an interpretive rule. Once repetition is established, the reading must supply a new point. -/
theorem repeated (n : Bool) : PermissionOrObligationToKeepSlaves.repeatedForNovelty true n = true ↔ n = true := by
  rw [(PermissionOrObligationToKeepSlaves.textualCase n).2.1]

/-! Deu.20.18 |  | Does the inscription leave room for repentance?
In Rabbi Shimon’s reading of the inscription the people can be received if they repent. The alternative reading rejects that possibility. -/
theorem repentance (r : Bool) : TorahOnPlasterAndRepentance.received true r = true ↔ r = true :=
  (TorahOnPlasterAndRepentance.textualCase r).2

/-! Deu.20.20 |  | What exception does Ravina discuss for a fruit tree?
Ravina compares the value of the wood with the fruit. Holding fruitfulness fixed isolates the economic condition in his exception. -/
theorem fig (w : Bool) : FigTreeCutBeforeItsTime.mayCut true w = true ↔ w = true := by
  rw [(FigTreeCutBeforeItsTime.textualCase w).2.1]

end Bible.WitnessAgreements

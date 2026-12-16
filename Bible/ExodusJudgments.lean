import VerifiedTalmud.CourtsActAsAgentsOnlyForCommonCases
import VerifiedTalmud.WomanEquatedWithManForPunishments
import VerifiedTalmud.WomenEqualForPunishmentsAndLaws
import VerifiedTalmud.HebrewSlaveTermAndDeduction
import VerifiedTalmud.FreedMaidservantAndChild
import VerifiedTalmud.MamzerSlaveFollowsTheFlaw
import VerifiedTalmud.MotherAndChildToMaster
import VerifiedTalmud.MaidservantLikeThePiercedSlave
import VerifiedTalmud.SellingDaughterOnlyAsMaid
import VerifiedTalmud.YohananPriorBondObjection
import VerifiedTalmud.NoMoneyRecipient
import VerifiedTalmud.StrikingWithoutAndHeDies
import VerifiedTalmud.LeviteExiledFromDistrictToDistrict
import VerifiedTalmud.TwoKillersAtOneInn
import VerifiedTalmud.FromMyAltarTheDailyOffering
import VerifiedTalmud.FistGivenToWitnesses
import VerifiedTalmud.UsufructSalesVoidForRabbiEliezer
import VerifiedTalmud.PursuerLimbOption
import VerifiedTalmud.ConspiringWitnessesAfterTheVerdict
import VerifiedTalmud.RabbiLifeForLifeMoney
import VerifiedTalmud.HealingWhereTheDamageIs
import VerifiedTalmud.PainBesideDamage
import VerifiedTalmud.PainPaidAlongsideDamage
import VerifiedTalmud.BenZomaOwnerClearOfTheOx
import VerifiedTalmud.BetrothalWithDungOfStonedOx
import VerifiedTalmud.StonedOxBenefit
import VerifiedTalmud.TheOwnerOfTheOxIsClear
import VerifiedTalmud.InnocuousOxInjuringPerson
import VerifiedTalmud.BondFixedAtTheVerdict
import VerifiedTalmud.OxKillsWithoutIntent
import VerifiedTalmud.OxThatDugPitsInTheCourtyard
import VerifiedTalmud.PitExcludesVesselsAndTheStone
import VerifiedTalmud.CarcassForWhomItBelongs
import VerifiedTalmud.OxAndDonkeyBothNeeded
import VerifiedTalmud.TenHandbreadthPitAndObstacles
import VerifiedTalmud.GoringOxesOfTwoHundred
import VerifiedTalmud.TiedOxThatBrokeOut

namespace Bible.ExodusJudgments
open Talmud

/-! Exo.21.1 | moses | When can a court act by delegation?
The opening of the ordinances leads to a question of judicial authority. In the imported account the local court must act as an agent and the dispute must belong to a common class. Either missing condition defeats this particular justification. -/
theorem agency (delegated common : Bool) :
    CourtsActAsAgentsOnlyForCommonCases.mayAct delegated common = true ↔
    (delegated = true ∧ common = true) := by
  cases common
  · rw [(CourtsActAsAgentsOnlyForCommonCases.consequence delegated).2.1]
    simp
  · rw [(CourtsActAsAgentsOnlyForCommonCases.textualCase delegated).2]
    simp

/-! Exo.21.1 Num.5.6 | moses | Can a reading about atonement settle a civil question on its own?
Numbers names both a man and a woman. One discussion objects to extending an atonement argument to commerce. Another supplies an independent source for civil law. Vary whether that source is available. The civil conclusion can be established despite the objection exactly when the independent source is present. -/
theorem civil (atonement independent : Bool) :
    (WomenEqualForPunishmentsAndLaws.covered false true (if independent then 1 else 0) = true ∧
      WomanEquatedWithManForPunishments.inferable atonement true = false) ↔
    independent = true := by
  rw [(WomanEquatedWithManForPunishments.consequence atonement).2]
  cases independent
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(WomenEqualForPunishmentsAndLaws.consequence false true).2.2]
    decide
  · simp only [↓reduceIte]
    rw [(WomenEqualForPunishmentsAndLaws.textualCase false).2.1]
    decide

/-! Exo.21.2 Exo.21.8 Lev.25.40 |  | How does early release differ from exhausting the redemption price?
For the example of sixty units over six years, two years of service leave forty. A Jubilee can release the worker at that point. At six years the ordinary term ends and the calculated balance vanishes. The two release rules therefore need separate tests. -/
theorem term (year : Nat) (checkpoint : year = 2 ∨ year = 6) :
    (HebrewSlaveTermAndDeduction.freed year true = true ∧
     0 < HebrewSlaveTermAndDeduction.redemption 60 year) ↔ year = 2 := by
  obtain ⟨_,_,early⟩ := HebrewSlaveTermAndDeduction.textualCase.2
  obtain ⟨part,full⟩ := HebrewSlaveTermAndDeduction.consequence.2
  rcases checkpoint with rfl | rfl
  · rw [early,part]
    decide
  · rw [full]
    decide

/-! Exo.21.4 |  | After the mother is freed, when do the two tests of the child’s status agree?
The verse is read as tying the child’s status to the mother’s. In a separate dispute an express reservation about the child may stand. Fix the case of a freed mother and ask when the reservation leaves the ordinary result unchanged. This describes the ancient legal categories. -/
theorem family (reservation : Bool) :
    FreedMaidservantAndChild.childFree true reservation =
    (!MotherAndChildToMaster.childToMaster false) ↔ reservation = false := by
  have h := (MotherAndChildToMaster.textualCase false).2.mpr rfl
  obtain ⟨free,kept⟩ := (FreedMaidservantAndChild.textualCase true).2
  rw [h]
  cases reservation
  · rw [free]
    decide
  · rw [kept]
    decide

/-! Exo.21.4 |  | When do the readings differ over adding a paternal designation?
The dispute concerns whether an additional legal designation follows the father in the case described. Fix the paternal condition that raises the dispute. Rabbi Eliezer includes it and the opposing reading excludes it. The flag selects a historical opinion. -/
theorem descent (eliezer : Bool) :
    MamzerSlaveFollowsTheFlaw.mamzerSlave eliezer true = true ↔ eliezer = true := by
  obtain ⟨no,yes⟩ := MamzerSlaveFollowsTheFlaw.consequence.2
  cases eliezer
  · rw [no]
  · rw [yes]

/-! Exo.21.5 Exo.21.6 Deu.15.17 |  | Which service continues to an heir in the three cases compared?
Deuteronomy’s reference to the maidservant is compared with the person who chose continued service. In the model both are exceptions to service for an heir. The flags distinguish three mutually exclusive cases. -/
theorem succession (pierced maid : Bool) (distinct : ¬ (pierced = true ∧ maid = true)) :
    MaidservantLikeThePiercedSlave.servesHeir pierced maid = true ↔
    (pierced = false ∧ maid = false) := by
  obtain ⟨m,p,o⟩ := MaidservantLikeThePiercedSlave.textualCase.2
  cases pierced <;> cases maid
  · rw [o]
    decide
  · rw [m]
    decide
  · rw [p]
    decide
  · exact False.elim (distinct ⟨rfl,rfl⟩)

/-! Exo.21.7 Exo.21.8 |  | Can an express allowance answer the objection to a condition?
One reading of the verse permits an arrangement limited to service. Hold fixed the objection that a stipulation would otherwise contradict the rule. The disputed allowance now decides whether the stipulation survives that objection. -/
theorem condition (allowance : Bool) :
    SellingDaughterOnlyAsMaid.stipulationHolds allowance true = true ↔ allowance = true := by
  obtain ⟨yes,no⟩ := (SellingDaughterOnlyAsMaid.textualCase true).2
  cases allowance
  · rw [no]
  · rw [yes]

/-! Exo.21.10 |  | What prevents a monetary precedent from transferring?
The objection concerns a prior relationship in the proposed precedent. Grant the monetary premise and ask what else could make the proposed inference fail. Within this comparison the earlier bond is decisive. -/
theorem bond (prior : Bool) :
    YohananPriorBondObjection.proposedInference true prior = true ↔ prior = false := by
  have neg := not_congr (YohananPriorBondObjection.textualCase prior).2
  cases prior <;> simp only [Bool.not_eq_false, Bool.not_eq_true] at neg ⊢ <;> simp_all

/-! Exo.21.11 |  | Which recipient does the negative phrase exclude?
Rav’s gloss retains the nouns for money and master while changing the negation and the demonstrative. Compare the final words in the two clauses. The positive clause points to another recipient and the negative one to this recipient. -/
theorem recipient (other : Bool) :
    (NoMoneyRecipient.gloss Catalog.«rav-yehudah-b-yechezkel» Catalog.«rav» other).getLast? =
      some "אחר" ↔ other = true := by
  obtain ⟨thisOne,another⟩ := NoMoneyRecipient.contrast
  cases other
  · rw [thisOne]
    decide
  · rw [another]
    decide

/-! Exo.21.12 Num.35.21 |  | What does the added statement of death contribute?
The comparison distinguishes a report of a blow from the further report that death followed. Hold the blow fixed and test the effect of adding those words. The formal result concerns what is stated, without inferring the outcome from the blow alone. -/
theorem wording (added : Bool) :
    StrikingWithoutAndHeDies.deathMeant added true = true ↔ added = true := by
  cases added
  · rw [(StrikingWithoutAndHeDies.consequence true).2]
  · decide

/-! Exo.21.13 Num.35.28 |  | When is the unit of relocation a city?
The discussion distinguishes a Levite from another Israelite and a case inside a refuge city from one outside. Read all four combinations. Two require a move between cities, while the others use a neighbourhood or district. -/
theorem refuge (levite inside : Bool) :
    LeviteExiledFromDistrictToDistrict.exileUnit levite inside = "city" ↔ levite = inside := by
  obtain ⟨a,b⟩ := LeviteExiledFromDistrictToDistrict.textualCase.2
  obtain ⟨c,d⟩ := LeviteExiledFromDistrictToDistrict.consequence.2
  cases levite <;> cases inside
  · rw [d]
    decide
  · rw [a]
    decide
  · rw [c]
    decide
  · rw [b]
    decide

/-! Exo.21.13 1Sa.24.14 | david | Which outcome in the story of the inn corresponds to intent?
The exposition brings the older proverb in Samuel into a story about two previously unwitnessed deaths. The model assigns exile to the accidental case. Its other outcome is complementary, so the second classification can be recovered from the first. -/
theorem inn (intent : Bool) :
    TwoKillersAtOneInn.executed intent = true ↔ intent = true := by
  obtain ⟨complement,exile⟩ := (TwoKillersAtOneInn.consequence intent).2
  rw [complement]
  cases intent <;> simp_all

/-! Exo.21.14 |  | Which assumptions would the festival inference require?
The discussion questions an inference about offerings from the words concerning the altar. Allowing private offerings on the festival defeats it. Restricting the altar reference to the daily offering also defeats it. Both objections must be absent in this model. -/
theorem altar (privateAllowed dailyOnly : Bool) :
    FromMyAltarTheDailyOffering.inferenceStands privateAllowed dailyOnly = true ↔
    (privateAllowed = false ∧ dailyOnly = false) := by
  cases privateAllowed
  · cases dailyOnly
    · decide
    · rw [(FromMyAltarTheDailyOffering.consequence false).2]
      decide
  · rw [(FromMyAltarTheDailyOffering.textualCase dailyOnly).2]
    simp

/-! Exo.21.18 |  | In which case do the two evidentiary standards disagree?
The dispute concerns whether an object seen by witnesses must also be available to the court. The stricter standard implies the other. They separate exactly when the witnesses have seen it and the court cannot examine it. -/
theorem evidence (court witnesses : Bool) :
    FistGivenToWitnesses.timniJudges court witnesses ≠
    FistGivenToWitnesses.akivaJudges court witnesses ↔
    (court = false ∧ witnesses = true) := by
  have strict := (FistGivenToWitnesses.textualCase court witnesses).2
  obtain ⟨transfer,seen,absent⟩ := (FistGivenToWitnesses.consequence court witnesses).2
  cases court <;> cases witnesses
  · decide
  · rw [seen,absent]
    decide
  · decide
  · have h := strict.mpr ⟨rfl,rfl⟩
    rw [transfer h,h]
    decide

/-! Exo.21.21 |  | What changes when the right to the produce is transferred?
The passage is read as requiring exclusive ownership. Assume the underlying title is retained and only the right to the produce may have been sold. Under that reading the sale removes the exclusivity on which the argument depends. -/
theorem produce (sold : Bool) :
    UsufructSalesVoidForRabbiEliezer.exclusivelyHis true (!sold) = true ↔ sold = false := by
  rw [(UsufructSalesVoidForRabbiEliezer.textualCase (!sold)).2]
  cases sold <;> decide

/-! Exo.21.22 Exo.21.23 |  | When would the rejected interpretation leave no case of liability?
The passage contrasts two opinions on a legal exception. One eliminates liability in every case in the model. For the other, liability turns on whether a lesser intervention would have sufficed. Compare their scope under the same assumption. -/
theorem exceptionScope (lesser : Bool) :
    PursuerLimbOption.liable lesser false ≠ PursuerLimbOption.liable lesser true ↔
    lesser = true := by
  rw [(PursuerLimbOption.consequence lesser).2]
  refine Iff.trans ?_ (PursuerLimbOption.textualCase lesser).2
  cases PursuerLimbOption.liable lesser false <;> decide

/-! Exo.21.23 Deu.19.19 |  | How does the verdict change the witness dispute?
The comparison of the two passages concerns when a judicial consequence applies to false witnesses. Hold fixed that the intended victim is alive. In that interval the views diverge exactly once a verdict exists. -/
theorem verdict (decided : Bool) :
    ConspiringWitnessesAfterTheVerdict.executedSages decided true ≠
    ConspiringWitnessesAfterTheVerdict.executedSadducees decided false ↔ decided = true := by
  rw [(ConspiringWitnessesAfterTheVerdict.textualCase decided).2]
  obtain ⟨after,before⟩ := (ConspiringWitnessesAfterTheVerdict.consequence true).2
  cases decided
  · rw [before]
    decide
  · rw [after]
    decide

/-! Exo.21.22 Exo.21.23 |  | What work does the comparison of the two uses of giving do?
Rabbi’s argument reads the second giving by analogy to the monetary award in the preceding clause. With the first clause taken as monetary, the proposed bridge succeeds precisely if the shared wording is admitted. -/
theorem giving (sharedWord : Bool) :
    RabbiLifeForLifeMoney.learnsMoney sharedWord true = true ↔ sharedWord = true := by
  obtain ⟨yes,no⟩ := (RabbiLifeForLifeMoney.consequence true).2
  cases sharedWord
  · rw [no]
  · rw [yes]

/-! Exo.21.19 Exo.21.24 Exo.21.36 |  | When does the comparison with the ox change the compensation figure?
The monetary reading invokes the restoration of value in the ox case. In the imported comparison, one route returns the assessed value and the other returns zero. A positive assessment is precisely what makes the two figures distinguishable. -/
theorem assessed (value : Nat) :
    HealingWhereTheDamageIs.compensation true value ≠
      HealingWhereTheDamageIs.compensation false value ↔ 0 < value := by
  obtain ⟨amount,zero⟩ := (HealingWhereTheDamageIs.consequence value).2
  rw [amount,zero]
  omega

/-! Exo.21.25 |  | How can two accounts of compensation agree on a separate payment for pain?
Both passages count categories of payment. Compare the count with both damage and pain against the count for damage alone. The extra category is present exactly when the second account also includes pain. No monetary amount is fixed by the count. -/
theorem pain (included : Bool) :
    PainBesideDamage.payments true true = PainPaidAlongsideDamage.payments true included ↔
    included = true := by
  obtain ⟨both,one⟩ := PainPaidAlongsideDamage.textualCase.2
  rw [PainBesideDamage.textualCase.2]
  cases included
  · rw [one]
    decide
  · rw [both]
    decide

/-! Exo.21.28 |  | When is the owner excluded from benefit?
Ben Zoma reads the phrase about the owner as excluding benefit after the verdict. The earlier slaughter case is treated separately. To lose the benefit under this account the verdict must have been given and that earlier exception must be absent. -/
theorem benefit (verdictGiven earlier : Bool) :
    BenZomaOwnerClearOfTheOx.ownerMayBenefit verdictGiven earlier = false ↔
    (verdictGiven = true ∧ earlier = false) := by
  cases verdictGiven
  · rw [(BenZomaOwnerClearOfTheOx.consequence earlier).2]
    simp
  · obtain ⟨early,late⟩ := (BenZomaOwnerClearOfTheOx.textualCase true).2
    cases earlier
    · rw [late]
      decide
    · rw [early]
      decide

/-! Exo.21.28 |  | Can the ban on flesh be extended to every by-product?
The case compares dung from the condemned ox with dung from animals associated with idolatry. Only in the first case does the restriction to flesh support the proposed betrothal. The two conditions keep the distinct legal sources apart. -/
theorem byproduct (idolatry fleshOnly : Bool) :
    BetrothalWithDungOfStonedOx.betrothalValid idolatry fleshOnly = true ↔
    (idolatry = false ∧ fleshOnly = true) := by
  obtain ⟨yes,no⟩ := (BetrothalWithDungOfStonedOx.textualCase fleshOnly).2
  cases idolatry
  · cases fleshOnly
    · rw [BetrothalWithDungOfStonedOx.consequence.2]
      decide
    · rw [yes]
      decide
  · rw [no]
    simp

/-! Exo.21.28 |  | Do the two readings agree on eating and on other benefits after the verdict?
One discussion classifies uses, while another supplies a timing condition. Fix the latter to the post-verdict case it addresses. The same prohibition is recovered in either direction, including the case in which neither use is proposed. -/
theorem uses (eat gain : Bool) :
    StonedOxBenefit.prohibited eat gain = true ↔
    TheOwnerOfTheOxIsClear.oxForbidden eat gain true = true := by
  have rule := (StonedOxBenefit.consequence eat gain).2.2
  cases eat
  · cases gain
    · have no := rule.mpr ⟨rfl,rfl⟩
      rw [no]
      decide
    · rw [(StonedOxBenefit.consequence false true).2.1,
          (TheOwnerOfTheOxIsClear.consequence false).2]
  · rw [(StonedOxBenefit.textualCase gain).2,
        (TheOwnerOfTheOxIsClear.textualCase true gain).2.1]

/-! Exo.21.31 |  | Which case separates the two payment scales for injury?
The comparison counts halves of the assessed damage. Rabbi Akiva assigns two halves. The other opinion assigns one for the animal without a prior warning and two after warning. Thus a warning brings the amounts into agreement. -/
theorem halves (warned : Bool) :
    InnocuousOxInjuringPerson.share warned true =
    InnocuousOxInjuringPerson.share warned false ↔ warned = true := by
  rw [(InnocuousOxInjuringPerson.textualCase warned).2]
  cases warned
  · rw [(InnocuousOxInjuringPerson.consequence false).2.mpr rfl]
    decide
  · decide

/-! Exo.21.32 |  | What would change if payment alone created the right?
The thirty-shekel case is used to question a reading of the future tense. Compare a right arising on verdict or payment with a hypothetical rule waiting for payment alone. The difference appears between judgment and payment. -/
theorem acquisition (judged paid : Bool) :
    BondFixedAtTheVerdict.ownerAcquires judged paid ≠ paid ↔
    (judged = true ∧ paid = false) := by
  obtain ⟨given,neither⟩ := (BondFixedAtTheVerdict.textualCase judged).2
  cases paid
  · cases judged
    · rw [neither]
      decide
    · decide
  · rw [given]
    simp

/-! Exo.21.32 |  | Which legal condition changes the thirty-shekel result?
The discussion tests a connection between the judgment on the ox and a fixed payment. In that interpretation the two outcomes are zero and thirty. The equivalence is confined to this proposed connection. -/
theorem fixedSum (judgment : Bool) :
    OxKillsWithoutIntent.owes judgment 30 = 30 ↔ judgment = true := by
  obtain ⟨yes,no⟩ := OxKillsWithoutIntent.textualCase.2
  cases judgment
  · rw [no]
    decide
  · rw [yes]
    decide

/-! Exo.21.33 |  | Can responsibility for the courtyard and responsibility for the pit fall on different people?
Rava distinguishes damage to a courtyard from later harm caused by the pit. Suppose the ox entered without leave and damaged the yard. If the landholder could fill the pit, the second attribution turns on whether it was filled. -/
theorem courtyard (filled : Bool) :
    (OxThatDugPitsInTheCourtyard.oxOwnerLiable true true = true ∧
     OxThatDugPitsInTheCourtyard.countsAsDigger true filled = true) ↔ filled = false := by
  rw [(OxThatDugPitsInTheCourtyard.textualCase true true).2.1]
  obtain ⟨openPit,closedPit,_⟩ := (OxThatDugPitsInTheCourtyard.consequence false).2
  cases filled
  · rw [openPit]
    decide
  · rw [closedPit]
    decide

/-! Exo.21.33 |  | What is the scope of the objection about animals and vessels?
The interpreter distinguishes the animal from the vessels it carried. In the imported objection the first flag admits the animal case and the second marks inclusion of the vessels. Either dropping the animal or admitting the vessels defeats this particular formulation. -/
theorem vessels (animal vesselsIncluded : Bool) :
    ¬ PitExcludesVesselsAndTheStone.pitObjection Catalog.«rav-hoshaya» animal vesselsIncluded = true ↔
    (animal = false ∨ vesselsIncluded = true) := by
  rw [(PitExcludesVesselsAndTheStone.textualCase animal vesselsIncluded).2]
  cases animal <;> cases vesselsIncluded <;> decide

/-! Exo.21.34 |  | Does the carcass clause decide liability or only allocation?
Rava’s reading makes entitlement to the carcass a condition of liability. The alternative reading uses the clause to allocate the remains. A disqualified consecrated animal with no such entitlement separates the two readings. -/
theorem carcass (excluded : Bool) :
    CarcassForWhomItBelongs.liable (CarcassForWhomItBelongs.carcassHis excluded) true ≠
    CarcassForWhomItBelongs.liable (CarcassForWhomItBelongs.carcassHis excluded) false ↔
    excluded = true := by
  obtain ⟨none,ordinary⟩ := CarcassForWhomItBelongs.textualCase.2
  cases excluded
  · rw [ordinary]
    decide
  · rw [none]
    change false ≠ CarcassForWhomItBelongs.liable false false ↔ true = true
    rw [CarcassForWhomItBelongs.consequence.2.1]
    decide

/-! Exo.21.33 Exo.21.34 |  | How far does the animal comparison extend?
The passage names an ox and a donkey. The discussion asks what remains outside its enlarged class once birds are included as well. In its two-category model both flags must be absent for the case to fall outside. -/
theorem species (animal bird : Bool) :
    ¬ OxAndDonkeyBothNeeded.pitLiable animal bird = true ↔
    (animal = false ∧ bird = false) := by
  rw [(OxAndDonkeyBothNeeded.consequence animal bird).2]
  cases animal <;> cases bird <;> decide

/-! Exo.21.34 |  | Where does the depth example distinguish damage from death?
The imported illustration compares nine and ten handbreadths. At nine it assigns liability for damage alone. At ten it assigns liability for both outcomes. This is a threshold in the legal model. -/
theorem depth (n : Nat) (exampleDepth : n = 9 ∨ n = 10) :
    (TenHandbreadthPitAndObstacles.pitLiable n false = true ∧
     TenHandbreadthPitAndObstacles.pitLiable n true = false) ↔ n = 9 := by
  obtain ⟨ten,nine,damage⟩ := TenHandbreadthPitAndObstacles.textualCase.2
  rcases exampleDepth with rfl | rfl
  · rw [damage,nine]
    decide
  · rw [ten]
    decide

/-! Exo.21.35 |  | Which award both equals the computed share and exhausts the proceeds?
In Rabbi Meir’s example the live animal is worth two hundred and the carcass contributes nothing. Compare the computed payment to the independent requirement that two identical awards account for the whole sum. -/
theorem split (award : Nat) :
    award = GoringOxesOfTwoHundred.share 200 2 ↔
    award + award = GoringOxesOfTwoHundred.divided 200 0 := by
  rw [GoringOxesOfTwoHundred.textualCase.2, (GoringOxesOfTwoHundred.consequence 0).2 rfl]
  omega

/-! Exo.21.36 |  | When do both opinions assign liability after an ox breaks free?
For the precautions assumed in the discussion the first opinion always assigns liability. Rabbi Yehuda distinguishes the animal whose owner had received a warning. The intersection of the two rulings singles out the case without warning. -/
theorem warning (warned : Bool) :
    (TiedOxThatBrokeOut.liable true warned = true ∧
     TiedOxThatBrokeOut.liable false warned = true) ↔ warned = false := by
  rw [(TiedOxThatBrokeOut.textualCase warned).2, (TiedOxThatBrokeOut.consequence warned).2]
  simp

end Bible.ExodusJudgments

import VerifiedTalmud.BlemishPermittedInBirds
import VerifiedTalmud.BlemishedConsecrationUnderRava
import VerifiedTalmud.SplitAndBroken
import VerifiedTalmud.BlemishedGiftOnlyForUpkeep
import VerifiedTalmud.CastratingADogInYourLand
import VerifiedTalmud.CastratingAfterCastrating
import VerifiedTalmud.HoursDisqualifyOfferings
import VerifiedTalmud.JaundiceCureAndSterility
import VerifiedTalmud.CorruptionMeansLewdnessAndIdolatry
import VerifiedTalmud.CorruptionMeansLicentiousnessOrIdolatry
import VerifiedTalmud.GentileOfferingBlemishes
import VerifiedTalmud.RejectedAnimalsAndTheTemporaryBlemish
import VerifiedTalmud.DayOldOxIsCalledAnOx
import VerifiedTalmud.ExclusionsFromTheTithePen
import VerifiedTalmud.ResemblingAHybrid
import VerifiedTalmud.SehExcludesDiverseKinds
import VerifiedTalmud.TenForSanctityFromAmongAndCongregation
import VerifiedTalmud.YohananAndTheScopeOfTheDecisionAtLod

namespace Bible.Offerings
open Talmud

/-! Lev.22.19 Lev.22.20 |  | What limit does the discussion place on the rule about blemishes?
The passage names cattle, sheep and goats in the context of the offering. The comparison distinguishes birds. In this two-class model a bird falls outside the particular blemish test. Other conditions of acceptance are left open. -/
theorem birds (bird : Bool) :
    ¬ BlemishPermittedInBirds.blemishDisqualifies bird = true ↔ bird = true := by
  rw [(BlemishPermittedInBirds.textualCase bird).2]
  cases bird <;> decide

/-! Lev.22.20 Lev.22.23 |  | Can a dedication take effect without securing acceptance at the altar?
Rava’s discussion distinguishes the legal effect of a dedication from acceptance for a vow. The discussion of voluntary gifts distinguishes the altar from support for the sanctuary. Hold the proposed altar destination fixed. The two results diverge when a verse establishes that the dedication takes effect despite the prohibition. -/
theorem destination (authority upkeep : Bool) :
    (BlemishedConsecrationUnderRava.ravaEffective true authority = true ∧
     BlemishedGiftOnlyForUpkeep.mayConsecrateBlemished true upkeep = false) ↔
    authority = true := by
  rw [(BlemishedConsecrationUnderRava.textualCase authority).2,
    (BlemishedGiftOnlyForUpkeep.textualCase upkeep).2]
  simp

/-! Lev.22.22 |  | In what order does Abaye compare the two Hebrew terms?
The discussion puts the pair of scriptural terms into reverse order when drawing its analogy. Reversing a proposed reading a second time recovers the original pair. This order concerns the Hebrew quotation preserved in the discussion. -/
theorem reversed (proposal : List String) :
    proposal = SplitAndBroken.inference Catalog.«abaye» ↔
    proposal.reverse = SplitAndBroken.scriptural Catalog.«abaye» := by
  rw [SplitAndBroken.reverse.2]
  constructor
  · intro h
    rw [h,List.reverse_reverse]
  · intro h
    rw [← h,List.reverse_reverse]

/-! Lev.22.24 |  | What changes when the words about the land extend the scope?
Ben Zoma takes the closing words to reach beyond animals eligible for the altar. Fix an animal outside that class and compare the wider reading with the one confined to altar eligibility. Only the wider reading reaches this case. -/
theorem scope (wide : Bool) :
    CastratingADogInYourLand.castrationForbidden false wide = true ↔ wide = true := by
  obtain ⟨broad,narrow⟩ := (CastratingADogInYourLand.textualCase false).2
  cases wide
  · rw [narrow]
  · rw [broad]

/-! Lev.22.24 Lev.6.17 |  | What is the logical force of listing separate categories?
Two discussions count the four entries of the list separately. The comparison with leavening also asks whether a prior act erases a later one from consideration. The model preserves the later assessment in either order and the two counts agree. -/
theorem entries (count : Nat) (act prior : Bool) :
    (count = CastratingAfterCastrating.castrationKinds 1 1 1 1 ∧
     CastratingAfterCastrating.liableAfterAnother act prior =
       CastratingAfterCastrating.liableAfterAnother act false) ↔
    count = 1 + 1 + 1 + 1 := by
  have four := (CastratingAfterCastrating.consequence 1 1 1 1).2 rfl rfl rfl rfl
  have sum := (HoursDisqualifyOfferings.consequence 1 1 1 1).2 rfl rfl rfl rfl
  rw [four, sum, (CastratingAfterCastrating.textualCase act prior).2]
  simp

/-! Lev.22.24 |  | How does the objection about an unintended consequence turn on intention?
The discussion of a treatment considers whether the cited prohibition reaches an unintended effect. In the proposed reply, when the effect is present, absence of intent excludes this particular ground. The formalization records that reply in the historical dispute. -/
theorem purpose (intended : Bool) :
    ¬ JaundiceCureAndSterility.forbiddenSterilizing true intended = true ↔
    intended = false := by
  rw [(JaundiceCureAndSterility.consequence intended).2]
  cases intended <;> decide

/-! Gen.6.12 Lev.22.25 |  | Do the two discussions give the same scope to the word corruption?
The school of Rabbi Yishmael compares uses of the term. Both discussions take either of two categories as sufficient. The equivalence compares the classifications even when both descriptions hold and when neither does. -/
theorem corruption (misconduct idolatry : Bool) :
    CorruptionMeansLewdnessAndIdolatry.schoolReading Catalog.«rabbi-yishmael-b-elisha»
      misconduct idolatry = true ↔
    CorruptionMeansLicentiousnessOrIdolatry.corruption misconduct idolatry = true := by
  refine Iff.trans (CorruptionMeansLewdnessAndIdolatry.textualCase misconduct idolatry).2 ?_
  obtain ⟨first,second,none⟩ := (CorruptionMeansLicentiousnessOrIdolatry.consequence misconduct idolatry).2
  cases misconduct
  · cases idolatry
    · rw [none]
      decide
    · rw [second]
      decide
  · rw [first]
    simp

/-! Lev.22.25 |  | Do both applications require the offering to fall within the blemish rule?
The arguments compare an offering and a heifer. Each uses two tests, whether a blemish disqualifies in that class and whether the case falls under the reading of corruption. Neither test on its own settles the outcome. -/
theorem disqualification (covered corruptionCase : Bool) :
    CorruptionMeansLewdnessAndIdolatry.disqualified covered corruptionCase = true ↔
    CorruptionMeansLicentiousnessOrIdolatry.heiferUnfit covered corruptionCase = true := by
  refine Iff.trans (CorruptionMeansLewdnessAndIdolatry.consequence covered corruptionCase).2 ?_
  obtain ⟨both,outside,absent⟩ := (CorruptionMeansLicentiousnessOrIdolatry.textualCase covered corruptionCase).2
  cases covered
  · rw [outside]
    simp
  · cases corruptionCase
    · rw [absent]
      decide
    · rw [both]
      decide

/-! Lev.22.25 |  | Which foreign offering tests whether the wider rule applies?
The discussion contrasts an exclusion already granted with a case involving a different blemish. Fix that second blemish. Acceptance then requires both the absence of the first exclusion and the absence of the wider application of the verse. -/
theorem foreignGift (missing widerRule : Bool) :
    GentileOfferingBlemishes.accepted missing true widerRule = true ↔
    (missing = false ∧ widerRule = false) := by
  cases missing
  · rw [(GentileOfferingBlemishes.consequence widerRule).2]
    simp
  · rw [(GentileOfferingBlemishes.textualCase true widerRule).2]
    simp

/-! Lev.22.25 |  | Where do the opinions about a previously rejected offering agree?
Rav takes a temporary blemish as evidence that rejection of a living animal need not be final. A narrower opinion admits only the temporary case. The opinions therefore coincide in the very example that grounds Rav’s wider inference. -/
theorem returnCase (temporary : Bool) :
    RejectedAnimalsAndTheTemporaryBlemish.acceptableAfterRejection true temporary =
      RejectedAnimalsAndTheTemporaryBlemish.acceptableAfterRejection false temporary ↔
    temporary = true := by
  rw [(RejectedAnimalsAndTheTemporaryBlemish.textualCase temporary).2,
      (RejectedAnimalsAndTheTemporaryBlemish.consequence temporary).2]
  exact eq_comm

/-! Lev.22.27 Gen.31.38 | israel laban | Why does the name of a newborn animal matter to a property dispute?
Rava appeals to the name used at birth. The Genesis passage supplies a second instance of animal terminology. If the adult name already applies at birth, the model needs a physical change. Otherwise a change of name supplies a separate route. -/
theorem nameChange (sameName physicalChange : Bool) :
    DayOldOxIsCalledAnOx.thiefAcquires sameName physicalChange = true ↔
    (sameName = false ∨ physicalChange = true) := by
  cases sameName
  · rw [(DayOldOxIsCalledAnOx.textualCase physicalChange).2]
    simp
  · rw [(DayOldOxIsCalledAnOx.consequence physicalChange).2]
    simp

/-! Lev.22.27 |  | How many exclusions are carried over and how many arise from the tithe itself?
The discussion carries five categories from offerings to the tithe and then adds one from the tithe passage. A proposed total agrees with the count of six exactly when it exceeds the inherited count by one. Each category is counted once. -/
theorem categories (total : Nat) :
    total = (1 + 1 + 1 + 1 + 1) + 1 ↔ total = 6 := by
  have inherited := (ExclusionsFromTheTithePen.textualCase 1 1 1 1 1).2 rfl rfl rfl rfl rfl
  have full := (ExclusionsFromTheTithePen.consequence 5).2 inherited
  exact ⟨fun h => h.trans full,fun h => h.trans full.symm⟩

/-! Lev.22.27 Num.18.17 |  | Why distinguish resemblance from actual mixed parentage?
The firstborn discussion considers a ewe whose offspring resembles a goat even though both parents are sheep. In the comparison of offerings this requires a separate exclusion beside actual mixed parentage. The second category is tested by appearance in the example. -/
theorem resemblance (goatLike : Bool) :
    (ResemblingAHybrid.treatedAsHybrid true goatLike = true ∧
     SehExcludesDiverseKinds.exclusionsNeeded true true = 2) ↔ goatLike = true := by
  rw [(ResemblingAHybrid.textualCase goatLike).2,SehExcludesDiverseKinds.textualCase.2]
  simp

/-! Lev.22.32 Num.16.21 Num.13.3 Deu.1.23 Num.14.6 Num.14.27 | joshua caleb | How does the comparison of congregations yield ten?
The discussion links the words for being among a people and for a congregation. It counts twelve scouts and removes Joshua and Caleb. Taking that remainder as the minimum gives the same public recitation test as the imported rule, for any proposed group size. -/
theorem congregation (size : Nat) :
    TenForSanctityFromAmongAndCongregation.saysKedusha size = true ↔
    12 - 2 ≤ size := by
  have count := (TenForSanctityFromAmongAndCongregation.consequence 12 2).2 rfl rfl
  rw [count]
  exact decide_eq_true_iff

/-! Lev.22.32 Lev.18.5 |  | Where does the distinction between a public and a private case change the decision?
The discussion sets the charge to sanctify the name among Israel beside the instruction to live by the commandments. Compare the council’s rule with a proposal changing the first exception only. They agree for a public act, when the first exception is absent, or when either remaining exception independently applies. -/
theorem publicCase (idolatry relations bloodshed publicAct : Bool) :
    YohananAndTheScopeOfTheDecisionAtLod.council idolatry relations bloodshed =
      YohananAndTheScopeOfTheDecisionAtLod.exceptionTest publicAct idolatry relations bloodshed ↔
    (publicAct = true ∨ idolatry = false ∨ relations = true ∨ bloodshed = true) := by
  have diff := (YohananAndTheScopeOfTheDecisionAtLod.textualCase idolatry relations bloodshed publicAct).2
  refine Iff.trans ⟨fun h x => diff.mpr x h, fun h => Classical.byContradiction (fun ne => h (diff.mp ne))⟩ ?_
  cases idolatry <;> cases relations <;> cases bloodshed <;> cases publicAct <;> decide

end Bible.Offerings

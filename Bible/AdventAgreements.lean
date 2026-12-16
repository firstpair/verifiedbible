import VerifiedTalmud.RequestsAfterThePrayer
import VerifiedTalmud.HornAndFlask
import VerifiedTalmud.FirstbornInTheWilderness
import VerifiedTalmud.BirthFromPlaceOfSeed
import VerifiedTalmud.BirthImpurityAndTeruma
import VerifiedTalmud.BothEmittedAtOnce
import VerifiedTalmud.CaesareanBirthOffering
import VerifiedTalmud.ShapelessBodyAndTwoSpines
import VerifiedTalmud.CircumcisionCutsThroughLeprosy
import VerifiedTalmud.RabbiEliezerOnTheEighthDay
import VerifiedTalmud.SearchAtTheSixthHourOrInTheMorning
import VerifiedTalmud.BirthAccessStages
import VerifiedTalmud.ImpureEnteringByTheRoofsIsExempt
import VerifiedTalmud.TempleLikenedToSacredFood
import VerifiedTalmud.FirstbornEatenWithinItsOwnYear
import VerifiedTalmud.SunsetComesOfItself
import VerifiedTalmud.AtonementAndMorningSanctification
import VerifiedTalmud.GarmentsAndAtonement
import VerifiedTalmud.ThreeStagesOfPurity

namespace Bible.AdventAgreements
open Talmud

/-! 1Sa.1.13 1Sa.1.15 | hannah | Does inaudibility exclude prayer in Hannah’s case?
Hannah explains what Eli has seen. In the imported two-mode model the flag for her manner of prayer marks exactly the silent case. Add moving lips as a separate observation. The equivalence applies within that model and cannot identify the intentions of every silent speaker. -/
theorem lips (moving asHannah : Bool) :
    (moving = true ∧ RequestsAfterThePrayer.audible asHannah = false) ↔
    (moving = true ∧ asHannah = true) := by
  rw [(RequestsAfterThePrayer.textualCase asHannah).2]

/-! 1Sa.2.1 1Sa.16.13 1Ki.1.39 1Sa.10.1 2Ki.9.1 | hannah david solomon saul jehu | Which two anointings belong together in the reading of Hannah’s horn?
The exposition compares the vessels used to anoint four kings. Use David and Solomon as the reference pair. A proposed vessel code agrees with both exactly when it marks a horn, distinct from the flask used for Saul and Jehu. The inference about dynasties is a further interpretation. -/
theorem vessels (horn : Bool) :
    (HornAndFlask.anointedWithHorn Catalog.«king-david» = some horn ∧
     HornAndFlask.anointedWithHorn Catalog.«king-solomon» = some horn ∧
     HornAndFlask.anointedWithHorn Catalog.«king-saul» ≠ some horn ∧
     HornAndFlask.anointedWithHorn Catalog.«yehu» ≠ some horn) ↔ horn = true := by
  obtain ⟨d,s,a,j⟩ := HornAndFlask.consequence.2
  rw [d,s,a,j]
  cases horn <;> decide

/-! Exo.13.2 Exo.13.5 Exo.13.11 Exo.13.12 Luk.2.23 | jesus | When do the two readings of the firstborn command disagree?
Luke cites the command at the presentation. In the Exodus debate Rabbi Yoḥanan applies the command in the wilderness too. Reish Lakish takes entry into the land as decisive. Compare the two rulings for the same birthplace, without attributing either argument to Luke. -/
theorem wilderness (desert : Bool) :
    FirstbornInTheWilderness.sanctified desert true ≠
    FirstbornInTheWilderness.sanctified desert false ↔ desert = true := by
  rw [(FirstbornInTheWilderness.consequence desert).2]
  cases desert
  · rw [(FirstbornInTheWilderness.textualCase true).2.2]
    decide
  · rw [(FirstbornInTheWilderness.textualCase true).2.1]
    decide

/-! Lev.12.2 |  | What places a case outside the Rabbis’ reading of childbirth?
Rav Mani bar Patish relates the wording to the route of birth. The model has two routes. Under this interpretation excluding the ordinary route is equivalent to exclusion from this particular impurity rule. -/
theorem route (ordinary : Bool) :
    BirthFromPlaceOfSeed.rabbisImpure ordinary = false ↔ ¬ ordinary = true := by
  rw [(BirthFromPlaceOfSeed.consequence ordinary).2]
  cases ordinary <;> decide

/-! Lev.12.2 Lev.12.4 Lev.7.19 |  | What happens if an earlier verse already excludes sacrificial food?
One argument rejects an interpretation because the restriction would duplicate Leviticus 7. Hold that earlier prohibition fixed. In the two candidate readings tested here only the alternative survives that particular objection. Other objections can still apply. -/
theorem redundancy (sacrificial : Bool) :
    BirthImpurityAndTeruma.refersTo sacrificial true = true ↔ sacrificial = false := by
  obtain ⟨barred,other⟩ := (BirthImpurityAndTeruma.textualCase true).2
  cases sacrificial
  · rw [other]
    decide
  · rw [barred]
    decide

/-! Lev.12.2 |  | Which case leaves room for the prayer in this discussion?
The ancient interpretation distinguishes simultaneous emission from either sequential order. Compare the simultaneous case with a choice of either sequence. This models the assumptions of the discussion and makes no biological prediction. -/
theorem prayer (first simultaneous : Bool) :
    (if simultaneous then BothEmittedAtOnce.prayerHelps true true
     else BothEmittedAtOnce.prayerHelps first (!first)) = true ↔ simultaneous = true := by
  obtain ⟨sameTime,ordered⟩ := (BothEmittedAtOnce.consequence first).2
  rw [sameTime,ordered]
  cases simultaneous <;> decide

/-! Lev.12.2 Lev.12.5 |  | Which births receive the same ruling under both interpretations?
Rabbi Shimon reads the offering obligation more broadly than the Rabbis. In the two cases under consideration, reversing the imported disagreement criterion isolates their common ground. -/
theorem agreement (side : Bool) :
    CaesareanBirthOffering.shimonObligates side =
    CaesareanBirthOffering.rabbisObligate side ↔ side = false := by
  have h := not_congr (CaesareanBirthOffering.consequence side).2
  exact ⟨fun eq => Bool.eq_false_iff.mpr (h.mp (fun ne => ne eq)), fun no => Classical.byContradiction (h.mpr (Bool.eq_false_iff.mp no))⟩

/-! Lev.12.2 Lev.12.3 |  | What two tests are combined in Rav’s added case?
The discussion links the classification of a birth to fitness for the eighth day and introduces an additional exclusion. Keep both flags explicit to separate the effect of the added case from the first test. This is a historical legal classification. -/
theorem combinedTest (fit excluded : Bool) :
    ShapelessBodyAndTwoSpines.birthImpurity fit excluded = true ↔
    (fit = true ∧ excluded = false) := by
  cases excluded
  · cases fit
    · rw [(ShapelessBodyAndTwoSpines.textualCase false).2]
      decide
    · rw [(ShapelessBodyAndTwoSpines.consequence true).2.2]
      decide
  · rw [(ShapelessBodyAndTwoSpines.consequence fit).2.1]
    decide +revert

/-! Deu.24.8 Lev.12.3 |  | Does the timing condition apply equally to both exceptions?
The discussion contrasts the rule concerning a skin mark with the festival rule. Test whether both exceptions hold together. In this model the festival condition supplies the timing requirement for the conjunction. -/
theorem timing (onTime : Bool) :
    (CircumcisionCutsThroughLeprosy.circumcisionOverrides true onTime = true ∧
     CircumcisionCutsThroughLeprosy.circumcisionOverrides false onTime = true) ↔ onTime = true := by
  rw [(CircumcisionCutsThroughLeprosy.consequence onTime).2,
      (CircumcisionCutsThroughLeprosy.textualCase onTime).2]
  simp

/-! Lev.12.3 Luk.1.59 Luk.2.21 | jesus john | Does the eighth day rule depend on which weekday it is?
Luke reports the eighth day for each child and gives no weekday here. The Talmud’s reading of Leviticus admits the eighth day even on the Sabbath. Fix that day and compare the result with any proposed answer. -/
theorem eighthDay (sabbath allowed : Bool) :
    RabbiEliezerOnTheEighthDay.overrides true sabbath = allowed ↔ allowed = true := by
  rw [(RabbiEliezerOnTheEighthDay.textualCase sabbath).2]
  exact eq_comm

/-! Gen.22.3 Lev.12.3 | abraham | What does the example of Abraham’s early start contribute?
The discussion distinguishes a day fixed by law from the practice of acting early on that day. It applies the example to a question about searching for leaven. For the vigilant searcher the morning condition distinguishes the early case. -/
theorem early (morning : Bool) :
    SearchAtTheSixthHourOrInTheMorning.searchEarly true morning = false ↔
    ¬ morning = true := by
  rw [(SearchAtTheSixthHourOrInTheMorning.consequence morning).2]
  cases morning <;> decide

/-! Lev.12.4 Lev.12.8 |  | When does access to teruma precede access to sacrificial food?
Abaye distinguishes completion of the days from the offering. The imported model orders the two permissions. Thus a difference between them can run in only one direction. Other requirements are held fixed. -/
theorem interval (days offering : Bool) :
    (BirthAccessStages.eligible false days offering = true ∧
     BirthAccessStages.eligible true days offering = false) ↔
    (days = true ∧ offering = false) := by
  rw [← (BirthAccessStages.difference days offering).2.2.2]
  have ordered := (BirthAccessStages.ordered days offering).2.2
  generalize BirthAccessStages.eligible true days offering = s at *
  generalize BirthAccessStages.eligible false days offering = t at *
  cases s <;> cases t <;> simp_all

/-! Lev.12.4 |  | Does every route count as ordinary entry?
The discussion of sanctuary entry distinguishes a normal approach from entry by the roofs. In the imported liability model both impurity and the normal route are required. Exemption from this liability alone gives no general permission. -/
theorem entrance (impure ordinary : Bool) :
    ImpureEnteringByTheRoofsIsExempt.liable impure ordinary = true ↔
    (impure = true ∧ ordinary = true) := by
  obtain ⟨normal,roof,clean⟩ := (ImpureEnteringByTheRoofsIsExempt.consequence ordinary).2
  cases impure
  · rw [clean]
    decide +revert
  · cases ordinary
    · rw [roof]
      decide
    · rw [normal]
      decide

/-! Lev.12.4 |  | Does inclusion in the ban always imply the same offering?
The imported example codes teruma as 3 and the Temple as 2. Teruma falls under the touching ban while the sliding-scale offering differs between those two cases. The pair tests whether one proposed answer can describe both. -/
theorem distinction (answer : Bool) :
    (TempleLikenedToSacredFood.touchBanCovers 3 = true ∧
     TempleLikenedToSacredFood.slidingScale 3 = answer ∧
     TempleLikenedToSacredFood.slidingScale 2 ≠ answer) ↔ answer = false := by
  obtain ⟨ban,food⟩ := TempleLikenedToSacredFood.consequence.2
  rw [ban,food,TempleLikenedToSacredFood.textualCase.2.2]
  cases answer <;> decide

/-! Lev.12.6 Deu.15.19 Deu.15.20 |  | Where is the boundary of an animal’s first year?
The lamb in Leviticus provides an age comparison for a firstborn animal. In the imported month count, test the count at eleven and twelve months. Only the earlier checkpoint has a month left. -/
theorem lastMonth (birth remaining : Nat) :
    (FirstbornEatenWithinItsOwnYear.monthsLeft birth (birth + 11) = remaining ∧
     FirstbornEatenWithinItsOwnYear.monthsLeft birth (birth + 12) = 0) ↔ remaining = 1 := by
  obtain ⟨a,b⟩ := (FirstbornEatenWithinItsOwnYear.consequence birth).2
  rw [a,b]
  omega

/-! Lev.12.6 Luk.2.22 Luk.2.24 | mary jesus | What remains to be done after the days have passed?
Luke distinguishes the completion of the days from bringing the offering. In Rav Kahana’s comparison sunset arrives on its own, while an outstanding offering requires an act. The flag tracks only the outstanding act. -/
theorem outstanding (offering sunset : Bool) :
    SunsetComesOfItself.lacking offering sunset = false ↔ offering = false := by
  cases offering
  · rw [(SunsetComesOfItself.consequence sunset).2.1]
  · rw [(SunsetComesOfItself.consequence sunset).2.2]

/-! Lev.12.8 |  | Could immersion alone supply the missing offering?
The argument reads the statement of purity after atonement as evidence about the earlier state. Within that reading, varying immersion while holding the offering absent leaves the same result. -/
theorem missing (immersed result : Bool) :
    AtonementAndMorningSanctification.pureNow false immersed = result ↔ result = false := by
  rw [(AtonementAndMorningSanctification.textualCase immersed).2]
  exact eq_comm

/-! Lev.12.8 |  | What earlier status does the argument infer from the final clause?
The interpreter takes purity upon atonement to imply an earlier state of impurity. In this two-state account denying that earlier status amounts to placing the case after atonement. The time distinction is an interpretive premise. -/
theorem prior (atoned : Bool) :
    GarmentsAndAtonement.impureBefore atoned = false ↔ atoned = true := by
  have h := not_congr (GarmentsAndAtonement.consequence atoned).2
  refine Bool.eq_false_iff.trans (h.trans ?_)
  cases atoned <;> decide

/-! Lev.12.8 Lev.22.6 Lev.22.7 |  | Which stage lies between washing and completed atonement?
For the three ordered milestones the exposition identifies second tithe, teruma and sacrificial food in turn. A proposed stage lies strictly between the first and the final one exactly when it is the sunset stage. -/
theorem stages (n : Nat) :
    (ThreeStagesOfPurity.stage true false false < n ∧
     n < ThreeStagesOfPurity.stage true true true) ↔
    n = ThreeStagesOfPurity.stage true true false := by
  obtain ⟨a,b,c⟩ := ThreeStagesOfPurity.textualCase.2
  rw [a,b,c]
  omega

end Bible.AdventAgreements

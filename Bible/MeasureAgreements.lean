import VerifiedTalmud.LashesForConspiringWitnesses
import VerifiedTalmud.LashesInPlaceOfDeath
import VerifiedTalmud.AbbaShaulIntentions
import VerifiedTalmud.NotBothInLevirateMarriage
import VerifiedTalmud.OutsideImpliesInside
import VerifiedTalmud.RabbahHandoverQuestion
import VerifiedTalmud.SamaritanLevirateReading
import VerifiedTalmud.TogetherAndBrothersInLevirateMarriage
import VerifiedTalmud.YoseMarriageObjections
import VerifiedTalmud.HeShallSucceedInHisBrothersName
import VerifiedTalmud.RivalOfAnAylonit
import VerifiedTalmud.YavamAndTheEnhancementAfterYibum
import VerifiedTalmud.AnyActOfLevirate
import VerifiedTalmud.EunuchAnHourBeforeDeath
import VerifiedTalmud.HalitzahWithoutYibbum
import VerifiedTalmud.HalitzahHolyTongue
import VerifiedTalmud.UnderTheElaTreeInEitam
import VerifiedTalmud.YevamaGoesToTheYavam
import VerifiedTalmud.DiverseMeasuresInTheHouse
import VerifiedTalmud.LevelOrHeapByCustom
import VerifiedTalmud.TiltingTheScaleAHandbreadth

namespace Bible.MeasureAgreements
open Talmud

/-! Deu.25.1 Deu.25.2 Deu.19.19 |  | Why seek a separate source about conspiring witnesses?
The discussion asks how the general rule about an act could cover false testimony. The equivalence isolates that general rule. It leaves the special derivation concerning the witnesses separate. -/
theorem witnesses (act : Bool) :
    LashesForConspiringWitnesses.lashes act = false ↔ act = false := by
  exact (LashesForConspiringWitnesses.consequence act).2

/-! Deu.25.2 Deu.25.3 |  | Which court hears the two kinds of case in this opinion?
The discussion compares the size of the court for corporal punishment with the size for a capital case. This reading assigns both to twenty-three judges. -/
theorem court (judges : Nat) :
    judges = LashesInPlaceOfDeath.courtSize false true ↔ judges = LashesInPlaceOfDeath.courtSize true false := by
  rw [LashesInPlaceOfDeath.textualCase.2.1, LashesInPlaceOfDeath.textualCase.2.2.1]

/-! Deu.25.5 |  | When does intention make a difference between Abba Shaul and the Sages?
The model varies the surviving brother’s motive while keeping eligibility fixed. The two views disagree precisely when his purpose is other than fulfilling the commandment. -/
theorem motive (duty : Bool) :
    AbbaShaulIntentions.shaulAllows duty ≠ AbbaShaulIntentions.sagesAllow duty ↔ duty = false := by
  exact (AbbaShaulIntentions.textualCase duty).2

/-! Deu.25.5 |  | Why does permission to marry either widow fail to imply permission to marry both?
In the two-widow case the ruling excludes the joint choice. The model tests that exclusion alone and leaves the separate obligation of release in place. -/
theorem joint (first second : Bool) :
    NotBothInLevirateMarriage.allowed first second = false ↔ first = true ∧ second = true := by
  exact (NotBothInLevirateMarriage.consequence first second).2

/-! Deu.25.5 |  | Which widow is called outside in the argument for Beit Shammai?
Rabbi Shimon ben Pazi contrasts the outer and inner cases. This records the criterion proposed for Beit Shammai without settling the dispute over the word. -/
theorem outside (outer : Bool) :
    OutsideImpliesInside.barred outer = true ↔ outer = true := by
  exact (OutsideImpliesInside.consequence outer).2

/-! Deu.25.5 |  | When could a handover requirement distinguish two marital states?
Rabbah’s proposed comparison depends on applying the ordinary handover rule. If an independent rule removes that requirement, the proposed test no longer distinguishes the cases. -/
theorem handover (ordinary : Bool) :
    RabbahHandoverQuestion.needs ordinary true ≠ RabbahHandoverQuestion.needs ordinary false ↔ ordinary = true := by
  exact (RabbahHandoverQuestion.textualCase ordinary).2

/-! Deu.25.5 |  | What does the reported Samaritan reading make of “outside”?
This interpretation takes the term to describe a betrothed woman still outside the household. The discussion reports the reading as a disputed restriction of the class of widows. -/
theorem betrothal (widow outsideHouse : Bool) :
    SamaritanLevirateReading.bound widow outsideHouse = true ↔ widow = true ∧ outsideHouse = true := by
  exact (SamaritanLevirateReading.textualCase widow outsideHouse).2

/-! Deu.25.5 |  | How does Rav read “brothers” and “together”?
The reading asks whether their lives overlapped and whether they shared a father. A brother born after the death fails the first test even if the second is satisfied. -/
theorem brothers (overlap father : Bool) :
    TogetherAndBrothersInLevirateMarriage.leviratePossible overlap father = true ↔ overlap = true ∧ father = true := by
  cases overlap
  · rw [(TogetherAndBrothersInLevirateMarriage.textualCase father).2]
    simp
  · cases father
    · rw [(TogetherAndBrothersInLevirateMarriage.consequence true).2]
      simp
    · decide

/-! Deu.25.5 |  | Can the two objections affect different conclusions?
Rabbi Yose bar Hanina considers a remaining duty of release and a revival of the earlier prohibition. Exactly one conclusion survives when the two proposed obstacles differ. -/
theorem objections (residual restored : Bool) :
    (YoseMarriageObjections.twoConclusions residual restored).1 ≠ (YoseMarriageObjections.twoConclusions residual restored).2 ↔ residual ≠ restored := by
  exact (YoseMarriageObjections.consequence residual restored).2

/-! Deu.25.6 |  | Why does testimony about the death matter to succession?
The discussion applies succession in the brother’s name to inheritance. Holding the marriage fixed, the remaining premise in its model is acceptance of the report of death. -/
theorem succession (death : Bool) :
    HeShallSucceedInHisBrothersName.succeeds true death = true ↔ death = true := by
  cases death
  · rw [(HeShallSucceedInHisBrothersName.consequence true).2]
  · rw [(HeShallSucceedInHisBrothersName.textualCase true).2.1]

/-! Deu.25.6 |  | When does the disputed status of one wife affect another?
The discussion considers a forbidden relative classified as an aylonit. Its special conclusion about the other wife requires both that classification and the exemption she would otherwise have. -/
theorem rival (classified exempt : Bool) :
    RivalOfAnAylonit.rivalForbidden classified exempt = true ↔ classified = true ∧ exempt = true := by
  exact (RivalOfAnAylonit.textualCase classified exempt).2

/-! Deu.25.6 |  | Which increase in the estate separates Abaye and Rava?
Both exclude gains before the marriage. The disputed interval runs from marriage to division. In the model only Abaye allows the brother to take that increase. -/
theorem gains (rava later : Bool) :
    YavamAndTheEnhancementAfterYibum.yavamTakesGain rava later = true ↔ rava = false ∧ later = true := by
  exact (YavamAndTheEnhancementAfterYibum.textualCase rava later).2

/-! Deu.25.7 |  | Does Abaye’s reading add a separate completeness test?
An objection questions whether the brother can establish a name. Abaye appeals to the breadth of the verb. The imported rule keeps the legal result unchanged when only the completeness condition varies. -/
theorem breadth (act : Bool) :
    AnyActOfLevirate.acquires act true = true ↔ AnyActOfLevirate.acquires act false = true := by
  rw [(AnyActOfLevirate.textualCase act).2]

/-! Deu.25.7 |  | Why distinguish a final condition from a lifelong one?
The discussion objects that a test confined to the moment of death would exclude too many cases. Its model also asks whether the man was ever fertile. -/
theorem lifetime (finalState earlier : Bool) :
    EunuchAnHourBeforeDeath.disqualified finalState earlier = true ↔ finalState = true ∧ earlier = false := by
  exact (EunuchAnHourBeforeDeath.textualCase finalState earlier).2

/-! Deu.25.7 |  | When can release still be required if marriage is unavailable?
Rav’s reading distinguishes the case of a simple prohibition. With marriage ruled out, that exception is decisive for the obligation of release by halitzah. -/
theorem release (exceptional : Bool) :
    HalitzahWithoutYibbum.halitzah false exceptional = true ↔ exceptional = true := by
  exact (HalitzahWithoutYibbum.textualCase exceptional).2

/-! Deu.25.7 Deu.25.8 Deu.25.9 |  | Whose words enter the discussion of language?
The passage assigns speech to the woman and to the brother. The language requirement in this reading applies to both speakers, so compliance by just one leaves the test unmet. -/
theorem language (woman brother : Bool) :
    (HalitzahHolyTongue.valid woman && HalitzahHolyTongue.valid brother) = true ↔ woman = true ∧ brother = true := by
  exact (HalitzahHolyTongue.consequence woman brother).2

/-! Deu.25.8 Deu.25.10 |  | Does a bystander join the public response?
The discussion begins with the elders speaking to the brother and distinguishes advice from the public response. Rabbi Yehuda includes those standing there, while the first opinion confines recitation to the judges. -/
theorem bystander (yehuda : Bool) :
    UnderTheElaTreeInEitam.recites false yehuda = true ↔ yehuda = true := by
  cases yehuda
  · rw [(UnderTheElaTreeInEitam.consequence false).2.2.1]
  · rw [(UnderTheElaTreeInEitam.consequence true).2.1]

/-! Deu.25.7 Deu.25.8 |  | Can the distance to the court change the venue?
Rabbi Ami reads the elders of his city as fixing the hearing in the surviving brother’s city. The comparison with a more prominent court elsewhere leaves the result unchanged. -/
theorem venue (hisCity far : Bool) :
    YevamaGoesToTheYavam.hearingAt hisCity far = true ↔ hisCity = true := by
  cases hisCity
  · rw [(YevamaGoesToTheYavam.consequence far false).2.1]
  · rw [(YevamaGoesToTheYavam.textualCase far).2]

/-! Deu.25.13 Deu.25.14 Deu.25.15 Deu.25.16 |  | Does honest weighing compensate for a false measure?
The teaching reads the warning about the house together with the promise that follows. Its condition requires both an honest measure and an honest weight. The proof concerns the teaching’s logic and makes no forecast of prosperity. -/
theorem integrity (measure weight : Bool) :
    DiverseMeasuresInTheHouse.prospers measure weight = true ↔ measure = true ∧ weight = true := by
  cases measure
  · rw [(DiverseMeasuresInTheHouse.textualCase weight).2]
    simp
  · cases weight
    · rw [(DiverseMeasuresInTheHouse.consequence true).2.2]
      simp
    · rw [(DiverseMeasuresInTheHouse.consequence true).2.1]
      simp

/-! Deu.25.15 |  | What counts as a full measure where local practices differ?
In one market the vessel is heaped, in another it is level. The teaching asks whether delivery matches local custom. A price change cannot by itself establish that match. -/
theorem custom (localHeap sellerHeap : Bool) :
    LevelOrHeapByCustom.followsCustom localHeap sellerHeap = true ↔ sellerHeap = localHeap := by
  constructor
  · cases localHeap <;> cases sellerHeap <;> decide
  · rintro rfl
    exact (LevelOrHeapByCustom.textualCase _).2

/-! Deu.25.15 |  | How do the two allowances compare for the same quantity?
The discussion of exact weighing adds a tenth for liquids and a twentieth for dry goods. For a quantity of twenty times any whole number, the liquid allowance is twice the dry one. The verse itself gives no fractions. -/
theorem allowances (n total : Nat) :
    total = TiltingTheScaleAHandbreadth.extra true (20*n) ↔ total = 2 * TiltingTheScaleAHandbreadth.extra false (20*n) := by
  have wet := (TiltingTheScaleAHandbreadth.textualCase (2*n)).2.1
  rw [show 10 * (2*n) = 20*n by omega] at wet
  rw [wet, (TiltingTheScaleAHandbreadth.textualCase n).2.2]


end Bible.MeasureAgreements

import VerifiedTalmud.RavaWholeHouseEntry
import VerifiedTalmud.SevenDaysForTheGroom
import VerifiedTalmud.AfflictionBySittingStill
import VerifiedTalmud.SisterWhoIsHisFathersWifesDaughter
import VerifiedTalmud.MealOfferingOfTheSoul
import VerifiedTalmud.MissingLimbInsideTheBody
import VerifiedTalmud.WavingDayProhibition
import VerifiedTalmud.CursingParentsByAnEpithet
import VerifiedTalmud.CursingParentsByTheName
import VerifiedTalmud.InquiryInMonetaryAndCapitalCases
import VerifiedTalmud.SubstituteOfAFirstborn
import VerifiedTalmud.DevotedPropertyStaysAsItIs
import VerifiedTalmud.UnspecifiedDedications
import VerifiedTalmud.ValuationsAndDedicationsInDispute
import VerifiedTalmud.SeeingOrKnowing
import VerifiedTalmud.KnowingCreeperOrCarcass
import VerifiedTalmud.UncertainKnowledgeOfImpurity
import VerifiedTalmud.AmmiOathAndFourSenses
import VerifiedTalmud.OathTimeAndBenefit
import VerifiedTalmud.OathsAboutThePastYishmaelAndAkiva
import VerifiedTalmud.OathsToHarmOrBenefitOthers
import VerifiedTalmud.RavShmuelOathSymmetry
import VerifiedTalmud.ResolvedInHisHeartFromWhere
import VerifiedTalmud.BetrothalWithHisPortion
import VerifiedTalmud.MixedForTheSakeOfMixing

namespace Bible.LeviticusChoices
open Talmud

/-! Lev.14.36 Lev.14.46 |  | When does the distinction between entering a house and being present in it matter?
Rava compares entry in the usual direction with the presence of the entire person. If complete presence entails sufficient extent, the readings agree exactly when the direction is ordinary or complete presence is absent. -/
theorem entry (normal enough whole : Bool) (extent : whole = true → enough = true) :
    RavaWholeHouseEntry.byEntry normal enough = RavaWholeHouseEntry.byPresence normal enough whole ↔
      normal = true ∨ whole = false := by
  have h := (RavaWholeHouseEntry.textualCase normal enough whole).2 extent
  refine Classical.not_not.symm.trans ((not_congr h).trans ?_)
  cases normal <;> cases whole <;> decide

/-! Lev.14.36 |  | How long is the festival allowance if it matches the groom’s seven days?
The discussion allows a delay for a groom and for a festival. Under the stated seven-day rule for the groom, equality of the two periods determines the other allowance. -/
theorem delay (wedding festival : Nat) (week : wedding = 7) :
    wedding = festival ↔ festival = 7 := by
  exact ⟨fun h => h.symm.trans week,(SevenDaysForTheGroom.textualCase wedding festival).2 week⟩

/-! Lev.16.29 |  | Does this reading require someone who is comfortable to move?
The argument compares affliction with refraining from labor. Under a rule of refraining, comfort alone creates no requirement to move. Contrast the hypothetical active rule. -/
theorem rest (passive comfortable : Bool) :
    AfflictionBySittingStill.toldToMove passive comfortable = true ↔ passive = false ∧ comfortable = true := by
  obtain ⟨still,active⟩ := (AfflictionBySittingStill.consequence comfortable).2
  cases passive
  · rw [active]
    simp
  · rw [still]
    simp

/-! Lev.18.9 |  | When do the two accounts of overlapping kinship give different counts?
One view assigns a second offering when the additional family description applies. Rabbi Yosei son of Rabbi Yehuda counts one throughout. Compare their totals for the same case. -/
theorem kinship (extra : Bool) :
    SisterWhoIsHisFathersWifesDaughter.sinOfferings false extra ≠ SisterWhoIsHisFathersWifesDaughter.sinOfferings true extra ↔ extra = true := by
  rw [(SisterWhoIsHisFathersWifesDaughter.consequence extra).2]
  constructor
  · intro ne
    cases extra
    · exact absurd rfl ne
    · rfl
  · intro h
    rw [((SisterWhoIsHisFathersWifesDaughter.textualCase extra).2).mpr h]
    decide

/-! Lev.22.18 | aaron israel | Which kind of offering prevents a pair from presenting it together?
The reading takes the singular language of the meal offering as an exception to shared offerings. Fix two donors and ask which kind the model permits. -/
theorem joint (meal : Bool) :
    MealOfferingOfTheSoul.jointOk meal 2 = true ↔ meal = false := by
  obtain ⟨one,two,_⟩ := MealOfferingOfTheSoul.textualCase.2
  cases meal
  · rw [two]
    decide
  · rw [one]
    decide

/-! Deu.15.21 Lev.22.21 Lev.22.22 |  | When does the broader reading of a blemish change the decision?
The discussion asks about a missing internal part. Its two readings can disagree only when an internal absence is present. Compare their verdicts directly. -/
theorem blemish (missingPart : Bool) :
    MissingLimbInsideTheBody.disqualifies missingPart true ≠ MissingLimbInsideTheBody.disqualifies missingPart false ↔ missingPart = true := by
  cases missingPart
  · rw [(MissingLimbInsideTheBody.textualCase true).2,(MissingLimbInsideTheBody.textualCase false).2]
    decide
  · rw [(MissingLimbInsideTheBody.consequence true).2,(MissingLimbInsideTheBody.consequence false).2]
    decide

/-! Lev.23.14 |  | Which time and period together allow the grain in this reading?
The discussion distinguishes the earlier midday boundary from the later observance of the whole day. Test the time of day together with the period to which it belongs. -/
theorem grain (later afternoon : Bool) :
    WavingDayProhibition.permittedAt later afternoon = true ↔ later = false ∧ afternoon = true := by
  cases later
  · rw [(WavingDayProhibition.textualCase afternoon).2]
    simp
  · rw [(WavingDayProhibition.consequence afternoon).2]
    simp

/-! Lev.24.16 |  | At which wording do the two views of a curse part company?
The disagreement is about an epithet. Both views include use of the Name. Compare the two results while varying only the wording. -/
theorem epithet (name : Bool) :
    CursingParentsByAnEpithet.liable name true = CursingParentsByAnEpithet.liable name false ↔ name = true := by
  rw [(CursingParentsByAnEpithet.consequence name).2,eq_comm,(CursingParentsByAnEpithet.textualCase name).2]

/-! Lev.24.16 |  | What does the narrower reading exclude?
The discussion carries the requirement of the divine Name into its comparison about parents. Reversing the test identifies the negative case under that particular reading. -/
theorem nameRequired (name : Bool) :
    CursingParentsByTheName.liableForParents name = false ↔ name = false := by
  rw [← Bool.not_eq_true,(CursingParentsByTheName.textualCase name).2]

/-! Lev.24.22 |  | When does the requirement of inquiry differ between the two kinds of cases?
The appeal to a single law gives the same requirement to both categories. The later distinction affects only the monetary case. Solve for the setting in which the requirements agree. -/
theorem inquiry (torah : Bool) :
    InquiryInMonetaryAndCapitalCases.needsInquiry false torah = InquiryInMonetaryAndCapitalCases.needsInquiry true torah ↔ torah = true := by
  cases torah
  · rw [InquiryInMonetaryAndCapitalCases.consequence.2.1,InquiryInMonetaryAndCapitalCases.consequence.2.2]
  · rw [InquiryInMonetaryAndCapitalCases.textualCase.2.1,InquiryInMonetaryAndCapitalCases.textualCase.2.2]

/-! Lev.27.26 |  | Does the rule for a firstborn extend to its substitute?
Fix the offering as belonging to the firstborn category. The discussion distinguishes the original from the substitute, allowing the result to identify which is being considered. -/
theorem original (substitute : Bool) :
    SubstituteOfAFirstborn.sacrificed true substitute = true ↔ substitute = false := by
  rw [(SubstituteOfAFirstborn.textualCase substitute).2]
  cases substitute <;> decide

/-! Lev.27.28 |  | When do the views on the effect of a forbidden transaction coincide?
The designation as most holy blocks effectiveness even under Abaye’s usual approach. The other approach already rejects effectiveness. Agreement therefore locates the exceptional designation. -/
theorem dedication (holy : Bool) :
    DevotedPropertyStaysAsItIs.actEffective true holy = DevotedPropertyStaysAsItIs.actEffective false holy ↔ holy = true := by
  rw [(DevotedPropertyStaysAsItIs.consequence holy).2]
  cases holy <;> decide

/-! Lev.27.28 |  | What happens if a dedication names no destination?
In Rabbi Yehuda ben Beteira’s reading the default is upkeep. A dedication specifically to the priests is the one destination that removes the gift from that default. -/
theorem upkeep (destination : Option Bool) :
    UnspecifiedDedications.repair destination = true ↔ destination ≠ some false := by
  rw [← Bool.not_eq_false,(UnspecifiedDedications.textualCase destination).2]

/-! Lev.27.21 Lev.27.28 |  | When do the competing readings give different conclusions about Temple repair?
The disagreement concerns an unspecified dedication. Comparing the same gift under both views shows why an explicit destination removes this particular difference. -/
theorem destination (unspecified : Bool) :
    ValuationsAndDedicationsInDispute.toTempleRepair unspecified true ≠ ValuationsAndDedicationsInDispute.toTempleRepair unspecified false ↔
      unspecified = true := by
  constructor
  · intro h
    cases unspecified
    · exact absurd rfl h
    · rfl
  · intro h
    have repair := ((ValuationsAndDedicationsInDispute.textualCase unspecified true).2).mpr ⟨h,rfl⟩
    rw [repair]
    cases unspecified <;> decide

/-! Lev.5.1 |  | Does the witness need both sight and knowledge?
The verse offers two routes to testimony. Under Rabbi Yose the Galilean’s reading the negative case requires the absence of both. Recover the positive test from that boundary. -/
theorem witness (saw knew : Bool) :
    SeeingOrKnowing.sufficient saw knew = true ↔ saw = true ∨ knew = true := by
  rw [← Bool.not_eq_false,(SeeingOrKnowing.consequence saw knew).2]
  cases saw <;> cases knew <;> decide

/-! Lev.5.2 |  | When must the person distinguish the source of impurity?
Rabbi Eliezer’s distinction between sources is compared with a separate offering context. Both the authority and the context matter for the requirement in this model. -/
theorem source (eliezer other : Bool) :
    KnowingCreeperOrCarcass.mustKnowSource eliezer other = true ↔ eliezer = true ∧ other = false := by
  cases eliezer
  · rw [(KnowingCreeperOrCarcass.consequence other).2]
    simp
  · cases other
    · rw [KnowingCreeperOrCarcass.textualCase.2.2]
      decide
    · rw [KnowingCreeperOrCarcass.textualCase.2.1]
      decide

/-! Lev.4.23 Lev.5.2 |  | When does uncertainty make the two cases differ?
The discussion contrasts knowledge in a sin offering with the language of concealment in the impurity passage. Holding the level of knowledge fixed isolates the point at which the cases diverge. -/
theorem doubt (uncertain : Bool) :
    UncertainKnowledgeOfImpurity.liableWithDoubt true uncertain ≠ UncertainKnowledgeOfImpurity.liableWithDoubt false uncertain ↔ uncertain = true := by
  rw [(UncertainKnowledgeOfImpurity.textualCase false uncertain).2.1]
  cases uncertain <;> decide

/-! Lev.5.4 |  | How many senses does the explanation of the oath particle list?
The imported reading locates the glosses in a consecutive run at the close of the paragraph. Counting the positions determines the length independently of their starting offset. -/
theorem glosses (count : Nat) : AmmiOathAndFourSenses.senses.length = count ↔ count = 4 := by
  rw [AmmiOathAndFourSenses.textualCase.2]
  simp [eq_comm]

/-! Lev.5.4 |  | When can removing the restriction to harm or benefit leave the answer unchanged?
Keep the condition that an oath concern the future. The broader reading agrees with the restricted reading for a past statement or when either of the two specified subjects applies. -/
theorem scope (future benefit harm : Bool) :
    OathTimeAndBenefit.narrow future benefit harm = future ↔
      future = false ∨ benefit = true ∨ harm = true := by
  have h := (OathTimeAndBenefit.textualCase future benefit harm).2
  refine Classical.not_not.symm.trans ((not_congr h).trans ?_)
  cases future <;> cases benefit <;> cases harm <;> decide

/-! Lev.5.4 |  | Does the time of an oath change the dispute between Rabbi Yishmael and Rabbi Akiva?
One reading limits the provision to future conduct. The other includes statements about the past. Fix the time and compare the answers. -/
theorem time (future : Bool) :
    OathsAboutThePastYishmaelAndAkiva.liableForUtterance true future = OathsAboutThePastYishmaelAndAkiva.liableForUtterance false future ↔ future = true := by
  rw [(OathsAboutThePastYishmaelAndAkiva.textualCase future).2,(OathsAboutThePastYishmaelAndAkiva.consequence future).2]

/-! Lev.5.4 |  | Which of the two cases concerning another person is counted?
The discussion distinguishes harm to another from benefit to another. Restrict the five examples to those last two cases. In this pair, liability identifies the latter example. -/
theorem others (kind : Nat) (pair : kind = 3 ∨ kind = 4) :
    OathsToHarmOrBenefitOthers.liableOath kind = true ↔ kind = 4 := by
  rcases pair with rfl|rfl
  · rw [OathsToHarmOrBenefitOthers.consequence.2.1]
    decide
  · rw [OathsToHarmOrBenefitOthers.consequence.2.2]
    decide

/-! Lev.5.4 |  | When do Rav and Shmuel agree on the symmetry of an oath?
Both test whether affirmation and negation are available. Shmuel also tests past and future forms. Their verdicts can differ only when the first test passes and the second fails. -/
theorem symmetry (polarity time : Bool) :
    RavShmuelOathSymmetry.meetsTest Catalog.rav polarity time = RavShmuelOathSymmetry.meetsTest Catalog.«shmuel-(amora)» polarity time ↔
      polarity = false ∨ time = true := by
  have h := (RavShmuelOathSymmetry.textualCase polarity time).2
  refine Classical.not_not.symm.trans ((not_congr h).trans ?_)
  cases polarity <;> cases time <;> decide

/-! Lev.5.4 |  | When does the difference between intention and expression matter?
Shmuel’s test requires resolution and expression together. The contrasting formulation accepts either. Comparing them separates a silent resolution from the cases in which both features match. -/
theorem expression (resolved spoken : Bool) :
    ResolvedInHisHeartFromWhere.bindsForShmuel resolved spoken = ResolvedInHisHeartFromWhere.liableForBaraita resolved spoken ↔ resolved = spoken := by
  cases resolved <;> cases spoken
  · decide
  · decide
  · rw [ResolvedInHisHeartFromWhere.textualCase.2.1,ResolvedInHisHeartFromWhere.textualCase.2.2]
    decide
  · decide

/-! Lev.7.10 Lev.7.9 | aaron | Can the result of the vote be inferred when a priest uses his portion?
The discussion records a vote on the status of a priest’s portion in betrothal. With use of the portion fixed, the negative result identifies the settled rule in the two-case model. -/
theorem portion (settled : Bool) : BetrothalWithHisPortion.betrothed true settled = false ↔ settled = true := by
  cases settled
  · decide
  · rw [(BetrothalWithHisPortion.textualCase true).2.1]
    decide

/-! Lev.7.10 Lev.7.33 | aaron | Does describing the mixing itself name a different offering?
The discussion distinguishes the act of mixing from a term that names an offering. With intent toward something else fixed, the second feature determines whether this intention counts. -/
theorem mixing (namesOffering : Bool) :
    MixedForTheSakeOfMixing.intentCounts true namesOffering = true ↔ namesOffering = true := by
  rw [(MixedForTheSakeOfMixing.consequence namesOffering).2]

end Bible.LeviticusChoices

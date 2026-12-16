import VerifiedTalmud.BirdsExchangedForIdolsAndBirdsThatKilled
import VerifiedTalmud.KillingATereifa
import VerifiedTalmud.NuriStrangulationAnalogy
import VerifiedTalmud.ApprovingTheInciterIndividual
import VerifiedTalmud.HintOfSeclusionFromTheTorah
import VerifiedTalmud.SecludedOnlyWithHisMother
import VerifiedTalmud.SeclusionHint
import VerifiedTalmud.FromTheNearLearnTheFar
import VerifiedTalmud.SeventeenDinarsAndCharity
import VerifiedTalmud.InquireInvestigateAsk
import VerifiedTalmud.PropertyOfTheRighteousInsideTheCity
import VerifiedTalmud.IdolatrousCityAsAWholeOffering
import VerifiedTalmud.MezuzaSavesTheCity
import VerifiedTalmud.MoundForeverOrGardens
import VerifiedTalmud.ThreeSignsAndSevenSons
import VerifiedTalmud.WealthyOfBabylonia
import VerifiedTalmud.ConsecratedFleeceAndPartners
import VerifiedTalmud.ChosenToStandNotToSit
import VerifiedTalmud.LearningToUnderstandAndRespectableVessels
import VerifiedTalmud.MoonImagesInTheNasisHouse
import VerifiedTalmud.SixProphetOffenses

namespace Bible.InquiryAgreements
open Talmud

/-! Deu.13.5 |  | Why does the discussion of birds cite the command to remove evil?
The discussion considers two independent grounds for exclusion in the law of the nest. One concerns an exchange involving idolatry and the other concerns the bird’s history. Either suffices in the imported reading. -/
theorem nest (exchange history : Bool) :
    BirdsExchangedForIdolsAndBirdsThatKilled.kosherExcludes exchange history = true ↔ exchange = true ∨ history = true := by
  constructor
  · cases exchange <;> cases history <;> decide
  · rintro (rfl|rfl)
    · exact (BirdsExchangedForIdolsAndBirdsThatKilled.textualCase history).2
    · exact (BirdsExchangedForIdolsAndBirdsThatKilled.consequence exchange).2

/-! Deu.13.5 |  | What does the court discussion require of testimony?
The discussion distinguishes what the court itself observed from what witnesses report. Where testimony is required, the model asks whether the testimony could be refuted. -/
theorem evidence (refutable : Bool) :
    KillingATereifa.testimonyCounts refutable true = true ↔ refutable = true := by
  rw [(KillingATereifa.consequence refutable).2]

/-! Deu.13.5 |  | Does agreement on a verse guarantee agreement on its interpretation?
The two opinions appeal to the same passage but use different analogies. Within the imported comparison the conclusions coincide precisely when the selected opinions coincide. -/
theorem analogy (first second : Bool) :
    NuriStrangulationAnalogy.penalty first = NuriStrangulationAnalogy.penalty second ↔ first = second := by
  exact (NuriStrangulationAnalogy.consequence first second).2

/-! Deu.13.6 Deu.13.8 |  | Why distinguish approval from listening?
The passage names both responses. Even when approval is assumed, the discussion’s combined test for assent still depends on listening. -/
theorem assent (listened : Bool) :
    ApprovingTheInciterIndividual.liableForAssent true listened = true ↔ listened = true := by
  rw [(ApprovingTheInciterIndividual.textualCase listened).2]

/-! Deu.13.6 |  | How do two discussions read the unusual phrase “son of thy mother”?
The two accounts draw a further inference about seclusion from the kinship phrase. In both models the exclusion applies to a forbidden relation outside the mother and son exception. -/
theorem kinship (mother restricted : Bool) :
    HintOfSeclusionFromTheTorah.permittedSeclusion mother restricted = false ↔
    SecludedOnlyWithHisMother.maySeclude mother restricted = false := by
  refine Iff.trans (HintOfSeclusionFromTheTorah.textualCase mother restricted).2 ?_
  cases mother
  · cases restricted
    · rw [(SecludedOnlyWithHisMother.consequence false).2.2]
      decide
    · rw [(SecludedOnlyWithHisMother.consequence false).2.1]
      decide
  · rw [(SecludedOnlyWithHisMother.textualCase restricted).2]
    simp

/-! Deu.13.6 |  | What is left when the comparison is confined to forbidden relations?
A third discussion singles out a son with his mother. Under the same restriction the more general permission gives exactly the result of that shorter reading. -/
theorem exceptionCase (mother : Bool) :
    SecludedOnlyWithHisMother.maySeclude mother true = true ↔ SeclusionHint.secluded mother = true := by
  rw [(SeclusionHint.textualCase mother).2]
  cases mother
  · rw [(SecludedOnlyWithHisMother.consequence false).2.1]
  · rw [(SecludedOnlyWithHisMother.textualCase true).2]

/-! Deu.13.6 Deu.13.7 |  | How does Rava get from nearby peoples to distant ones?
The invitation may describe nearby peoples alone. To extend what was heard to distant peoples the listener must also draw an inference. The reading distinguishes the speaker’s words from the listener’s reasoning. -/
theorem distance (near inferred : Bool) :
    FromTheNearLearnTheFar.knowsFar near inferred = true ↔ near = true ∧ inferred = true := by
  exact (FromTheNearLearnTheFar.textualCase near inferred).2

/-! Deu.13.13 Deu.15.9 |  | What connects a report about a city with a warning about refusing a loan?
The Hebrew word בליעל appears in both texts. The discussion uses it to compare the gravity of turning away a poor person with that of idolatry. In English the two renderings differ. -/
theorem sharedWord (city loan : Bool) :
    SeventeenDinarsAndCharity.analogy city loan = true ↔ city = true ∧ loan = true := by
  exact (SeventeenDinarsAndCharity.consequence city loan).2

/-! Deu.13.12 Deu.13.13 Deu.13.14 |  | How many verbs of inquiry come from this one verse?
The Hebrew reading counts inquiry, investigation and asking separately. With the first two counted once, a total of three requires exactly one further occurrence. The larger discussion draws on additional passages. -/
theorem questions (asking : Nat) :
    InquireInvestigateAsk.verbs 1 1 asking = 3 ↔ asking = 1 := by
  exact (InquireInvestigateAsk.textualCase asking).2

/-! Deu.13.15 |  | Does the discussion treat the location of property and its owner’s conduct as the same question?
The model distinguishes property inside the city from the conduct of its owner. To fall outside its rule of loss both the location and the attribution of wrongdoing must be absent. -/
theorem property (inside wrongdoing : Bool) :
    PropertyOfTheRighteousInsideTheCity.righteousLoses inside wrongdoing = false ↔ inside = false ∧ wrongdoing = false := by
  exact (PropertyOfTheRighteousInsideTheCity.consequence inside wrongdoing).2

/-! Deu.13.16 |  | Does “its spoil” include everything physically present?
The teaching contrasts the city’s goods with sacred property. It assigns redemption to consecrated items and safekeeping to second tithe, so the categories have different outcomes. -/
theorem sacred (result : String) :
    (result = IdolatrousCityAsAWholeOffering.fate "consecrated" ∨ result = IdolatrousCityAsAWholeOffering.fate "second tithe") ↔
    (result = "redeemed" ∨ result = "hidden") := by
  rw [IdolatrousCityAsAWholeOffering.textualCase.2.1, IdolatrousCityAsAWholeOffering.textualCase.2.2.2]

/-! Deu.13.16 Deu.12.4 |  | How can a single mezuzah change the conclusion about a city?
Rabbi Eliezer reads the universal wording alongside the prohibition concerning the divine name. A single protected inscription defeats the universal condition in this opinion. -/
theorem mezuzah (present : Bool) :
    MezuzaSavesTheCity.condemned true present = false ↔ present = true := by
  cases present
  · rw [MezuzaSavesTheCity.consequence.2]
    decide
  · rw [(MezuzaSavesTheCity.textualCase true).2]
    decide

/-! Deu.13.16 |  | Does the prohibition on rebuilding extend to a garden?
The two opinions agree about rebuilding a city. When only planting is proposed, Rabbi Yose haGelili’s broader reading and Rabbi Akiva’s narrower reading give different answers. -/
theorem garden (rebuild : Bool) :
    MoundForeverOrGardens.allowedYoseHaGelili rebuild true ≠ MoundForeverOrGardens.allowedAkiva rebuild true ↔ rebuild = false := by
  have denied : MoundForeverOrGardens.allowedYoseHaGelili rebuild true ≠ true := by
    rw [ne_eq, (MoundForeverOrGardens.textualCase rebuild true).2]
    simp
  cases rebuild
  · rw [(MoundForeverOrGardens.consequence true).2.1]
    exact iff_of_true denied rfl
  · rw [(MoundForeverOrGardens.consequence true).2.2]
    decide

/-! Deu.13.17 Gen.18.19 |  | What does mercy contribute to the three signs in the discussion?
The reading joins mercy to a sense of shame and acts of kindness. Genesis supplies the concern for righteousness. The three-part description requires all three traits together. -/
theorem traits (mercy shame kindness : Bool) :
    ThreeSignsAndSevenSons.fit mercy shame kindness = true ↔
    mercy = true ∧ shame = true ∧ kindness = true := by
  exact (ThreeSignsAndSevenSons.textualCase mercy shame kindness).2

/-! Deu.13.17 |  | How does the story about wealthy people in Babylonia use the word mercy?
In the story the speaker asks for help and receives none. He treats mercy as a sign of Abraham’s example. The equivalence compares two responses under that rhetorical criterion and makes no claim about actual ancestry. -/
theorem compassion (first second : Bool) :
    WealthyOfBabylonia.fromAbraham first = WealthyOfBabylonia.fromAbraham second ↔ first = second := by
  exact (WealthyOfBabylonia.consequence first second).2

/-! Deu.18.4 |  | Why does Rava distinguish consecrated fleece?
The reading joins shearing and giving. A requirement of redemption intervening between them removes the fleece from the class that can be given directly. -/
theorem fleece (direct redemption : Bool) :
    ConsecratedFleeceAndPartners.firstShearingDue direct redemption = true ↔ direct = true ∧ redemption = false := by
  exact (ConsecratedFleeceAndPartners.textualCase direct redemption).2

/-! Deu.18.5 Deu.18.7 |  | What force does the discussion give to the word “stand”?
The reading treats posture as a condition of the priestly service in question. Its model tests the role and the posture separately. -/
theorem service (standing priest : Bool) :
    ChosenToStandNotToSit.serviceValid standing priest = true ↔ standing = true ∧ priest = true := by
  exact (ChosenToStandNotToSit.consequence standing priest).2

/-! Deu.18.9 |  | Why distinguish studying a practice from intending to adopt it?
The discussion permits study for understanding and teaching. With a learning purpose already present, the additional intention of practising changes the answer. -/
theorem study (practice : Bool) :
    LearningToUnderstandAndRespectableVessels.mayFashion true practice = true ↔ practice = false := by
  cases practice
  · rw [(LearningToUnderstandAndRespectableVessels.textualCase false).2.1]
    decide
  · rw [(LearningToUnderstandAndRespectableVessels.textualCase true).2.2]
    decide

/-! Deu.18.9 |  | What do the moon images and the general teaching about study have in common?
Set aside the separate explanation that many people were present and assume no intent to practise. Both readings then turn on whether the images serve learning. -/
theorem moon (learning : Bool) :
    MoonImagesInTheNasisHouse.imagesAllowed false learning = true ↔ LearningToUnderstandAndRespectableVessels.mayFashion learning false = true := by
  cases learning
  · rw [(MoonImagesInTheNasisHouse.consequence false).2.2.1]
    decide
  · rw [(MoonImagesInTheNasisHouse.consequence true).2.1, (LearningToUnderstandAndRespectableVessels.textualCase true).2.1]

/-! Deu.18.19 Deu.18.20 |  | How does the teaching arrive at six cases involving prophetic speech?
The discussion separates three cases assigned to human judgment from three assigned to divine judgment. Treating the groups as disjoint gives six in total. Equal group sizes do not imply identical cases. -/
theorem six (human divine total : Nat) (h : human = 3) (d : divine = 3) :
    total = human + divine ↔ total = 6 := by
  exact Eq.to_iff (congrArg (fun n : Nat => total = n) ((SixProphetOffenses.textualCase human divine).2 h d).1)


end Bible.InquiryAgreements

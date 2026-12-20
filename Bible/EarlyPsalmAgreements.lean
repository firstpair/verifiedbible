import VerifiedTalmud.PsalmOfFlightNotLament
import VerifiedTalmud.EasyMitzvaOfSukka
import VerifiedTalmud.SpiderThreadAndWagonRope
import VerifiedTalmud.DavidFramesHisDearChapterWithAshrei
import VerifiedTalmud.OgAndTheThreeTens
import VerifiedTalmud.HandsFullOfBlood
import VerifiedTalmud.GravityBeforePrayerProofTexts
import VerifiedTalmud.LoveAndFearInTheDreams
import VerifiedTalmud.CushTheBenjaminite
import VerifiedTalmud.HandsOfTheRighteous
import VerifiedTalmud.AngelicConsultations
import VerifiedTalmud.HiddenTreasureBeforeCreation
import VerifiedTalmud.DozingDrinkerAtTheTavern
import VerifiedTalmud.ConspiracyOfTheWickedIsNotCounted
import VerifiedTalmud.FoundationsThreeReadings
import VerifiedTalmud.SurroundedByMitzvotDavidAtTheBath
import VerifiedTalmud.TwoReadingsOfTheFoolishNation
import VerifiedTalmud.ThankfulOnlyToThePatriarchs
import VerifiedTalmud.BedNorthToSouthAndNoMiscarriage
import VerifiedTalmud.ChildFromTheSelectedPart
import VerifiedTalmud.EarPegReading

namespace Bible.EarlyPsalmAgreements
open Talmud

/-! Psa.2.1 Psa.3.1 | david absalom | Why might the heading of David’s flight surprise the reader?
Berakhot compares the nations’ tumult with trouble in David’s own house. The Hebrew heading at Psalm 3:1 calls the flight a psalm. The question expects a lament. In the imported coding the expected title has code 2 and a psalm has code 1. -/
theorem flight (title : Nat) :
    title = PsalmOfFlightNotLament.expectedTitle true ↔ title = 2 := by
  rw [PsalmOfFlightNotLament.consequence.2.1]

/-! Psa.2.3 |  | What makes a test in oppressive heat comparable?
The discussion invokes casting off bonds when describing a rejected obligation. In its model of the sukkah test, when heat is present the fairness check depends on whether Israel experiences the heat as well. -/
theorem heat (shared : Bool) : EasyMitzvaOfSukka.fairTest true shared = true ↔ shared = true := by
  cases shared
  · rw [EasyMitzvaOfSukka.consequence.2.2]
  · rw [EasyMitzvaOfSukka.consequence.2.1]

/-! Psa.2.8 Psa.20.5 |  | How do the offer to ask and the request for life come together?
The discussion reads the invitation to ask alongside the verse about asking for life. Its model requires both the preceding sight and the offer. With the offer given, the remaining condition is the sight. -/
theorem request (saw : Bool) : SpiderThreadAndWagonRope.asksLife saw true = true ↔ saw = true := by
  rw [(SpiderThreadAndWagonRope.consequence saw true).2]; simp

/-! Psa.1.1 Psa.2.13 | david | Why read the beginning of the first psalm alongside the end of the second?
Berakhot treats the two as one unit framed by the Hebrew word ashrei. For a cherished unit that begins that way, the remaining test is whether it also ends that way. -/
theorem frame (closes : Bool) : DavidFramesHisDearChapterWithAshrei.framedByAshrei true true closes = true ↔ closes = true := by
  rw [(DavidFramesHisDearChapterWithAshrei.textualCase true closes).2]
  cases closes <;> decide

/-! Psa.3.8 | og | How does the mountain in the story of Og match the camp?
The discussion associates the verse about broken teeth with a story about Og. The mountain is measured to match a camp of three parasangs. Given that camp size, matching it is equivalent to the mountain having the same measure. -/
theorem mountain (camp size : Nat) (c : camp = 3) : size = camp ↔ size = 3 := by
  exact ⟨(OgAndTheThreeTens.textualCase camp size).2 c,fun h => h.trans c.symm⟩

/-! Psa.5.5 Psa.5.6 Isa.1.15 |  | Which qualifications belong to the two rebukes?
The discussion places the psalm’s language about dwelling in God’s presence beside Isaiah’s image of hands full of blood. Its two tests use different pairs of conditions. Both hold exactly when both pairs hold. -/
theorem rebukes (thought deliberate hand adultery : Bool) :
    (HandsFullOfBlood.barredFromPresence thought deliberate = true ∧ HandsFullOfBlood.handsFullOfBlood hand adultery = true) ↔
    (thought = true ∧ deliberate = true) ∧ (hand = true ∧ adultery = true) := by
  rw [(HandsFullOfBlood.textualCase thought deliberate).2, (HandsFullOfBlood.consequence hand adultery).2]

/-! Psa.5.8 |  | When can a verse about entering in reverence establish a general rule for prayer?
The comparison tests whether the verse describes an exceptional individual or admits a different plain reading. Either objection prevents using that verse as a general proof under this test. -/
theorem prayer (special other : Bool) :
    GravityBeforePrayerProofTexts.provesGravity special other = true ↔ special = false ∧ other = false := by
  cases special
  · cases other
    · rw [GravityBeforePrayerProofTexts.consequence.2.2]; decide
    · rw [GravityBeforePrayerProofTexts.consequence.2.1]; decide
  · rw [(GravityBeforePrayerProofTexts.textualCase other).2]; simp

/-! Psa.5.12 Psa.30.20 |  | What distinguishes the two dream verses about love and fear?
The passages mention those who love the name and those who fear God. In the dream comparison, when the first verse is present, the attribution to love alone turns on the absence of the second. -/
theorem dreams (fear : Bool) :
    LoveAndFearInTheDreams.servesFromLove true fear = true ↔ fear = false := by
  rw [(LoveAndFearInTheDreams.consequence fear).2]
  cases fear <;> decide

/-! Psa.7.1 |  | Is Cush treated as a second personal name in this reading?
The Hebrew heading of Psalm 7 mentions Cush the Benjaminite. The discussion treats the description as an epithet for Saul. With the word Cush fixed, the model still requires that identification. -/
theorem epithet (saul : Bool) : CushTheBenjaminite.epithet true saul = true ↔ saul = true := by
  cases saul
  · rw [(CushTheBenjaminite.textualCase true).2.2]
  · rw [(CushTheBenjaminite.textualCase true).2.1]

/-! Psa.8.4 Isa.48.13 |  | How does reading the plural as fingers affect the objection about creation?
Isaiah mentions a hand and a right hand. The psalm describes fingers. The Talmudic comparison tests whether a plural expression counts as hands. A reading as fingers removes that objection even when the form is plural. -/
theorem fingers (f : Bool) : HandsOfTheRighteous.objection true f = true ↔ f = false := by
  rw [(HandsOfTheRighteous.consequence true f).2]; simp

/-! Psa.8.5 |  | How many replies precede the final response in the consultation about humanity?
The question about humanity is voiced twice in this account. The imported list records two objections and one different response. Count the two kinds independently. -/
theorem responses (a b : Nat) :
    (a = AngelicConsultations.response.count false ∧ b = AngelicConsultations.response.count true) ↔ a = 2 ∧ b = 1 := by
  rw [AngelicConsultations.textualCase.2.1, AngelicConsultations.textualCase.2.2]

/-! Psa.8.5 | moses | How far short of a thousand is the span named in the angels’ objection?
In the account of Moses ascending, the same question about humanity accompanies a description of the Torah as a hidden treasure. The three stated components give 974 generations. The additional number needed to reach a thousand is uniquely determined. -/
theorem generations (h t u n : Nat) (span : HiddenTreasureBeforeCreation.beforeCreation h t u) :
    h * 100 + t * 10 + u + n = 1000 ↔ n = 26 := by
  refine ⟨(HiddenTreasureBeforeCreation.consequence h t u n).2 span,?_⟩
  intro eq
  rw [(HiddenTreasureBeforeCreation.textualCase h t u).2 span,eq]

/-! Psa.9.30 |  | Why is drowsiness alone insufficient in the tavern story?
The discussion takes up the psalm’s image of lying in wait. Its account of a dozing visitor includes alternative explanations. Test the literary model with and without the explanation of night work. -/
theorem tavern (night : Bool) : DozingDrinkerAtTheTavern.arrest true false false night = true ↔ night = false := by
  cases night
  · rw [DozingDrinkerAtTheTavern.consequence.2.2.2.2]; decide
  · rw [DozingDrinkerAtTheTavern.consequence.2.2.2.1]; decide

/-! Psa.10.3 Isa.8.12 |  | How does the rule about a conspiracy change the larger count?
Shebna’s thirteen myriads outnumber Hezekiah’s eleven before the exclusion. In the model the excluded group contributes zero, reversing the order. The result depends on the exclusion rule. -/
theorem counted (a b : Nat) :
    (a = ConspiracyOfTheWickedIsNotCounted.counted true 13 ∧ b = ConspiracyOfTheWickedIsNotCounted.counted false 11) ↔ a = 0 ∧ b = 11 := by
  rw [ConspiracyOfTheWickedIsNotCounted.consequence.2.1,ConspiracyOfTheWickedIsNotCounted.consequence.2.2.1]

/-! Psa.10.4 |  | Can the two unnamed assignments of the readings about foundations be exchanged?
The passage gives two readings without assigning each by name. Ulla’s separate reading remains outside that choice. Swapping the first two assignments preserves validity. -/
theorem foundations (a b : Bool) : FoundationsThreeReadings.fits a b = true ↔ FoundationsThreeReadings.fits b a = true := by
  exact ⟨fun h => ((FoundationsThreeReadings.consequence a b).2 h).1,fun h => ((FoundationsThreeReadings.consequence b a).2 h).1⟩

/-! Psa.11.1 Psa.118.164 | david | What changes David’s distress in the bath?
The discussion links repeated praise to commandments surrounding David and recalls the Hebrew heading concerning the eighth. In the bath episode, remembering circumcision removes the modeled distress. -/
theorem bath (c : Bool) : SurroundedByMitzvotDavidAtTheBath.distressed true c = true ↔ c = false := by
  cases c
  · rw [(SurroundedByMitzvotDavidAtTheBath.consequence false).2.2.1]; decide
  · rw [(SurroundedByMitzvotDavidAtTheBath.consequence true).2.1]; decide

/-! Psa.13.1 Deu.32.21 |  | Which reading of the foolish nation receives code two?
The cited teaching compares the word for fool in two passages. The code for the Sadducees occurs precisely for Rabbi Eliezer in the second verse. -/
theorem foolish (p : Person) (v : Bool) :
    TwoReadingsOfTheFoolishNation.target p v = 2 ↔ p = Catalog.«rabbi-eliezer-b-hyrcanus» ∧ v = true :=
  (TwoReadingsOfTheFoolishNation.consequence p v).2

/-! Psa.15.3 |  | Is making God known enough for the particular credit requested?
The discussion directs attention to the patriarchs who did so first. Even when the act is granted, the model tests priority separately. -/
theorem priority (first : Bool) : ThankfulOnlyToThePatriarchs.credited true first = true ↔ first = true := by
  rw [(ThankfulOnlyToThePatriarchs.consequence first).2]

/-! Psa.16.14 Gen.25.24 |  | How many blessings does the expanded reading count?
The two passages are brought together in a traditional interpretation of blessing and birth. Count the statements in that interpretation. This is a textual count with no medical inference. -/
theorem blessings (n : Nat) : BedNorthToSouthAndNoMiscarriage.bedBlessings true true = n ↔ n = 2 := by
  exact ⟨(BedNorthToSouthAndNoMiscarriage.consequence n).2,fun h => by rw [h]; rfl⟩

/-! Psa.17.33 Psa.138.3 Psa.138.4 |  | How does the discussion distinguish a selected part from the whole?
The Hebrew excerpt joins the sifting of the path to “all my ways”. Douay begins 138:4 with the latter phrase. The reading of the two poetic passages uses selection as its image. In the imported interpretation, once selection is granted, the whole is excluded. This models the wording of the commentary. -/
theorem selection (whole : Bool) : ChildFromTheSelectedPart.formsChild true whole = true ↔ whole = false := by
  rw [(ChildFromTheSelectedPart.consequence true whole).2]; simp

/-! Psa.18.2 Deu.23.13 |  | Which image answers the question about the heavens declaring glory?
The passage connects the heavens’ declaration to rain and separately reads a word in Deuteronomy as a reminder about hearing improper speech. The two tests have independent inputs. -/
theorem hearing (rain improper : Bool) :
    (EarPegReading.declared rain = true ∧ EarPegReading.plug improper = true) ↔ rain = true ∧ improper = true := by
  rw [(EarPegReading.textualCase rain).2,(EarPegReading.consequence improper).2]

end Bible.EarlyPsalmAgreements

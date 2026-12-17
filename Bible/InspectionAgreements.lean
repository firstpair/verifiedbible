import VerifiedTalmud.AccidentalMarksForRabbiShimon
import VerifiedTalmud.DisputesLikeLeprousMarks
import VerifiedTalmud.HeadAndFeetNotIncluded
import VerifiedTalmud.LeprousMarkHeadToFeet
import VerifiedTalmud.QuarantinedLeperSentOut
import VerifiedTalmud.YochananOnBleedingAfterImmersion
import VerifiedTalmud.LeperWhoEnteredHisBoundary
import VerifiedTalmud.NadavReportedRecipients
import VerifiedTalmud.LeperLawsAsWritten
import VerifiedTalmud.PriestSprinklesLepersOfferings
import VerifiedTalmud.ShavingAndBirdsOnlyForConfirmedLeper

import VerifiedTalmud.TwoLambsOfTheLeper
import VerifiedTalmud.SotaAndLeperStandBeforeTheLord
import VerifiedTalmud.HandAndVessel
import VerifiedTalmud.TwoPriestsReceiveTheLepersBlood
import VerifiedTalmud.RemnantOilAndAtonementBeforeHeaven
import VerifiedTalmud.PoorLeperBringsTheRichOffering
import VerifiedTalmud.ExceptClauseExcludesFully
import VerifiedTalmud.VowFromTheHouseAndTheLeprousHouse
import VerifiedTalmud.HalitzaMeansRemoval
import VerifiedTalmud.FirstSightingOfALeper

import VerifiedTalmud.DischargeMeasureDispute
import VerifiedTalmud.ZavaAndTheSpacedGorings
import VerifiedTalmud.StainsWereDecreedForLeniency
import VerifiedTalmud.AbayeTwoExceptions
import VerifiedTalmud.WarningForTheMenstruant
import VerifiedTalmud.BirthPurifiesWhichZavaDays
import VerifiedTalmud.BloodOnAccountOfTheChild
import VerifiedTalmud.DryBloodOfTheMenstruant

import VerifiedTalmud.CircumcisionAfterSunrise
import VerifiedTalmud.SeparateNearTheTimeOfHerPeriod
import VerifiedTalmud.FirstSightingOfZivaByAccident
import VerifiedTalmud.BirdSinOfferingForADoubt
import VerifiedTalmud.DayOldInfantAndZiva
import VerifiedTalmud.OneDayOldZav
import VerifiedTalmud.TumtumAndTheTempleEntry

namespace Bible.InspectionAgreements
open Talmud Talmud.Catalog

/-! Lev.13.2 |  | Which reading excludes a mark that arose by accident?
The question assumes a mark appearing after the giving of the Torah. With those circumstances fixed, Rabbi Shimon’s position accounts for the exception. -/
theorem accident (shimon : Bool) : AccidentalMarksForRabbiShimon.markDefiles true true shimon = false ↔ shimon = true := by
  rw [(AccidentalMarksForRabbiShimon.textualCase shimon).2]
  cases shimon <;> decide

/-! Lev.13.2 Lev.13.12 Lev.13.14 |  | Does the comparison with a dispute carry over to the number of examiners?
The discussion draws lessons about daylight and sight from the examination. The choice of Aaron or one of his sons permits one examiner. A dispute still takes three judges. -/
theorem panel (dispute : Bool) : DisputesLikeLeprousMarks.examiners dispute = 3 ↔ dispute = true := by
  cases dispute
  · rw [DisputesLikeLeprousMarks.consequence.2.1]; decide
  · rw [DisputesLikeLeprousMarks.consequence.2.2]; decide

/-! Lev.13.12 |  | Does the required coverage include the head and feet?
In the reading that treats both limits as exclusive, a part of the stated range needs coverage precisely when it is away from the endpoints. -/
theorem ends (endpoint : Bool) : HeadAndFeetNotIncluded.mustCover endpoint false = true ↔ endpoint = false :=
  (HeadAndFeetNotIncluded.textualCase endpoint).2

/-! Lev.13.12 |  | Do the two readings of the limits agree at the head, midpoint and feet?
Compare three positions on the discussion’s scale with the rule excluding endpoints. Only the midpoint of these three must be covered. The numbers mark positions in the illustration. -/
theorem middle (x : Nat) (sample : x = 0 ∨ x = 5 ∨ x = 10) : LeprousMarkHeadToFeet.within 0 10 x = true ↔ HeadAndFeetNotIncluded.mustCover (decide (x = 0 ∨ x = 10)) false = true := by
  rw [(HeadAndFeetNotIncluded.textualCase _).2]
  have h := LeprousMarkHeadToFeet.consequence.2
  cases sample
  case inr other =>
    cases other
    · subst x; rw [h.2.2]; decide
    · subst x; rw [h.2.1]; decide
  · subst x; rw [h.1]; decide

/-! Lev.13.45 Lev.13.46 |  | Why does the phrase about all the days matter for someone under observation?
The discussion distinguishes tearing garments from leaving the camp. In the case still awaiting a decision, exclusion depends on reading all the days as including that interval. -/
theorem days (included : Bool) : QuarantinedLeperSentOut.sentOut false included = true ↔ included = true :=
  (QuarantinedLeperSentOut.consequence included).2

/-! Lev.13.45 |  | Which town appears in the parallel account about speaking of distress?
The discussion quotes the public cry and recounts a case after immersion. Of the two places compared here, Rav Yosef’s report names Pumbedita. This identifies the setting of the report only. -/
theorem town (town : String) (choices : town = "Pumbedita" ∨ town = "Sura") : YochananOnBleedingAfterImmersion.curedLikewise «rav-yosef-b-chiyya» town = true ↔ town = "Pumbedita" := by
  cases choices <;> subst town
  · rw [YochananOnBleedingAfterImmersion.consequence.2.1]; decide
  · rw [YochananOnBleedingAfterImmersion.consequence.2.2]; decide

/-! Lev.13.46 |  | Does crossing the boundary alone entail lashes?
Rav Hisda reads dwelling outside as a positive command. In the model, once entry is established, lashes still depend on a separate prohibition. -/
theorem boundary (prohibition : Bool) : LeperWhoEnteredHisBoundary.lashed true prohibition = true ↔ prohibition = true := by
  cases prohibition
  · rw [(LeperWhoEnteredHisBoundary.textualCase true).2.1]
  · rw [(LeperWhoEnteredHisBoundary.consequence true).2.1]

/-! Lev.13.46 |  | Who was asked why the person must dwell alone?
The short and expanded accounts agree on the recipient of the question. Only the alternative report names Rabbi Yehoshua ben Levi. -/
theorem recipient (report : NadavReportedRecipients.Report) : NadavReportedRecipients.recipient report = «rabbi-yehoshua-b-levi» ↔ report = .alternative :=
  (NadavReportedRecipients.alternative report).2

/-! Lev.14.2 |  | How strictly does the prescribed form govern this rite?
Rav Pappa treats the wording about the law of purification as decisive for this particular rite. The comparison makes no inference about other ceremonies. -/
theorem written (asWritten : Bool) : LeperLawsAsWritten.valid asWritten = true ↔ asWritten = true :=
  (LeperLawsAsWritten.textualCase asWritten).2

/-! Lev.14.2 |  | When may the priest sprinkle on another person’s behalf?
In a discussion of prohibited benefit, the need for the owner’s intent makes a difference. The sin and guilt offerings for this purification are the exception among the cases compared. -/
theorem sprinkle (purification : Bool) : PriestSprinklesLepersOfferings.maySprinkle (PriestSprinklesLepersOfferings.requiresIntent purification) = true ↔ purification = true := by
  cases purification
  · rw [PriestSprinklesLepersOfferings.textualCase.2.2]
  · rw [PriestSprinklesLepersOfferings.textualCase.2.1]

/-! Lev.14.3 |  | Who needs both shaving and birds?
The discussion reads healing as the end of a confirmed condition. The passing of a period of observation alone requires neither of these two rites. -/
theorem birds (confirmed : Bool) : ShavingAndBirdsOnlyForConfirmedLeper.purificationRites confirmed = 2 ↔ confirmed = true := by
  cases confirmed
  · rw [ShavingAndBirdsOnlyForConfirmedLeper.textualCase.2.2]; decide
  · rw [ShavingAndBirdsOnlyForConfirmedLeper.textualCase.2.1]; decide

/-! Lev.14.10 |  | What makes an unequal pair acceptable?
The discussion finds a preference for matching lambs in the explicit number two. For an unmatched pair, validity depends on the latitude inferred from the repeated word for lamb. -/
theorem lambs (latitude : Bool) : TwoLambsOfTheLeper.validPair false latitude = true ↔ latitude = true := by
  have h := (TwoLambsOfTheLeper.consequence false).2
  cases latitude
  · rw [h.1]
  · rw [h.2]

/-! Lev.14.11 |  | Who stands at the gate before the Lord?
The priest presents the person seeking purification. A parallel instruction places a woman undergoing the ordeal there too. Either case supplies the reason to stand at the gate. -/
theorem gate (ordeal purification : Bool) : SotaAndLeperStandBeforeTheLord.atGate ordeal purification = true ↔ ordeal = true ∨ purification = true :=
  (SotaAndLeperStandBeforeTheLord.consequence ordeal purification).2

/-! Lev.14.13 |  | Can receipt in a vessel serve the same destination as receipt by hand?
The hand carries the blood to the person and the vessel carries it to the altar. A route ends at the person precisely when its mode of receipt matches the hand route. -/
theorem route (mode : HandAndVessel.Mode) : HandAndVessel.route mode = .person ↔ mode = .hand :=
  (HandAndVessel.distinct mode .hand).2

/-! Lev.14.13 |  | Which portion does the priest receive directly in his hand?
The discussion distinguishes the blood applied to the person from the portion for the altar. Only the former follows the hand route. -/
theorem hand (person altar : Bool) : TwoPriestsReceiveTheLepersBlood.byHand person altar = true ↔ person = true ∧ altar = false :=
  (TwoPriestsReceiveTheLepersBlood.textualCase person altar).2

/-! Lev.14.18 |  | Why does the oil remaining in the palm matter?
The discussion distinguishes fulfillment of the offering obligation from atonement before Heaven. With the first settled, the second turns on applying the remaining oil. -/
theorem oil (applied : Bool) : RemnantOilAndAtonementBeforeHeaven.atonedBeforeHeaven true applied = true ↔ applied = true := by
  rw [(RemnantOilAndAtonementBeforeHeaven.consequence true applied).2.2]

/-! Lev.14.21 |  | Who may use the less costly offering?
The passage provides for a person of limited means. Holding the cheaper offering fixed, the discussion restricts fulfillment by that route to the person who qualifies for the concession. -/
theorem means (poor : Bool) : PoorLeperBringsTheRichOffering.fulfills poor false = true ↔ poor = true := by
  rw [(PoorLeperBringsTheRichOffering.consequence poor).2]

/-! Lev.14.34 |  | Does location alone bring every house under the rule?
The cited interpretation restricts the houses covered by the law. Even within the specified land it excludes a house belonging to a gentile. -/
theorem house (excludedOwner : Bool) : ExceptClauseExcludesFully.contracts true excludedOwner = true ↔ excludedOwner = false := by
  have h := (ExceptClauseExcludesFully.textualCase true).2
  cases excludedOwner
  · rw [h.1]; decide
  · rw [h.2]; decide

/-! Lev.14.38 |  | What if the priest announces quarantine away from the doorway?
The preferred place is beside the lintel. For a priest standing elsewhere the ruling depends on whether the text permits the declaration from any location. -/
theorem door (anyPlace : Bool) : VowFromTheHouseAndTheLeprousHouse.quarantineValid false anyPlace = true ↔ anyPlace = true := by
  have h := (VowFromTheHouseAndTheLeprousHouse.consequence false).2
  cases anyPlace
  · rw [h.2]
  · rw [h.1]

/-! Lev.14.40 Num.31.3 |  | How do the stones in the wall help explain removing a shoe?
The discussion compares the verb for taking stones out with a military use in Numbers. Given the stone example, removal follows once the competing interpretation of girding for battle is set aside. -/
theorem stones (rival : Bool) : HalitzaMeansRemoval.readAsRemoval true rival = true ↔ rival = false :=
  (HalitzaMeansRemoval.textualCase rival).2

/-! Lev.15.2 |  | Does the first occurrence establish ritual impurity through carrying?
The discussion distinguishes a first occurrence in an ordinary case from one in a person already subject to the skin affliction rules. Rava applies the inclusion to the latter case. -/
theorem first (afflicted : Bool) : FirstSightingOfALeper.defilesByCarrying true afflicted = true ↔ afflicted = true := by
  cases afflicted
  · rw [(FirstSightingOfALeper.textualCase false).2.1]
  · rw [FirstSightingOfALeper.consequence.2.1]

/-! Lev.15.3 |  | When do the two proposed measures disagree?
Compare a rule accepting any positive amount with a rule requiring a specified minimum. For a positive amount, disagreement means falling strictly below that minimum. -/
theorem measure (minimum amount : Nat) (positive : 0 < amount) : (0 < amount ∧ ¬ minimum ≤ amount) ↔ amount < minimum :=
  ⟨fun h => Nat.lt_of_not_ge h.2, (DischargeMeasureDispute.consequence minimum amount).2 positive⟩

/-! Lev.15.3 |  | What limits the analogy between successive and spaced events?
The discussion of an ox that gores tests whether successive events necessarily count like events on separate days. The cited contrast assigns one rule to the number of occurrences and the other to days. -/
theorem count (male : Bool) : ZavaAndTheSpacedGorings.zavByCount male true = true ↔ male = true := by
  have h := (ZavaAndTheSpacedGorings.consequence true).2
  cases male
  · rw [h.2.1]
  · rw [h.1]

/-! Lev.15.19 |  | When can another source explain a stain?
In the absence of direct evidence of bleeding, the discussion allows a stain to be attributed to another source. That attribution is precisely what removes ritual impurity in this case. -/
theorem stain (attributed : Bool) : StainsWereDecreedForLeniency.stainImpure false attributed = false ↔ attributed = true := by
  rw [(StainsWereDecreedForLeniency.textualCase attributed).2.1]
  cases attributed <;> decide

/-! Lev.15.24 |  | Where does the citation end and the interpretation begin?
Abaye’s two exceptions frame the discussion. Its three-word quotation begins at word 23 counting from zero. The gloss about the continuing possibility of marriage begins immediately after those words. -/
theorem abaye (position : Nat) : position ∈ AbayeTwoExceptions.atWords ["אפילו", "בשעת", "נדתה", "תהא", "בה", "הויה"] ↔ ∃ start ∈ AbayeTwoExceptions.atWords ["ותהי", "נדתה", "עליו"], position = start + 3 := by
  rw [AbayeTwoExceptions.analysis.2.2.2, AbayeTwoExceptions.analysis.2.2.1]
  simp

/-! Lev.15.24 Lev.18.19 |  | What case does the warning about immediate withdrawal address?
The discussion distinguishes advance warning from a disclosure during intercourse. Its ruling against immediate withdrawal concerns the latter case. -/
theorem warning (during : Bool) : WarningForTheMenstruant.separateAtOnce during = false ↔ during = true :=
  (WarningForTheMenstruant.consequence during).2

/-! Lev.15.25 |  | Which days does the birth rule include?
Rabbi Levi restricts the ruling to days eligible for the longer status. Rav also includes days eligible for the shorter status. The views therefore agree in the longer case. -/
theorem birth (levi longer : Bool) : BirthPurifiesWhichZavaDays.birthPurifies levi longer = true ↔ levi = false ∨ longer = true :=
  (BirthPurifiesWhichZavaDays.textualCase levi longer).2

/-! Lev.15.25 |  | Why distinguish labor from other causes beyond a woman’s control?
The discussion reads the possessive in the verse through the period of ritual purity that follows childbirth. Within the two cases considered, that subsequent period identifies the exclusion. -/
theorem labor (child : Bool) : BloodOnAccountOfTheChild.zavaBlood child = false ↔ BloodOnAccountOfTheChild.purityAfter child = true := by
  rw [(BloodOnAccountOfTheChild.consequence child).2]
  cases BloodOnAccountOfTheChild.purityAfter child <;> decide

/-! Lev.15.25 |  | Does the settled ruling cover material that was dry from the start?
The passage establishes ritual impurity for blood that was wet before drying. A false result here marks a question left open about the original state. -/
theorem dry (initiallyWet : Bool) : DryBloodOfTheMenstruant.settledImpure initiallyWet true = true ↔ initiallyWet = true :=
  (DryBloodOfTheMenstruant.textualCase initiallyWet).2

/-! Lev.15.26 Lev.15.32 |  | Why does counting a clean day affect the time of immersion?
The discussion compares someone who must count a clean day with a case allowing immersion that same day. Holding the comparison fixed isolates the effect of the counting requirement. -/
theorem sunrise (countDay : Bool) : CircumcisionAfterSunrise.immerseBeforeSunrise countDay true = false ↔ countDay = true := by
  have h := (CircumcisionAfterSunrise.consequence true).2
  cases countDay
  · rw [h.2]; decide
  · rw [h.1]; decide

/-! Lev.15.31 |  | What triggers the precaution for a married couple?
The teaching reads the instruction to keep apart as extending to the interval near the expected period. For a married couple, the timing determines whether this particular precaution applies. -/
theorem near (nearTime : Bool) : SeparateNearTheTimeOfHerPeriod.mustSeparate nearTime true = true ↔ nearTime = true := by
  have h := (SeparateNearTheTimeOfHerPeriod.textualCase true).2
  cases nearTime
  · rw [h.2]
  · rw [h.1]

/-! Lev.15.32 |  | When does an accidental occurrence cease to count?
The comparison with a seminal emission admits even an accidental first occurrence. The second requires a different assessment. Holding the cause fixed exposes the difference between the first two occurrences. -/
theorem second (n : Nat) (early : n = 1 ∨ n = 2) : FirstSightingOfZivaByAccident.counts n true = true ↔ n = 1 := by
  cases early <;> subst n
  · rw [FirstSightingOfZivaByAccident.textualCase.2.1]; decide
  · rw [FirstSightingOfZivaByAccident.consequence.2.1]; decide

/-! Lev.15.33 |  | Does bringing the bird resolve whether it may be eaten?
The comparison permits a bird offering in a case of doubt. For this offering the unresolved doubt still matters when the discussion turns to eating it. -/
theorem doubt (uncertain : Bool) : BirdSinOfferingForADoubt.eaten uncertain true = false ↔ uncertain = true := by
  have h := (BirdSinOfferingForADoubt.textualCase true).2
  cases uncertain
  · rw [h.2]; decide
  · rw [h.1]; decide

/-! Lev.15.33 |  | What includes an infant if the repeated noun is ordinary speech?
When repetition carries no additional force, inclusion rests on the concluding words male or female. The discussion takes those words to cover every age. -/
theorem infant (closing : Bool) : DayOldInfantAndZiva.infantIncluded false closing = true ↔ closing = true :=
  (DayOldInfantAndZiva.consequence closing).2

/-! Lev.15.33 |  | Do the two discussions agree when the closing words apply?
One approach gives weight to the doubled noun. The other relies on the closing classification. With the closing words in force, both discussions include the infant even if the repetition carries no weight. -/
theorem age (doubled : Bool) : OneDayOldZav.includesInfant doubled true = true ↔ DayOldInfantAndZiva.infantIncluded doubled true = true := by
  constructor
  · intro _
    cases doubled
    · exact (DayOldInfantAndZiva.consequence true).2.mpr rfl
    · exact (DayOldInfantAndZiva.textualCase true).2
  · exact fun _ => (OneDayOldZav.consequence doubled).2

/-! Lev.15.33 |  | What further condition does the discussion place on liability for Temple entry?
The discussion compares the closing classification with the wording about exclusion from the camp. With ritual impurity assumed, this reading requires definite classification under the terms of that verse. -/
theorem entry (definite : Bool) : TumtumAndTheTempleEntry.liableEntry definite true = true ↔ definite = true :=
  (TumtumAndTheTempleEntry.textualCase definite).2

end Bible.InspectionAgreements

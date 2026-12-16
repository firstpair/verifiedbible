import VerifiedTalmud.ArkOfTheCommunityOrOfMoses
import VerifiedTalmud.TwoGoatsIdenticalInThreeWays
import VerifiedTalmud.ScapegoatJuxtaposedForAtonementOrLooks
import VerifiedTalmud.ScapegoatsAlikeAndTheMajority
import VerifiedTalmud.FlickeringCoalsForTheIncense
import VerifiedTalmud.SevenDownwardForTheGoat
import VerifiedTalmud.GoatAtonementFromItsOwnPlace
import VerifiedTalmud.GoatAtonesForThreeImpurities
import VerifiedTalmud.BloodBroughtInsideToAtone
import VerifiedTalmud.SharedIncenseAtonement
import VerifiedTalmud.BloodOfBullAndGoatNotNullified
import VerifiedTalmud.CirclingOrStandingAtTheGoldenAltar
import VerifiedTalmud.MixedBloodOfBullAndGoat
import VerifiedTalmud.AtonedAndFinished
import VerifiedTalmud.AtonementAndCompletion
import VerifiedTalmud.BullsBloodAtonesForThePriests
import VerifiedTalmud.ClothBetweenHandAndOffering
import VerifiedTalmud.FiveImmersionsTenSanctifications
import VerifiedTalmud.TwoVersesBothNeeded
import VerifiedTalmud.PassageInOrderExceptFromThisVerse
import VerifiedTalmud.OneCampForTheYomKippurBull
import VerifiedTalmud.CrimsonStripAndTheSecondConfession
import VerifiedTalmud.FourKindsOfAtonement
import VerifiedTalmud.TheHighPriestConfessesOverHisBull
import VerifiedTalmud.UnknownSinAtonement
import VerifiedTalmud.AllAtonedByTheScapegoat
import VerifiedTalmud.ArkCoverAndSanctifiedPlace
import VerifiedTalmud.OrderOfTheYomKippurService

namespace Bible.AtonementAgreements
open Talmud

/-! Deu.10.1 Exo.25.10 Lev.16.2 | moses | Who makes the ark in the two addresses?
Exodus gives the community a plural command. In Deuteronomy Moses recalls a singular one. Abba Hanan reconciles them by distinguishing the people’s conduct. In his reading the community takes responsibility when Israel does God’s will. -/
theorem ark (obeys : Bool) :
    ArkOfTheCommunityOrOfMoses.fromCommunity Catalog.«abba-hanan» obeys = true ↔ obeys = true := by
  exact (ArkOfTheCommunityOrOfMoses.textualCase obeys).2

/-! Lev.16.3 Lev.16.5 Lev.16.6 Lev.9.3 Exo.30.34 Num.10.2 | aaron moses | Why does the discussion assign the calf to Aaron personally?
The spices and silver trumpets illustrate commands addressed to Moses. Here the text also distinguishes what Israel supplies from Aaron’s own offering, as at the inauguration. The reading of personal ownership depends on the extra possessive in Hebrew once the calf is already identified. -/
theorem personal (written redundant : Bool) :
    ArkOfTheCommunityOrOfMoses.ownBull written redundant = true ↔
    (written = true ∧ redundant = true) := by
  exact (ArkOfTheCommunityOrOfMoses.consequence written redundant).2

/-! Lev.16.5 Lev.16.7 |  | What does the threefold comparison add to the shorter test of likeness?
The shorter test compares appearance and value. Adding height gives exactly the three features listed in the fuller account. The calculation concerns the ideal pair. -/
theorem likeness (look height value : Bool) :
    TwoGoatsIdenticalInThreeWays.idealPair look height value = true ↔
    (ScapegoatsAlikeAndTheMajority.equalPair look value = true ∧ height = true) := by
  rw [(TwoGoatsIdenticalInThreeWays.consequence look height value).2, (ScapegoatsAlikeAndTheMajority.consequence look value).2]
  grind

/-! Lev.16.5 Lev.16.7 Lev.16.8 Lev.16.9 Lev.16.10 |  | Must every valid pair be identical?
The repetition of the word for goat is read as broadening acceptance. Fix this reading. The exception to the ideal of identical animals is then exactly the case in which they differ. -/
theorem exceptionCase (identical : Bool) :
    (TwoGoatsIdenticalInThreeWays.goatsValid identical true = true ∧ identical ≠ true) ↔
    identical = false := by
  rw [(TwoGoatsIdenticalInThreeWays.textualCase identical).2]
  cases identical <;> decide

/-! Lev.16.7 Lev.16.15 Lev.16.33 |  | Does placing the goats together also determine whom they represent?
One reading transfers the inner goat’s limitation to the people across to the live goat. The other uses the pairing to infer likeness alone. In the case of the priests, extending the comparison to atonement changes the answer. -/
theorem juxtaposition (scope : Bool) :
    ScapegoatJuxtaposedForAtonementOrLooks.atonesForPriests true scope = true ↔ scope = false := by
  cases scope
  · rw [ScapegoatJuxtaposedForAtonementOrLooks.consequence.2.2]
    decide
  · rw [ScapegoatJuxtaposedForAtonementOrLooks.textualCase.2.1]
    decide

/-! Lev.16.12 Lev.16.13 | aaron | When must the coals meet the description in the verse?
The verse describes what is taken into the sanctuary. Abaye distinguishes a live glow from fading embers. In the discussion the test applies at the time of taking. -/
theorem coals (glowing fading : Bool) :
    FlickeringCoalsForTheIncense.bringsFrom glowing fading = true ↔
    (glowing = true ∧ fading = false) := by
  exact (FlickeringCoalsForTheIncense.textualCase glowing fading).2

/-! Lev.16.14 Lev.16.15 |  | How does the comparison to the calf determine the count for the goat?
The discussion distinguishes one upward application from seven downward. The clause “as he did” transfers the latter count to the goat. The total here follows that interpretive division of verse 14. -/
theorem eight (total : Nat) :
    total = SevenDownwardForTheGoat.sprinkles true true + SevenDownwardForTheGoat.sprinkles false true ↔
    total = 8 := by
  rw [(SevenDownwardForTheGoat.textualCase true).2, (SevenDownwardForTheGoat.consequence true).2.1]

/-! Lev.16.16 |  | Where do Rabbi Shimon and Rabbi Yehuda locate the inference?
Rabbi Shimon uses the sanctuary phrase here as his direct source. Rabbi Yehuda uses the wording for a different lesson. Their decisions about this particular source differ precisely when the phrase is supplied. -/
theorem localSource (phrase : Bool) :
    GoatAtonementFromItsOwnPlace.ownPlace Catalog.«shimon-bar-yochai» phrase ≠
    GoatAtonementFromItsOwnPlace.ownPlace Catalog.«rabbi-yehudah-b-ilai» phrase ↔ phrase = true := by
  obtain ⟨a,b⟩ := (GoatAtonementFromItsOwnPlace.textualCase phrase).2
  rw [a,b]
  cases phrase <;> decide

/-! Lev.16.16 Lev.18.30 Lev.20.3 Num.35.34 |  | Which three uses of defilement enter the discussion?
The discussion first surveys the word across idolatry, forbidden relations and bloodshed. With idolatry already counted, reaching three requires both other examples. This is a count of candidate readings. -/
theorem impurities (relations bloodshed : Bool) :
    GoatAtonesForThreeImpurities.count true relations bloodshed = 3 ↔
    (relations = true ∧ bloodshed = true) := by
  constructor
  · cases relations <;> cases bloodshed <;> decide
  · rintro ⟨rfl,rfl⟩
    exact GoatAtonesForThreeImpurities.textualCase.2

/-! Lev.16.17 Lev.16.27 |  | When do the two readings of “to atone” agree?
In the discussion of blood brought inside, Rabbi Eliezer’s disqualification already applies on entry. Rabbi Shimon requires the inner act of atonement. Once it occurs their rulings coincide. -/
theorem entry (sprinkled : Bool) :
    BloodBroughtInsideToAtone.disqualified true sprinkled = BloodBroughtInsideToAtone.disqualified false sprinkled ↔
    sprinkled = true := by
  rw [(BloodBroughtInsideToAtone.textualCase sprinkled).2]
  exact (BloodBroughtInsideToAtone.consequence sprinkled).2

/-! Lev.16.12 Lev.16.13 Lev.16.17 | aaron | Where does the incense answer follow the list of beneficiaries?
The discussion names the priest, his household, fellow priests and all Israel. The two words for the assembly of Israel end that list. The identification of incense begins immediately after the second occurrence of those words. Offsets count words from zero. -/
theorem incense (offset : Nat) :
    SharedIncenseAtonement.atWords ["קהל","ישראל"] = [30,offset] ↔
    SharedIncenseAtonement.atWords ["הוי","אומר","זה","הקטרת","הקטורת"] = [offset + 2] := by
  rw [SharedIncenseAtonement.parallel.2.2.2, SharedIncenseAtonement.conclusion.2.2.2]
  simp
  omega

/-! Lev.16.18 Exo.30.10 |  | Why does the mixture matter for a proposed rule about cancellation?
The discussion reads “once” as requiring a single presentation. If the resulting mixture is available as a counterexample, the proposed general inference about one component cancelling the other fails even without treating the ram as exceptional. -/
theorem mixture (yoshiah novelty : Bool) :
    MixedBloodOfBullAndGoat.mixed yoshiah true = true ↔
    BloodOfBullAndGoatNotNullified.derivesNullification novelty (MixedBloodOfBullAndGoat.mixed yoshiah true) = false := by
  rw [(MixedBloodOfBullAndGoat.textualCase yoshiah).2, (BloodOfBullAndGoatNotNullified.textualCase novelty).2]
  decide

/-! Lev.16.18 |  | What stays constant when the priest’s position changes?
Rabbi Eliezer describes one position. The other account describes four. Both reach four corners, so the number of positions equals the number of corners only on the circling account. -/
theorem corners (stationary : Bool) :
    CirclingOrStandingAtTheGoldenAltar.placesStood stationary = CirclingOrStandingAtTheGoldenAltar.cornersSprinkled stationary ↔
    stationary = false := by
  cases stationary
  · rw [CirclingOrStandingAtTheGoldenAltar.textualCase.2.1,CirclingOrStandingAtTheGoldenAltar.textualCase.2.2]
    decide
  · rw [CirclingOrStandingAtTheGoldenAltar.consequence.2.1,CirclingOrStandingAtTheGoldenAltar.consequence.2.2]
    decide

/-! Lev.16.19 Lev.16.20 |  | When do the two tests for completion give different answers?
One account takes completion to follow atonement. The other explicitly includes all the required applications. They diverge only if atonement is affirmed while the applications remain incomplete. -/
theorem finished (atoned gifts : Bool) :
    (AtonedAndFinished.finished atoned = true ∧ AtonementAndCompletion.completed atoned gifts = false) ↔
    (atoned = true ∧ gifts = false) := by
  rw [(AtonedAndFinished.textualCase atoned).2]
  cases gifts
  · rw [(AtonementAndCompletion.consequence atoned).2]
  · rw [(AtonementAndCompletion.textualCase atoned).2]
    cases atoned <;> decide

/-! Lev.16.6 Lev.16.15 Lev.16.20 Lev.16.33 | aaron | Which group does the calf represent in the sanctuary impurity argument?
Rabbi Shimon distinguishes the calf for the priesthood from the goat for the people. Fixing the offering as the calf isolates the group boundary in this reading. -/
theorem priests (priesthood : Bool) :
    BullsBloodAtonesForThePriests.atones true priesthood = true ↔ priesthood = true := by
  obtain ⟨yes,no⟩ := (BullsBloodAtonesForThePriests.textualCase true).2
  cases priesthood
  · rw [no]
  · rw [yes]

/-! Lev.16.21 | aaron | Why can a cloth affect the placing of hands?
Fix the two hands specified in the passage. The discussion requires placement on the head with nothing intervening. The two conditions can fail independently. -/
theorem contact (head cloth : Bool) :
    ClothBetweenHandAndOffering.validPlacing 2 head cloth = true ↔
    (head = true ∧ cloth = false) := by
  obtain ⟨blocked,clear,offHead⟩ := (ClothBetweenHandAndOffering.textualCase cloth).2
  cases head
  · rw [offHead]
    simp
  · cases cloth
    · rw [clear]
      decide
    · rw [blocked]
      decide

/-! Lev.16.4 Lev.16.23 Lev.16.24 | aaron | How do five immersions correspond to ten sanctifications?
Rabbi Yehuda’s reading links removal of garments to putting them on. Counting two sanctifications per immersion makes ten the distinctive total for five immersions. The number of immersions comes from the discussion. -/
theorem washing (n : Nat) :
    FiveImmersionsTenSanctifications.sanctifications n = 10 ↔ n = 5 := by
  constructor
  · unfold FiveImmersionsTenSanctifications.sanctifications
    omega
  · rintro rfl
    exact (FiveImmersionsTenSanctifications.consequence 4).2.1

/-! Lev.16.23 |  | Why does the discussion retain both proof texts?
The discussion adjoining Aaron’s return distinguishes obligatory and voluntary offerings in its answer for Rabbi Elazar son of Rabbi Shimon. If either text is dropped, one of the two categories loses its stated basis. -/
theorem categories (required voluntary : Bool) :
    (TwoVersesBothNeeded.covered true required voluntary = true ∧
      TwoVersesBothNeeded.covered false required voluntary = true) ↔
    (required = true ∧ voluntary = true) := by
  exact (TwoVersesBothNeeded.textualCase required voluntary).2

/-! Lev.16.24 Lev.16.25 Lev.16.27 | aaron | Where does this reading stop assuming that written order is service order?
The discussion contrasts the altar passage with the removal of the calf and goat. In its boundary example verse 24 still falls within the ordered section while verse 25 marks the change. -/
theorem cutoff (verse : Nat) (near : verse = 24 ∨ verse = 25) :
    PassageInOrderExceptFromThisVerse.inOrder verse 25 = true ↔ verse = 24 := by
  rcases near with h|h <;> subst verse
  · rw [PassageInOrderExceptFromThisVerse.textualCase.2]
    decide
  · rw [PassageInOrderExceptFromThisVerse.consequence.2.1]
    decide

/-! Lev.16.27 Lev.16.28 Lev.4.12 |  | Does crossing one camp have the same consequence for both examples?
The comparison concerns the clothing of those taking the offerings outside. At the first boundary this discussion distinguishes the Day of Atonement case from its comparison case. The destination is a separate question. -/
theorem camp (day : Bool) :
    OneCampForTheYomKippurBull.garmentsImpure day 1 = true ↔ day = true := by
  obtain ⟨yes,no,_⟩ := OneCampForTheYomKippurBull.consequence.2
  cases day
  · rw [no]
  · rw [yes]

/-! Lev.16.6 Lev.16.11 Lev.16.21 Lev.16.30 | aaron | Why do two accounts of confession both arrive at three?
The second confession in the discussion names the priest, his household and fellow priests. The other count concerns kinds of wrongdoing. Doubling the latter gives six, so each count equals three even though they classify different things. -/
theorem confession (n kinds : Nat) (record : kinds = TheHighPriestConfessesOverHisBull.sinKinds) :
    n = CrimsonStripAndTheSecondConfession.confessFor 1 1 1 ↔ n = kinds := by
  have h := (TheHighPriestConfessesOverHisBull.consequence kinds).2 record
  rw [(CrimsonStripAndTheSecondConfession.consequence 1 1 1).2 rfl rfl rfl]
  omega

/-! Lev.16.30 Jer.3.14 Psa.88.33 |  | Which case receives immediate forgiveness in the fourfold discussion?
Jeremiah’s call to return supports the immediate case. The Psalm’s language of correction figures in a different stage. The immediate rule here requires repentance and a breach confined to a positive command. -/
theorem immediate (positive repentance : Bool) :
    FourKindsOfAtonement.forgivenAtOnce positive repentance = true ↔
    (positive = true ∧ repentance = true) := by
  obtain ⟨yes,no⟩ := (FourKindsOfAtonement.textualCase repentance).2
  cases positive
  · rw [no]
    simp
  · rw [yes]
    simp

/-! Lev.16.30 |  | How does knowledge affect the provisional offering case?
The discussion limits its inference to a particular doubtful offence. The model checks the restriction on confession and the restriction on what the day covers together. It makes no claim about all known sins. -/
theorem doubt (due known : Bool) :
    (UnknownSinAtonement.confessionCovers due = true ∧ UnknownSinAtonement.dayAtones known = true) ↔
    (due = false ∧ known = false) := by
  rw [(UnknownSinAtonement.textualCase due).2]
  have h := (UnknownSinAtonement.consequence known).2
  cases known
  · simp [UnknownSinAtonement.dayAtones]
  · rw [h.mpr rfl]
    simp

/-! Lev.16.33 |  | When are priests and people included in the same atonement?
Rabbi Yehuda groups them together for other transgressions. The discussion sets the sanctuary impurity case apart. Both the chosen interpretation and the category of offence therefore matter. -/
theorem common (yehuda other : Bool) :
    AllAtonedByTheScapegoat.sameAtonement yehuda other = true ↔
    (yehuda = true ∧ other = true) := by
  obtain ⟨yes,excluded,different⟩ := (AllAtonedByTheScapegoat.consequence yehuda other).2
  cases yehuda
  · rw [different]
    simp
  · cases other
    · rw [excluded]
      decide
    · rw [yes]
      decide

/-! Lev.16.2 Lev.16.14 Lev.16.33 |  | What if the Ark is absent from the sanctified place?
The discussion uses the Second Temple as the test case. Without the Ark the rite at the sanctified place remains possible in the broader reading. Insisting on the physical cover prevents that result. -/
theorem place (strict : Bool) :
    (ArkCoverAndSanctifiedPlace.atonesAt false true = true ∧ ArkCoverAndSanctifiedPlace.possible strict false = false) ↔
    strict = true := by
  rw [(ArkCoverAndSanctifiedPlace.consequence false).2.1]
  obtain ⟨no,yes⟩ := (ArkCoverAndSanctifiedPlace.textualCase false).2
  cases strict
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.16.4 Lev.16.23 Lev.16.32 Lev.16.34 | aaron | Where does Rabbi Nehemiah require an order that Rabbi Yehuda does not?
Both insist on order for the inner rites in white garments. The difference occurs in white garments outside, where Rabbi Nehemiah still requires the sequence. -/
theorem order (white inside : Bool) :
    (OrderOfTheYomKippurService.orderIndispensable true white inside = true ∧
      ¬ OrderOfTheYomKippurService.orderIndispensable false white inside = true) ↔
    (white = true ∧ inside = false) := by
  rw [(OrderOfTheYomKippurService.consequence true white inside).2, (OrderOfTheYomKippurService.textualCase white inside).2]
  cases white <;> cases inside <;> decide

/-! Lev.16.5 Lev.16.7 Lev.16.8 |  | Which pairs are valid but fall short of the ideal?
Take agreement in appearance, height and value as the three measures of likeness. Under the reading that allows a nonidentical pair, falling short on any one measure leaves a valid pair outside the ideal. This comparison holds the separate assignment of lots open. -/
theorem validException (look height value : Bool) :
    (TwoGoatsIdenticalInThreeWays.goatsValid (TwoGoatsIdenticalInThreeWays.idealPair look height value) true = true ∧
      TwoGoatsIdenticalInThreeWays.idealPair look height value ≠ true) ↔
    (look = false ∨ height = false ∨ value = false) := by
  rw [(TwoGoatsIdenticalInThreeWays.textualCase _).2]
  have ideal := (TwoGoatsIdenticalInThreeWays.consequence look height value).2
  rw [ne_eq,ideal]
  cases look <;> cases height <;> cases value <;> decide

end Bible.AtonementAgreements

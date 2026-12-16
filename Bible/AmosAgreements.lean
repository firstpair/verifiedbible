import VerifiedTalmud.TallShouldNotMarryTall
import VerifiedTalmud.RavSafraAndTheVerseInAmos
import VerifiedTalmud.HatredAndRobberyPenalties
import VerifiedTalmud.AmosAndIsaiahFrameTheRepeatedSequence
import VerifiedTalmud.PrayerAttireInTroubleAndPeace
import VerifiedTalmud.MountainsWindAndTheFace
import VerifiedTalmud.PillarsOfTheEarth
import VerifiedTalmud.TalkToldAtDeath
import VerifiedTalmud.AshreiWithoutNun
import VerifiedTalmud.AllThisAndOnlyPerhaps
import VerifiedTalmud.RoosterAndBatAwaitingTheLight
import VerifiedTalmud.BalsamGloss
import VerifiedTalmud.ExiledAtTheHeadOfTheExiles
import VerifiedTalmud.MournerAndGroomAtTheHead
import VerifiedTalmud.MournerAtTheHead
import VerifiedTalmud.UllaLineageRetort
import VerifiedTalmud.RabbiAndTheBurialCutoff
import VerifiedTalmud.TheFestivalComparisonForMourning
import VerifiedTalmud.SonOfTheFallen

namespace Bible.AmosAgreements
open Talmud

/-! Amo.2.9 | amos | Does the comparison with cedars decide the advice on height?
The verse describes the Amorite’s stature. A debate about priestly service then turns to a separate question about a match. In that advice hold the husband’s height fixed. -/
theorem stature (tallWife : Bool) :
    TallShouldNotMarryTall.advisedMatch true tallWife = true ↔ tallWife = false := by
  rw [(TallShouldNotMarryTall.consequence tallWife).2]
  simp

/-! Amo.3.2 | amos | Why did Rav Safra’s reputation fail to settle a question on Amos?
The praise concerns mastery of rabbinic teachings. The questioners extend it to interpreting a verse. The distinction holds even with all thirteen years of exemption granted. -/
theorem praise (verse : Bool) :
    (RavSafraAndTheVerseInAmos.exemption 13 true = 13 ∧ RavSafraAndTheVerseInAmos.expectedToAnswer true verse = true) ↔ verse = false := by
  rw [RavSafraAndTheVerseInAmos.textualCase.2.1]
  cases verse
  · rw [RavSafraAndTheVerseInAmos.consequence.2.2]; simp
  · rw [RavSafraAndTheVerseInAmos.consequence.2.1]; simp

/-! Amo.4.1 Lev.26.16 | amos | Which count belongs to the discussion of robbery?
Amos denounces oppression of the poor. The discussion distinguishes a list of three consequences of hatred from the first two consequences it names for robbery. The count of two is local to that pair. -/
theorem oppression (robbery : Bool) :
    HatredAndRobberyPenalties.plagues robbery + 1 = 3 ↔ robbery = true := by
  rw [← (HatredAndRobberyPenalties.consequence robbery).2]
  omega

/-! Amo.4.9 | amos | Where does the repeated verb occur in the discussion?
Between citations from Amos and Isaiah the same verb recurs at intervals of four words. Count from zero in the Talmud paragraph to distinguish the repeated chain from its biblical frame. -/
theorem chain (i : Nat) :
    i ∈ AmosAndIsaiahFrameTheRepeatedSequence.hits ↔ i = 24 ∨ i = 28 ∨ i = 32 := by
  rw [AmosAndIsaiahFrameTheRepeatedSequence.textualCase.2.1]
  simp

/-! Amo.4.12 | amos | How does a time of trouble change preparation for prayer?
The call to prepare for a meeting becomes a question of dress. Under the distinction drawn in the discussion the same attire cannot fit both circumstances. -/
theorem attire (dressed : Bool) :
    PrayerAttireInTroubleAndPeace.fitting true dressed = true ↔ PrayerAttireInTroubleAndPeace.fitting false dressed ≠ true := by
  rw [Ne, (PrayerAttireInTroubleAndPeace.consequence true dressed).2, (PrayerAttireInTroubleAndPeace.consequence false dressed).2]
  cases dressed <;> decide

/-! Amo.4.13 Gen.1.27 Gen.2.7 | amos adam | Can two verbs establish two creators?
The objection pairs forming mountains with creating wind. Apply the proposed rule also to the two descriptions of Adam. With two verbs in both cases, the disputed premise alone controls the inference. -/
theorem verbs (rule : Bool) :
    MountainsWindAndTheFace.twoCreators true rule = true ↔ rule = true := by
  cases rule
  · rw [(MountainsWindAndTheFace.textualCase true).2.2]
  · rw [(MountainsWindAndTheFace.textualCase true).2.1]

/-! Amo.4.13 Job.9.6 Pro.9.1 | amos | What connects the pillars to the mountains?
In Rabbi Yosei’s chain the pillars stand on water. The second link places water on mountains. Whether the argument reaches the mountains is independent of the separate dispute over how many pillars there are. -/
theorem waters (mountains : Bool) :
    PillarsOfTheEarth.standsOn true mountains = true ↔ mountains = true := by
  rw [(PillarsOfTheEarth.textualCase mountains).2]

/-! Amo.4.13 | amos | Is private conversation excluded from the reckoning?
The discussion reads the declaration of a person’s speech as extending even to talk between spouses. Hold the kind of speech fixed and change only who is present. -/
theorem speech (idle : Bool) :
    TalkToldAtDeath.reckoned idle true = true ↔ TalkToldAtDeath.reckoned idle false = true := by
  rw [(TalkToldAtDeath.textualCase idle true).2, (TalkToldAtDeath.textualCase idle false).2]

/-! Amo.5.2 | amos | How does a missing letter affect the alphabetic count?
The discussion of Ashrei associates the omission of nun with the word for falling in Amos. In a sequence of twenty-two positions the count of twenty-one identifies the number of omissions. -/
theorem alphabet (omitted : Nat) :
    AshreiWithoutNun.verses 22 omitted = 21 ↔ omitted = 1 := by
  constructor
  · unfold AshreiWithoutNun.verses
    omega
  · exact (AshreiWithoutNun.consequence omitted).2

/-! Amo.5.15 Lam.3.29 Zep.2.3 | amos | Does fulfilling the demands guarantee mercy?
Amos asks for justice at the gate and still says perhaps. Compare the expressions of hope in Lamentations and Zephaniah. The distinction concerns assurance of the outcome, leaving the outcome itself open. -/
theorem perhaps (certain : Bool) :
    AllThisAndOnlyPerhaps.onlyPerhaps true certain = true ↔ certain = false := by
  exact (AllThisAndOnlyPerhaps.consequence certain).2

/-! Amo.5.18 Amo.5.20 | amos | Is waiting for daylight enough to benefit from it?
Both creatures in the parable await the light. The rooster and the bat differ in their ability to use it. Test the benefit while holding expectation fixed. -/
theorem daylight (sees : Bool) :
    RoosterAndBatAwaitingTheLight.benefits true sees = true ↔ sees = true := by
  cases sees
  · rw [(RoosterAndBatAwaitingTheLight.consequence true).2]
  · decide

/-! Amo.6.6 | amos | Is balsam part of the quoted phrase?
The paragraph begins with the reference and the phrase about fine oils. The identification as balsam belongs to the later attribution to Shmuel. Locate both clauses by word position in that paragraph. -/
theorem oils (i : Nat) :
    (i ∈ BalsamGloss.atWords ["וראשית","שמנים","ימשחו"] ∨
    i ∈ BalsamGloss.atWords ["אמר","שמואל","זה","פלייטון"]) ↔ i = 3 ∨ i = 9 := by
  rw [BalsamGloss.quotation.2.2.2, BalsamGloss.identification.2.2.2]
  simp

/-! Amo.6.7 Lam.5.11 | amos | What explains going first into exile?
Two discussions distinguish indecency from a grave offense. Take the exchange described in the discussions as the grave offense and grant the lesser charge. Both models then pick out the same cases. -/
theorem exile (exchange : Bool) :
    ExiledAtTheHeadOfTheExiles.exiledFirst exchange true = true ↔ UllaLineageRetort.exiled true exchange = true := by
  refine Iff.trans ?_ (UllaLineageRetort.consequence true exchange).2.symm
  cases exchange
  · rw [ExiledAtTheHeadOfTheExiles.textualCase.2]
  · rw [(ExiledAtTheHeadOfTheExiles.consequence true).2]

/-! Amo.6.7 Isa.61.10 Job.29.25 | amos | When do the two readings of the head seat agree?
Two discussions connect Amos and Job with the mourner’s place. One also considers a bridegroom through Isaiah. Set aside the bridegroom case before comparing the seating rules. -/
theorem seat (mourner : Bool) :
    MournerAndGroomAtTheHead.sitsAtHead mourner false = true ↔ MournerAtTheHead.seat mourner = 1 := by
  cases mourner
  · have h := MournerAtTheHead.textualCase.2
    rw [(MournerAndGroomAtTheHead.consequence false).2.2]
    exact iff_of_false (by decide) (by omega)
  · rw [(MournerAndGroomAtTheHead.textualCase false).2, MournerAtTheHead.textualCase.2.1]
    simp

/-! Amo.8.10 | amos | When do the burial and evening endpoints differ?
The image of a bitter day enters a discussion of two possible endpoints. If burial is earlier, the all-day rule alone continues during the intervening interval. At evening that difference ends. -/
theorem endpoints (burial evening t : Nat) :
    (RabbiAndTheBurialCutoff.untilTime t evening ∧ ¬ RabbiAndTheBurialCutoff.untilTime t burial) ↔ burial ≤ t ∧ t < evening := by
  exact (RabbiAndTheBurialCutoff.textualCase t evening burial).2

/-! Amo.8.10 | amos | What does the comparison with a festival establish?
The analogy transfers the duration of the festival chosen for comparison. With a seven-day festival it fixes seven days of mourning. The choice of festival is a premise. -/
theorem festival (days : Nat) :
    TheFestivalComparisonForMourning.analogy 7 days ↔ days = 7 := by
  exact ⟨fun h => (TheFestivalComparisonForMourning.textualCase 7 days).2 h rfl, fun h => h⟩

/-! Amo.9.11 | amos david | Why is David’s fallen booth cited in the question about a name?
Rav Naḥman cites the promise to raise the fallen booth. With the citation fixed, the proposed title depends on taking the question to concern the Messiah. -/
theorem booth (messiah : Bool) :
    SonOfTheFallen.called messiah true = true ↔ messiah = true := by
  cases messiah
  · rw [(SonOfTheFallen.consequence true).2.2]
  · rw [(SonOfTheFallen.consequence true).2.1]

end Bible.AmosAgreements

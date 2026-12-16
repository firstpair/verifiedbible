import VerifiedTalmud.BlessingWordingSign
import VerifiedTalmud.LeviteSongFromTheSinaiVoice
import VerifiedTalmud.IntercalationPlaceAndTime
import VerifiedTalmud.SeventyLanguagesAndALetter
import VerifiedTalmud.JusticeFromYourOwn
import VerifiedTalmud.BornBecauseTheySinned
import VerifiedTalmud.TorahAndAngelOfDeath
import VerifiedTalmud.TheBelovedSonOfTheBeloved
import VerifiedTalmud.LeviNinePrayerHours
import VerifiedTalmud.FromSynagogueToStudyHall
import VerifiedTalmud.NoRestForScholarsEvenAfter
import VerifiedTalmud.RainForTheFaithfulAndTheWeaselAndPit
import VerifiedTalmud.NoDeathWithoutSin
import VerifiedTalmud.MightyAndSilent
import VerifiedTalmud.TorahAndRepentanceBeforeTheWorld
import VerifiedTalmud.SongOfPlaguesOrOfEvilSpirits
import VerifiedTalmud.WhoTestifiesAgainstAPerson
import VerifiedTalmud.SuspendedAyinOfTheWicked
import VerifiedTalmud.SackclothAndAshesOnTheArk
import VerifiedTalmud.CloudsBoundForAmmonAndMoab
import VerifiedTalmud.TrueAndFirmAndBowing
import VerifiedTalmud.DestructionOnTheDayOfGuilt
import VerifiedTalmud.SongOnTheDayOfDestruction

namespace Bible.RainPsalmAgreements
open Talmud

/-! Psa.80.11 |  | What distinguishes two forms of the invitation to bless?
The discussion treats the chosen wording as a sign of learning. Two classifications differ exactly when the speakers differ in their choice of the preferred wording. -/
theorem wording (a b : Bool) : BlessingWordingSign.learned a ≠ BlessingWordingSign.learned b ↔ a ≠ b :=
  (BlessingWordingSign.textualCase a b).2

/-! Psa.80.3 Exo.19.19 Num.7.9 |  | Why connect the Levites’ song with Sinai?
The call for music is read alongside the work of the sons of Kohath and the voice answering Moses. With Moses speaking, the answer in song depends on the answering voice. -/
theorem song (v : Bool) : LeviteSongFromTheSinaiVoice.answeredInSong true v = true ↔ v = true := by
  cases v
  · rw [(LeviteSongFromTheSinaiVoice.consequence true).2.2]
  · rw [(LeviteSongFromTheSinaiVoice.consequence true).2.1]

/-! Psa.80.4 Deu.12.5 |  | When does the stricter ruling uphold intercalation?
The discussion links the appointed day with a question of place. The stricter view requires both daylight and a decision made in Judea. -/
theorem calendar (j d : Bool) : IntercalationPlaceAndTime.stands true j d = true ↔ j = true ∧ d = true := by
  cases d
  · rw [(IntercalationPlaceAndTime.consequence true j).2]; simp
  · simp only [(IntercalationPlaceAndTime.textualCase j).2.2, and_true]

/-! Psa.80.6 Gen.41.44 |  | How does hearing an unfamiliar language enter Joseph’s appointment?
The account reads the testimony about Joseph beside Pharaoh’s grant of authority. The proposed test joins signs of royalty with knowledge of seventy languages. -/
theorem joseph (r s : Bool) : SeventyLanguagesAndALetter.fitToRule r s = true ↔ r = true ∧ s = true :=
  (SeventyLanguagesAndALetter.textualCase r s).2

/-! Psa.81.3 Exo.23.3 |  | How can a judge help the poor without favoring a litigant?
The psalm calls for justice for those in need. Exodus limits partiality in court. The reading permits generosity from one’s own resources outside the judgment. -/
theorem justice (j f : Bool) : JusticeFromYourOwn.favorPoor j f = true ↔ j = false ∧ f = true := by
  cases j
  · rw [(JusticeFromYourOwn.consequence f).2]; simp
  · rw [(JusticeFromYourOwn.textualCase f).2]; simp

/-! Psa.81.6 Gen.9.7 |  | Does the argument about birth depend entirely on ancestral sin?
The objection appeals to the command to multiply. The model allows another path to later births when families are allowed to return to their tents. -/
theorem birth (s t : Bool) : BornBecauseTheySinned.born s t = true ↔ s = true ∨ t = true := by
  cases t
  · cases s
    · rw [(BornBecauseTheySinned.textualCase false).2.2]; decide
    · rw [(BornBecauseTheySinned.textualCase false).2.1]; decide
  · rw [(BornBecauseTheySinned.consequence s).2]; simp

/-! Psa.81.6 |  | What does the reading call the greatest good?
The discussion asks what Israel might have received at Sinai. In this opinion the greatest good would be freedom from the rule of death. -/
theorem mortality (d : Bool) : TorahAndAngelOfDeath.greatestGood d = true ↔ d = false :=
  (TorahAndAngelOfDeath.textualCase d).2

/-! Psa.83.2 Isa.5.1 Jer.11.15 |  | How many individual people appear in the chain of beloveds?
The reading connects the beloved in Isaiah and Jeremiah with the lovely dwelling in the psalm. Filtering the five identifications for individuals leaves Abraham and Benjamin. -/
theorem beloved (n : Nat) : ((List.range 5).filterMap TheBelovedSonOfTheBeloved.yedidPerson).length = n ↔ n = 2 := by
  rw [TheBelovedSonOfTheBeloved.consequence.2]
  exact eq_comm

/-! Psa.83.5 Psa.139.14 |  | How do the hours surrounding prayer add up to nine?
An hour of preparation and an hour of waiting surround an hour of prayer. With that schedule, nine hours correspond to three sessions. -/
theorem prayer (n : Nat) : LeviNinePrayerHours.hours n 1 = 9 ↔ n = 3 :=
  (LeviNinePrayerHours.textualCase n).2

/-! Psa.83.8 |  | What does going from strength to strength require here?
The route starts in the synagogue and leads to the study hall. This reading includes actual study after arrival. -/
theorem study (l e s : Bool) : FromSynagogueToStudyHall.merits l e s = true ↔ l = true ∧ e = true ∧ s = true :=
  (FromSynagogueToStudyHall.textualCase l e s).2

/-! Psa.83.8 |  | Can the journey also run in reverse?
Another discussion takes either direction between prayer and study as an instance of going from strength to strength. -/
theorem directions (s h : Bool) : NoRestForScholarsEvenAfter.merits s h = true ↔ s = true ∨ h = true := by
  cases s
  · cases h
    · decide
    · rw [(NoRestForScholarsEvenAfter.textualCase false true).2.2]; decide
  · rw [(NoRestForScholarsEvenAfter.textualCase true h).2.1]; simp

/-! Psa.84.12 |  | How does truth rising from earth enter a teaching about rain?
The commentary pairs truth below with righteousness looking down from heaven. Its argument for rain invokes faithful people and truth springing from the earth. -/
theorem rain (f t : Bool) : RainForTheFaithfulAndTheWeaselAndPit.rainForFaithful f t = true ↔ f = true ∧ t = true :=
  (RainForTheFaithfulAndTheWeaselAndPit.textualCase f t).2

/-! Psa.88.33 |  | Does the father’s sin change the proposed test of responsibility?
The discussion examines a claim about death and sin. In the case of a father who sinned, both proposed tests still turn on the individual’s own conduct. -/
theorem responsibility (s : Bool) : NoDeathWithoutSin.deathFollows s true = true ↔ NoDeathWithoutSin.soulDies s true = true :=
  ((NoDeathWithoutSin.textualCase s).2).trans ((NoDeathWithoutSin.consequence s).2).symm

/-! Psa.88.9 |  | What makes silence remarkable in this account?
The reading takes divine strength to include the restraint shown on hearing blasphemy. Both power and the provocation belong to this example. -/
theorem silence (m h : Bool) : MightyAndSilent.silentDespiteMight m h = true ↔ m = true ∧ h = true := by
  cases m
  · rw [(MightyAndSilent.consequence h).2.2]; simp
  · rw [(MightyAndSilent.consequence h).2.1]; simp

/-! Psa.89.3 |  | Why read the call to return before the creation of the world?
The call to return follows the description of a time before the mountains. The argument for including repentance requires an item on the list and a verse offered in support. -/
theorem returnBefore (l v : Bool) : TorahAndRepentanceBeforeTheWorld.beforeWorld l v = true ↔ l = true ∧ v = true := by
  cases v
  · rw [(TorahAndRepentanceBeforeTheWorld.consequence l).2]; simp
  · cases l
    · rw [(TorahAndRepentanceBeforeTheWorld.textualCase true).2.2]; decide
    · rw [(TorahAndRepentanceBeforeTheWorld.textualCase true).2.1]; decide

/-! Psa.90.10 |  | Which verse gives the song its name in this reading?
The line about a plague staying away from the tent gives one traditional title. In this two-title model the plague label is assigned to verse ten. -/
theorem plagues (v : Nat) : SongOfPlaguesOrOfEvilSpirits.songName v = 1 ↔ v = 10 := by
  refine ⟨?_, (SongOfPlaguesOrOfEvilSpirits.textualCase v).2⟩
  intro h
  apply Classical.byContradiction
  intro hv
  simp [SongOfPlaguesOrOfEvilSpirits.songName, hv] at h

/-! Psa.90.11 Isa.43.10 |  | How many answers are given to the question of witnesses?
The two angels form one answer. The house, the soul and the limbs each supply another. Counting answers differs from counting individual witnesses. -/
theorem witnesses (n : Nat) : 1 + 1 + 1 + 1 = n ↔ n = 4 := by
  rw [(WhoTestifiesAgainstAPerson.consequence 1 1 1 1).2 rfl rfl rfl rfl, eq_comm]

/-! Psa.90.14 Job.38.15 |  | How are desire and calling joined?
The discussion reads the promise of deliverance together with the following promise of an answer. The model requires both desire and calling. -/
theorem answer (c d : Bool) : SuspendedAyinOfTheWicked.answered c d = true ↔ c = true ∧ d = true := by
  cases c
  · rw [(SuspendedAyinOfTheWicked.textualCase d).2.2]; simp
  · rw [(SuspendedAyinOfTheWicked.textualCase d).2.1]; simp

/-! Psa.90.15 |  | Can ordinary dust replace ashes in the appeal to Isaac?
The fast-day rite puts ashes on the Torah ark as a sign of shared distress. Under the explanation recalling Isaac, ordinary dust cannot serve the same purpose. -/
theorem ashes (d : Bool) : SackclothAndAshesOnTheArk.dustSuffices true d = true ↔ d = false := by
  rw [(SackclothAndAshesOnTheArk.consequence d).2]
  simp

/-! Psa.91.13 |  | Why compare the righteous to two trees?
The passage about clouds and rain also contrasts a fruit-bearing palm with a cedar that grows back. The comparison combines fruitfulness and renewal. -/
theorem clouds (p c : Bool) : CloudsBoundForAmmonAndMoab.likeTheRighteous p c = true ↔ p = true ∧ c = true :=
  (CloudsBoundForAmmonAndMoab.consequence p c).2

/-! Psa.91.3 |  | Why do morning and evening use different words?
The verse pairs mercy in the morning with faithfulness at night. The reading requires the corresponding form of affirmation at each time. -/
theorem morning (m e : Bool) : TrueAndFirmAndBowing.fulfilled m e = true ↔ m = true ∧ e = true :=
  (TrueAndFirmAndBowing.textualCase m e).2

/-! Psa.93.23 |  | When does the destruction fit the character of the day?
The account places a harmful event on a day already associated with misfortune. Holding the event fixed leaves the character of the day as the test. -/
theorem day (d : Bool) : DestructionOnTheDayOfGuilt.fitsDay true d = true ↔ d = true := by rw [(DestructionOnTheDayOfGuilt.textualCase d).2]

/-! Psa.93.23 |  | How many days separate the two dates in the account of the song?
The discussion of the interrupted song counts from the seventeenth of Tammuz through the ninth of Av. A twenty-nine-day Tammuz leaves twelve days before the nine in Av. -/
theorem interval (n : Nat) : SongOnTheDayOfDestruction.daysBetween 17 9 = n ↔ n = 21 := by
  rw [SongOnTheDayOfDestruction.textualCase.2, eq_comm]

/-! Psa.91.13 |  | What changes the course of the clouds in the story?
Before the comparison of palm and cedar, the discussion describes clouds headed toward Ammon and Moab. With their original destination fixed, the story turns on the prayer that the rain fall where the clouds stand. -/
theorem destination (p : Bool) : CloudsBoundForAmmonAndMoab.rainGoesThere true p = true ↔ p = false := by
  cases p
  · rw [(CloudsBoundForAmmonAndMoab.textualCase true).2.2]; decide
  · rw [(CloudsBoundForAmmonAndMoab.textualCase true).2.1]; decide

end Bible.RainPsalmAgreements

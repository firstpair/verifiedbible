import VerifiedTalmud.SongForBothMeasures
import VerifiedTalmud.NoDifferenceButLettingHairGrow
import VerifiedTalmud.LovingRebuke
import VerifiedTalmud.NeedsBeforeOrAfterPrayer
import VerifiedTalmud.PrayingLowAndWithAlignedFeet
import VerifiedTalmud.JerusalemWatchmenAnswers
import VerifiedTalmud.RefiningAfterRefining
import VerifiedTalmud.ArtistWithoutBreath
import VerifiedTalmud.FestivalJoyAndMeasures
import VerifiedTalmud.LizardAndItsKinds
import VerifiedTalmud.PraisingTheCreatorNotTheIdolater
import VerifiedTalmud.HalleluyaAfterTheWicked
import VerifiedTalmud.TorahJudgedFirstAndRewardedFirst
import VerifiedTalmud.MosesAndTheTwoOccurrencesOfCamp
import VerifiedTalmud.SuspicionWithoutBasis
import VerifiedTalmud.WineLikeOfferingOfferingLikeTheDead
import VerifiedTalmud.CalfAndTheOpeningForPenitents
import VerifiedTalmud.HallelujahChapterHeads
import VerifiedTalmud.LivingByWisdomAndTheWorldToCome
import VerifiedTalmud.YavamAfflictedWithBoils
import VerifiedTalmud.AbrahamAndTheHappyMan
import VerifiedTalmud.FearAndTrust
import VerifiedTalmud.HallelVersesForReadingInOrder
import VerifiedTalmud.AmramRemarriageCeremony
import VerifiedTalmud.JochebedYouthRestored
import VerifiedTalmud.PoorInMitzvotYetYours
import VerifiedTalmud.SevenAltarsComparison
import VerifiedTalmud.TwoWaysToMarkTheHallelBoundary
import VerifiedTalmud.FiveThemesOfTheEgyptianHallel
import VerifiedTalmud.ScaleTippedToKindness
import VerifiedTalmud.TooFewToReachHallelAndSixForSix
import VerifiedTalmud.BlessingForGoodAndForBad
import VerifiedTalmud.RulingBeforeOnesTeacher
import VerifiedTalmud.NationsConcededTheFirstWords
import VerifiedTalmud.JoyAndDevotionKeepCommandments
import VerifiedTalmud.LightJoyGladnessHonor
import VerifiedTalmud.LatePrayerAndTheWordNugei
import VerifiedTalmud.DisclosingTheTractate
import VerifiedTalmud.FireOfHeavenIllness
import VerifiedTalmud.ZechariahExplains

namespace Bible.HallelAgreements
open Talmud

/-! Psa.100.1 |  | Does the song depend on the measure received?
Mercy and judgment both occasion praise. Exchanging kindness for judgment leaves the decision to sing unchanged. -/
theorem measures (k : Bool) : SongForBothMeasures.sings k = true ↔ SongForBothMeasures.sings (!k) = true := by rw [(SongForBothMeasures.textualCase k).2]

/-! Psa.100.5 Lev.14.2 |  | What connects the law of the afflicted person with secret slander?
A play on the word metzora connects Leviticus with the psalm’s condemnation of slander. The comparison of legal states lists two differences in outward mourning. -/
theorem slander (n : Nat) : NoDifferenceButLettingHairGrow.differences.length = n ∧ NoDifferenceButLettingHairGrow.lawOf "metzora" = "motzi shem ra" ↔ n = 2 := by
  rw [NoDifferenceButLettingHairGrow.textualCase.2,NoDifferenceButLettingHairGrow.consequence.2]
  simp [eq_comm]

/-! Psa.100.6 Pro.24.25 Pro.28.23 |  | When does correction deserve praise?
The faithful person in the psalm is read alongside the proverbs about correction. The model requires both the act of rebuke and a motive directed toward heaven. -/
theorem rebuke (r h : Bool) : LovingRebuke.merits r h = true ↔ r = true ∧ h = true :=
  (LovingRebuke.consequence r h).2

/-! Psa.101.1 |  | Where does the request for personal needs belong?
The heading speaks of the poor person pouring out a plea. Rabbi Eliezer places the request first in a sequence of two acts. The other opinion places it last. -/
theorem request (e : Bool) : NeedsBeforeOrAfterPrayer.needsPosition e = 1 ↔ e = true := by
  cases e
  · rw [NeedsBeforeOrAfterPrayer.consequence.2.1]; decide
  · rw [NeedsBeforeOrAfterPrayer.textualCase.2.1]; decide

/-! Psa.101.1 Ezk.1.7 |  | Why bring Ezekiel’s description of feet into a teaching on prayer?
The discussion moves from the lowly petitioner to the posture of the angels. During prayer the test of posture asks whether the feet are aligned. -/
theorem feet (a : Bool) : PrayingLowAndWithAlignedFeet.feetOk a true = true ↔ a = true := by rw [(PrayingLowAndWithAlignedFeet.consequence a).2.1]

/-! Psa.101.14 |  | In what order do the watchmen’s answers appear?
The plea for mercy on Zion precedes the line about rebuilding. The discussion then asks what the watchmen used to say earlier. -/
theorem watchmen (n : Nat) : JerusalemWatchmenAnswers.mercy < JerusalemWatchmenAnswers.rebuilding ∧ JerusalemWatchmenAnswers.rebuilding < n ↔ JerusalemWatchmenAnswers.rebuilding < n := by
  exact and_iff_right JerusalemWatchmenAnswers.textualCase.2

/-! Psa.101.15 |  | Where does a second change between sun and shade leave the traveler?
The account of affection for the land describes moving between sunlight and shade. A second move restores the starting condition. -/
theorem shade (s : Bool) : RefiningAfterRefining.shift (RefiningAfterRefining.shift s) = true ↔ s = true := by rw [(RefiningAfterRefining.textualCase s).2]

/-! Psa.102.1 Psa.103.29 |  | What distinguishes an artist’s image from a living creature?
The call to bless the Lord is read with the account of breath being withdrawn. The analogy reserves the power to animate the image for the divine maker. -/
theorem breath (d : Bool) : ArtistWithoutBreath.canAnimate d = true ↔ d = true :=
  (ArtistWithoutBreath.consequence d).2

/-! Psa.103.15 Deu.27.7 |  | What ratio follows from adding a quarter to the measure?
The discussion of wine and festival joy compares measures. If the addition equals a quarter of the original, four enlarged measures equal five originals. -/
theorem festival (s q n : Nat) (h : 4*q = s) : 4*(s+q) = n ↔ n = 5*s := by
  rw [(FestivalJoyAndMeasures.consequence (s+q) s q).2 rfl h,eq_comm]

/-! Psa.103.24 Psa.103.25 |  | How does the account of many creatures connect sea and land?
The commentary sees the variety of creation in creatures of both realms. Once creatures in the sea are given, the comparison needs creatures on land too. -/
theorem habitats (l : Bool) : LizardAndItsKinds.creaturesBoth true l = true ↔ l = true := by rw [(LizardAndItsKinds.consequence l).2]

/-! Psa.103.24 |  | Where is the praise directed?
The exclamation about the multitude of divine works helps distinguish praise of the Creator from praise directed solely at the person seen. -/
theorem praise (p c : Bool) : PraisingTheCreatorNotTheIdolater.permittedSaying p c = true ↔ c = true ∨ p = false := by
  cases c
  · cases p
    · rw [(PraisingTheCreatorNotTheIdolater.textualCase false).2.2]; decide
    · rw [(PraisingTheCreatorNotTheIdolater.textualCase false).2.1]; decide
  · rw [(PraisingTheCreatorNotTheIdolater.consequence p).2]; simp

/-! Psa.103.35 |  | What brings the first Hallelujah in this counting of psalms?
The reading joins the downfall of the wicked with the closing line of the psalm. Both marks are required in the account. -/
theorem closing (s c : Bool) : HalleluyaAfterTheWicked.saysHalleluya s c = true ↔ s = true ∧ c = true :=
  (HalleluyaAfterTheWicked.textualCase s c).2

/-! Psa.104.44 |  | Does the same priority hold for judgment and reward?
The gift of lands is connected with keeping the law. In this model the same ordering puts study first in judgment and in reward. -/
theorem study (a b : Bool) : TorahJudgedFirstAndRewardedFirst.judgedBefore a b = true ↔ TorahJudgedFirstAndRewardedFirst.rewardedBefore a b = true := by
  rw [(TorahJudgedFirstAndRewardedFirst.consequence a b).2]

/-! Psa.105.16 Exo.33.7 |  | What separates the two references to the camp?
The psalm places Moses in the camp and Exodus describes his tent outside it. The word positions in the discussion put two of the four marked references strictly between the two occurrences. -/
theorem camp (n : Nat) : ([4,26,39,44].filter fun i => decide (MosesAndTheTwoOccurrencesOfCamp.inner < i ∧ i < MosesAndTheTwoOccurrencesOfCamp.outer)).length = n ↔ n = 2 := by
  rw [MosesAndTheTwoOccurrencesOfCamp.consequence.2.2.1,eq_comm]

/-! Psa.105.16 |  | What distinguishes an unfounded accusation?
The discussion of jealousy toward Moses distinguishes being suspected from being guilty. The praise described here concerns an accused person who is innocent. -/
theorem suspicion (s g : Bool) : SuspicionWithoutBasis.praised s g = true ↔ s = true ∧ g = false :=
  (SuspicionWithoutBasis.consequence s g).2

/-! Psa.105.28 Deu.32.38 |  | How do the two comparisons extend the prohibition?
Deuteronomy connects wine with offerings. The psalm speaks of sacrifices of the dead. Either comparison supplies a ground in the model for prohibiting benefit. -/
theorem offering (o d : Bool) : WineLikeOfferingOfferingLikeTheDead.forbiddenBenefit o d = true ↔ o = true ∨ d = true := by
  cases o
  · cases d
    · decide
    · rw [(WineLikeOfferingOfferingLikeTheDead.consequence false).2]; decide
  · rw [(WineLikeOfferingOfferingLikeTheDead.textualCase d).2]; simp

/-! Psa.108.22 |  | When can a failure become an example for penitents?
The account puts David’s wounded heart beside Israel’s failure at the calf. An example of return requires both the wrong and repentance. -/
theorem penitents (s r : Bool) : CalfAndTheOpeningForPenitents.opening s r = true ↔ s = true ∧ r = true :=
  (CalfAndTheOpeningForPenitents.textualCase s r).2

/-! Psa.110.10 Psa.111.10 |  | How many verses enter the discussion of chapter boundaries?
The first paragraph cites three verses about where Hallelujah belongs. Two further verses extend the comparison to five. -/
theorem heads (n : Nat) : 3 + 2 = n ↔ n = 5 := by
  rw [(HallelujahChapterHeads.consequence 3 2).2 rfl rfl,eq_comm]

/-! Psa.110.10 Exo.24.11 |  | How does the reading describe enjoyment in the world to come?
The discussion of wisdom recalls the vision at Sinai. It describes enjoyment of radiance without bodily activity. -/
theorem radiance (b r : Bool) : LivingByWisdomAndTheWorldToCome.worldToComeState b r = true ↔ b = false ∧ r = true := by
  have h := (LivingByWisdomAndTheWorldToCome.consequence r).2
  cases b
  · cases r
    · rw [(LivingByWisdomAndTheWorldToCome.consequence false).2.2.2]; decide
    · rw [(LivingByWisdomAndTheWorldToCome.consequence true).2.2.1]; decide
  · rw [h.1]; simp

/-! Psa.110.8 |  | What licenses an inference from neighboring verses?
The description of commandments standing together supports a discussion of juxtaposition. This model requires adjacency and textual support for reading the verses together. -/
theorem adjacent (j s : Bool) : YavamAfflictedWithBoils.learnable j s = true ↔ j = true ∧ s = true :=
  (YavamAfflictedWithBoils.textualCase j s).2

/-! Psa.111.1 Gen.11.4 |  | How does timing enter the blessing of the happy man?
One reading praises repentance while still young. With repentance assumed, youth is the remaining condition in this account. -/
theorem youth (y : Bool) : AbrahamAndTheHappyMan.happy true y = true ↔ y = true := by
  cases y
  · rw [(AbrahamAndTheHappyMan.consequence true).2.2]
  · rw [(AbrahamAndTheHappyMan.consequence true).2.1]

/-! Psa.111.7 Isa.33.14 Pro.28.14 |  | What steadies the heart on hearing bad news?
The verse joins confidence and freedom from fear of bad news. The discussion distinguishes that fear from the caution praised in study. -/
theorem trust (t : Bool) : FearAndTrust.fearsBadNews t = false ↔ t = true :=
  (FearAndTrust.textualCase t).2

/-! Psa.112.2 Psa.112.3 Psa.117.24 |  | Which two teachers cite the same verse for reading Hallel in order?
Rav Avya and Rav Aha bar Jacob both appeal to the blessing from now to eternity. Their citations coincide through the verse also cited by Rav Nahman bar Isaac. -/
theorem order (v : String) : HallelVersesForReadingInOrder.psalmVerse Catalog.«rav-avya» = v ↔ HallelVersesForReadingInOrder.psalmVerse Catalog.«rav-aha-b-yaakov» = v := by
  rw [HallelVersesForReadingInOrder.consequence.2.1,HallelVersesForReadingInOrder.consequence.2.2]

/-! Psa.112.9 |  | Why describe a remarriage as a new taking?
In the account of Amram and Jochebed, a fresh ceremony explains the wording. The psalm supplies the image of the joyful mother. -/
theorem remarriage (c : Bool) : AmramRemarriageCeremony.wordFits true c = true ↔ c = true :=
  (AmramRemarriageCeremony.textualCase c).2

/-! Psa.112.9 |  | How does the account arrive at Jochebed’s age?
The calculation takes the stay in Egypt as 210 years and Moses’ age at departure as eighty. Their difference gives the age attributed to his mother at his birth. -/
theorem age (n : Nat) : JochebedYouthRestored.ageAtMoses 210 80 = n ↔ n = 130 := by
  rw [(JochebedYouthRestored.textualCase 210 80).2 rfl rfl,eq_comm]

/-! Psa.112.9 Psa.114.1 |  | What sustains the plea for rescue when merits are few?
Israel appeals to belonging to God even when poor in commandments. In that case belonging is sufficient for the plea. -/
theorem belonging (y : Bool) : PoorInMitzvotYetYours.fitToSave false y = true ↔ y = true := by
  cases y
  · decide
  · rw [(PoorInMitzvotYetYours.consequence false).2.1]

/-! Psa.112.9 |  | How does the mother compare her seven altars with Abraham’s one?
The mother’s address uses the altar figuratively. Her own count is seven times the single altar she attributes to Abraham. -/
theorem altars (k : Nat) : k * SevenAltarsComparison.count false = SevenAltarsComparison.count true ↔ k = 7 :=
  (SevenAltarsComparison.consequence k).2

/-! Psa.112.9 Psa.113.1 |  | How can two different lines mark the same stopping point?
One report includes the final line and another excludes the opening of the next psalm. Within either school the last completed psalm stays the same. -/
theorem boundary (s : Bool) (n : Nat) : TwoWaysToMarkTheHallelBoundary.lastPsalm s true = n ↔ TwoWaysToMarkTheHallelBoundary.lastPsalm s false = n := by
  rw [(TwoWaysToMarkTheHallelBoundary.textualCase s).2.1]

/-! Psa.113.1 Psa.113.3 Psa.113.4 |  | Where does the sea crossing fit in the five themes of Hallel?
The Exodus, the splitting of the sea and the giving of the Torah form three memories. Resurrection and the pangs of the Messiah supply two future themes. -/
theorem themes (n : Nat) : n = FiveThemesOfTheEgyptianHallel.themes 3 2 ↔ n = 5 := by
  refine ⟨(FiveThemesOfTheEgyptianHallel.textualCase n).2, ?_⟩
  rintro rfl
  rfl

/-! Psa.114.1 |  | What happens when the balance is even?
The reading tips an even scale toward kindness. A strictly smaller number of merits is the condition for failure to acquit. -/
theorem kindness (m s : Nat) : ¬ ScaleTippedToKindness.acquitted m s ↔ m < s :=
  (ScaleTippedToKindness.consequence m s).2

/-! Psa.114.1 |  | Why does exchanging six blasts for six preserve the count?
The discussion records that the third group finished before reaching this psalm. Its separate count of signals replaces six with six when at least six were available. -/
theorem blasts (b n : Nat) (h : 6 ≤ b) : TooFewToReachHallelAndSixForSix.blasts b 6 6 = n ↔ n = b := by
  rw [(TooFewToReachHallelAndSixForSix.consequence b 6 6).2 h rfl rfl,eq_comm]

/-! Psa.115.4 |  | Is the divine name invoked only over the cup of salvation?
The cup supplies one occasion for calling on the name. A related plea in trouble supplies another. Either suffices in the reading. -/
theorem cup (s t : Bool) : BlessingForGoodAndForBad.callsTheName s t = true ↔ s = true ∨ t = true := by
  cases t
  · simp [BlessingForGoodAndForBad.callsTheName]
  · rw [(BlessingForGoodAndForBad.textualCase s).2]; simp

/-! Psa.118.11 Job.32.6 |  | When does the teaching count two censures?
The words kept in the heart and the younger speaker’s reluctance in Job are read together. The discussion attaches two censures to ruling before one’s teacher. -/
theorem teacher (r : Bool) : RulingBeforeOnesTeacher.censures r = 2 ↔ r = true :=
  (RulingBeforeOnesTeacher.consequence r).2

/-! Psa.118.160 |  | What changes the nations’ reading of the first commands?
The command to honor parents challenges the claim that the speaker sought only his own honor. The model requires that command and abandonment of the earlier claim. -/
theorem firstWords (s h : Bool) : NationsConcededTheFirstWords.nationsConcede s h = true ↔ h = true ∧ s = false := by
  cases h
  · rw [(NationsConcededTheFirstWords.consequence s).2.2]; simp
  · cases s
    · rw [(NationsConcededTheFirstWords.consequence false).2.1]; decide
    · rw [(NationsConcededTheFirstWords.textualCase true).2.1]; decide

/-! Psa.118.162 Num.11.10 |  | What connects present joy with the first reception of a commandment?
The psalm’s delight in a word is contrasted with weeping in Numbers. The reading carries the original joy forward into later observance. -/
theorem joy (j : Bool) : JoyAndDevotionKeepCommandments.stillJoyful j = true ↔ j = true :=
  (JoyAndDevotionKeepCommandments.textualCase j).2

/-! Psa.118.162 Deu.28.10 Pro.6.23 |  | How does honor complete the fourfold reading?
Light, joy and gladness are interpreted separately. Adding honor as the fourth item completes the enumeration. -/
theorem honor (n : Nat) : 3 + 1 = n ↔ n = 4 := by
  rw [(LightJoyGladnessHonor.consequence 3 1).2 rfl rfl,eq_comm]

/-! Psa.118.28 |  | Why can the fifth hour be late for one prayer and timely for another?
A discussion of sorrow cites the psalm while distinguishing prayer deadlines. In the fifth hour morning prayer is late and the additional prayer is still timely. -/
theorem deadlines (m : Bool) : LatePrayerAndTheWordNugei.late (if m then 0 else 1) 5 = true ↔ m = true := by
  cases m
  · change LatePrayerAndTheWordNugei.late 1 5 = true ↔ false = true
    rw [LatePrayerAndTheWordNugei.consequence.2.2.2]
  · change LatePrayerAndTheWordNugei.late 0 5 = true ↔ true = true
    rw [LatePrayerAndTheWordNugei.consequence.2.1]

/-! Psa.118.74 |  | How does the verse about gladness enter the comparison of students?
The discussion relates making the tractate known to the gladness of those who see the student. The model compares whether the two signs agree. -/
theorem tractate (d g : Bool) : DisclosingTheTractate.outcome d g = true ↔ d = g :=
  (DisclosingTheTractate.consequence d g).2

/-! Psa.118.91 |  | When can all things act as servants in this reading?
The line about all things serving God is applied to the appointed time. In the account, once that time comes any agent can carry out the decree. -/
theorem servants (t : Bool) : FireOfHeavenIllness.allRule t = true ↔ t = true :=
  (FireOfHeavenIllness.consequence t).2

/-! Psa.118.96 |  | Who explains the breadth that the psalm leaves open?
The discussion distinguishes those who speak of the breadth of the commandment from Zechariah, who is credited with explaining it. -/
theorem breadth (p : Person) : ZechariahExplains.explained p = true ↔ p = Catalog.«zechariah» := by
  constructor
  · exact of_decide_eq_true
  · rintro rfl
    exact ZechariahExplains.textualCase.2

end Bible.HallelAgreements

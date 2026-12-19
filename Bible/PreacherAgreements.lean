import Bible.Catalog
import VerifiedTalmud.DemonsAndTheRingOfSolomon
import VerifiedTalmud.TheSuccessionFromAkivaToAshi
import VerifiedTalmud.YohananAndTheSunsOfEliAndSamuel
import VerifiedTalmud.SunBehindTheDomeAtNight
import VerifiedTalmud.TwoKindsOfSpeechObligation
import VerifiedTalmud.AshmedaiPortionOfRavAndShmuel
import VerifiedTalmud.AkivaUnsureOfBeitHillelsDate
import VerifiedTalmud.GreatKiddushOfMehoza
import VerifiedTalmud.WisdomToMordecaiGatheringToHaman
import VerifiedTalmud.SilenceRewardedAaronDavidSolomon
import VerifiedTalmud.FewWordsBeforeTheHolyOne
import VerifiedTalmud.EightyLoavesForTwoThanksOfferings
import VerifiedTalmud.AherExcluded
import VerifiedTalmud.ChallaAndUnfulfilledVows
import VerifiedTalmud.VainOathFromHimAndTheWorld
import VerifiedTalmud.VowsAndTheHousehold
import VerifiedTalmud.OfferingsNameOnly
import VerifiedTalmud.AngelsAskAboutAdamsDeath
import VerifiedTalmud.BenaiahAndTheTwoSensesOfLife
import VerifiedTalmud.TeachingsWithoutNames
import VerifiedTalmud.TeachingATradeAndSwimming
import VerifiedTalmud.MajorityTipsTheScale
import VerifiedTalmud.FlyOrGrainOfWheat
import VerifiedTalmud.TzipporetKeramimTalisman
import VerifiedTalmud.MasterOfMishnahAndGemara
import VerifiedTalmud.StonesAndWoodReadings
import VerifiedTalmud.LionBearAndWickedRulerOverPurim
import VerifiedTalmud.ProverbsWithVerses
import VerifiedTalmud.DeedsOfYouthDarkenTheFace
import VerifiedTalmud.StonesAndBuildersReading
import VerifiedTalmud.ShmuelTearsBoundary
import VerifiedTalmud.SolomonHandles
import VerifiedTalmud.WorldCreatedForTheGodFearing

namespace Bible.PreacherAgreements
open Talmud

/-! Ecc.1.3 | solomon | What remains of Solomon’s advantage after he gives up the ring?
The story puts the question about the profit of labour in Solomon’s mouth. The equivalence records the distance assigned to the episode in the story, without treating it as historical geography. -/
theorem ring (given : Bool) :
    DemonsAndTheRingOfSolomon.thrownParasangs given = 400 ↔ given = true := by
  cases given
  · rw [DemonsAndTheRingOfSolomon.consequence.2.2]
    decide
  · rw [DemonsAndTheRingOfSolomon.consequence.2.1]
    decide

/-! Ecc.1.5 1Sa.3.3 | eli samuel | Who stands between Rabbi and Rava in the succession reading?
The discussion reads sunrise before sunset alongside Samuel’s call before the lamp goes out. In the named succession that illustrates the same idea, exactly one teacher links Rabbi to Rava in two steps. -/
theorem succession (p : Person) :
    (TheSuccessionFromAkivaToAshi.succession Talmud.Catalog.«rabi» p ∧ TheSuccessionFromAkivaToAshi.succession p Talmud.Catalog.«rava») ↔
    p = Talmud.Catalog.«rav-yehudah-b-yechezkel» := by
  exact (TheSuccessionFromAkivaToAshi.textualCase p).2

/-! Ecc.1.5 1Sa.3.2 1Sa.3.3 1Sa.3.4 | eli samuel | What distinguishes Samuel’s sunrise before Eli’s sunset from the two meeting at one instant?
Rabbi Yohanan sees the rising sun and the setting sun as overlapping generations. On a whole-number timeline, strict precedence gives two different instants of overlap. Equality gives only one. -/
theorem overlap (rise sunset : Nat) :
    rise < sunset ↔ ∃ a b, YohananAndTheSunsOfEliAndSamuel.overlaps rise sunset a ∧ YohananAndTheSunsOfEliAndSamuel.overlaps rise sunset b ∧ a ≠ b := by
  exact (YohananAndTheSunsOfEliAndSamuel.consequence rise sunset).2

/-! Ecc.1.6 |  | Why does the northern turn depend on the model of the sky?
The ancient discussion compares two pictures of the sky. The northern route in Rabbi Yehoshua’s account requires both an enclosed north and nighttime. The equivalence describes his model only. -/
theorem north (enclosed night : Bool) :
    SunBehindTheDomeAtNight.passesNorth enclosed night = true ↔ enclosed = true ∧ night = true := by
  cases enclosed
  · rw [(SunBehindTheDomeAtNight.textualCase night false).2.1]
    simp
  · cases night
    · rw [(SunBehindTheDomeAtNight.textualCase false true).2.2.2]
      simp
    · rw [(SunBehindTheDomeAtNight.textualCase true true).2.2.1]
      simp

/-! Ecc.1.8 |  | What does a single yes or no obscure about speech?
The two opinions distinguish a positive duty from a prohibition. For idle speech the classifications differ even when both readings find an obligation. -/
theorem speech (idle : Bool) :
    TwoKindsOfSpeechObligation.classification Talmud.Catalog.«rava» idle ≠ TwoKindsOfSpeechObligation.classification Talmud.Catalog.«rav-aha-b-yaakov» idle ↔ idle = true := by
  exact (TwoKindsOfSpeechObligation.textualCase idle).2

/-! Ecc.1.12 Ecc.2.10 | solomon | What do the two readings of Solomon’s portion have in common?
The former king says this was his portion. The discussion proposes a staff or a cloak. The model checks whether either answer has been offered, leaving the choice between them open. -/
theorem portion (staff cloak : Bool) :
    AshmedaiPortionOfRavAndShmuel.portion staff cloak = true ↔ staff = true ∨ cloak = true := by
  constructor
  · cases staff <;> cases cloak <;> decide
  · rintro (rfl|rfl)
    · exact (AshmedaiPortionOfRavAndShmuel.textualCase cloak).2.1
    · cases staff
      · exact (AshmedaiPortionOfRavAndShmuel.textualCase true).2.2.1
      · exact (AshmedaiPortionOfRavAndShmuel.textualCase true).2.1

/-! Ecc.2.14 |  | Why distinguish following two strict opinions from uncertainty about one school’s date?
The discussion invokes the fool walking in darkness for taking both schools’ stringencies. Rabbi Akiva’s uncertainty about the date within one school is a separate explanation of his practice. -/
theorem schools (shammai hillel : Bool) :
    AkivaUnsureOfBeitHillelsDate.fool shammai hillel = true ↔ shammai = true ∧ hillel = true := by
  exact (AkivaUnsureOfBeitHillelsDate.textualCase shammai hillel).2

/-! Ecc.2.14 |  | What did watching the elder tell the visitor in Mehoza?
The visitor pauses after the blessing over wine to learn the local custom. With the pause given, seeing the elder drink resolves whether another blessing remains. -/
theorem pause (drank : Bool) :
    GreatKiddushOfMehoza.continuesBlessing true drank = false ↔ drank = true := by
  cases drank
  · rw [(GreatKiddushOfMehoza.consequence true).2.2]
    decide
  · rw [(GreatKiddushOfMehoza.consequence true).2.1]
    decide

/-! Ecc.2.26 Est.8.1 Est.8.2 | esther haman mordecai | How does the Esther reading distinguish the gatherer from the beneficiary?
The discussion assigns the gathering to Haman. Esther puts Mordecai over Haman’s house. The proof identifies the recipient in that interpretation of Ecclesiastes. -/
theorem house (p : Person) :
    p = WisdomToMordecaiGatheringToHaman.receives Catalog.haman ↔ p = Catalog.mordecai := by
  unfold Catalog.haman Catalog.mordecai
  rw [WisdomToMordecaiGatheringToHaman.textualCase.2.1]

/-! Ecc.3.7 Lev.10.3 | aaron | When can silence and speech each be praised?
Aaron’s silence illustrates acceptance. The other clause commends speech at the right time. With the actions given, each has its own condition for praise. -/
theorem seasons (acceptance timely : Bool) :
    (SilenceRewardedAaronDavidSolomon.rewardedForSilence true acceptance = true ∧ SilenceRewardedAaronDavidSolomon.rewardedForSpeech true timely = true) ↔
    acceptance = true ∧ timely = true := by
  rw [(SilenceRewardedAaronDavidSolomon.textualCase acceptance).2, (SilenceRewardedAaronDavidSolomon.consequence timely).2]

/-! Ecc.5.1 |  | What is the scope of the instruction to use few words?
The saying concerns speech before God. In the imported model it is the combination of that setting and many words that violates the instruction. -/
theorem few (brief beforeGod : Bool) :
    FewWordsBeforeTheHolyOne.fitting brief beforeGod = false ↔ brief = false ∧ beforeGod = true := by
  exact (FewWordsBeforeTheHolyOne.consequence brief beforeGod).2

/-! Ecc.5.3 Ecc.5.4 |  | How does the preference for making no vow enter the discussion of two offerings?
The proposed solution involves another offering. The warning against a vow left unpaid explains why adding an obligation matters even when enough loaves are available. Hold payment absent and vary the vow. -/
theorem vow (made : Bool) :
    EightyLoavesForTwoThanksOfferings.better made false = true ↔ made = false := by
  cases made
  · rw [(EightyLoavesForTwoThanksOfferings.consequence false).2.1]
    decide
  · rw [(EightyLoavesForTwoThanksOfferings.consequence false).2.2]
    decide

/-! Ecc.5.5 Jer.3.14 |  | What exception does Aher report hearing?
In the narrative Aher hears the call to return with a personal exception. The equivalence records his report without extending that exception to other people. -/
theorem invitation (aher : Bool) :
    AherExcluded.invited aher = true ↔ aher = false := by
  exact (AherExcluded.textualCase aher).2

/-! Ecc.5.5 Jer.2.30 Pro.22.27 |  | Where do the two household discussions agree about vows?
Both discussions attach a warning to leaving a vow unfulfilled. The comparison holds the vow fixed and checks both payment cases. It records an ancient interpretation and makes no prediction about any family. -/
theorem household (paid : Bool) :
    ChallaAndUnfulfilledVows.childrenAtRisk true paid = true ↔ VowsAndTheHousehold.childrenAtRisk true paid = true := by
  refine Iff.trans ?_ ((VowsAndTheHousehold.consequence paid).2.symm)
  cases paid
  · rw [ChallaAndUnfulfilledVows.consequence.2.1]
    decide
  · rw [ChallaAndUnfulfilledVows.consequence.2.2]
    decide

/-! Ecc.5.5 |  | Why is the oath treated separately in this discussion?
The teaching contrasts an empty oath with other offences. Even holding repentance fixed, the model assigns different answers to the two cases. -/
theorem oath (empty : Bool) :
    VainOathFromHimAndTheWorld.clearedByRepentance empty true = true ↔ empty = false := by
  cases empty
  · rw [(VainOathFromHimAndTheWorld.textualCase true).2.2]
    decide
  · rw [(VainOathFromHimAndTheWorld.textualCase true).2.1]
    decide

/-! Ecc.5.10 |  | How can the goods and those who consume them both increase?
The verse pairs a growing supply with more consumers. Adding the same increase to two amounts preserves their order and allows the original comparison to be recovered. This does not assume that real increases are equal. -/
theorem increase (a b k : Nat) :
    a + k ≤ b + k ↔ a ≤ b := by
  exact ⟨fun h => Nat.le_of_add_le_add_right h, (OfferingsNameOnly.textualCase a b k).2⟩

/-! Ecc.9.2 | adam moses aaron | What do the angels question about a common fate?
The exchange moves from Adam to Moses and Aaron. Once death is given, an explanation requiring a prior sin depends on establishing that further premise. The fact of death alone supplies no such premise. -/
theorem mortality (sinned : Bool) :
    AngelsAskAboutAdamsDeath.deathExplainedBySin sinned true = true ↔ sinned = true := by
  rw [(AngelsAskAboutAdamsDeath.consequence sinned).2]

/-! Ecc.9.5 2Sa.23.20 | benaiah | When does the interpretation of “living” change the answer?
The discussion of Benaiah extends the term to the righteous after death. This changes the ordinary classification only for a righteous person no longer alive. -/
theorem living (alive righteous : Bool) :
    BenaiahAndTheTwoSensesOfLife.calledLiving alive righteous ≠ alive ↔ alive = false ∧ righteous = true := by
  exact (BenaiahAndTheTwoSensesOfLife.textualCase alive righteous).2

/-! Ecc.9.6 Psa.9.7 |  | Can a teaching survive when its author’s name disappears?
The saying distinguishes continued study from explicit credit. Once the teaching is still being studied, receiving credit depends on being named. -/
theorem memory (named : Bool) :
    TeachingsWithoutNames.credited true named = true ↔ named = true := by
  rw [(TeachingsWithoutNames.textualCase named).2]

/-! Ecc.9.9 |  | Why does the argument for teaching a trade survive both readings of “wife”?
The discussion takes the word either literally or as a figure for Torah. Granting the father’s two duties in the passage, the trade follows whichever route is chosen. -/
theorem trade (literal : Bool) :
    TeachingATradeAndSwimming.tradeDerived literal true true = true ↔ TeachingATradeAndSwimming.tradeDerived (!literal) true true = true := by
  exact iff_of_true (TeachingATradeAndSwimming.textualCase literal).2 (TeachingATradeAndSwimming.textualCase (!literal)).2

/-! Ecc.9.9 |  | Who adds swimming in a river to a father’s duties?
The passage reports an additional opinion with the words “some say.” Given the stated reason that swimming may save a life, the obligation in this model turns on adopting that opinion. Ecclesiastes itself speaks of life and labour. -/
theorem swimming (additional : Bool) :
    TeachingATradeAndSwimming.mustTeach true additional = true ↔ additional = true := by
  exact (TeachingATradeAndSwimming.consequence additional).2

/-! Ecc.9.18 |  | How can a single deed tip a balance?
The discussion compares merits with debts. A strict majority of merits means that twice their number exceeds the total. When the two sides start level, one additional merit is enough to cross that threshold. -/
theorem majority (merits debts : Nat) :
    debts < merits ↔ merits + debts < 2 * merits := by
  exact (MajorityTipsTheScale.consequence merits debts (merits+debts)).2 rfl

/-! Ecc.9.18 |  | Does the first extra merit settle every starting balance?
From equality one more merit suffices. If debts already exceed merits, one extra merit can at most restore equality. This pins down exactly which starting positions yield a strict majority after the addition. -/
theorem balance (merits debts : Nat) :
    debts < merits + 1 ↔ debts ≤ merits := by
  constructor
  · omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with less | equal
    · exact Nat.lt_succ_of_lt less
    · exact (MajorityTipsTheScale.textualCase merits debts).2 equal.symm

/-! Ecc.10.1 |  | Which opinion supplies the image of a grain rather than a fly?
The discussion uses the fly in the perfumer’s ointment as one image for the inclination to do wrong. Shmuel offers a grain of wheat. Code two identifies the second image. -/
theorem image (shmuel : Bool) :
    FlyOrGrainOfWheat.image shmuel = 2 ↔ shmuel = true := by
  cases shmuel
  · rw [FlyOrGrainOfWheat.consequence.2.1]
    decide
  · rw [FlyOrGrainOfWheat.consequence.2.2]
    decide

/-! Ecc.10.2 |  | How does an ancient account use the verse’s contrast of right and left?
The account attaches significance to matching sides. Holding the left side of the object fixed, the classification in the story depends on the side of the body. The equivalence makes no claim about efficacy. -/
theorem sides (left : Bool) :
    TzipporetKeramimTalisman.hungOnArm true left = true ↔ left = true := by
  rw [(TzipporetKeramimTalisman.consequence left).2]

/-! Ecc.10.9 |  | Do the two readings agree on who is represented by moving stones?
Rava reverses an earlier assignment of the harder lot. In the reversed reading the master of Mishnah has the harder lot, matching the other discussion’s identification of the stone clause. The two sides use opposite labels for the disciplines. -/
theorem stones (gemara : Bool) :
    MasterOfMishnahAndGemara.hardLot gemara true = true ↔ StonesAndWoodReadings.mishnah (!gemara) = true := by
  refine Iff.trans (MasterOfMishnahAndGemara.consequence gemara).2 ?_
  refine Iff.trans ?_ (StonesAndWoodReadings.textualCase (!gemara)).2.symm
  cases gemara <;> decide

/-! Ecc.10.18 Lev.27.8 |  | Why does a discussion of Purim turn to a sagging roof?
The reading takes the language of poverty and neglect figuratively. Its interpretation of the neglected house requires both idleness and neglect of Torah. -/
theorem neglect (lazy neglected : Bool) :
    LionBearAndWickedRulerOverPurim.godMadePoor lazy neglected = true ↔ lazy = true ∧ neglected = true := by
  exact (LionBearAndWickedRulerOverPurim.consequence lazy neglected).2

/-! Ecc.10.18 |  | What pattern links the popular sayings and their verses?
The passage supplies one scriptural parallel for each saying. Continuing that pattern gives as many verse citations as sayings. It counts occurrences without assuming that every verse is different. -/
theorem parallels (citations sayings : Nat) :
    citations = sayings * 1 ↔ citations = sayings := by
  exact ⟨(ProverbsWithVerses.consequence citations sayings).2, fun h => by rw [h, Nat.mul_one]⟩

/-! Ecc.11.10 |  | Why connect youth to a darkened face in old age?
The play on the word for youth looks forward to old age. With that later stage given, the figurative consequence in the story depends on the earlier conduct. -/
theorem youth (earlier : Bool) :
    DeedsOfYouthDarkenTheFace.darkens earlier true = true ↔ earlier = true := by
  rw [(DeedsOfYouthDarkenTheFace.textualCase earlier).2]

/-! Ecc.11.10 Deu.8.9 |  | How does the shift from stones to builders lead into a warning about anger?
A play on the Hebrew words for stones and builders precedes the counsel to cultivate gentleness. The two words have the same length even though their opening letters differ. -/
theorem builders (n : Nat) :
    n = StonesAndBuildersReading.builders.length ↔ n = StonesAndBuildersReading.stones.length := by
  rw [StonesAndBuildersReading.consequence.2.2]

/-! Ecc.12.2 |  | What boundary does Shmuel’s reading place between adjacent years?
The darkening lights prompt a historical reflection on tears. The question here is solely about the first transition within Shmuel’s numerical scheme, without treating it as a medical finding. -/
theorem boundary (age : Nat) :
    ShmuelTearsBoundary.returnsAt age ∧ ¬ShmuelTearsBoundary.returnsAt (age+1) ↔ age = 39 := by
  exact (ShmuelTearsBoundary.textualCase age).2

/-! Ecc.12.9 | solomon | Why compare Solomon’s teaching to handles on a vessel?
The analogy describes a change in how easily the teaching can be grasped. With time divided into before and after Solomon, a difference in handles marks a difference in period. -/
theorem handles (first second : Bool) :
    SolomonHandles.hasHandles first ≠ SolomonHandles.hasHandles second ↔ first ≠ second := by
  exact (SolomonHandles.consequence first second).2

/-! Ecc.12.13 |  | What does Rav Huna draw from the closing counsel to fear God?
The interpretation concerns whose words receive a hearing. With a speaker given, the condition in this saying is fear of heaven. -/
theorem heard (fear : Bool) :
    WorldCreatedForTheGodFearing.heeded true fear = true ↔ fear = true := by
  rw [(WorldCreatedForTheGodFearing.textualCase true fear).2.1]


end Bible.PreacherAgreements

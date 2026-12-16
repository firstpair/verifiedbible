import VerifiedTalmud.LevitesAnswerInTheVoiceOfMoses
import VerifiedTalmud.AfflictionLearnedFromHunger
import VerifiedTalmud.JoyOfFirstFruitsAndSolomonsMatza
import VerifiedTalmud.ThirdYearHasOneTithe
import VerifiedTalmud.UntithedUntilPoorTithe
import VerifiedTalmud.TwoOilReadings
import VerifiedTalmud.TorahAtNightAndIdleTalk
import VerifiedTalmud.DefiledAltarStonesAndHiddenGold
import VerifiedTalmud.VersesThatBroughtTears
import VerifiedTalmud.TorahNewEveryDay
import VerifiedTalmud.CurseBanOath
import VerifiedTalmud.BlessingsAndCursesForAdulterers
import VerifiedTalmud.PairedDreamReadings
import VerifiedTalmud.PrayerDreamUnfinished
import VerifiedTalmud.ThreadAndStrap
import VerifiedTalmud.ThreadAndStrapForAbraham
import VerifiedTalmud.TwoVersesTwoTefillinDetails
import VerifiedTalmud.UpperChambersAndTheDeep
import VerifiedTalmud.BlindManWithATorch
import VerifiedTalmud.OneVerseTwoHalves
import VerifiedTalmud.MashilinAndMashhilin
import VerifiedTalmud.BarHedyasTwoReadings
import VerifiedTalmud.CursingAnotherWithTheName

namespace Bible.FirstFruitsAgreements
open Talmud

/-! Deu.26.5 Deu.27.14 Exo.19.19 |  | How does the language of the Levites enter the first-fruits declaration?
The analogy links the word for answering to the Levites’ response and then their voice to Moses at Sinai. Given the analogy, its result depends on the language of that response. -/
theorem voice (h : Bool) : LevitesAnswerInTheVoiceOfMoses.hebrewOnly true h = true ↔ h = true := by
  obtain ⟨a,b⟩ := (LevitesAnswerInTheVoiceOfMoses.textualCase true).2
  cases h
  · rw [b]
  · rw [a]

/-! Deu.26.7 |  | Why distinguish the affliction in Egypt from hunger in the desert?
Both experiences concern a community. The comparison requires the second condition as well, attributing the affliction to Heaven. In Egypt the discussion identifies human agents. -/
theorem affliction (h : Bool) : AfflictionLearnedFromHunger.derivable true h = true ↔ h = true := by
  cases h
  · rw [(AfflictionLearnedFromHunger.consequence true).2]
  · rw [AfflictionLearnedFromHunger.textualCase.2]

/-! Deu.26.11 |  | What closes the season of rejoicing for first fruits?
In the discussion the declaration accompanies the gift from Shavuot to Sukkot. With the starting boundary met, the closing boundary determines whether both acts go together. -/
theorem joy (s : Bool) : JoyOfFirstFruitsAndSolomonsMatza.bringsAndReads true s = true ↔ s = true := by
  rw [(JoyOfFirstFruitsAndSolomonsMatza.textualCase s).2]

/-! Deu.26.12 Num.18.26 |  | Does replacing the second tithe change the total number of portions?
The first tithe continues as an inheritance for the Levites. Replacing the second with the poor tithe preserves the count precisely when the replacement contributes one portion. -/
theorem tithes (n : Nat) : ThirdYearHasOneTithe.tithes 1 0 n = ThirdYearHasOneTithe.tithes 1 1 0 ↔ n = 1 := by
  obtain ⟨a,b⟩ := (ThirdYearHasOneTithe.textualCase n).2
  rw [a,b]
  omega

/-! Deu.26.12 |  | What remains if only the poor tithe is missing?
Rabbi Yose’s argument counts a missing poor tithe even when the other portions have been separated. Varying just that last portion reveals its effect. -/
theorem poor (p : Bool) : UntithedUntilPoorTithe.untithed true true true p = true ↔ p = false :=
  (UntithedUntilPoorTithe.consequence p).2

/-! Deu.26.14 |  | Where does the paragraph repeat its restriction on burning oil?
The repeated words occur twice around a question introducing the alternative reading. The positions count words from zero in the imported paragraph. They establish the sequence of this debate. -/
theorem oil (n : Nat) : TwoOilReadings.atWords ["ממנו", "אי", "אתה", "מבעיר"] = [16,n] ↔ TwoOilReadings.atWords ["ואימא"] = [n - 1] ∧ 0 < n := by
  rw [TwoOilReadings.premise.2.2.1,TwoOilReadings.analysis.2.2.1]
  simp
  omega

/-! Deu.26.15 |  | What promise does the literal reading about study at night make?
The saying contrasts study at night with kindness by day. Hold the figurative reading about this world aside to isolate the literal comparison. -/
theorem night (s : Bool) : TorahAtNightAndIdleTalk.graceByDay s false = true ↔ s = true := by
  obtain ⟨a,b⟩ := (TorahAtNightAndIdleTalk.textualCase false).2
  cases s
  · rw [b]
  · rw [a]

/-! Deu.27.5 |  | Which two conditions apply to the altar stones?
The discussion reads the instruction to use whole stones together with the restriction on iron. Either defect rules out a stone in this comparison. -/
theorem stones (a b : Bool) : DefiledAltarStonesAndHiddenGold.usable a b = true ↔ a = false ∧ b = false :=
  (DefiledAltarStonesAndHiddenGold.textualCase a b).2

/-! Deu.27.7 1Sa.28.15 Gen.45.3 |  | Why does the account of Joseph’s brothers lead to an argument about divine rebuke?
The discussion places several readings that moved the sages to tears together. If human rebuke already exceeds a listener’s capacity and divine rebuke weighs at least as heavily, both exceed that capacity. -/
theorem tears (t h d : Nat) (order : h ≤ d) : t < h ↔ t < h ∧ t < d := by
  exact ⟨fun a => ⟨a,(VersesThatBroughtTears.consequence t h d).2 order a⟩,fun a => a.1⟩

/-! Deu.27.9 |  | How can Moses say today after forty years?
The teaching distinguishes the calendar day at Sinai from the experience of studying. Outside Sinai’s own day, the absence of study is exactly what leaves the sense of newness absent in this model. -/
theorem today (s : Bool) : TorahNewEveryDay.feelsNew s false = false ↔ s = false := by
  exact (TorahNewEveryDay.consequence s false).2.2.trans ⟨And.left,fun h => ⟨h,rfl⟩⟩

/-! Deu.27.13 Deu.27.15 Ezk.17.13 Jdg.5.23 |  | How many uses does the discussion distinguish?
The comparisons with Judges and Ezekiel distinguish a ban, a curse and an oath. Counting one instance of each gives three uses in the argument. -/
theorem curse (n : Nat) : 1 + 1 + 1 = n ↔ n = 3 := by
  rw [(CurseBanOath.textualCase 1 1 1).2 rfl rfl rfl,eq_comm]

/-! Deu.27.15 |  | Where does this reading place the curse?
The discussion interprets the idolatry verse through a claim about the parents’ conduct. With the child’s idolatry given, the argument turns on the further premise about the union. -/
theorem parents (p : Bool) : BlessingsAndCursesForAdulterers.cursedParents p true = true ↔ p = true := by
  obtain ⟨a,b⟩ := (BlessingsAndCursesForAdulterers.consequence true).2
  cases p
  · rw [b]
  · rw [a]

/-! Deu.28.10 |  | Which listener receives the favorable reading?
The narrative gives Abaye and Rava opposite readings of the same dreams. In the selected comparisons the favorable interpretation is the one addressed to Abaye. -/
theorem paired (a : Bool) : PairedDreamReadings.favorable a = true ↔ a = true :=
  (PairedDreamReadings.textualCase a).2

/-! Deu.28.10 |  | What qualification follows the teaching about the divine name?
The paragraph moves from the head tefillin to a separate saying about prayer in a dream. The latter treats only an unfinished prayer as a favorable sign. This checks that adjacent saying. -/
theorem prayer (f : Bool) : PrayerDreamUnfinished.goodSign f = true ↔ f = false :=
  (PrayerDreamUnfinished.textualCase f).2

/-! Deu.28.10 Gen.14.23 |  | Why distinguish two gifts from one explanation?
The discussion connects Abraham’s thread and sandal strap with two commandments. At this stage the passage about seeing the divine name explains the strap, leaving the thread to be explained. -/
theorem thread (n : Nat) : ThreadAndStrap.mitzvot 1 1 - ThreadAndStrap.mitzvot 1 0 = n ↔ n = 1 := by
  rw [ThreadAndStrap.textualCase.2,ThreadAndStrap.consequence.2.1]
  simp [eq_comm]

/-! Deu.28.10 Gen.14.23 |  | Do the two discussions of Abraham’s refusal count the same rewards?
Each discussion assigns one commandment to the thread and one to the strap. The two counts agree for any proposed total. -/
theorem rewards (n : Nat) : ThreadAndStrapForAbraham.rewards 1 1 = n ↔ ThreadAndStrap.mitzvot 1 1 = n := by
  exact Iff.trans (by rw [(ThreadAndStrapForAbraham.textualCase 1 1).2 rfl rfl,eq_comm] : ThreadAndStrapForAbraham.rewards 1 1 = n ↔ n = 2) (by rw [ThreadAndStrap.textualCase.2,eq_comm])

/-! Deu.28.10 |  | How often does the term for phylacteries appear in the paragraph?
The first mention concerns the head. The later mention comes in the account of Moses and the knot. The count belongs to this paragraph alone. -/
theorem mentions (n : Nat) : TwoVersesTwoTefillinDetails.hits.length = n ↔ n = 2 := by
  rw [TwoVersesTwoTefillinDetails.textualCase.2.1,eq_comm]

/-! Deu.28.24 |  | Where do the two teachers locate the source of rain?
The discussion of rain contrasts Rabbi Eliezer’s ocean with Rabbi Yehoshua’s upper waters. The imported coding assigns one to the deep and two to the waters above. -/
theorem rain (n : Nat) : UpperChambersAndTheDeep.rainSource Talmud.Catalog.«rabbi-eliezer-b-hyrcanus» = n ↔ UpperChambersAndTheDeep.rainSource Talmud.Catalog.«rabbi-yehoshua-b-hananyah» = n + 1 := by
  rw [UpperChambersAndTheDeep.consequence.2.1,UpperChambersAndTheDeep.textualCase.2]
  omega

/-! Deu.28.29 |  | How does the light help the man who carries it?
In Rabbi Yosei’s story the torch lets other people see the blind traveler and warn him about hazards. The comparison requires both his light and their noticing him. -/
theorem torch (t o : Bool) : BlindManWithATorch.benefitsFromLight t o = true ↔ t = true ∧ o = true := by
  obtain ⟨a,b,c⟩ := (BlindManWithATorch.textualCase o t).2
  cases t
  · simp [b]
  · cases o
    · simp [c]
    · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => a⟩

/-! Deu.28.38 |  | Which half of the harvest verse does the interpreter emphasize?
The beginning describes much seed and the end describes little gathered. In the story Bar Hedya favors the beginning for the paying listener and the ending for the other. -/
theorem halves (p : Bool) : OneVerseTwoHalves.favorable p = true ↔ OneVerseTwoHalves.half p = 1 := by
  obtain ⟨a,b⟩ := OneVerseTwoHalves.textualCase.2
  obtain ⟨c,d⟩ := OneVerseTwoHalves.consequence.2
  cases p
  · rw [b,d]
    decide
  · rw [a,c]
    decide

/-! Deu.28.40 |  | How many distinct verb forms are under discussion?
The falling olive supports one form and another text supports the other. Counting two different forms gives two readings where repeating the same form gives one. -/
theorem olive (n : Nat) : MashilinAndMashhilin.versions 0 1 = n ↔ n = MashilinAndMashhilin.versions 0 0 + 1 := by
  rw [MashilinAndMashhilin.textualCase.2.1,MashilinAndMashhilin.textualCase.2.2]
  simp [eq_comm]

/-! Deu.28.41 |  | Can the same verse about children receive opposite readings?
In the story Abaye paid the interpreter and Rava did not. Hold the verse constant to see how the interpretation changes with the fee. -/
theorem children (p : Bool) : BarHedyasTwoReadings.favorable p true = true ↔ p = true := by
  cases p
  · rw [(BarHedyasTwoReadings.textualCase true).2]
  · exact (BarHedyasTwoReadings.consequence true).2

/-! Deu.28.58 |  | Is every use of the divine name treated alike?
The discussion contrasts improper speech with an oath expressly required by the law. Under the stated interpretation both use of the name and misuse are required for liability. -/
theorem name (u i : Bool) : CursingAnotherWithTheName.flogged u i = true ↔ u = true ∧ i = true := by
  obtain ⟨a,b⟩ := (CursingAnotherWithTheName.textualCase i).2
  cases u
  · simp [b]
  · cases i
    · simp [(CursingAnotherWithTheName.consequence true).2.1]
    · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => a⟩

end Bible.FirstFruitsAgreements

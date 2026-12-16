import VerifiedTalmud.RichHonouredLikeKindness
import VerifiedTalmud.OneVerseManyReasons
import VerifiedTalmud.ElazarAlternativeCitation
import VerifiedTalmud.CreationInTishreiOrNisan
import VerifiedTalmud.FirstAndSecondMatch
import VerifiedTalmud.BeastLikeStudy
import VerifiedTalmud.LentAgainstTheirWill
import VerifiedTalmud.ElishaManOfWings
import VerifiedTalmud.GoldenDoveReturn
import VerifiedTalmud.PunctiliousShemaCoolsGehenna
import VerifiedTalmud.MountainsBeforeSinai
import VerifiedTalmud.EstherInvitesHamanToTheBanquet
import VerifiedTalmud.ThreeBooksFromTwoVerses
import VerifiedTalmud.ModestPriestsWithdraw
import VerifiedTalmud.RobberUntilTheDayOfHisDeath
import VerifiedTalmud.FetusLikeANutInWater
import VerifiedTalmud.WhereTheEmbryoIsFormed
import VerifiedTalmud.MouthFilledWithPraise
import VerifiedTalmud.GamlielDailyFruit
import VerifiedTalmud.RighteousRiseClothedLikeWheat
import VerifiedTalmud.SolomonsGoldenTrees
import VerifiedTalmud.TurnipOfSixtyLitra
import VerifiedTalmud.FiveCreatedBeforeTheWorld
import VerifiedTalmud.NamesProposedForTheMessiah
import VerifiedTalmud.ReishLakishOnTheSerpent
import VerifiedTalmud.EndOfMishnaAndInstruction
import VerifiedTalmud.DoegAndAhitophelLearning
import VerifiedTalmud.AxesAtTheGateOfJerusalem
import VerifiedTalmud.YadMeansTheLeftHand
import VerifiedTalmud.FearThenQuiet
import VerifiedTalmud.TheEarthAtRestInAvodahZarah
import VerifiedTalmud.ThirdBeforeTwoThirdsBehind
import VerifiedTalmud.FourAcquisitions
import VerifiedTalmud.ThreePilgrimagesEachYear

namespace Bible.DoveAgreements
open Talmud

/-! Psa.60.8 |  | What sustains the throne?
The reading joins kindness and truth before God. Neither quality alone satisfies its condition. -/
theorem throne (k t : Bool) : RichHonouredLikeKindness.enthroned k t = true ↔ k = true ∧ t = true :=
  (RichHonouredLikeKindness.consequence k t).2

/-! Psa.61.12 |  | How can one utterance yield two hearings?
The rule permits multiple reasons from a single verse. With two verses it excludes a single shared reason. -/
theorem reasons (r : Nat) : OneVerseManyReasons.validDerivation 2 r ↔ 2 ≤ r := by
  constructor
  · intro h
    have bad := (OneVerseManyReasons.consequence r).2
    unfold OneVerseManyReasons.validDerivation at h
    omega
  · exact Or.inr

/-! Psa.62.12 |  | Who remains when Rava is excluded?
The alternative attribution of the teaching about the rejoicing king leaves Rabbi Joshua ben Levi among the two candidates. -/
theorem attribution (p : Person) (h : p ∈ ElazarAlternativeCitation.candidates) : p ≠ Catalog.«rava» ↔ p = Catalog.«rabbi-yehoshua-b-levi» := by
  refine ⟨(ElazarAlternativeCitation.consequence p).2 h, ?_⟩
  rintro rfl
  decide

/-! Psa.64.14 |  | When does the growth fit the Tishrei reading?
Given sprouting grass, the distinguishing sign in this account of creation is a tree full of fruit. -/
theorem season (t : Bool) : CreationInTishreiOrNisan.isTishrei t true = true ↔ t = true := by rw [(CreationInTishreiOrNisan.textualCase t).2]

/-! Psa.67.7 Psa.124.3 |  | When do deeds determine the match?
The discussion distinguishes a first match from a subsequent one. In the second case the model asks whether the deeds fit. -/
theorem secondMatch (d : Bool) : FirstAndSecondMatch.matched false d = true ↔ d = true := by rw [(FirstAndSecondMatch.textualCase d).2]

/-! Psa.67.11 |  | When do the two animal analogies agree?
The two versions compare study to different habits of an animal. They give the same result precisely when trampling and soiling have the same truth value. -/
theorem study (t s : Bool) : BeastLikeStudy.eatsUnder true t s = BeastLikeStudy.eatsUnder false t s ↔ t = s :=
  (BeastLikeStudy.textualCase t s).2

/-! Psa.67.13 Exo.12.36 |  | How complete is the emptying of Egypt?
The division of spoil recalls Exodus. The storehouse analogy contrasts an empty supply with a full hundred measures. -/
theorem stores (e : Bool) : LentAgainstTheirWill.grainLeft e 100 = 0 ↔ e = true := by
  have h := LentAgainstTheirWill.consequence.2
  cases e
  · rw [h.2]; decide
  · rw [h.1]; decide

/-! Psa.67.14 |  | How do the wings of a dove protect Elisha?
The story of Elisha and his tefillin compares the protection of wings to Israel’s observance of the commandments. -/
theorem elisha (k : Bool) : ElishaManOfWings.shielded true k = true ↔ k = true := by rw [(ElishaManOfWings.consequence k).2]

/-! Psa.67.14 |  | Why name a golden dove as the reason to return?
The traveler gives a reason for going back to bless after eating. The explanation draws on the dove whose wings enable escape. -/
theorem goldenDove (w : Bool) : GoldenDoveReturn.saved w = true ↔ w = true :=
  (GoldenDoveReturn.consequence w).2

/-! Psa.67.15 |  | How does snow enter the reading of the Shema?
The interpretation takes the snow image as cooling and connects it with careful articulation during recitation. -/
theorem shema (r p : Bool) : PunctiliousShemaCoolsGehenna.gehennaCooled r p = true ↔ r = true ∧ p = true := by
  have h := (PunctiliousShemaCoolsGehenna.textualCase p).2
  cases r
  · rw [h.2.2]; simp
  · cases p
    · rw [(PunctiliousShemaCoolsGehenna.textualCase false).2.2.1]; simp
    · rw [(PunctiliousShemaCoolsGehenna.textualCase true).2.1]; simp

/-! Psa.67.17 Lev.21.20 |  | What fault does the reading find in the rival mountains?
The comparison with Leviticus extends the language of bodily blemish to pride. To escape both charges requires the absence of each fault. -/
theorem mountains (h d : Bool) : MountainsBeforeSinai.blemished h d = false ↔ h = false ∧ d = false :=
  (MountainsBeforeSinai.consequence h d).2

/-! Psa.68.23 |  | When can the table become a snare?
One explanation of Esther’s invitation to Haman reads the psalm’s table as a trap. The model requires the invitation and the table together. -/
theorem banquet (i t : Bool) : EstherInvitesHamanToTheBanquet.trapSet i t = true ↔ i = true ∧ t = true := by
  cases i
  · rw [(EstherInvitesHamanToTheBanquet.consequence t).2.2]; simp
  · rw [(EstherInvitesHamanToTheBanquet.consequence t).2.1]; simp

/-! Psa.68.29 Exo.32.32 |  | How many books does this reading distinguish?
The plea to be erased and the reference to the book of life yield separate records for the wicked, the righteous and those between them. -/
theorem books (n : Nat) : ThreeBooksFromTwoVerses.books 1 1 1 = n ↔ n = 3 := by
  rw [(ThreeBooksFromTwoVerses.textualCase 1 1 1).2 rfl rfl rfl, eq_comm]

/-! Psa.70.4 Isa.1.17 |  | Who reaches for a share?
The priests’ conduct illustrates the word for a grasping person. Even with appetite assumed, modesty makes the difference. -/
theorem withdraw (m : Bool) : ModestPriestsWithdraw.takesShare m true = true ↔ m = false :=
  (ModestPriestsWithdraw.textualCase m).2

/-! Psa.70.4 Isa.1.17 |  | What does the phrase until his death add?
The discussion compares the language of violence in Isaiah and the psalm. For someone already called a robber the further condition is persistence until death. -/
theorem robber (d : Bool) : RobberUntilTheDayOfHisDeath.robber true d = true ↔ d = true := by rw [(RobberUntilTheDayOfHisDeath.textualCase d).2]

/-! Psa.70.6 Jer.7.29 |  | When does the nut float in the basin?
The commentary on dependence from the womb pictures a nut in water. It floats in the basin unless pressed down. The water belongs to the analogy. -/
theorem nut (p b : Bool) : FetusLikeANutInWater.floats p b = true ↔ b = true ∧ p = false := by
  cases p
  · rw [(FetusLikeANutInWater.consequence b).2.1]; simp
  · rw [(FetusLikeANutInWater.consequence b).2.2]; simp

/-! Psa.70.6 Jer.7.29 |  | Where do the accounts of formation differ?
The two opinions place the beginning of formation at the head or navel. The model assigns the navel to Abba Shaul’s view. -/
theorem formation (a : Bool) : WhereTheEmbryoIsFormed.origin true a = 1 ↔ a = true := by
  cases a
  · rw [WhereTheEmbryoIsFormed.textualCase.2.1]; decide
  · rw [WhereTheEmbryoIsFormed.textualCase.2.2]; decide

/-! Psa.70.8 |  | What makes room for praise?
The image of a mouth filled with praise grounds a rule about saying a blessing. Food still in the mouth prevents the blessing in both cases considered. -/
theorem praise (f d : Bool) : MouthFilledWithPraise.mayBless f d = true ↔ f = false := by
  cases f
  · rw [(MouthFilledWithPraise.consequence d).2]; decide
  · cases d
    · rw [MouthFilledWithPraise.textualCase.2.1]; decide
    · rw [MouthFilledWithPraise.textualCase.2.2]; decide

/-! Psa.71.16 Ezk.17.23 |  | Why expect fruit every day?
The reading joins Ezekiel’s branch and fruit with the psalm’s abundance. It transfers the interval of new growth to the bearing of fruit. -/
theorem fruit (b : Bool) : GamlielDailyFruit.fruitDaily b = true ↔ b = true :=
  (GamlielDailyFruit.textualCase b).2

/-! Psa.71.16 2Ki.19.34 |  | How does a bare grain answer the question of clothing?
The analogy appeals to a grain that rises clothed after being sown bare. Within that comparison wheat supplies the affirmative case. -/
theorem wheat (w : Bool) : RighteousRiseClothedLikeWheat.risesClothed true w = true ↔ w = true := by
  cases w
  · decide
  · rw [(RighteousRiseClothedLikeWheat.consequence true true).2.1]

/-! Psa.71.16 |  | When do the golden trees bear fruit?
The account of Solomon’s trees places their fruitfulness in the standing Temple before the invaders enter. -/
theorem trees (s e : Bool) : SolomonsGoldenTrees.goldenTreesBear s e = true ↔ s = true ∧ e = false :=
  (SolomonsGoldenTrees.textualCase s e).2

/-! Psa.71.16 Deu.32.14 |  | When are the two extraordinary products expected?
The discussion of abundance pictures cakes and fine wool garments in the future Land of Israel. The model fixes the place and varies the time. -/
theorem produce (f : Bool) : (TurnipOfSixtyLitra.futureProduce true f).length = 2 ↔ f = true := by
  cases f
  · rw [TurnipOfSixtyLitra.textualCase.2.2]; decide
  · rw [TurnipOfSixtyLitra.textualCase.2.1]; decide

/-! Psa.71.17 Jer.17.12 Psa.92.2 |  | Where does the Messiah’s name appear in the list?
The psalm’s enduring name closes this enumeration of five things placed before creation. The garden opens it. -/
theorem beforeWorld (n : Nat) : FiveCreatedBeforeTheWorld.createdFirst.length = n ∧ FiveCreatedBeforeTheWorld.createdFirst.getLast? = some "שמו של משיח" ↔ n = 5 := by
  rw [FiveCreatedBeforeTheWorld.textualCase.2.1, FiveCreatedBeforeTheWorld.consequence.2.1]
  simp [eq_comm]

/-! Psa.71.17 Gen.49.10 Jer.16.13 |  | How many proposals remain beyond the three schools?
The name Yinnon belongs to one of three school readings. The discussion counts five proposals in all, leaving two beyond those schools. -/
theorem names (n : Nat) : 5 - 3 = n ↔ n = 2 := by
  rw [(NamesProposedForTheMessiah.consequence 5 3).2 rfl rfl, eq_comm]

/-! Psa.72.9 |  | Who gains from the harm described by the serpent?
The comparison distinguishes a predator that feeds from one who wounds with speech. The latter receives no such advantage. -/
theorem serpent (p s : Bool) : ReishLakishOnTheSerpent.advantage p s = true ↔ p = true ∧ s = false := by
  cases s
  · cases p
    · decide
    · rw [ReishLakishOnTheSerpent.consequence.2.2]; decide
  · rw [(ReishLakishOnTheSerpent.textualCase p).2]; simp

/-! Psa.72.17 |  | Whom does the sanctuary mnemonic recall?
The reading uses the sanctuary as a reminder of Rav Ashi at the close of instruction. The preceding list names two teachers at the close of the Mishnah. -/
theorem instruction (p : Person) : EndOfMishnaAndInstruction.endOfInstruction = p ↔ p = Catalog.«rav-ashi» := by
  rw [EndOfMishnaAndInstruction.consequence.2, eq_comm]

/-! Psa.72.27 Pro.5.23 |  | Does skill in argument settle the ruling?
The discussion grants Doeg and Ahitophel the ability to reason. Mastery in this account also requires reaching the accepted ruling. -/
theorem learning (h : Bool) : DoegAndAhitophelLearning.mastered true h = true ↔ h = true := by rw [(DoegAndAhitophelLearning.textualCase h).2]

/-! Psa.73.5 Psa.73.6 |  | What remains after all but one load disappear?
The psalm’s axes prompt an account of loads swallowed at the gate of Jerusalem. The subtraction counts loads left over. -/
theorem axes (n k : Nat) : AxesAtTheGateOfJerusalem.axesLeft (n + 1) n = k ↔ k = 1 := by
  rw [(AxesAtTheGateOfJerusalem.consequence n).2, eq_comm]

/-! Psa.73.11 Isa.48.13 Jdg.5.26 |  | What distinguishes hand from right hand?
The parallel expressions in the psalm, Isaiah and Judges support a distinction between the unqualified hand and an explicit right hand. -/
theorem hand (r : Bool) : YadMeansTheLeftHand.side true r = 0 ↔ r = false := by
  cases r
  · rw [YadMeansTheLeftHand.textualCase.2.1]; decide
  · rw [YadMeansTheLeftHand.textualCase.2.2.2]; decide

/-! Psa.75.9 Gen.1.31 |  | How close can fear and quiet be?
The reading puts fear before calm. An inclusive span of two moments makes calm the immediately following moment. -/
theorem fear (f q : Nat) (h : FearThenQuiet.reading f q) : q + 1 - f = 2 ↔ q = f + 1 :=
  ((FearThenQuiet.consequence f q).2 h).2

/-! Psa.75.9 |  | Do both discussions agree on adjacent moments?
The two readings share the sequence of fear and rest. Their bounds show that a span of at most two moments amounts to immediate succession. -/
theorem quiet (f q : Nat) (h : FearThenQuiet.reading f q) : q + 1 - f ≤ 2 ↔ q = f + 1 := by
  refine ⟨(TheEarthAtRestInAvodahZarah.consequence f q).2 h, ?_⟩
  exact fun e => Nat.le_of_eq (((FearThenQuiet.consequence f q).2 h).2.mpr e)

/-! Psa.77.38 Deu.29.9 |  | How do the thirds recombine?
The discussion connects a recital about mercy with a prescribed total divided into a third and two thirds. The arithmetic recovers the total for multiples of three. -/
theorem thirds (n k : Nat) : ThirdBeforeTwoThirdsBehind.frontLashes (3 * n) + ThirdBeforeTwoThirdsBehind.backLashes (3 * n) = k ↔ k = 3 * n := by
  rw [(ThirdBeforeTwoThirdsBehind.textualCase n).2, eq_comm]

/-! Psa.77.54 |  | How is the mountain counted among the acquisitions?
The sanctuary joins Torah, heaven and earth taken together, and Israel. Each contributes one entry. -/
theorem acquisitions (n : Nat) : FourAcquisitions.acquisitions 1 1 1 1 = n ↔ n = 4 := by
  rw [FourAcquisitions.consequence.2, eq_comm]

/-! Psa.79.9 Exo.1.7 |  | How many full annual cycles do the branches represent?
The vine brought from Egypt enters a reading of three branches as yearly pilgrimages. One or two extra occasions leave the number of full years unchanged. -/
theorem vine (y r n : Nat) (h : r < 3) : (ThreePilgrimagesEachYear.occasions y + r) / 3 = n ↔ n = y := by
  rw [(ThreePilgrimagesEachYear.consequence y r).2 h, eq_comm]

end Bible.DoveAgreements

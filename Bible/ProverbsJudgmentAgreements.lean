import Bible.Catalog
import VerifiedTalmud.RepentanceForAPositiveMitzva
import VerifiedTalmud.BanForOnesOwnHonour
import VerifiedTalmud.DeferenceAndDesecration
import VerifiedTalmud.DignityAndTheDisgraceOfTheName
import VerifiedTalmud.FishOutOfWater
import VerifiedTalmud.WindAndCold
import VerifiedTalmud.CupOfBlessingForTheGenerous
import VerifiedTalmud.SolomonAndTheTwoAppealsToTheSon
import VerifiedTalmud.SolomonAndTheTwoResponsesFromProverbs
import VerifiedTalmud.HoniSparedTheBan
import VerifiedTalmud.WhoCriesWoeOverWine
import VerifiedTalmud.FourCupsForChildren
import VerifiedTalmud.WineReadingsMerit
import VerifiedTalmud.YoseAndTheDistinctionBetweenPraiseAndDecision
import VerifiedTalmud.SolomonSequence
import VerifiedTalmud.HisdaAndTheFiveKingsInTheVineyard
import VerifiedTalmud.HezekiahTeachingManasseh
import VerifiedTalmud.PreciousStonesWithTheManna
import VerifiedTalmud.AnswerAFoolOrNot
import VerifiedTalmud.GreatestJudgeAnnouncesTheVerdict
import VerifiedTalmud.AhijahsCurseAndBalaamsBlessing
import VerifiedTalmud.AhijahsCurseBetterThanBalaamsBlessing
import VerifiedTalmud.CoinToTheShopkeeper
import VerifiedTalmud.KamtzaAndBarKamtza
import VerifiedTalmud.JudgeLikeKingOrPriest
import VerifiedTalmud.FishEatenFreely
import VerifiedTalmud.SpeakBeforeTeacher
import VerifiedTalmud.ButterBloodStrife
import VerifiedTalmud.WineForMournersAndTheWicked
import VerifiedTalmud.WineForTheCondemned
import VerifiedTalmud.GraceBeautyAndFear

namespace Bible.ProverbsJudgmentAgreements
open Talmud Talmud.Catalog

/-! Pro.21.27 |  | What room is left for the offering after a neglected commandment?
With no repentance the account rejects the offering. For the positive commandment under discussion it treats repentance as bringing immediate forgiveness. Either branch excludes the conjunction of acceptance and continued lack of forgiveness. (Shevuot 12b:11.) -/
theorem immediateForgiveness (repents wicked : Bool) :
    (RepentanceForAPositiveMitzva.offeringAccepted repents wicked = true ∧ RepentanceForAPositiveMitzva.forgivenAtOnce true repents = false) ↔
      False := by
  rw [(RepentanceForAPositiveMitzva.consequence repents).2]
  cases repents
  · rw [(RepentanceForAPositiveMitzva.textualCase wicked).2] <;> simp
  · simp

/-! Pro.21.30 |  | What can be inferred from a ban that exempts the teacher?
The discussion reads the proverb as excluding rank in a matter of Heaven. A teacher’s exemption therefore points to a ban concerning the student’s own honour. The two alternatives in this model are exhaustive. (Moed Katan 17a:1–2.) -/
theorem honour (heavenly : Bool) :
    BanForOnesOwnHonour.forOwnHonour heavenly = true ↔
      heavenly = false := by
  exact (BanForOnesOwnHonour.consequence heavenly).2

/-! Pro.21.30 |  | When does the exception actually change conduct?
The exception concerns desecration of the Name. The absence of deference by itself does not identify that circumstance. The exception changes the result only where deference would otherwise have been due. (Sanhedrin 82a:14.) -/
theorem deference (owed desecration : Bool) :
    DeferenceAndDesecration.deference owed desecration ≠ owed ↔
      owed = true ∧ desecration = true := by
  exact (DeferenceAndDesecration.textualCase owed desecration).2

/-! Pro.21.30 |  | What distinguishes the marketplace from the disputed path?
The discussion distinguishes a Torah prohibition from a rabbinic restriction concerning the path. Given a prohibition, the distinction decides whether dignity must yield under this interpretation. (Berakhot 19b:2–5.) -/
theorem dignity (torah : Bool) :
    DignityAndTheDisgraceOfTheName.setsDignityAside true torah = true ↔
      torah = true := by
  cases torah
  · rw [(DignityAndTheDisgraceOfTheName.consequence).2]
  · rw [(DignityAndTheDisgraceOfTheName.textualCase).2]

/-! Pro.22.5 |  | Why does the comparison require the fish to stay in the sea?
In the surrounding discussion the fish stands for a person dependent on Torah and commandments. Within the image, survival and remaining in the water go together. The fish belongs to the commentary. The proverb itself speaks about guarding one’s life. (Avodah Zarah 3b:16–17.) -/
theorem fish (inSea : Bool) :
    FishOutOfWater.alive inSea = true ↔
      inSea = true := by
  exact (FishOutOfWater.textualCase inSea).2

/-! Pro.22.5 |  | What does the warning to guard one’s life leave to human care?
The Hebrew words read here as cold and snares differ from the Douay wording about weapons. In the discussion of exposure, harm from cold is the case expressly taken outside the general rule about Heaven. (Bava Metzia 107b:3–4.) -/
theorem cold (cold : Bool) :
    WindAndCold.inHeavensHands cold = false ↔
      cold = true := by
  exact (WindAndCold.consequence cold).2

/-! Pro.22.9 |  | Who may receive the cup in the reading of the generous eye?
Giving bread to a poor person illustrates generosity. Reading the blessing as the task of blessing others, the discussion restricts the handover of the cup. With the handover fixed, the test singles out generosity. (Sotah 38b:10–11.) -/
theorem generosity (generous : Bool) :
    CupOfBlessingForTheGenerous.leadsGrace generous true = true ↔
      generous = true := by
  have h := (CupOfBlessingForTheGenerous.textualCase true).2
  cases generous
  · rw [h.1]
  · rw [h.2]

/-! Pro.23.15 Pro.27.11 |  | What remains in last place when the two appeals change order?
The shared Hebrew words for my son, wise and my heart occur with the opening pair reversed. In both orders the last shared word is my heart. Comparing the filtered lists keeps the two forms of rejoicing separate. (Berakhot 4a:13.) -/
theorem heart (w : List Char) :
    SolomonAndTheTwoAppealsToTheSon.common.getLast? = some w ∧ ((SolomonAndTheTwoAppealsToTheSon.verses.getLast?.getD []).filter (fun x => SolomonAndTheTwoAppealsToTheSon.common.contains x)).getLast? = some w ↔
      w = "לבי".toList := by
  rw [(SolomonAndTheTwoAppealsToTheSon.consequence).2, (SolomonAndTheTwoAppealsToTheSon.textualCase).2]
  change (some "לבי".toList = some w ∧ some "לבי".toList = some w) ↔ _
  simp [eq_comm]

/-! Pro.23.15 Pro.27.11 |  | Does the second response to Solomon start with the same shared word?
Filtering each quotation by the other retains three words. The first starts the shared sequence with my son and the second with wise. In this comparison the sequences agree at the last position only. (Eruvin 21b:16.) -/
theorem openingWords (i : Nat) (within : i < 3) :
    SolomonAndTheTwoResponsesFromProverbs.shared[i]? = (SolomonAndTheTwoResponsesFromProverbs.second.filter (fun w => SolomonAndTheTwoResponsesFromProverbs.first.contains w))[i]? ↔
      i = 2 := by
  rw [(SolomonAndTheTwoResponsesFromProverbs.textualCase).2, (SolomonAndTheTwoResponsesFromProverbs.consequence).2.1]
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases casesI with h | h | h <;> subst i <;> decide

/-! Pro.23.25 |  | What does the comparison of Honi to a son change?
The verse’s rejoicing parents illuminate the exceptional treatment of Honi. The act counted as presumptuous would bring a ban in the ordinary case, while the filial comparison singles him out. (Taanit 19a:9.) -/
theorem honi (honi presumes : Bool) :
    HoniSparedTheBan.banned honi presumes = true ↔
      presumes = true ∧ honi = false := by
  exact (HoniSparedTheBan.textualCase honi presumes).2

/-! Pro.23.29 |  | Does reversing the reading double the number of questions in the verse?
The six questions about woe and wounds can be read towards the answer about wine or back from it. Counting visits to a question across both directions gives twelve, while the wording still supplies six. (Sanhedrin 70a:16.) -/
theorem sixQuestions (visits : Nat) :
    visits = WhoCriesWoeOverWine.whoQuestions * WhoCriesWoeOverWine.directions ↔
      visits = 12 := by
  rw [(WhoCriesWoeOverWine.textualCase WhoCriesWoeOverWine.whoQuestions).2 rfl, (WhoCriesWoeOverWine.consequence WhoCriesWoeOverWine.directions).2 rfl]

/-! Pro.23.31 |  | Under Rabbi Yehuda’s rule, does taste suffice for the cup?
The discussion cites the visible colour of the wine. The Hebrew here speaks of redness where the Douay has yellow. The comparison tests whether an appearance is required and leaves the translations distinct. (Pesachim 108b:7–8.) -/
theorem appearance (looksLikeWine : Bool) :
    FourCupsForChildren.validCup true looksLikeWine true = true ↔
      looksLikeWine = true := by
  have h := (FourCupsForChildren.textualCase).2
  cases looksLikeWine
  · rw [h.1]
  · rw [h.2.1]

/-! Pro.23.31 |  | What accounts for two different outcomes in the reading about wine?
One form of the saying makes wine bring gladness according to merit. Applying that same rule to two people gives different outcomes precisely when the inputs concerning merit differ. (Sanhedrin 70a:13–15.) -/
theorem gladness (first second : Bool) :
    WineReadingsMerit.gladdens first ≠ WineReadingsMerit.gladdens second ↔
      first ≠ second := by
  exact (WineReadingsMerit.consequence first second).2

/-! Pro.24.26 |  | Is the teacher praised for an answer necessarily followed in practice?
The saying about a right answer is applied to praise. In the two positions reported here the teacher praised and the teacher followed are different. A compliment alone cannot identify a ruling. (Gittin 9a:2.) -/
theorem praise (s : YoseAndTheDistinctionBetweenPraiseAndDecision.Sage) :
    YoseAndTheDistinctionBetweenPraiseAndDecision.praised s = true ↔
      YoseAndTheDistinctionBetweenPraiseAndDecision.followed s = false := by
  rw [(YoseAndTheDistinctionBetweenPraiseAndDecision.textualCase s).2]
  simp

/-! Pro.24.27 |  | Which order of preparations fits the first exposition?
The first exposition arranges a house, a vineyard and a wife. Matching all three positions of the earlier teaching against Solomon’s words constrains order as well as membership. (Sotah 44a:6.) -/
theorem sequence (a b c : Option String) :
    [a,b,c] = SolomonSequence.teaching ↔
      a = some "בית" ∧ b = some "כרם" ∧ c = some "אשה" := by
  rw [SolomonSequence.agree.1]
  exact SolomonSequence.unique a b c

/-! Pro.24.30 | ahaz zedekiah | Who stands at the two ends of the neglected vineyard reading?
The exposition names five distinct kings. It opens the field comparison with Ahaz and closes the broken-wall comparison with Zedekiah. Any proposed pair of endpoints must match those two in order. (Sanhedrin 103a:11.) -/
theorem vineyard (first last : Person) :
    HisdaAndTheFiveKingsInTheVineyard.kings.head? = some first ∧ HisdaAndTheFiveKingsInTheVineyard.kings.getLast? = some last ↔
      first = Catalog.ahaz ∧ last = Catalog.zedekiah := by
  have h := (HisdaAndTheFiveKingsInTheVineyard.consequence).2
  rw [h.1,h.2.1]
  simp [eq_comm, Catalog.ahaz, Catalog.zedekiah]

/-! Pro.25.1 |  | Does failure to reform establish a lack of instruction?
The men of Hezekiah copy the sayings. The discussion asks about his teaching Manasseh. Holding failure to heed fixed, that example refutes the sufficiency of teaching only if instruction actually took place. (Sanhedrin 101b:1.) -/
theorem manasseh (taught : Bool) :
    HezekiahTeachingManasseh.refutes taught false = true ↔
      taught = true := by
  exact (HezekiahTeachingManasseh.consequence taught).2

/-! Pro.25.14 |  | What connects the cloud image with the stones brought as gifts?
The discussion moves between the words for clouds and princes. Given the morning fall of manna, the account of the donors requires the additional claim that stones fell with it. (Yoma 75a:19.) -/
theorem morning (stones : Bool) :
    PreciousStonesWithTheManna.morningFall true stones = true ↔
      stones = true := by
  rw [(PreciousStonesWithTheManna.textualCase stones).2]

/-! Pro.26.4 Pro.26.5 |  | Can the two neighbouring commands be applied without contradiction?
One saying warns against becoming like the fool. The next warns against leaving him wise in his own eyes. The discussion assigns opposite answers to matters of Torah and ordinary affairs. Switching cases changes the instruction. (Shabbat 30b:7–8.) -/
theorem answerFool (torah : Bool) :
    AnswerAFoolOrNot.answerFool torah = true ↔
      AnswerAFoolOrNot.answerFool (!torah) = false := by
  have h := (AnswerAFoolOrNot.textualCase torah).2
  generalize AnswerAFoolOrNot.answerFool torah = a at *
  generalize AnswerAFoolOrNot.answerFool (Bool.not torah) = b at *
  cases a <;> cases b <;> simp_all

/-! Pro.27.2 |  | When is the presiding judge required to speak?
The proverb directs personal praise to other lips. A court’s announcement is a separate responsibility. At the highest rank, the modeled duty to announce follows whether the matter belongs to the court. (Sanhedrin 42a:17–19.) -/
theorem verdict (court : Bool) :
    GreatestJudgeAnnouncesTheVerdict.greatestSpeaks 0 court = true ↔
      court = true := by
  rw [(GreatestJudgeAnnouncesTheVerdict.textualCase court).2]

/-! Pro.27.6 |  | When can a curse be preferred to a blessing?
Ahijah and Balaam exemplify the contrast between the friend’s wound and the enemy’s kiss. This reading tests the relationship of each speaker to the hearer separately. (Taanit 20a:13.) -/
theorem friend (first second : Bool) :
    AhijahsCurseAndBalaamsBlessing.better first second = true ↔
      first = true ∧ second = false := by
  exact (AhijahsCurseAndBalaamsBlessing.consequence first second).2

/-! Pro.27.6 |  | Why can a friend’s harsh image offer more security?
The reed shaken by water also lives beside its source of support. The exposition compares that sustaining image with a word from a friend. With the roots and sustaining content fixed, the remaining tests are position by the water and friendship. (Sanhedrin 105b:20.) -/
theorem reed (friend water : Bool) :
    (AhijahsCurseBetterThanBalaamsBlessing.betterWord friend true = true ∧ AhijahsCurseBetterThanBalaamsBlessing.reedEndures water true = true) ↔
      friend = true ∧ water = true := by
  have a := (AhijahsCurseBetterThanBalaamsBlessing.textualCase true).2
  have b := (AhijahsCurseBetterThanBalaamsBlessing.consequence true).2
  cases friend
  · rw [a.2] <;> simp
  · cases water
    · rw [b.2] <;> decide
    · rw [a.1,b.1] <;> decide

/-! Pro.27.26 Pro.27.27 |  | In which direction does the advice about goats and a field run?
The account of milk for a household is read with the preceding exchange. The interpretation recommends selling a field to buy goats. Reversing the exchange would reverse both actions in the test. (Chullin 84a:22–24.) -/
theorem goats (sold bought : Bool) :
    CoinToTheShopkeeper.advised sold bought = true ↔
      sold = true ∧ bought = true := by
  exact (CoinToTheShopkeeper.consequence sold bought).2

/-! Pro.28.14 |  | Does mentioning Kamtza alone identify the whole episode?
The warning about a hardened heart introduces the banquet narrative. With Kamtza already named, the model identifies the pair of incidents only if the affair of Bar Kamtza is included too. (Gittin 55b:15–16.) -/
theorem feast (barKamtza : Bool) :
    KamtzaAndBarKamtza.destroyedFor true barKamtza = true ↔
      barKamtza = true := by
  rw [(KamtzaAndBarKamtza.consequence barKamtza).2]

/-! Pro.29.4 |  | What distinguishes the judge compared to a king?
The exposition focuses on dependence on gifts. Comparing two judges by that criterion changes the verdict about establishing the land exactly when their dependence differs. (Ketubot 105b:2.) -/
theorem king (first second : Bool) :
    JudgeLikeKingOrPriest.establishes first ≠ JudgeLikeKingOrPriest.establishes second ↔
      first ≠ second := by
  exact (JudgeLikeKingOrPriest.consequence first second).2

/-! Pro.30.20 |  | Does the verb for eating settle the question about fish in Egypt?
The woman’s speech supplies an example of a figurative use of eating. In the debate over the fish of Egypt, reliance on the verb supports literal fish only under the reading that rules out that euphemism. (Yoma 75a:6–7.) -/
theorem fishOfEgypt (figurative : Bool) :
    FishEatenFreely.fishReading true figurative = true ↔
      figurative = false := by
  exact (FishEatenFreely.consequence figurative).2

/-! Pro.30.32 |  | Is the advice about speaking before a teacher confined to major questions?
The discussion encourages raising even a point that seems minor. Whatever the classification of a second point, the first receives the same advice to speak. (Niddah 27a:14.) -/
theorem speak (first second : Bool) :
    SpeakBeforeTeacher.shouldSpeak first = true ↔
      SpeakBeforeTeacher.shouldSpeak second = true := by
  rw [(SpeakBeforeTeacher.consequence first second).2]

/-! Pro.30.33 |  | How many effects does the proverb set beside one another?
Butter, blood and strife close three comparisons about pressure. Counting each outcome once distinguishes the three examples from the separate count of occasions when a teacher’s anger is borne in silence. (Berakhot 63b:16–19.) -/
theorem pressure (butter blood strife n : Nat) (hb : butter = 1) (hd : blood = 1) (hs : strife = 1) :
    butter + blood + strife = n ↔
      n = 3 := by
  rw [(ButterBloodStrife.textualCase butter blood strife).2 hb hd hs, eq_comm]

/-! Pro.31.6 |  | Is comforting mourners the only purpose given for wine?
The reading includes a second purpose, a reward in this world for the wicked. Holding that second purpose absent isolates how the reference to people in grief supports the first. (Eruvin 65a:20–21.) -/
theorem mourners (comfort : Bool) :
    WineForMournersAndTheWicked.wineCreatedFor comfort false = true ↔
      comfort = true := by
  have h := (WineForMournersAndTheWicked.textualCase).2
  cases comfort
  · rw [h.2.2]
  · rw [h.1]

/-! Pro.31.6 |  | Who provides the cup when the customary donation is absent?
The discussion applies the verse to a person under sentence of death. It distinguishes the women’s voluntary gift from the provision that falls to public funds if they do not donate. (Sanhedrin 43a:10–11.) -/
theorem publicFunds (donated : Bool) :
    WineForTheCondemned.fromPublic donated = true ↔
      donated = false := by
  exact (WineForTheCondemned.textualCase donated).2

/-! Pro.31.30 | hezekiah palti | Which positions receive the commendation at the end of the proverb?
Two readings distribute the three clauses across individuals and generations. Limiting the index to the three clauses, the place assigned to Palti in the first is the place assigned to Hezekiah in the other. (Sanhedrin 20a:3–4.) -/
theorem thirdClause (i : Nat) (within : i < 3) :
    GraceBeautyAndFear.clause i = Catalog.palti ↔
      GraceBeautyAndFear.generation i = Catalog.hezekiah := by
  have a := (GraceBeautyAndFear.textualCase).2
  have b := (GraceBeautyAndFear.consequence).2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with h | h | h <;> subst i
  · rw [a.1,b.1] <;> decide
  · rw [a.2.1,b.2.1] <;> decide
  · rw [a.2.2,b.2.2] <;> decide

end Bible.ProverbsJudgmentAgreements

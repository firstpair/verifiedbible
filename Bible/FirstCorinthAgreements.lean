import Bible.Catalog
import VerifiedTalmud.ProphecyForThoseWhoSupportScholars
import VerifiedTalmud.CleaveExclusions
import VerifiedTalmud.JudahGenesisRejoinder
import VerifiedTalmud.AbrahamRepaidMeasureForMeasure
import VerifiedTalmud.RainForOneSustenanceForMany
import VerifiedTalmud.PinchasPrayedAndTheDeadFell
import VerifiedTalmud.SixMiraclesOfPinchas
import VerifiedTalmud.LookingUpwardInBattleAndInTheWilderness
import VerifiedTalmud.TwoPlannedOneCreated
import VerifiedTalmud.WithoutAWife
import VerifiedTalmud.IndividualWhoAfflictsHimself
import VerifiedTalmud.DustAndTheTwelveMonths
import VerifiedTalmud.HarpanyaAndTheServantsOfSolomon
import VerifiedTalmud.YohananAndTheMaternalHome

namespace Bible.FirstCorinthAgreements

open Talmud

/-! 1Co.2.9 1Co.2.10 Isa.64.4 |  | What does Berakhot place beyond what the prophets foretold?
Paul follows the saying about what no eye has seen with disclosure by the Spirit. Berakhot 34b uses the same Isaiah wording in distinguishing the supporter of a scholar from the scholar. In that model prophecy about the reward applies exactly to the supporter who is not in the second category. The edition numbers Hebrew Isaiah 64:3 as verse 4. -/
theorem unseen (supports scholar : Bool) :
    ProphecyForThoseWhoSupportScholars.prophesiedFor supports scholar = true ↔ supports = true ∧ scholar = false := by
  cases scholar
  · cases supports
    · rw [(ProphecyForThoseWhoSupportScholars.textualCase false).2.2]
      decide
    · rw [(ProphecyForThoseWhoSupportScholars.textualCase false).2.1]
      decide
  · rw [(ProphecyForThoseWhoSupportScholars.consequence supports).2]
    simp

/-! 1Co.6.16 Gen.2.24 |  | Where is the one-flesh clause in the objection and reply?
Paul invokes the last clause of Genesis 2:24. Sanhedrin 57b cites the verse twice, first for the objection from leaving and then for the rejoinder about becoming one flesh. The checked count and the wording of the second passage determine both entries in the comparison. -/
theorem oneFlesh (count : Nat)
    (phrase : List String) :
    JudahGenesisRejoinder.hits.length = count ∧ (JudahGenesisRejoinder.words.drop 24).take 3 = phrase ↔ count = 2 ∧ phrase = ["והיו","לבשר","אחד"] := by
  have h := JudahGenesisRejoinder.textualCase
  have words := congrArg (List.take 3) h.1.2.2
  simp only [List.take_take] at words
  rw [h.2]
  have part : (JudahGenesisRejoinder.words.drop 24).take 3 = ["והיו","לבשר","אחד"] := words
  rw [part]
  exact and_congr eq_comm eq_comm

/-! 1Co.6.15 1Co.6.16 1Co.6.17 Gen.2.24 |  | How many exclusions are counted across the clauses of Genesis 2:24?
Paul applies the one-flesh clause to the bodily consequence of joining. Sanhedrin 58a considers that clause alongside the earlier words about cleaving and wife. Its model counts three exclusions with one for each clause. It also tests when a proposed reading of father would add a teaching. The two criteria stay separate. -/
theorem cleaving (total : Nat)
    (literal : Bool) :
    1 + 1 + 1 = total ∧ CleaveExclusions.addsTeaching literal = true ↔ total = 3 ∧ literal = false := by
  have h := (CleaveExclusions.textualCase 1 1 1).2 rfl rfl rfl
  rw [h,(CleaveExclusions.consequence literal).2]
  exact and_congr eq_comm Iff.rfl

/-! 1Co.7.1 1Co.7.2 1Co.7.3 1Co.7.4 1Co.7.5 Gen.2.18 Job.5.24 |  | What conditions attach to the assessment about visiting a spouse in Yevamot?
Paul describes reciprocal duties and a limited exception by consent. Yevamot 62b quotes Genesis in a list of lacks and separately discusses visiting one's wife. The imported assessment applies when the man knows she fears Heaven and fails to visit. The comparison leaves the two sets of conditions distinct. -/
theorem household (knows visits : Bool) :
    WithoutAWife.sinner knows visits = true ↔ knows = true ∧ visits = false := by
  have h := (WithoutAWife.consequence visits).2
  cases knows <;> cases visits <;> simp_all

/-! 1Co.10.1 1Co.10.2 1Co.10.3 1Co.10.4 Exo.16.4 | moses | How does the number addressed in the promise of bread matter in Taanit?
Paul repeats that all ate the same food. Taanit 9a reads the plural in the promise of bread with a singular promise of rain. For a single petitioner without a group, the rain test succeeds and the sustenance test fails. Their ordered results therefore select one pair of truth values. -/
theorem bread (rain bread : Bool) :
    RainForOneSustenanceForMany.rainGranted true false = rain ∧ RainForOneSustenanceForMany.sustenanceGranted true false = bread ↔ rain = true ∧ bread = false := by
  rw [(RainForOneSustenanceForMany.textualCase false).2,(RainForOneSustenanceForMany.consequence true).2]
  exact and_congr eq_comm eq_comm

/-! 1Co.10.2 1Co.10.3 1Co.10.4 Exo.17.6 | abraham moses jesus | Which kind of action corresponds to water from the rock in Bava Metzia?
The letter speaks of common drink and the spiritual rock. Bava Metzia 86b pairs the water that Abraham arranged to have fetched with water brought through Moses striking the rock. In the imported classification, direct repayment requires both personal action and the absence of an agent. The water example takes the mediated branch. -/
theorem water (personally throughAgent : Bool) :
    AbrahamRepaidMeasureForMeasure.repaidDirectly personally throughAgent = true ↔ personally = true ∧ throughAgent = false := by
  cases throughAgent
  · cases personally
    · rw [(AbrahamRepaidMeasureForMeasure.consequence false).2]
      decide
    · rw [(AbrahamRepaidMeasureForMeasure.textualCase true).2.1]
      decide
  · rw [(AbrahamRepaidMeasureForMeasure.textualCase personally).2.2]
    simp

/-! 1Co.10.8 Num.25.7 Num.25.9 Num.25.11 | phinehas | Which count is shared by the two Sanhedrin discussions of the plague?
The letter gives twenty-three thousand for a day. Both Sanhedrin 44a and 82b cite the twenty-four thousand of Numbers. In one proof the number is supplied in thousands, in the other by two digits. Both also identify the same Phinehas, son of Eleazar, among the figures discussed. Their agreement supplies the difference from the letter's count without a chronology for it. -/
theorem toll (difference : Nat) :
    PinchasPrayedAndTheDeadFell.inPassage Catalog.phinehas = true ∧ SixMiraclesOfPinchas.inPassage Catalog.phinehas = true ∧ PinchasPrayedAndTheDeadFell.dead 24 = 23000 + difference ∧ SixMiraclesOfPinchas.plagueDead 2 4 = 23000 + difference ↔ difference = 1000 := by
  have a := PinchasPrayedAndTheDeadFell.consequence
  have b := SixMiraclesOfPinchas.consequence
  have first : PinchasPrayedAndTheDeadFell.inPassage Catalog.phinehas = true := a.1.2.2.1
  have second : SixMiraclesOfPinchas.inPassage Catalog.phinehas = true := b.1.2.1
  rw [first,second,a.2,b.2]
  simp
  omega

/-! 1Co.10.9 Num.21.6 Num.21.8 | moses jesus | What does the Rosh Hashanah model require in the case of someone bitten?
Paul recalls death from serpents as a warning. Rosh Hashanah 29a follows the wilderness story to the sign raised by Moses. It distinguishes the serpent from the act of looking upwards and submitting the heart. For a bitten person the latter condition is exactly when the model records survival. -/
theorem healing (looksUp : Bool) :
    LookingUpwardInBattleAndInTheWilderness.lived true looksUp = true ↔ looksUp = true := by
  have h := (LookingUpwardInBattleAndInTheWilderness.consequence looksUp).2
  cases looksUp
  · rw [h.2.1]
  · rw [h.1]

/-! 1Co.11.7 1Co.11.8 1Co.11.9 1Co.11.10 1Co.11.11 1Co.11.12 Gen.1.27 Gen.5.2 | adam | How does a count by plan differ from a count by act in Ketubot?
Paul argues about creation and then about the mutual dependence of man and woman. Ketubot 8a brings two Genesis descriptions into its discussion of the creation blessing. Its count can follow the plan of two or the making of one. Under that restriction being different from the smaller count singles out the larger. -/
theorem creation (count : Nat)
    (chosen : count = 2 ∨ count = 1) : count ≠ 1 ↔ count = 2 := by
  exact ((TwoPlannedOneCreated.consequence 2 1 count).2 rfl rfl chosen).symm

/-! 1Co.15.30 1Co.15.31 1Co.15.32 1Co.15.45 Gen.2.7 Psa.106.23 Psa.106.24 Psa.106.25 Psa.106.26 Psa.106.27 Psa.106.28 Psa.106.29 Psa.106.30 |  | Where does a storm-tossed ship enter the discussion that quotes the living soul?
Paul mentions danger before quoting Genesis in his account of the body. Psalm 106 describes sailors crying out during a storm. In Taanit 22b a ship tossed at sea is among specified dangers in a discussion of voluntary fasting, followed by the Genesis citation. Fixing the danger as present, the imported rule permits the fast precisely outside Rabbi Yosei's view. The ship belongs to that discussion and the Psalm. -/
theorem ship (yosei : Bool)
    (danger : List String) :
    (IndividualWhoAfflictsHimself.paragraph10.drop 13).take 3 = danger ∧ IndividualWhoAfflictsHimself.permitted yosei true = true ↔ danger = ["ספינה","המיטרפת","בים"] ∧ yosei = false := by
  have passage : (IndividualWhoAfflictsHimself.paragraph10.drop 13).take 3 = ["ספינה","המיטרפת","בים"] := by decide
  rw [passage,(IndividualWhoAfflictsHimself.textualCase yosei true).2]
  simp [eq_comm]

/-! 1Co.15.44 1Co.15.45 Gen.2.7 | adam | What practical danger accompanies the quotation about a living soul?
Paul applies the words to the first Adam. In Taanit 22b the same words appear in support of preserving one's life. The concern about voluntary deprivation combines two conditions, needing others and finding no mercy. The risk disappears when either condition fails. The words compared here are the four at the end of the Genesis verse. -/
theorem soul (needs mercy : Bool)
    (words : List String) :
    (IndividualWhoAfflictsHimself.paragraph11.drop 29).take 4 = words ∧ IndividualWhoAfflictsHimself.atRisk needs mercy = false ↔ words = ["ויהי","האדם","לנפש","חיה"] ∧ (needs = false ∨ mercy = true) := by
  have passage : (IndividualWhoAfflictsHimself.paragraph11.drop 29).take 4 = ["ויהי","האדם","לנפש","חיה"] := by decide
  rw [passage]
  apply and_congr eq_comm
  have risk := (IndividualWhoAfflictsHimself.consequence needs mercy).2
  cases needs <;> cases mercy <;> simp_all

/-! 1Co.15.42 1Co.15.43 1Co.15.44 1Co.15.45 1Co.15.46 1Co.15.47 1Co.15.48 1Co.15.49 Gen.3.19 | adam | Where does Shabbat put the return to dust in the exceptional case?
Paul speaks of an earthly first man, sowing in corruption and rising in incorruption. Shabbat 152b discusses the return to dust in Genesis with a distinction for the righteous. Its test gives the hour before resurrection for that case. A general absence of return to dust does not follow from a delay. -/
theorem dust (righteous finalHour : Bool) :
    DustAndTheTwelveMonths.toDust righteous finalHour = false ↔ righteous = true ∧ finalHour = false := by
  have h := (DustAndTheTwelveMonths.textualCase finalHour).2
  cases righteous <;> cases finalHour <;> simp_all

/-! 1Co.15.54 1Co.15.55 Hos.13.14 | solomon hosea | Which five words of Hosea occur in both discussions of deliverance?
Paul's questions about death recall the latter part of Hosea 13:14. Yevamot 17a and Pesachim 87b share its opening promise of release from the grave and death. The comparison locates that promise in both passages while checking the separate contexts mentioning Solomon and Rabbi Yohanan. The common excerpt does not contain the letter's two questions. -/
theorem redemption (words : List String) :
    HarpanyaAndTheServantsOfSolomon.inPassage Catalog.solomon = true ∧ YohananAndTheMaternalHome.inPassage Talmud.Catalog.«rabbi-yochanan-b-napacha» = true ∧ (HarpanyaAndTheServantsOfSolomon.paragraph7.drop 27).take 5 = words ∧ (YohananAndTheMaternalHome.paragraph20.drop 50).take 5 = words ↔ words = ["מיד","שאול","אפדם","ממות","אגאלם"] := by
  have a : HarpanyaAndTheServantsOfSolomon.inPassage Catalog.solomon = true := (HarpanyaAndTheServantsOfSolomon.textualCase true true).1.2.2.1
  have b := YohananAndTheMaternalHome.consequence.1.2.1
  have c : (HarpanyaAndTheServantsOfSolomon.paragraph7.drop 27).take 5 = ["מיד","שאול","אפדם","ממות","אגאלם"] := by decide
  have d : (YohananAndTheMaternalHome.paragraph20.drop 50).take 5 = ["מיד","שאול","אפדם","ממות","אגאלם"] := by decide
  rw [a,b,c,d]
  simp [eq_comm]

end Bible.FirstCorinthAgreements

import VerifiedTalmud.BenZomaBetweenTheWaters
import VerifiedTalmud.BlessingOfTheRighteousCurseOfTheWicked
import VerifiedTalmud.DaybreakCalledDayByRava
import VerifiedTalmud.HouseOfTheGodOfJacob
import VerifiedTalmud.AmmiAndTheTwoLettersOfCreation
import VerifiedTalmud.CreationInTishreiOrNisan
import VerifiedTalmud.TheMistAnalogyForRoofing
import VerifiedTalmud.WhenceTheWorldDrinks
import VerifiedTalmud.IndividualWhoAfflictsHimself
import VerifiedTalmud.LightCoalPanAndSevenGolds
import VerifiedTalmud.HagarAcceptsTheTitle
import VerifiedTalmud.NeedsBeforeOrAfterPrayer
import VerifiedTalmud.IsaacComfortedThenAbraham
import VerifiedTalmud.BrotherInDeception
import VerifiedTalmud.RachelWarnsJacobOfTheDeceiver
import VerifiedTalmud.AbrahamRepaidMeasureForMeasure

namespace Bible.WellAgreements
open Talmud

/-! Gen.1.2 Gen.1.6 |  | What interval does Ben Zoma assign to the waters?
His reading places the upper surface three fingerbreadths above the lower. Taking the difference also recovers the upper level. -/
theorem gap (lower upper : Nat) : upper - lower = 3 ↔ lower + 3 = upper := by
  exact ⟨fun h => by omega, (BenZomaBetweenTheWaters.textualCase lower upper).2⟩

/-! Gen.1.4 Gen.18.19 |  | How many righteous people suffice in this reading of good?
The homily links the good of creation to the righteous. For the good case the threshold is a single person. -/
theorem good (n : Nat) : BlessingOfTheRighteousCurseOfTheWicked.worldCreated n true = true ↔ 0 < n := by
  cases n with
  | zero => simp [(BlessingOfTheRighteousCurseOfTheWicked.consequence 0).2.2]
  | succ n => simp [(BlessingOfTheRighteousCurseOfTheWicked.consequence n).2.1]

/-! Gen.1.5 |  | When can emerging light count as day?
Hold full daylight absent. In Rava’s reading the onset of light is then decisive. -/
theorem emerging (rising : Bool) : DaybreakCalledDayByRava.calledThus true rising false = true ↔ rising = true := by
  rw [(DaybreakCalledDayByRava.consequence rising).2.2]

/-! Gen.1.5 Gen.24.63 Gen.28.19 Gen.22.14 | israel isaac abraham | When does the gathering analogy have a matching word?
The discussion contrasts Jacob’s house with Isaac’s field and Abraham’s mountain. Its adjacent analogy needs the word day in both Hosea and Genesis. -/
theorem dayWord (hosea genesis : Bool) : HouseOfTheGodOfJacob.sameWord hosea genesis = true ↔ hosea = true ∧ genesis = true := by
  exact (HouseOfTheGodOfJacob.consequence hosea genesis).2

/-! Gen.2.4 |  | Which order of the two letters survives the reading?
Ammi’s reading isolates a letter in the creation account. Among the two proposed orders only he followed by yod survives the filter. -/
theorem letters (pair : String × String) :
    pair ∈ (AmmiAndTheTwoLettersOfCreation.alternatives.filter (fun p => p.1.toList == AmmiAndTheTwoLettersOfCreation.glyph)) ↔ pair = ("ה","י") := by
  rw [AmmiAndTheTwoLettersOfCreation.textualCase.2, List.mem_singleton]

/-! Gen.1.11 Gen.1.12 Gen.2.6 |  | Does sprouting grass settle the creation season?
In the Tishrei argument, once sprouting is granted, fruit already on the trees supplies the distinguishing condition. -/
theorem season (fruit : Bool) : CreationInTishreiOrNisan.isTishrei fruit true = true ↔ fruit = true := by
  rw [(CreationInTishreiOrNisan.textualCase fruit).2]

/-! Gen.2.6 |  | What does the rising mist suggest about eligible covering?
The roofing analogy combines growth from the ground with freedom from susceptibility to impurity. -/
theorem cover (susceptible grown : Bool) : TheMistAnalogyForRoofing.eligible susceptible grown = true ↔ susceptible = false ∧ grown = true := by
  have h := (TheMistAnalogyForRoofing.textualCase susceptible grown).2
  generalize TheMistAnalogyForRoofing.eligible susceptible grown = b at *
  cases susceptible <;> cases grown <;> cases b <;> simp_all

/-! Gen.2.6 |  | When do the two accounts of irrigation give the same answer?
Compare the ocean and upper-water explanations on the same proposed sources. Agreement requires the two source indicators to coincide. -/
theorem rain (ocean above : Bool) : WhenceTheWorldDrinks.wateredFrom ocean above true = WhenceTheWorldDrinks.wateredFrom ocean above false ↔ ocean = above := by
  obtain ⟨a,b⟩ := (WhenceTheWorldDrinks.textualCase ocean above).2
  rw [a,b]

/-! Gen.2.7 |  | Which exception allows a person to impose hardship?
The discussion cites the living soul. Its permission depends on danger and on which opinion is applied. -/
theorem life (yose danger : Bool) : IndividualWhoAfflictsHimself.permitted yose danger = true ↔ yose = false ∧ danger = true := by
  exact (IndividualWhoAfflictsHimself.textualCase yose danger).2

/-! Gen.2.12 |  | How many varieties does the gold discussion count?
The description of good gold occasions distinctions among golds. A proposed count agrees with the list precisely at seven. -/
theorem gold (count : Nat) : LightCoalPanAndSevenGolds.goldKinds.length = count ↔ count = 7 := by
  rw [LightCoalPanAndSevenGolds.consequence.2, eq_comm]

/-! Gen.16.8 | hagar | What makes Hagar’s reply an acknowledgment?
The interpretation takes the reply as acceptance. Given that acceptance, acknowledgment depends on having been addressed by the title. -/
theorem title (called : Bool) : HagarAcceptsTheTitle.acknowledges called true = true ↔ called = true := by
  rw [(HagarAcceptsTheTitle.textualCase called).2]

/-! Gen.24.63 | isaac | How far apart are the proposed times for requests?
The debate citing Isaac’s meditation puts personal requests on opposite sides of prayer. The later position immediately follows the earlier. -/
theorem prayer (pos : Nat) : pos = NeedsBeforeOrAfterPrayer.needsPosition false ↔ pos = NeedsBeforeOrAfterPrayer.needsPosition true + 1 := by
  rw [NeedsBeforeOrAfterPrayer.consequence.2.2]

/-! Gen.24.67 Gen.25.1 | isaac rebekah abraham | Which events precede Abraham’s marriage in this interpretation?
The discussion joins the death of Isaac’s mother with his marriage before turning to Abraham’s household. -/
theorem comfort (married bereaved : Bool) : IsaacComfortedThenAbraham.remarried married bereaved = true ↔ married = true ∧ bereaved = true := by
  exact (IsaacComfortedThenAbraham.consequence married bereaved).2

/-! Gen.29.12 | rachel israel laban | When does Rachel’s warning leave a fear of deceit?
Assume the father deceives. In this reading the remaining question is whether the suitor can match him. -/
theorem warning (matchesFather : Bool) : BrotherInDeception.fearsDeceit true matchesFather = true ↔ matchesFather = false := by
  obtain ⟨a,b⟩ := (BrotherInDeception.textualCase true).2
  cases matchesFather <;> simp [a,b]

/-! Gen.29.12 | rachel israel | Which obstacle does Rachel foresee?
The account of Jacob’s kinship introduces the warning about a younger daughter and an older sister still unmarried. -/
theorem elder (younger elderSingle : Bool) : RachelWarnsJacobOfTheDeceiver.mayMarry younger elderSingle = false ↔ younger = true ∧ elderSingle = true := by
  exact (RachelWarnsJacobOfTheDeceiver.consequence younger elderSingle).2

/-! Gen.18.4 Exo.16.4 Exo.17.6 | abraham moses | How does the commentary pair the water at the tent with the rock?
In the measure-for-measure reading even a personal act is repaid indirectly when performed through an agent. -/
theorem water (agent : Bool) : AbrahamRepaidMeasureForMeasure.repaidDirectly true agent = true ↔ agent = false := by
  obtain ⟨a,b⟩ := (AbrahamRepaidMeasureForMeasure.textualCase true).2
  cases agent <;> simp [a,b]

end Bible.WellAgreements

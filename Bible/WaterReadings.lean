import VerifiedTalmud.FirstWifeConversation
import VerifiedTalmud.BlessingBeyondEnough
import VerifiedTalmud.WonderThatIsTorahAndTheFamineOfTheWord
import VerifiedTalmud.HorayotLotAndShechem
import VerifiedTalmud.LotAndShechemEcho
import VerifiedTalmud.WineIsNotAllottedToAWife
import VerifiedTalmud.InclinationNamesByProphets
import VerifiedTalmud.NamesProposedForTheMessiah
import VerifiedTalmud.HatredAndRobberyPenalties
import VerifiedTalmud.FrequentWithTheDivinePresence
import VerifiedTalmud.ShimonBenMenasyaAndTheCutoffForCompromise
import VerifiedTalmud.TorahJudgedFirstAndRewardedFirst
import VerifiedTalmud.ColdWaterUponAWearySoul
import VerifiedTalmud.FiveOrSevenWomenWhoHateHer

namespace Bible.WaterReadings
open Talmud

/-! Amo.8.11 Amo.8.12 | amos | What can remain scarce after bread and water are ruled out?
The people travel from sea to sea looking for the word. The imported reading excludes both ordinary shortages and requires the remaining one. All three conditions matter. -/
theorem famine (bread water word : Bool) :
    WonderThatIsTorahAndTheFamineOfTheWord.famineOf bread water word = true ↔
    bread = false ∧ water = false ∧ word = true := by
  obtain ⟨onlyWord,food,drink,none⟩ :=
    (WonderThatIsTorahAndTheFamineOfTheWord.consequence water word bread).2
  cases bread
  · cases water
    · cases word
      · rw [none]
        decide
      · rw [onlyWord]
        decide
    · rw [drink]
      simp
  · rw [food]
    simp

/-! Hos.2.5 | lot | How do the two discussions connect a plain and a drink?
The discussions read the watered plain in Lot’s story beside words for bread and drink. The shared excerpt in Horayot and Nazir gives the same ordered pair. The second Hebrew term links watering to the list in Hosea. -/
theorem echoes (pair : List String) :
    pair = [HorayotLotAndShechem.shared[11]?.getD "",HorayotLotAndShechem.shared[25]?.getD ""] ↔
    pair = ["ככר","משקה"] := by
  rw [← HorayotLotAndShechem.consequence.2.2.1,LotAndShechemEcho.consequence.2.1]

/-! Hos.2.5 |  | Does a reference to a drink settle the discussion about wine?
Hosea lists water and other provisions. Even if the customary-use premise is granted, the proposed inference to a wine allowance still requires reading the last item as wine. This models the interpretive test in Ketubot. -/
theorem provision (wine : Bool) :
    WineIsNotAllottedToAWife.allotWine true wine = true ↔ wine = true := by
  cases wine
  · rw [(WineIsNotAllottedToAWife.textualCase true).2]
  · rw [WineIsNotAllottedToAWife.consequence.2]

/-! Jol.2.20 Pro.25.21 | solomon | Why do the northern enemy and the thirsty enemy appear in one list?
The discussion treats the enemy in Proverbs and the hidden one in Joel as names of the inclination. Counting one designation from Solomon, reaching four in the selected paragraphs requires three from the prophets together. -/
theorem enemies (prophets : Nat) :
    1 + prophets = 4 ↔ prophets = 3 :=
  ⟨fun _ => by omega,fun h => (InclinationNamesByProphets.textualCase 1 prophets).2 rfl h⟩

/-! Lam.1.16 |  | How many proposals remain after the three schools?
The lament about flowing tears and an absent comforter supplies the proposed name Menaḥem. Counting this proposal and the Rabbis’ suggestion alongside three school names gives five. The count does not select a winner. -/
theorem comfort (remaining : Nat) :
    3 + remaining = 5 ↔ remaining = 2 := by
  have total := (NamesProposedForTheMessiah.textualCase 1 1 1 1 1).2 rfl rfl rfl rfl rfl
  have rest := (NamesProposedForTheMessiah.consequence 5 3).2 total rfl
  omega

/-! Mal.3.10 | malachi | Does the promise about the storehouse belong to the following list of penalties?
The fourteen words quoted in the discussion about rain agree with the separate blessing passage. They precede a fresh heading on robbery. Separating the two readings leaves the same two requirements for the storehouse blessing in either text. -/
theorem tithe (whole delivered : Bool) :
    (BlessingBeyondEnough.blessed whole delivered = true ∧
      (HatredAndRobberyPenalties.paragraph8.drop 59).take 14 =
        (BlessingBeyondEnough.words.drop 6).take 14 ∧
      (HatredAndRobberyPenalties.words.drop 198).take 2 = ["בעון","גזל"]) ↔
    whole = true ∧ delivered = true := by
  have heading := (HatredAndRobberyPenalties.consequence true).1.2.2.1
  have first := congrArg (List.take 2) heading
  have rule := (BlessingBeyondEnough.textualCase whole delivered).2
  exact ⟨fun h => rule.mp h.1,fun h => ⟨rule.mpr h,by decide,first⟩⟩

/-! Neh.9.6 |  | Does the direction of the heavenly hosts’ movement locate the one they worship?
The praise of the maker of the seas includes the hosts of heaven bowing down. In the discussion the alternative of a servant walking backward blocks the inference from motion toward the west. -/
theorem west (backward : Bool) :
    FrequentWithTheDivinePresence.presenceInWest true backward = true ↔ backward = false := by
  obtain ⟨servant,direct⟩ := FrequentWithTheDivinePresence.consequence.2
  cases backward
  · rw [direct]; decide
  · rw [servant]; decide

/-! Pro.17.14 |  | When does the opportunity to offer compromise close?
The proverb compares the onset of a quarrel to releasing water. Rabbi Shimon ben Menasya distinguishes hearing the parties from recognizing which way judgment inclines. Together those two facts close the opportunity in this model. -/
theorem compromise (heard knows : Bool) :
    ShimonBenMenasyaAndTheCutoffForCompromise.mayOffer heard knows = false ↔
    heard = true ∧ knows = true :=
  (ShimonBenMenasyaAndTheCutoffForCompromise.textualCase heard knows).2

/-! Pro.17.14 |  | How does another interpretation use the word “beginning”?
The discussion takes the image of water as a reference to Torah study. For the comparison between study and a different matter, the model puts the same matter first in judgment and reward. -/
theorem priority (study : Bool) :
    TorahJudgedFirstAndRewardedFirst.judgedBefore study (!study) = true ↔
    TorahJudgedFirstAndRewardedFirst.rewardedBefore study (!study) = true := by
  obtain ⟨yes,no⟩ := TorahJudgedFirstAndRewardedFirst.textualCase.2
  refine Iff.trans ?_ (TorahJudgedFirstAndRewardedFirst.consequence study (!study)).2.symm
  cases study
  · change TorahJudgedFirstAndRewardedFirst.judgedBefore false true = true ↔ _
    rw [no]
    decide
  · change TorahJudgedFirstAndRewardedFirst.judgedBefore true false = true ↔ _
    rw [yes]
    decide

/-! Pro.25.25 |  | Why does the preposition matter in the comparison with cold water?
The discussion distinguishes water upon a weary person from water in a person. Under the imported coding, one represents “upon” and zero represents “in”. Only the former supports the proposed washing interpretation. -/
theorem cold (word : Nat) (choice : word = 0 ∨ word = 1) :
    ColdWaterUponAWearySoul.meansWashing word = true ↔ word = 1 := by
  obtain ⟨upon,inside⟩ := ColdWaterUponAWearySoul.consequence.2
  rcases choice with rfl | rfl
  · rw [inside]
    decide
  · rw [upon]
    decide

/-! Pro.27.19 |  | When does the reflection in water suggest a reciprocal feeling?
The discussion applies the face in the water to one person’s hostility toward another. Once the mirror premise is accepted, the returned feeling follows exactly when the first person has the feeling. The model does not establish a universal claim about human behavior. -/
theorem mirror (hates : Bool) :
    FiveOrSevenWomenWhoHateHer.hatredReturned hates true = true ↔ hates = true := by
  obtain ⟨yes,no⟩ := (FiveOrSevenWomenWhoHateHer.consequence true).2
  cases hates
  · rw [no]
  · rw [yes]

/-! Pro.5.15 Pro.5.16 Pro.5.17 Pro.5.18 |  | Where does the image of a private well lead in the discussion?
The water images lead to rejoicing with the wife of one’s youth. In the exchange between Rav Yehuda and his son the three words cited from this line precede the question and example. Their starting positions differ by four words. -/
theorem well (distance : Nat) :
    (FirstWifeConversation.atWords ["ושמח","מאשת","נעוריך"] = [23] ∧
     FirstWifeConversation.atWords ["כגון","מאן","כגון","אמך"] = [23 + distance]) ↔
    distance = 4 := by
  rw [FirstWifeConversation.premise.2.2.2,FirstWifeConversation.analysis.2.2.2]
  simp
  omega

end Bible.WaterReadings

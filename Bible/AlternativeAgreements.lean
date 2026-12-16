import VerifiedTalmud.HezekiahAndTheContestedPrecedent
import VerifiedTalmud.ConvertedBetweenHimselfAndHimself
import VerifiedTalmud.JustifyThenDecide
import VerifiedTalmud.DrinkingCountedAsEating
import VerifiedTalmud.SecondMoneyInJerusalem
import VerifiedTalmud.WineIsDrinkingCountedAsEating
import VerifiedTalmud.WithoutAWife
import VerifiedTalmud.LeviBarrennessReadings
import VerifiedTalmud.ErrorsWeighedLikeSins
import VerifiedTalmud.OwnerNotExecutedForHisOx
import VerifiedTalmud.SwordOrStoningForTheSorceress
import VerifiedTalmud.FromHisHandMeansHisHand
import VerifiedTalmud.BuildingStonesAndParticulars
import VerifiedTalmud.GeneralizationAndDetail
import VerifiedTalmud.PartialDenialForTheftClaim
import VerifiedTalmud.TwoSilverOfClaimOrOfDenial
import VerifiedTalmud.MaliciousSpeechThreeSins
import VerifiedTalmud.YehudaAndTheTwoNoticeIntervals
import VerifiedTalmud.AhabsLightSinsLikeJeroboams

namespace Bible.AlternativeAgreements
open Talmud

/-! 2Ch.30.18 | hezekiah passover | Does Hezekiah’s precedent settle whether a prohibition applies?
Assume the event occurred and that the ruling must account for it. If a prohibition is in force, an exception becomes necessary. If there is no prohibition, no exception is needed. -/
theorem precedent (ban exception : Bool) :
    HezekiahAndTheContestedPrecedent.accepts ban true exception = true ↔ (ban = true → exception = true) := by
  rw [(HezekiahAndTheContestedPrecedent.textualCase ban exception).2]
  cases ban <;> cases exception <;> decide

/-! Deu.1.16 |  | Can acceptance alone replace appearing before a court?
The interpretation of “between” treats a court as necessary for the conversion under discussion. Separate this from the distinct question of whose testimony can be accepted. -/
theorem court (present accepts : Bool) :
    ConvertedBetweenHimselfAndHimself.isConvert present accepts = true ↔ present = true ∧ accepts = true := by
  cases present
  · rw [(ConvertedBetweenHimselfAndHimself.textualCase accepts).2]
    simp
  · simp [ConvertedBetweenHimselfAndHimself.isConvert]

/-! Deu.1.16 |  | Does giving reasons before judgment allow the opposite order?
Represent the time of justification and the time of the decision by whole numbers. Distinct times with no earlier decision characterize the required order. -/
theorem reasonFirst (reason decision : Nat) :
    reason < decision ↔ reason ≠ decision ∧ ¬ decision < reason := by
  exact ⟨(JustifyThenDecide.textualCase reason decision).2,by omega⟩

/-! Deu.14.26 |  | When does the argument for counting a drink as food lack both supports?
One reading allows wine in a sauce. The other relies on the verse describing consumption as eating. The model fails exactly when neither support is available. -/
theorem wine (sauce wording : Bool) :
    DrinkingCountedAsEating.countsAsEating sauce wording = false ↔ sauce = false ∧ wording = false := by
  cases sauce
  · cases wording
    · rw [(DrinkingCountedAsEating.consequence false).2.2]
      decide
    · rw [(DrinkingCountedAsEating.consequence false).2.1]
      decide
  · rw [(DrinkingCountedAsEating.textualCase wording).2]
    simp

/-! Deu.14.26 |  | When does the location control the exchange of money?
The later discussion distinguishes money already received through exchange. Jerusalem removes this restriction. Outside Jerusalem the flag for a second exchange decides the modeled case. -/
theorem exchange (city second : Bool) :
    SecondMoneyInJerusalem.mayExchangeSecondMoney city second = false ↔ city = false ∧ second = true := by
  cases city
  · cases second <;> decide
  · rw [(SecondMoneyInJerusalem.textualCase second).2]
    simp

/-! Deu.14.26 |  | Why does the interpretation distinguish a drink from wine in a stew?
If wine could enter the meal through a stew, eating the meal would not demonstrate the rule about drinking. The narrower test also requires the reference to intoxicating drink. -/
theorem stew (drink cooked : Bool) :
    WineIsDrinkingCountedAsEating.drinkingIsEating drink cooked = true ↔ drink = true ∧ cooked = false := by
  cases cooked
  · cases drink
    · decide
    · rw [(WineIsDrinkingCountedAsEating.consequence true).2]
      decide
  · rw [(WineIsDrinkingCountedAsEating.textualCase drink).2]
    simp

/-! Deu.14.26 Ezk.44.30 Gen.2.18 Jer.31.22 Job.5.24 Job.6.13 |  | How many items does the final contribution add to the household readings?
The discussion brings together texts about joy, blessing, goodness, help and the household. The first two lists supply three and two items. The recorded total of six fixes the size of the last contribution. -/
theorem household (last : Nat) :
    WithoutAWife.lacks 3 2 last = 6 ↔ last = 1 := by
  constructor
  · rw [(WithoutAWife.textualCase 3 2 last).2.2]
    omega
  · rintro rfl
    exact (WithoutAWife.textualCase 3 2 1).2.1

/-! Deu.7.14 |  | How often does the blessing recur after the first two citations?
The discussion counts the same formula on either side of an attribution. Subtract the earlier occurrences from the full list to isolate the later reading. -/
theorem blessing (later : Nat) :
    (LeviBarrennessReadings.hits.filter (· < 22)).length + later = LeviBarrennessReadings.hits.length ↔ later = 1 := by
  rw [LeviBarrennessReadings.textualCase.2.1,LeviBarrennessReadings.textualCase.2.2]
  omega

/-! Ecc.12.14 |  | When do the two examples of a hidden deed give different answers?
The two readings use different examples in explaining what is brought to judgment. Their verdicts diverge precisely when only one example applies. -/
theorem hidden (louse spit : Bool) :
    ErrorsWeighedLikeSins.hiddenDeed louse spit true ≠ ErrorsWeighedLikeSins.hiddenDeed louse spit false ↔ louse ≠ spit := by
  rw [(ErrorsWeighedLikeSins.consequence louse spit).2.1,(ErrorsWeighedLikeSins.consequence louse spit).2.2]

/-! Exo.19.13 Num.35.21 |  | Does an animal’s act by itself determine the owner’s liability?
The reading compares two verses and distinguishes the agent who acted from the owner. In this particular test changing only the animal’s flag cannot establish personal action. -/
theorem owner (selfAct animalAct : Bool) :
    OwnerNotExecutedForHisOx.executed selfAct animalAct = true ↔ selfAct = true := by
  cases selfAct
  · rw [(OwnerNotExecutedForHisOx.textualCase animalAct).2]
  · rfl

/-! Deu.20.16 Exo.19.13 Exo.22.18 |  | When does choosing the subject instead of the wording change an analogy?
One interpretation selects verbal resemblance. The second selects a resemblance of subject matter. Test both criteria on the same comparison to locate their point of disagreement. -/
theorem analogy (words subject : Bool) :
    SwordOrStoningForTheSorceress.chosenAnalogy words subject false = SwordOrStoningForTheSorceress.chosenAnalogy words subject true ↔ words = subject := by
  rw [(SwordOrStoningForTheSorceress.textualCase words subject).2.1,(SwordOrStoningForTheSorceress.consequence words subject).2.1]

/-! Exo.22.4 |  | Is a literal reading of “hand” always required?
The discussion contrasts an objection with its conclusion. A literal reading in the model requires both reaching that conclusion and having a case where the literal meaning is possible. -/
theorem hand (possible conclusion : Bool) :
    FromHisHandMeansHisHand.meansActualHand possible conclusion = true ↔ possible = true ∧ conclusion = true := by
  cases conclusion
  · rw [(FromHisHandMeansHisHand.textualCase possible).2]
    simp
  · rw [(FromHisHandMeansHisHand.consequence possible).2]
    simp

/-! Exo.22.9 |  | How many particular examples accompany the general wording?
The later reading counts an ox, a donkey, a sheep and a garment. Given one entry in each of the first three categories, the count of four determines the contribution of the last category. -/
theorem particulars (garments : Nat) : 1 + 1 + 1 + garments = 4 ↔ garments = 1 := by
  constructor
  · omega
  · intro one
    exact (BuildingStonesAndParticulars.consequence 1 1 1 garments).2 rfl rfl rfl one

/-! Exo.22.9 |  | Which properties place an item outside the inferred class?
Two general clauses surround four examples. The discussion uses the examples to require both mobility and inherent value. Failure of either test excludes an item in this reading. -/
theorem property (movable value : Bool) :
    GeneralizationAndDetail.covered movable value = false ↔ movable = false ∨ value = false := by
  obtain ⟨yes,noMove,noValue⟩ := (GeneralizationAndDetail.consequence movable value).2
  cases movable
  · rw [noMove]
    simp
  · cases value
    · rw [noValue]
      decide
    · rw [yes]
      decide

/-! Exo.22.9 |  | Why is a denial alone insufficient on the partial admission reading?
The disputed phrase is read here as requiring both an admission and a denial. Fixing the denial leaves the admission decisive. This models one side of the dispute. -/
theorem denial (deny acknowledge : Bool) :
    PartialDenialForTheftClaim.oathLiable deny acknowledge = true ↔ deny = true ∧ acknowledge = true := by
  cases deny
  · simp [PartialDenialForTheftClaim.oathLiable]
  · rw [(PartialDenialForTheftClaim.textualCase acknowledge).2]
    simp

/-! Exo.22.7 Exo.22.9 |  | Can the same claim reach one threshold and miss the other?
The discussion measures either the full claim or the amount denied. At a claim of sixty-four small units with one admitted, the denied amount is sixty-three. In that case the answer identifies which measure was used. -/
theorem silver (claimRule : Bool) :
    TwoSilverOfClaimOrOfDenial.oathDue claimRule 64 1 = true ↔ claimRule = true := by
  cases claimRule
  · rw [TwoSilverOfClaimOrOfDenial.textualCase.2.2]
  · rw [TwoSilverOfClaimOrOfDenial.textualCase.2.1]

/-! Exo.32.31 Gen.39.9 | moses | How does the argument from the plural depend on the possible exception?
The discussion compares individual uses of “great” with a plural description of harmful speech. Grant the plural wording. The collective reading then depends on excluding a lesser member of the comparison. -/
theorem speech (lesser : Bool) :
    MaliciousSpeechThreeSins.pluralMeansAll true lesser = true ↔ lesser = false := by
  rw [(MaliciousSpeechThreeSins.consequence lesser).2]
  cases lesser <;> decide

/-! Ezr.7.26 |  | How can the middle notice period be recognized from its starting day?
The discussion of Ezra’s list distinguishes two thirty-day intervals. Count whole days from zero. A day belongs to the second interval precisely when it has an offset below thirty from day thirty. -/
theorem notice (day : Nat) :
    YehudaAndTheTwoNoticeIntervals.middle day ↔ ∃ offset, offset < 30 ∧ day = 30 + offset := by
  rw [(YehudaAndTheTwoNoticeIntervals.textualCase day).2]
  constructor
  · exact fun h => ⟨day-30,h.2,h.1⟩
  · rintro ⟨n,h,rfl⟩
    omega

/-! 1Ki.16.31 1Ki.21.21 Hos.12.11 | ahab jeroboam gilead gilgal | Which of Jeroboam’s categories matches the lesser offenses attributed to Ahab?
The discussion brings the lines about Ahab together with Hosea’s image of heaps. Its comparison distinguishes the ordinary lesser and graver weights. Fix Ahab’s lesser category and solve for the matching category on the other side. -/
theorem weight (grave : Bool) :
    AhabsLightSinsLikeJeroboams.weight true false = AhabsLightSinsLikeJeroboams.weight false grave ↔ grave = true := by
  obtain ⟨same,less⟩ := AhabsLightSinsLikeJeroboams.textualCase.2
  rw [same]
  cases grave
  · exact iff_of_false (Nat.ne_of_gt less) (by decide)
  · simp

end Bible.AlternativeAgreements

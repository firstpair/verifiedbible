import VerifiedTalmud.ShmuelPovertyAndRule
import VerifiedTalmud.MaintenanceSurplusReading
import VerifiedTalmud.MasterAcquiredForHimself
import VerifiedTalmud.NightLaborAndTheCanaaniteMaidservant
import VerifiedTalmud.PiercedWhenBothHaveFamilies
import VerifiedTalmud.SlaveAndMasterBothIll
import VerifiedTalmud.AvyaAndRavaBarUllaOnFestivalLoans
import VerifiedTalmud.ReleaseAndAcceptance
import VerifiedTalmud.VisiblePermanentBlemishes
import VerifiedTalmud.UnderTheShakyWall
import VerifiedTalmud.FirstOfNisanNewYear
import VerifiedTalmud.SeasonOfTevetAndTheFullMoon
import VerifiedTalmud.GatheringOrHarvestInTheVerse
import VerifiedTalmud.ThreshingFloorAndVegetables
import VerifiedTalmud.WasteOfFloorAndWinepress
import VerifiedTalmud.RejoicingOnTheLastFestivalNight
import VerifiedTalmud.EatersAndPropertyOfThePilgrim
import VerifiedTalmud.SecondPesachWithoutLodging
import VerifiedTalmud.YehudahAndTheLimitsOfTheOvernightRule
import VerifiedTalmud.MatzaOptionalExceptTheFirstNight
import VerifiedTalmud.SevenCompleteWeeks
import VerifiedTalmud.RebelliousElderAndTheUnordainedStudent
import VerifiedTalmud.SanhedrinLeftToAvoidCapitalCases
import VerifiedTalmud.RebelliousElderTiming
import VerifiedTalmud.ConvertJudgesConvert
import VerifiedTalmud.SlaveWhoRebelsNow
import VerifiedTalmud.KingWivesAndTheReason
import VerifiedTalmud.ScrollPlacesAndScripts
import VerifiedTalmud.IdolatrousCityLimits
import VerifiedTalmud.ManyCourtsForTheCity
import VerifiedTalmud.PronounReadingRepetition
import VerifiedTalmud.TribeJudgedBySeventyOne
import VerifiedTalmud.HandsOfTheWitnessesSevered
import VerifiedTalmud.PureBloodInAWoman
import VerifiedTalmud.ThreeCourtsForTheRebelliousElder
import VerifiedTalmud.ElderJudgeScope
import VerifiedTalmud.ElderJudgesAndKingForTheHeifer

namespace Bible.ReleaseAgreements
open Talmud

/-! Deu.15.11 |  | Does a change in political rule imply that poverty ends?
Shmuel separates political subjection from poverty. If poverty was present before the change, preserving that part of the comparison means it remains afterward. -/
theorem poverty (later : Bool) : (ShmuelPovertyAndRule.profile true true).2 = (ShmuelPovertyAndRule.profile false later).2 ↔ later = true :=
  (ShmuelPovertyAndRule.consequence later).2

/-! Deu.15.16 |  | Who falls outside the two protected categories in this argument?
The discussion uses the words “with you” when considering food. Within the cases it compares, neither the Hebrew servant nor the daughter can be denied maintenance. -/
theorem maintenance (h d : Bool) : MaintenanceSurplusReading.maintained h d = false ↔ h = false ∧ d = false :=
  (MaintenanceSurplusReading.textualCase h d).2

/-! Deu.15.16 |  | May the master reserve fine bread for himself?
The discussion tests “with you” at the table. When the master eats fine bread the servant must have it too. -/
theorem bread (s : Bool) : MasterAcquiredForHimself.equalTreatment true s = true ↔ s = true := by
  cases s
  · rw [(MasterAcquiredForHimself.consequence true false).2.1]
  · rw [(MasterAcquiredForHimself.consequence true true).2.2.1]

/-! Deu.15.16 Deu.15.18 |  | How does the discussion reconcile double service with welfare?
The commentator reads the second shift as a reference to a forced domestic arrangement involving an enslaved woman. This interpretation depends on both the welfare clause and the reading of night service. -/
theorem doubleService (f n : Bool) : NightLaborAndTheCanaaniteMaidservant.masterGivesMaidservant f n = true ↔ f = true ∧ n = true :=
  (NightLaborAndTheCanaaniteMaidservant.consequence f n).2

/-! Deu.15.16 |  | Whose households enter the decision to stay?
The discussion compares the servant’s declarations in Exodus and Deuteronomy. It requires a family on each side before the ear can be pierced. -/
theorem households (s m : Bool) : PiercedWhenBothHaveFamilies.pierced s m = true ↔ s = true ∧ m = true := by
  obtain ⟨a,b,c⟩ := (PiercedWhenBothHaveFamilies.textualCase m).2
  cases s
  · rw [b]
    simp
  · cases m
    · rw [a]
      decide
    · rw [c]
      decide

/-! Deu.15.16 |  | What if both are ill?
Equal circumstances and well-being give different answers when both are sick. The discussion leaves the legal question open. This comparison identifies the disagreement when their conditions match. -/
theorem illness (s : Bool) : (SlaveAndMasterBothIll.byWithYou s s = true ∧ SlaveAndMasterBothIll.byFaresWell s = false) ↔ s = true := by
  constructor
  · intro h
    cases s
    · contradiction
    · rfl
  · rintro rfl
    exact (SlaveAndMasterBothIll.consequence true).2

/-! Deu.15.2 |  | When may the lender accept a voluntary payment in the release year?
In the festival loan discussion the lender has already declared release. The borrower’s insistence then decides whether the lender may accept payment. -/
theorem festivalLoan (d : Bool) : AvyaAndRavaBarUllaOnFestivalLoans.accepts d true = true ↔ d = true := by
  rw [(AvyaAndRavaBarUllaOnFestivalLoans.textualCase d).2]

/-! Deu.15.2 |  | Do the two discussions agree after the declaration of release?
Once the creditor declares release, the two accounts give the same answer for each possible reply by the debtor. -/
theorem voluntaryPayment (d : Bool) : ReleaseAndAcceptance.mayAccept true d = true ↔ AvyaAndRavaBarUllaOnFestivalLoans.accepts d true = true := by
  rw [(ReleaseAndAcceptance.textualCase true d).2, (AvyaAndRavaBarUllaOnFestivalLoans.textualCase d).2]
  simp

/-! Deu.15.21 |  | Must a visible permanent blemish prevent work?
The example of a nicked ear separates the two readings. With visibility and permanence fixed, the stricter test alone rejects a blemish that leaves the animal able to work. -/
theorem blemish (r : Bool) : VisiblePermanentBlemishes.qualifies true true false r = false ↔ r = true := by
  cases r
  · rw [(VisiblePermanentBlemishes.textualCase false false false false).2.1]
    decide
  · rw [(VisiblePermanentBlemishes.consequence true).2.1]
    decide

/-! Deu.15.4 |  | Where does danger enter the story of Ilfa and Rabbi Yoḥanan?
The discussion cites the verse about poverty as the two men set out to earn a living. Given an unstable wall, the story’s immediate danger depends on sitting beneath it. -/
theorem wall (s : Bool) : UnderTheShakyWall.danger true s = true ↔ s = true :=
  (UnderTheShakyWall.consequence s).2

/-! Deu.16.1 Exo.12.2 |  | How long separates the two dates in the first month?
The calendar discussion connects the spring month with the first month in Exodus. The tenth and fourteenth days are four days apart when counting elapsed days. -/
theorem nisan (n : Nat) : 14 - 10 = n ↔ n = 4 := by
  rw [(FirstOfNisanNewYear.consequence 10 14).2 rfl rfl, eq_comm]

/-! Deu.16.1 |  | Which of the two adjacent dates triggers intercalation?
The comparison considers a winter season lasting into Nisan. The fifteenth is still below the threshold, while the sixteenth reaches it. -/
theorem springBoundary (sixteen : Bool) : SeasonOfTevetAndTheFullMoon.intercalate (if sixteen then 16 else 15) = true ↔ sixteen = true := by
  obtain ⟨a,b⟩ := SeasonOfTevetAndTheFullMoon.textualCase.2
  cases sixteen
  · simp only [Bool.false_eq_true, ↓reduceIte, b]
  · simp only [↓reduceIte, a]

/-! Deu.16.13 |  | Why question the identification of gathering with harvest?
The objection sets the proposed meaning of gathering beside a reading about the remnants of threshing and pressing. It needs both readings. -/
theorem gathering (h w : Bool) : GatheringOrHarvestInTheVerse.challenged h w = true ↔ h = true ∧ w = true :=
  (GatheringOrHarvestInTheVerse.textualCase h w).2

/-! Deu.16.13 |  | How does the water that sustained a crop enter its tithe year?
Grain and wine represent produce sustained by the past year’s water. The discussion excludes vegetables from that reckoning even when the first condition is supplied. -/
theorem pastWater (g v : Bool) : ThreshingFloorAndVegetables.tithedForPastYear g v = true ↔ g = true ∧ v = false := by
  cases v
  · rw [(ThreshingFloorAndVegetables.textualCase g).2]
    simp
  · rw [(ThreshingFloorAndVegetables.consequence g).2]
    simp

/-! Deu.16.13 |  | Why take material from a winepress to mean its remnants?
The argument assumes that the contents cannot roof a booth. The suggestion of congealed wine tests precisely that premise. If the contents were usable, this inference would fail. -/
theorem winepress (c : Bool) : WasteOfFloorAndWinepress.readsAsWaste c true = true ↔ c = false := by
  obtain ⟨a,b⟩ := (WasteOfFloorAndWinepress.consequence true).2
  cases c
  · rw [a]
    decide
  · rw [b]
    decide

/-! Deu.16.15 |  | Which night follows days of rejoicing?
The discussion includes the closing night because days of celebration precede it. In this test the preceding rejoicing decides the case even when the label of the night is supplied separately. -/
theorem festivalNight (l p : Bool) : RejoicingOnTheLastFestivalNight.included l p = true ↔ p = true := by
  cases p
  · rw [(RejoicingOnTheLastFestivalNight.consequence l).2]
  · rw [(RejoicingOnTheLastFestivalNight.textualCase l).2]

/-! Deu.16.17 |  | When does the minimum contribution apply?
The discussion of giving according to means distinguishes the size of the household from its wealth. The minimum case has few mouths to feed and little property. -/
theorem pilgrim (e p : Bool) : EatersAndPropertyOfThePilgrim.minimumApplies e p = true ↔ e = false ∧ p = false :=
  (EatersAndPropertyOfThePilgrim.consequence e p).2

/-! Deu.16.7 Deu.16.8 |  | Why is the second Passover treated differently for lodging?
In this reading the command to stay overnight accompanies the first Passover and six further days of unleavened bread. The one-day observance lacks that continuation. -/
theorem lodging (f e : Bool) : SecondPesachWithoutLodging.needsLodging f e = true ↔ f = true ∧ e = true := by
  obtain ⟨a,b,c⟩ := (SecondPesachWithoutLodging.textualCase e f).2
  cases f
  · rw [b]
    simp
  · cases e
    · rw [c]
      decide
    · rw [a]
      decide

/-! Deu.16.7 Deu.16.8 |  | Which occasion cannot distinguish the two lodging rules?
A general exemption and one confined to the second Passover agree there alone. That example cannot settle whether the eighth day requires lodging. -/
theorem exemption (x : YehudahAndTheLimitsOfTheOvernightRule.Occasion) : YehudahAndTheLimitsOfTheOvernightRule.broad x = YehudahAndTheLimitsOfTheOvernightRule.narrow x ↔ x = .secondPassover :=
  (YehudahAndTheLimitsOfTheOvernightRule.textualCase x).2

/-! Deu.16.8 |  | What singles out the first night for unleavened bread?
The discussion distinguishes permission during the festival from the first night’s obligation. The separate verse joining unleavened bread and bitter herbs supplies the additional premise. -/
theorem firstNight (f b : Bool) : MatzaOptionalExceptTheFirstNight.obligatoryMatza f b = true ↔ f = true ∧ b = true :=
  (MatzaOptionalExceptTheFirstNight.consequence f b).2

/-! Deu.16.9 |  | How many days end with the seventh complete week?
Counting the day of reaping as day one puts the end of the seventh week on day forty-nine. -/
theorem completeWeeks (n : Nat) : 7 * 7 = n ↔ n = 49 := by
  rw [(SevenCompleteWeeks.textualCase 7).2 rfl, eq_comm]

/-! Deu.17.10 Deu.17.12 |  | When does dissent become actionable in this discussion?
The discussion distinguishes teaching an opinion from instructing others to act against the ruling. Ordination is a separate condition. -/
theorem instruction (o i : Bool) : RebelliousElderAndTheUnordainedStudent.liable o i = true ↔ o = true ∧ i = true := by
  obtain ⟨a,b⟩ := RebelliousElderAndTheUnordainedStudent.textualCase.2
  cases o
  · simp [(RebelliousElderAndTheUnordainedStudent.consequence i).2]
  · cases i
    · simp [b]
    · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => a⟩

/-! Deu.17.10 |  | What work does the phrase about place do?
The discussion links jurisdiction to the Sanhedrin sitting in the Chamber of Hewn Stone. Changing the location removes one of the two necessary conditions. -/
theorem chamber (i s : Bool) : SanhedrinLeftToAvoidCapitalCases.mayJudgeCapital i s = true ↔ i = true ∧ s = true :=
  (SanhedrinLeftToAvoidCapitalCases.consequence i s).2

/-! Deu.17.13 |  | Which proposed date falls before the festival?
The two opinions supply a choice between the verdict date and the next festival. With the verdict strictly earlier, only one of those dates precedes the festival. -/
theorem timing (v f d : Nat) (before : v < f) (dates : d = v ∨ d = f) : d < f ↔ d = v :=
  (RebelliousElderTiming.consequence v f d).2 before dates

/-! Deu.17.15 |  | Do the same qualifications apply in both proceedings?
For a convert judging another convert, the ordinary case differs from the release of a levirate bond. In the latter case the discussion requires both parents to be Jewish from birth. -/
theorem judge (m : Bool) : ConvertJudgesConvert.mayJudge m false = true ↔ ConvertJudgesConvert.halitzaJudge false m = false := by
  rw [(ConvertJudgesConvert.textualCase m).2, (ConvertJudgesConvert.consequence m).2]
  simp

/-! Deu.17.15 |  | What limits the prediction in the story of Herod?
The narrative reports a prediction about an enslaved person rebelling at a particular moment. Both the person’s status and the timing belong to that prediction. -/
theorem herod (s r : Bool) : SlaveWhoRebelsNow.succeeds s r = true ↔ s = true ∧ r = true := by
  obtain ⟨a,b⟩ := (SlaveWhoRebelsNow.textualCase r).2
  cases s <;> simp [a,b]

/-! Deu.17.17 |  | When does the stated reason limit the rule about royal wives?
Rabbi Yehuda permits an increase only if the king’s heart will remain steady. Rabbi Shimon rejects an increase even in that case. -/
theorem heart (y t : Bool) : KingWivesAndTheReason.mayTakeMore y t = true ↔ y = true ∧ t = false := by
  obtain ⟨a,b,c⟩ := (KingWivesAndTheReason.textualCase y t).2
  cases y
  · simp [c]
  · cases t
    · simp [a]
    · simp [b]

/-! Deu.17.19 |  | Where may the royal scroll accompany the king?
The discussion identifies two exceptions to the instruction that the king keep the scroll with him. Either place excludes carrying it in. -/
theorem scroll (b p : Bool) : ScrollPlacesAndScripts.mayCarry b p = true ↔ b = false ∧ p = false :=
  (ScrollPlacesAndScripts.textualCase b p).2

/-! Deu.17.5 |  | What limits judgment at the local gate?
The singular description of the person before the court limits the local proceeding. A case against an entire city falls outside that reading. -/
theorem town (w : Bool) : IdolatrousCityLimits.atLocalGate true w = true ↔ w = false :=
  (IdolatrousCityLimits.textualCase w).2

/-! Deu.17.5 |  | Do the two discussions draw the same boundary for the town gate?
The second discussion distinguishes preliminary examinations from final jurisdiction. Both accounts exclude a whole city from judgment at the local gate. -/
theorem cityCourts (w : Bool) : ManyCourtsForTheCity.atGates true w = true ↔ IdolatrousCityLimits.atLocalGate true w = true := by
  refine Iff.trans ?_ (IdolatrousCityLimits.textualCase w).2.symm
  obtain ⟨a,b⟩ := (ManyCourtsForTheCity.textualCase true).2
  cases w
  · exact ⟨fun _ => rfl,fun _ => a⟩
  · rw [b]
    decide

/-! Deu.17.5 |  | How many times does the three-word formula occur?
The normalized phrase occurs twice in the discussion. The count concerns that discussion’s wording, including its reply. -/
theorem repetition (n : Nat) : PronounReadingRepetition.hits.length = n ↔ n = 2 := by
  rw [PronounReadingRepetition.textualCase.2.2, eq_comm]

/-! Deu.17.5 |  | Does changing the size of the lesser court affect the tribal case?
The interpretation extends the distinction between a person and a city to an entire tribe. The number of judges for the tribe stays fixed at seventy-one. -/
theorem tribe (g n : Nat) : TribeJudgedBySeventyOne.courtSize true g = n ↔ n = 71 := by
  rw [(TribeJudgedBySeventyOne.textualCase g).2.1, eq_comm]

/-! Deu.17.7 |  | Why does the condition at testimony matter?
This legal discussion distinguishes a later loss of capacity from a condition already present when the witnesses testified. Only the change supports the exemption under consideration. -/
theorem witnesses (s a : Bool) : HandsOfTheWitnessesSevered.exempt s a = true ↔ s = true ∧ a = false := by
  cases a
  · simp [(HandsOfTheWitnessesSevered.textualCase s).2]
  · simp [(HandsOfTheWitnessesSevered.consequence s).2]

/-! Deu.17.8 |  | What distinction does the phrase about blood presuppose?
The discussion of ritual status recognizes a pure category. In the case under discussion, the source alone cannot establish impurity. -/
theorem distinction (k : Bool) : PureBloodInAWoman.impure true k = true ↔ k = false := by
  cases k
  · simp [(PureBloodInAWoman.consequence false).2.1]
  · simp [PureBloodInAWoman.textualCase.2]

/-! Deu.17.8 |  | When is the third court reached?
The question passes from the Temple Mount to the Courtyard and then to the Chamber of Hewn Stone only if neither earlier court has a received answer. -/
theorem referral (a b : Bool) : ThreeCourtsForTheRebelliousElder.courtsVisited a b = 3 ↔ a = false ∧ b = false := by
  obtain ⟨x,y,z⟩ := (ThreeCourtsForTheRebelliousElder.consequence b).2
  cases a
  · cases b <;> simp [y,z]
  · simp [x]

/-! Deu.17.9 Pro.29.4 |  | Who is included in the broad reading of elders and judges?
The discussion of the heifer draws on the offices named here and in Proverbs. One reading requires the Sanhedrin, the king and the High Priest together. -/
theorem offices (s k h : Bool) : ElderJudgeScope.required s k h = true ↔ s = true ∧ k = true ∧ h = true :=
  (ElderJudgeScope.textualCase s k h).2

/-! Deu.17.9 Pro.29.4 |  | How much does including the full court change the count?
Replacing five judges with seventy-one adds sixty-six participants. Adding the same number of other officials to each group leaves that difference unchanged. -/
theorem measuring (k n : Nat) : ElderJudgesAndKingForTheHeifer.measurers true k = n ↔ n = ElderJudgesAndKingForTheHeifer.measurers false k + 66 := by
  rw [(ElderJudgesAndKingForTheHeifer.consequence k).2, eq_comm]

end Bible.ReleaseAgreements

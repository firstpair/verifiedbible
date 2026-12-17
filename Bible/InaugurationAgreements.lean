import VerifiedTalmud.InauguralReading
import VerifiedTalmud.AnointingOilAndItsUses
import VerifiedTalmud.CrownAndChiAnointing
import VerifiedTalmud.ThreeSourcesForIndispensable
import VerifiedTalmud.UnspecifiedHandIsTheRight

import VerifiedTalmud.ThreePriestsForTheWaving
import VerifiedTalmud.AaronAscent
import VerifiedTalmud.HighPriestRaisingHandsAboveTheFrontplate
import VerifiedTalmud.AshesOrderOfHonor
import VerifiedTalmud.ThirtyDaysFromTheNazirite
import VerifiedTalmud.MuzzledBeforeThreshing
import VerifiedTalmud.QuarterLogOfFortyDayWine
import VerifiedTalmud.WineAloneForbiddenBeforeEnteringTheSanctuary

import VerifiedTalmud.DamagedAltarAndTheRemainder
import VerifiedTalmud.BurnedSinOfferingOfTheEighthDay
import VerifiedTalmud.BreadOfHerFatherNotBreast
import VerifiedTalmud.MosesThreeGoats
import VerifiedTalmud.BloodNotBroughtInside
import VerifiedTalmud.BloodMeatAndOwners
import VerifiedTalmud.BurnedBullsAndGoats
import VerifiedTalmud.MosesMemoryDistinction

import VerifiedTalmud.WingsThatGrowLater
import VerifiedTalmud.FathersInvokedOnRoad
import VerifiedTalmud.TraditionFromElazarBarYosei
import VerifiedTalmud.SecondLoafMakesAThird
import VerifiedTalmud.CarcassOfTheKosherWildAnimal
import VerifiedTalmud.DeadFetusTouchedByShepherd
import VerifiedTalmud.EighthMonthSlaughter
import VerifiedTalmud.SnakeScorpionAndManyFeet
import VerifiedTalmud.DulledHeartReading
import VerifiedTalmud.HalfLoafWithinALoaf
import VerifiedTalmud.SeparatingNearThePeriod

namespace Bible.InaugurationAgreements
open Talmud Talmud.Catalog

/-! Lev.8.5 |  | When does silence invalidate the inauguration?
Moses addresses the assembly before the rites begin. In this reading, if every other requirement holds, failure is equivalent to omitting the spoken reading. -/
theorem reading (read other : Prop) (ok : other) : ¬ InauguralReading.conforms «moses» read other ↔ ¬ read :=
  InauguralReading.indispensable read other ok

/-! Lev.8.10 |  | Could the entire reserve remain after ordinary use?
The discussion counts twelve logs at the outset. Under ordinary accounting an intact reserve rules out any positive use for anointing or loss in preparation. -/
theorem oil (p r h a : Nat) : AnointingOilAndItsUses.balance p r h a 12 ↔ p = 0 ∧ r = 0 ∧ h = 0 ∧ a = 0 :=
  ⟨(AnointingOilAndItsUses.consequence p r h a).2, by rintro ⟨rfl,rfl,rfl,rfl⟩; rfl⟩

/-! Lev.8.12 |  | Does pouring oil on Aaron come first in both readings?
Leviticus mentions pouring before anointing. The discussion also records a view giving anointing priority. The two answers depend on which interpretation is followed. -/
theorem order (v : Bool) :
    CrownAndChiAnointing.comesFirst v true = "pouring" ↔ v = true := by
  have h := (CrownAndChiAnointing.consequence true).2
  constructor
  · intro hp
    cases v
    · rw [h.2] at hp
      contradiction
    · rfl
  · rintro rfl
    exact h.1

/-! Lev.8.35 |  | Would setting aside the charge to keep settle the question?
The charge is one of three proposed grounds for indispensability. To exhaust this set one must also rule out the analogy of the opening and the language of command. -/
theorem sources (a b c : Bool) : ThreeSourcesForIndispensable.derived a b c = false ↔ a = false ∧ b = false ∧ c = false :=
  (ThreeSourcesForIndispensable.textualCase a b c).2

/-! Lev.9.17 |  | Which hand takes the handful of flour?
The discussion interprets an unspecified hand as the right. With no explicit mention of the left, the inference depends on whether the wording supplies a hand. -/
theorem hand (h : Bool) : UnspecifiedHandIsTheRight.rightHandMeant false h = true ↔ h = true := by
  rw [(UnspecifiedHandIsTheRight.textualCase h).2]

/-! Lev.9.20 |  | When is the fat underneath the breast and thigh?
The parts change hands. The fat lies on top during delivery and again before burning. The intervening act of waving accounts for the reversed order. -/
theorem waving (bringing burning : Bool) : ThreePriestsForTheWaving.fatOnTop bringing burning = false ↔ bringing = false ∧ burning = false := by
  have h := ThreePriestsForTheWaving.textualCase.2
  cases bringing <;> cases burning
  · rw [h.2.2]; simp
  · rw [h.2.1]; simp
  · rw [h.1]; simp
  · decide

/-! Lev.9.22 |  | Can a priest start on time but arrive late?
Aaron blesses the people before descending. The discussion distinguishes starting toward the platform from reaching it. A start exactly at the deadline still qualifies. -/
theorem ascent (start finish limit : Nat) (ordered : start ≤ finish) : (AaronAscent.timely «rabbi-oshaya» start limit ∧ ¬ AaronAscent.timely «rabbi-oshaya» finish limit) ↔ start ≤ limit ∧ limit < finish :=
  AaronAscent.strict start finish limit ordered

/-! Lev.9.22 |  | Does the High Priest lift his hands above his head?
Rabbi Yehuda appeals to Aaron lifting his hands. In the Temple his reading removes the exception for the High Priest that the other view retains. -/
theorem height (yehuda : Bool) : HighPriestRaisingHandsAboveTheFrontplate.handHeight true true yehuda = 1 ↔ yehuda = true := by
  cases yehuda
  · rw [HighPriestRaisingHandsAboveTheFrontplate.textualCase.2.2.2]; simp
  · rw [HighPriestRaisingHandsAboveTheFrontplate.consequence.2.1]; simp

/-! Lev.10.6 |  | Why does Moses address Aaron first?
The discussion takes the order of address as a sign of honor. In its contrast between honor and a curse, only the latter begins with the lesser figure. -/
theorem honor (honor : Bool) : AshesOrderOfHonor.startsWithGreatest honor = false ↔ honor = false :=
  (AshesOrderOfHonor.textualCase honor).2

/-! Lev.10.6 Num.6.5 |  | How does the discussion reach thirty days for mourning?
The shared expression about growing hair links mourning to the Nazirite. Given the thirty-day Nazirite term, matching its duration fixes the mourning period in both directions. -/
theorem mourning (nazirite mourning : Nat) (term : nazirite = 30) : mourning = nazirite ↔ mourning = 30 :=
  ⟨(ThirtyDaysFromTheNazirite.textualCase nazirite mourning).2 term, fun h => h.trans term.symm⟩

/-! Lev.10.9 Lev.10.10 |  | Why does the moment of entry matter for an earlier drink?
The discussion asks whether a condition persists into the regulated activity. Its parallel case is a muzzle fitted before threshing. The test turns on whether it remains in place. -/
theorem entry (remains : Bool) : MuzzledBeforeThreshing.atThreshing true remains = true ↔ remains = true := by
  cases remains
  · rw [MuzzledBeforeThreshing.textualCase.2.2]
  · rw [MuzzledBeforeThreshing.textualCase.2.1]

/-! Lev.10.9 |  | What changes between the thirty-ninth and fortieth day?
For one quarter-log the discussion distinguishes the threshold for the severe penalty from the broader warning. These two adjacent ages isolate the effect of age. -/
theorem age (days : Nat) (near : days = 39 ∨ days = 40) : QuarterLogOfFortyDayWine.capital 1 days = true ↔ days = 40 := by
  cases near <;> subst days
  · rw [QuarterLogOfFortyDayWine.textualCase.2.2]; decide
  · rw [QuarterLogOfFortyDayWine.textualCase.2.1]; decide

/-! Lev.10.9 |  | What if the intoxicant is something other than wine?
Hold the drink fixed and change the interpretation. Rabbi Yehuda extends liability to this case while the wine-only reading excludes it. -/
theorem otherDrink (yehuda : Bool) : WineAloneForbiddenBeforeEnteringTheSanctuary.liableInSanctuary false true yehuda = true ↔ yehuda = true := by
  cases yehuda
  · rw [(WineAloneForbiddenBeforeEnteringTheSanctuary.textualCase true false).2.2]
  · rw [(WineAloneForbiddenBeforeEnteringTheSanctuary.consequence true).2.1]

/-! Lev.10.12 |  | Does standing beside a damaged altar suffice?
The instruction locates the meal beside the altar. The discussion reads this as requiring both the proper place and an intact altar. -/
theorem altar (whole beside : Bool) : DamagedAltarAndTheRemainder.mayEat whole beside = true ↔ whole = true ∧ beside = true :=
  (DamagedAltarAndTheRemainder.textualCase whole beside).2

/-! Lev.10.13 |  | Would acute mourning cancel this particular command to eat?
Moses appeals to a specific command concerning the remainder. In this reading the command holds whether or not the priests are in acute mourning. -/
theorem command (mourning : Bool) : BurnedSinOfferingOfTheEighthDay.eatInMourning true mourning = true ↔ BurnedSinOfferingOfTheEighthDay.eatInMourning true false = true :=
  ⟨fun _ => (BurnedSinOfferingOfTheEighthDay.textualCase false).2, fun _ => (BurnedSinOfferingOfTheEighthDay.textualCase mourning).2⟩

/-! Lev.10.14 |  | Which foods can a daughter eat on returning to her father’s house?
The discussion distinguishes the bread of the household from portions received at the altar. Permission to return to the bread does not extend to the breast and thigh. -/
theorem daughter (bread portion : Bool) : BreadOfHerFatherNotBreast.mayEatReturning bread portion = true ↔ bread = true ∧ portion = false :=
  (BreadOfHerFatherNotBreast.textualCase bread portion).2

/-! Lev.10.16 |  | Which two goats does the identification of the burnt goat exclude?
Moses searches for a single goat. If the new moon goat was the one burned, the count rules out both Nahshon’s goat and the eighth-day goat. -/
theorem goats (nahshon eighth moon : Bool) : (MosesThreeGoats.countBurnt nahshon eighth moon = 1 ∧ moon = true) ↔ (nahshon = false ∧ eighth = false ∧ moon = true) :=
  (MosesThreeGoats.textualCase nahshon eighth moon).2

/-! Lev.10.17 Lev.10.18 |  | What reason for burning remains once Moses rules out the blood entering the sanctuary?
In the account that considers entry of the blood and impurity, the first explanation falls away. The remaining explanation depends entirely on impurity. -/
theorem impurity (impure : Bool) : BloodNotBroughtInside.mustBurn false impure = true ↔ impure = true := by
  rw [(BloodNotBroughtInside.consequence impure).2]

/-! Lev.10.18 |  | Why ask about the blood and the flesh separately?
The blood can cross inward while the flesh can cross outward. In this argument either movement alone supplies a reason to burn the offering. -/
theorem boundary (inside outside : Bool) : BloodMeatAndOwners.burned inside outside = true ↔ inside = true ∨ outside = true :=
  (BloodMeatAndOwners.textualCase inside outside).2

/-! Lev.10.18 |  | Does bringing blood inside always disqualify the offering?
The discussion distinguishes ordinary outer sin offerings from bulls and goats whose ritual already calls for burning. With entry fixed, the type of offering decides the modeled disqualification. -/
theorem outer (ordinary : Bool) : BurnedBullsAndGoats.disqualified true ordinary = true ↔ ordinary = true := by
  rw [(BurnedBullsAndGoats.consequence ordinary).2]

/-! Lev.10.20 |  | What does Moses’ acceptance of Aaron’s explanation tell us about memory?
The discussion distinguishes never hearing a ruling from hearing and forgetting it. Only after establishing prior hearing can we infer forgetting from the absence of recollection. -/
theorem memory (forgot : Bool) : MosesMemoryDistinction.presentMemory true forgot = false ↔ forgot = true :=
  (MosesMemoryDistinction.textualCase forgot).2

/-! Lev.11.22 |  | Can wings that will grow later satisfy the test?
In this reading the immature locust fails the wing test only when it lacks wings now and will never grow them. -/
theorem wings (now later : Bool) : WingsThatGrowLater.permittedLocust now later = false ↔ now = false ∧ later = false :=
  (WingsThatGrowLater.textualCase now later).2.2

/-! Lev.11.29 |  | Did the promise protect the traveler who answered the question?
The verse about creeping things enters a story about answering in a teacher’s presence. The account reports punishment despite the undertaking. The comparison describes the story’s model of the promise. -/
theorem road (promised : Bool) : FathersInvokedOnRoad.punished promised = true ↔ FathersInvokedOnRoad.punished false = true :=
  ⟨fun _ => (FathersInvokedOnRoad.consequence false).2, fun _ => (FathersInvokedOnRoad.consequence promised).2⟩

/-! Lev.11.29 |  | Who transmitted the ruling about the blood of creeping things?
Rabbi Shimon gives the answer. Rabbi Matya traces the interpretation to Rabbi Elazar son of Rabbi Yose. Starting from either teacher gives the same attribution. -/
theorem tradition (teacher : Talmud.Person) : TraditionFromElazarBarYosei.originOf «shimon-bar-yochai» = teacher ↔ TraditionFromElazarBarYosei.originOf «rabbi-elazar-b-yose» = teacher := by
  rw [TraditionFromElazarBarYosei.consequence.2.1, TraditionFromElazarBarYosei.consequence.2.2]

/-! Lev.11.33 |  | Which degree of impurity can produce a third degree?
Rabbi Akiva reads the vessel passage as permitting transmission onward. Under the one-step rule, the source loaf must carry second-degree impurity. -/
theorem loaf (degree : Nat) : SecondLoafMakesAThird.makes degree = 3 ↔ degree = 2 := by
  rw [(SecondLoafMakesAThird.textualCase degree).2]
  omega

/-! Lev.11.39 |  | What brings the edible wild animal under the carcass rule?
The earlier cases left the edible wild animal unresolved. Extending the term for a domestic animal to wild animals closes that gap. -/
theorem wild (includesWild : Bool) : CarcassOfTheKosherWildAnimal.covered false includesWild = true ↔ includesWild = true := by
  cases includesWild
  · rw [(CarcassOfTheKosherWildAnimal.consequence false).2.2]
  · rw [(CarcassOfTheKosherWildAnimal.consequence false).2.1]

/-! Lev.11.39 |  | When do the two rulings about the shepherd differ?
A shepherd touches a dead fetus inside its mother. The two readings agree for a clean species and diverge for an unclean one. -/
theorem shepherd (clean : Bool) : DeadFetusTouchedByShepherd.firstPure clean ≠ DeadFetusTouchedByShepherd.galileanPure clean ↔ clean = false :=
  (DeadFetusTouchedByShepherd.textualCase clean).2

/-! Lev.11.39 |  | Does slaughter remove carcass impurity in the eighth-month case?
The discussion contrasts the majority with Rabbi Yose son of Rabbi Yehuda and his colleague. Only the dissent credits slaughter with that effect here. -/
theorem slaughter (dissent : Bool) : EighthMonthSlaughter.purifies true dissent = true ↔ dissent = true :=
  (EighthMonthSlaughter.consequence dissent).2

/-! Lev.11.42 |  | What does the phrase about many feet add?
After the snake and scorpion, the description of many feet adds a third class represented by the centipede. -/
theorem feet (many : Bool) : SnakeScorpionAndManyFeet.classes true true many = 3 ↔ many = true := by
  cases many
  · rw [SnakeScorpionAndManyFeet.consequence.2.2]; decide
  · rw [SnakeScorpionAndManyFeet.consequence.2.1]; decide

/-! Lev.11.43 |  | How much longer is the full spelling with alef?
The school of Rabbi Yishmael reads a warning about a dulled heart. Counting the six written letters gives a check on the spelling with one additional letter. -/
theorem letters (written full : Nat) (six : written = 6) : full = 7 ↔ full = written + 1 :=
  ⟨(DulledHeartReading.textualCase written full).2 six, by omega⟩

/-! Lev.11.43 |  | Does the verse itself establish the eating measure?
The half-loaf discussion distinguishes a scriptural source from a verse cited in support of a received measure. The latter classification leaves the measure outside direct biblical derivation. -/
theorem support (support : Bool) : HalfLoafWithinALoaf.biblical support = false ↔ support = true :=
  (HalfLoafWithinALoaf.consequence support).2

/-! Lev.11.47 |  | How does the discussion connect two acts of distinction?
The teaching associates both separation near the expected period and reciting havdala over wine with a blessing of sons. The equivalence describes when neither practice supplies the stated ground for that blessing. -/
theorem distinction (separates havdala : Bool) : SeparatingNearThePeriod.maleChildren separates havdala = false ↔ separates = false ∧ havdala = false :=
  (SeparatingNearThePeriod.consequence separates havdala).2

end Bible.InaugurationAgreements

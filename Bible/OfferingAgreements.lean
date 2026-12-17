import VerifiedTalmud.DaughtersOfIsraelAndLeaning
import VerifiedTalmud.HandsOptional
import VerifiedTalmud.LeaningWithFullStrengthOnTheFestival
import VerifiedTalmud.RitesDoneByMenNotWomen

import VerifiedTalmud.DeviationOfOwnerAfterDeath
import VerifiedTalmud.ShimonAndTheThreeKindsOfLoss
import VerifiedTalmud.AkivaSacredException
import VerifiedTalmud.FirstbornBloodNotNullified
import VerifiedTalmud.MinorsThoughtAndUnawareSlaughter
import VerifiedTalmud.SlaughterByANonPriest
import VerifiedTalmud.SlaughterWithIntent
import VerifiedTalmud.VavAndTheNonPriestSlaughter
import VerifiedTalmud.FiveTraitsOfTheAltarFire
import VerifiedTalmud.FlayingAndCuttingByANonPriest
import VerifiedTalmud.RulingInMosesPresence

import VerifiedTalmud.NoSoakingOfMealOfferingWheat
import VerifiedTalmud.PouringByANonPriest
import VerifiedTalmud.TheMealOfferingBroughtToAaronsSons
import VerifiedTalmud.HandfulSaltedRemaindersEaten
import VerifiedTalmud.SinOfferingLimbsAsWood
import VerifiedTalmud.OmerFromBarleyProofs
import VerifiedTalmud.RabbahAndEliezerOnTheBarleyComparison
import VerifiedTalmud.HalfTenthWithIntentToAdd
import VerifiedTalmud.TabernacleCalledTemple
import VerifiedTalmud.FirstOffspringOnly

import VerifiedTalmud.AkivaWitnessClaimKind
import VerifiedTalmud.OrClausesAndOaths
import VerifiedTalmud.IshmaelOfferingSequence
import VerifiedTalmud.NeckForAnimalAndBird
import VerifiedTalmud.ExtraBloodPouredOnTheBase
import VerifiedTalmud.RemainderOfTheBloodDoesNotDisqualify
import VerifiedTalmud.PriestsSinnerMealOfferingForRabbiShimon
import VerifiedTalmud.KnowledgeAtForgiveness
import VerifiedTalmud.PriestlyInterpretation

namespace Bible.OfferingAgreements
open Talmud Talmud.Catalog

/-! Lev.1.2 Lev.1.4 |  | Which teachers treat the laying on of hands as voluntary for women?
Compare the permission recorded in one discussion with the word for voluntary participation in the other. The comparison is confined to the three teachers whose positions are reported. -/
theorem optionalHands (p : Talmud.Person)
    (named : p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai» ∨ p = «rabbi-yehudah-b-ilai») :
    DaughtersOfIsraelAndLeaning.mayLean p = true ↔ HandsOptional.optional p = some "רשות:" := by
  refine Iff.trans ?_ (HandsOptional.who p).symm
  obtain ⟨a,b,c⟩ := DaughtersOfIsraelAndLeaning.textualCase.2
  rcases named with rfl | rfl | rfl
  · exact ⟨fun _ => .inl rfl,fun _ => a⟩
  · exact ⟨fun _ => .inr rfl,fun _ => b⟩
  · rw [c]
    decide

/-! Lev.1.2 Lev.1.4 |  | How does the amount of pressure change the festival case?
The discussion distinguishes resting hands lightly from leaning with full strength. With the festival and the wish to accommodate participation both given, the two tests give complementary answers. -/
theorem pressure (f : Bool) : LeaningWithFullStrengthOnTheFestival.womenMayLean f true = true ↔
    ¬ (LeaningWithFullStrengthOnTheFestival.isShevut f true = true) := by
  refine (LeaningWithFullStrengthOnTheFestival.consequence f).2.trans ?_
  exact Iff.trans (by cases f <;> decide) (not_congr (LeaningWithFullStrengthOnTheFestival.textualCase f).2.symm)

/-! Lev.1.2 |  | How does the discussion qualify the rule for waving an offering?
The list of rites includes placing hands and waving. For waving, the discussion singles out the offerings of a woman suspected of adultery and a woman under a Nazirite vow. -/
theorem waving (s : Bool) : RitesDoneByMenNotWomen.waves true s = true ↔ s = true := by
  rw [(RitesDoneByMenNotWomen.consequence s).2.1]

/-! Lev.1.4 |  | When does a change of owner matter after death?
The ordinary distinction depends on whether the owner is living. Rav Pinehas extends the rule beyond death. Fixing the case after death isolates the disagreement. -/
theorem owner (p : Bool) : DeviationOfOwnerAfterDeath.ownerDeviationApplies false p = true ↔ p = true := by
  obtain ⟨a,b,_⟩ := (DeviationOfOwnerAfterDeath.textualCase p).2
  cases p
  · rw [b]
  · rw [a]

/-! Lev.1.4 |  | Does changing the kind of loss change responsibility?
Rabbi Shimon contrasts a personal undertaking with designating a particular animal. The two responsibilities agree exactly when the undertakings agree, even across death, theft and loss. -/
theorem loss (a b : Bool) (x y : ShimonAndTheThreeKindsOfLoss.Loss) : ShimonAndTheThreeKindsOfLoss.responsible a x = ShimonAndTheThreeKindsOfLoss.responsible b y ↔ a = b :=
  (ShimonAndTheThreeKindsOfLoss.textualCase a b x y).2

/-! Lev.1.5 |  | What follows the repeated verb in the exchange?
The first occurrence introduces the object in the verse. The reply invokes sacred offerings. The imported text check gives two following words in that order. -/
theorem exception (n : Nat) : (AkivaSacredException.hits.map (fun i => AkivaSacredException.letters (AkivaSacredException.words.getD (i+1) ""))).length = n ↔ n = 2 := by
  rw [AkivaSacredException.consequence.2]
  simp [eq_comm]

/-! Lev.1.5 |  | When does the mixture retain its firstborn designation for this ruling?
The discussion treats firstborn blood as eligible after mixing when the other blood has not nullified it. Fix the firstborn designation and vary that condition. -/
theorem mixture (n : Bool) : FirstbornBloodNotNullified.offeredAfterMixing true n = true ↔ n = true := by
  obtain ⟨a,b⟩ := (FirstbornBloodNotNullified.textualCase true).2
  cases n
  · rw [b]
  · rw [a]

/-! Lev.1.5 |  | Which two intentions enter the first reading?
The discussion requires awareness of the act and direction toward the particular animal. Either condition can fail independently. -/
theorem awareness (i a : Bool) : MinorsThoughtAndUnawareSlaughter.validSlaughter i a = true ↔ i = true ∧ a = true := by
  obtain ⟨x,y⟩ := (MinorsThoughtAndUnawareSlaughter.consequence a).2
  cases i
  · simp [x]
  · simp [y]

/-! Lev.1.5 Num.18.7 |  | Where does the requirement of priesthood begin?
The verse names Aaron’s sons when they take charge of the blood. The discussion distinguishes that stage from the preceding act. At the receiving stage the status of the person matters. -/
theorem receiving (p : Bool) : SlaughterByANonPriest.validBy p 1 = true ↔ p = true := by
  rw [(SlaughterByANonPriest.consequence p).2.2.2]

/-! Lev.1.5 |  | Do the two intention tests have the same logical form?
One discussion specifies the animal and the other the kind of offering. Give the two distinct specifications the same truth value for this comparison. The tests then agree for either state of awareness. -/
theorem intent (i s : Bool) : SlaughterWithIntent.validSlaughter i s = true ↔ MinorsThoughtAndUnawareSlaughter.validSlaughter i s = true := by
  refine Iff.trans ?_ (awareness i s).symm
  cases i
  · simp [(SlaughterWithIntent.textualCase s).2]
  · obtain ⟨a,b⟩ := SlaughterWithIntent.consequence.2
    cases s
    · simp [b]
    · exact ⟨fun _ => ⟨rfl,rfl⟩, fun _ => a⟩

/-! Lev.1.5 |  | What limits the inference from the connecting letter?
Even when the conjunction extends the previous rule, the proximity to laying on of hands supplies an independent reason for permitting a non-priest to perform the earlier act. -/
theorem juxtaposition (j : Bool) : VavAndTheNonPriestSlaughter.slaughterZarValid true j = true ↔ j = true := by
  obtain ⟨a,b⟩ := (VavAndTheNonPriestSlaughter.textualCase true).2
  cases j
  · rw [b]
  · rw [a]

/-! Lev.1.7 |  | Does heavenly fire remove the instruction to bring ordinary fire?
The discussion preserves the instruction in either case. Changing the premise about heavenly fire leaves the duty unchanged. -/
theorem fire (h : Bool) : FiveTraitsOfTheAltarFire.bringOrdinary h true = true ↔ FiveTraitsOfTheAltarFire.bringOrdinary (!h) true = true := by
  exact ⟨fun _ => (FiveTraitsOfTheAltarFire.consequence (!h)).2,fun _ => (FiveTraitsOfTheAltarFire.consequence h).2⟩

/-! Lev.1.7 |  | Does the reference to priests extend to the earlier preparation?
Compare placing the fire with the preceding preparation. The discussion identifies the priestly requirement at the former stage and excludes the earlier work. -/
theorem preparation (p : Bool) : FlayingAndCuttingByANonPriest.needsPriest p (!p) = true ↔ p = true := by
  cases p <;> simp only [Bool.not_false, Bool.not_true]
  · rw [(FlayingAndCuttingByANonPriest.textualCase false).2]
  · rw [(FlayingAndCuttingByANonPriest.consequence false).2]
    decide

/-! Lev.1.7 |  | What makes the ruling an instance of speaking before a teacher?
The discussion of the altar fire distinguishes giving a ruling from doing so in the teacher’s presence. Its test of culpability requires both facts. -/
theorem ruling (r p : Bool) : RulingInMosesPresence.culpable r p = true ↔ r = true ∧ p = true :=
  (RulingInMosesPresence.textualCase r p).2

/-! Lev.2.1 |  | Why does the comparison distinguish two stages of preparing wheat?
The discussion attributes diligence to the priests who knead the offering. Its argument about supervision does not extend that assumption to soaking. -/
theorem soaking (s : Bool) : NoSoakingOfMealOfferingWheat.diligentAct true s = true ↔ s = false := by
  rw [(NoSoakingOfMealOfferingWheat.textualCase s).2]
  cases s <;> decide

/-! Lev.2.1 |  | Where does Rabbi Shimon differ about pouring the oil?
The Rabbis permit a non-priest to pour the oil because the expressly priestly stage comes later. Rabbi Shimon’s reading extends the restriction to pouring. -/
theorem pouring (s : Bool) : PouringByANonPriest.fitByLayman s true = true ↔ s = false := by
  obtain ⟨a,b⟩ := (PouringByANonPriest.textualCase true).2
  cases s
  · rw [a]
    decide
  · rw [b]
    decide

/-! Lev.2.1 Lev.2.2 |  | What remains after the owner adds oil and frankincense?
The ordered list begins with two ingredients. The offering then passes to Aaron’s sons and is brought near the altar. Subtracting the initial pair leaves two stages. -/
theorem sequence (n : Nat) : TheMealOfferingBroughtToAaronsSons.steps.length - (TheMealOfferingBroughtToAaronsSons.steps.take 2).length = n ↔ n = 2 := by
  rw [TheMealOfferingBroughtToAaronsSons.textualCase.2,TheMealOfferingBroughtToAaronsSons.consequence.2.2]
  simp [eq_comm]

/-! Lev.2.2 Lev.2.3 Lev.2.13 |  | When may Aaron receive the remainder?
The discussion places the priestly share after the offering of the handful. The result depends on completion of that stage. -/
theorem remainder (h : Bool) : HandfulSaltedRemaindersEaten.remainderTo «aaron» h = true ↔ h = true := by
  rw [(HandfulSaltedRemaindersEaten.consequence h).2]

/-! Lev.2.12 |  | Why distinguish fuel from a fragrant offering?
Rabbi Eliezer’s reading allows the material to be treated as wood. The restriction on raising it for a pleasing odor remains in force. -/
theorem wood (p : Bool) : SinOfferingLimbsAsWood.mayRaise p true = true ↔ p = false := by
  cases p
  · rw [SinOfferingLimbsAsWood.textualCase.2]
    decide
  · rw [(SinOfferingLimbsAsWood.consequence true).2]
    decide

/-! Lev.2.14 |  | How does the account of Egypt enter the grain comparison?
Given that the grain described in Egypt was barley, the argument about the omer depends on the shared expression for grain in the ear. -/
theorem barley (e : Bool) : OmerFromBarleyProofs.barleyByAnalogy e true = true ↔ e = true := by
  obtain ⟨a,b⟩ := (OmerFromBarleyProofs.textualCase true).2
  cases e
  · rw [b]
  · rw [a]

/-! Lev.2.14 |  | How often does the expression recur in the discussion?
The count includes the two occurrences setting up the comparison and the two applying it. It counts the unprefixed form in this paragraph. -/
theorem grainWords (n : Nat) : RabbahAndEliezerOnTheBarleyComparison.hits.length = n ↔ n = 4 := by
  rw [RabbahAndEliezerOnTheBarleyComparison.textualCase.2.1,eq_comm]

/-! Lev.3.2 |  | Can a partial measure acquire sanctity before completion?
The discussion applies its comparison to half a tenth. Rabbi Yohanan’s position and the intention to complete the measure must both be present for this conclusion. -/
theorem partialMeasure (y i : Bool) : HalfTenthWithIntentToAdd.sanctified y i = true ↔ y = true ∧ i = true := by
  cases i
  · simp [(HalfTenthWithIntentToAdd.consequence y).2]
  · exact ((HalfTenthWithIntentToAdd.textualCase y).2).trans ⟨fun h => ⟨h,rfl⟩,And.left⟩

/-! Lev.3.2 |  | Why can a verse about the Tabernacle apply to the Temple?
The discussion appeals to a shared designation. Given the original setting in the Tabernacle, the application turns on calling that sanctuary a Temple. -/
theorem doors (c : Bool) : TabernacleCalledTemple.appliesToTemple true c = true ↔ c = true :=
  (TabernacleCalledTemple.textualCase c).2

/-! Lev.3.7 |  | Which of the two generations does the cited teaching include?
The comparison distinguishes the first offspring from the next generation. The rule being tested is confined to those two cases. -/
theorem offspring (s : Bool) : FirstOffspringOnly.offered s = true ↔ s = false :=
  (FirstOffspringOnly.textualCase s).2

/-! Lev.5.5 |  | Does counting a single liability decide which claim is covered?
Reversing the two cases still gives one liability. Checking the result for either known claim against the monetary classification distinguishes the two possible readings. -/
theorem claim (r m : Bool) : AkivaWitnessClaimKind.reading r m = m ↔ r = false :=
  (AkivaWitnessClaimKind.consequence r m).2

/-! Lev.5.5 |  | What limits the comparison between passages containing alternatives?
The discussion requires an oath and excludes proceedings involving a priest. Those conditions rule out two competing analogies for different reasons. -/
theorem oaths (o p : Bool) : OrClausesAndOaths.comparable o p = true ↔ o = true ∧ p = false :=
  (OrClausesAndOaths.textualCase o p).2

/-! Lev.5.8 Lev.5.10 |  | Which time determines when the sequence is complete?
Given that the sin offering precedes the burnt offering, the later of the two remaining times determines whether all three requirements are met by the proposed deadline. -/
theorem precedence (s g b t : Nat) (earlier : s < b) : IshmaelOfferingSequence.completed s g b t ↔ max g b ≤ t :=
  (IshmaelOfferingSequence.textualCase s g b t).2 earlier

/-! Lev.5.8 |  | How far does the analogy with a bird extend?
The discussion distinguishes a rule about the neck from the more specific exception concerning the nape. For the procedure under discussion that exception is confined to birds. -/
theorem bird (b : Bool) : NeckForAnimalAndBird.napeAllowed b true = true ↔ b = true := by
  obtain ⟨a,c⟩ := (NeckForAnimalAndBird.consequence true).2
  cases b
  · rw [c]
  · rw [a]

/-! Lev.5.9 |  | What does the additional word include?
The earlier inference covers the four-placement case. For the single-placement case, the discussion needs the additional inclusive reading to reach the same conclusion about the base. -/
theorem base (i : Bool) : ExtraBloodPouredOnTheBase.learnedFor 1 i = true ↔ i = true := by
  obtain ⟨_,a,b⟩ := ExtraBloodPouredOnTheBase.consequence.2
  cases i
  · rw [a]
  · rw [b]

/-! Lev.5.9 |  | Does an omitted final act always invalidate the offering?
The discussion distinguishes the duty concerning a remainder from an act essential to validity. With the omission fixed, the classification of what remains determines the answer. -/
theorem remainderBlood (r : Bool) : RemainderOfTheBloodDoesNotDisqualify.valid false r = true ↔ r = true := by
  obtain ⟨a,b,_⟩ := RemainderOfTheBloodDoesNotDisqualify.textualCase.2
  cases r
  · rw [b]
  · rw [a]

/-! Lev.5.13 |  | What changes for a priest’s own grain offering?
In the priest’s case the removal of the handful depends on Rabbi Shimon’s reading. For the ordinary case the discussion does not require that additional premise. -/
theorem priest (s : Bool) : PriestsSinnerMealOfferingForRabbiShimon.handfulRemoved true s = true ↔ s = true := by
  rw [(PriestsSinnerMealOfferingForRabbiShimon.textualCase s).2]

/-! Lev.5.18 |  | At what point does knowledge matter in Rava’s reading?
Rava tests whether the person knew at the time of atonement. The ruling about eating the offering tracks the absence of knowledge at that moment. -/
theorem knowledge (k : Bool) : KnowledgeAtForgiveness.eaten k = true ↔ k = false :=
  (KnowledgeAtForgiveness.textualCase k).2

/-! Lev.5.19 |  | Which two allocations follow the purchase of offerings?
The cited interpretation assigns the flesh and the hide separately. In the imported paragraph the clause concerning the hide begins two words after the clause concerning the flesh. Positions start at zero. -/
theorem proceeds (n : Nat) : PriestlyInterpretation.atWords ["הבשר", "לשם"] = [n] ↔ PriestlyInterpretation.atWords ["עורה", "לכהנים"] = [n + 2] := by
  rw [PriestlyInterpretation.proceeds.2.2.1,PriestlyInterpretation.proceeds.2.2.2]
  simp
  omega

end Bible.OfferingAgreements

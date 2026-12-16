import VerifiedTalmud.NineInjuryCases
import VerifiedTalmud.PermittedToConvertAndFreedwoman
import VerifiedTalmud.WoundedMenWhoTookTheirYevama
import VerifiedTalmud.DefiniteAndDoubtfulCongregation
import VerifiedTalmud.EgyptianDaughtersAndBirth
import VerifiedTalmud.PresenceBeforeSin
import VerifiedTalmud.BoughtToBeFreed
import VerifiedTalmud.SlaveBoughtToBeFreed
import VerifiedTalmud.AshiAndTheTwoPermittedReversals
import VerifiedTalmud.TwoNotFour
import VerifiedTalmud.BenAzzaiOnItAndTheLateVow
import VerifiedTalmud.LateVowStillAccepted
import VerifiedTalmud.SinInYouNotInYourWife
import VerifiedTalmud.HandsAndFeetOfTheLaborer
import VerifiedTalmud.WorkerEatingFromDetachedProduce
import VerifiedTalmud.AbayeRavaBetrothalTest
import VerifiedTalmud.ConsecratedRedeemedOnPeruta
import VerifiedTalmud.DivorceForBurntDishOrAnotherWoman
import VerifiedTalmud.OneWitnessInference
import VerifiedTalmud.RavaBetrothalFilter
import VerifiedTalmud.YohananBenNuriAndTheTwoWitnessCounts
import VerifiedTalmud.PermittedToOneMan
import VerifiedTalmud.ToAnotherManAndNotToTheYavam
import VerifiedTalmud.AnotherManNotTheLevir
import VerifiedTalmud.DivorceOfAYevamaIsRabbinic
import VerifiedTalmud.LashesForBetrothalAndConsummation
import VerifiedTalmud.FearfulAndFainthearted
import VerifiedTalmud.IndirectRemovalOfTheSpot
import VerifiedTalmud.MillstonesAndTwoProhibitions
import VerifiedTalmud.PledgeReturnedByVerse
import VerifiedTalmud.SleepingWithThePledge
import VerifiedTalmud.CreditorAcquiresLaterPledge
import VerifiedTalmud.DayGarmentAndNightGarment
import VerifiedTalmud.PledgeHeldBySeizure
import VerifiedTalmud.MarLineageObjection

namespace Bible.PledgeAgreements
open Talmud

/-! Deu.23.1 Deu.23.2 |  | Which distinction governs the nine cases?
The discussion groups three kinds of injury at three sites. In this model their legal effect turns on whether human action caused the injury. -/
theorem injury (h : Bool) : NineInjuryCases.disqualifies h = true ↔ h = true :=
  (NineInjuryCases.textualCase h).2

/-! Deu.23.1 |  | How does the discussion classify the two marriages?
The commentator distinguishes a woman born within the congregation from a convert or a freedwoman. The latter cases fall outside the specific restriction being discussed. -/
theorem membership (b : Bool) : PermittedToConvertAndFreedwoman.allowed b = true ↔ b = false :=
  (PermittedToConvertAndFreedwoman.consequence b).2

/-! Deu.23.1 |  | Does the legal effect of a union settle whether it may continue?
The discussion separates formation of the marriage from permission to remain married. Given a marriage that has taken effect, the cited restriction still matters. -/
theorem continuance (r : Bool) : WoundedMenWhoTookTheirYevama.mayStayMarried r true = true ↔ r = false := by
  obtain ⟨a,b⟩ := (WoundedMenWhoTookTheirYevama.consequence true).2
  cases r
  · rw [b]
    decide
  · rw [a]
    decide

/-! Deu.23.2 |  | What if either classification is doubtful?
The discussion requires certainty about both the status of the individual and the congregation. Doubt on either side puts the case outside the stated bar. -/
theorem certainty (d c : Bool) : DefiniteAndDoubtfulCongregation.mayEnter d c = false ↔ d = true ∧ c = true :=
  (DefiniteAndDoubtfulCongregation.textualCase d c).2

/-! Deu.23.8 |  | Which reading extends the waiting period to daughters?
Rabbi Shimon limits the earlier restriction to sons. Rabbi Yehuda treats birth as decisive. For a daughter before the third generation the readings diverge. -/
theorem birth (y : Bool) : EgyptianDaughtersAndBirth.barredEgyptian y true = true ↔ y = true := by
  obtain ⟨a,b,_⟩ := (EgyptianDaughtersAndBirth.textualCase y).2
  cases y
  · rw [a]
  · rw [b]

/-! Deu.23.14 |  | How does the warning about the camp become a claim about divine presence?
The discussion uses the warning of withdrawal to contrast the time before Israel sinned with what follows. The comparison fixes all other conditions. -/
theorem presence (s : Bool) : PresenceBeforeSin.dwells s = true ↔ s = false :=
  (PresenceBeforeSin.consequence s).2

/-! Deu.23.15 |  | When does the written promise of freedom take effect?
In the case proposed by Rabbi Yehuda HaNasi, the deed is written in advance. Once the purchase occurs, freedom is reckoned from the writing. -/
theorem freedom (b : Bool) : BoughtToBeFreed.selfOwned b = true ↔ b = true :=
  (BoughtToBeFreed.textualCase b).2

/-! Deu.23.15 |  | Do the two discussions agree when a deed has been written?
Restrict the comparison to a purchase expressly for release. Both discussions make the purchase the condition for the already written deed to operate. -/
theorem deed (b : Bool) : SlaveBoughtToBeFreed.verseApplies b true = true ↔ BoughtToBeFreed.selfOwned b = true := by
  exact Iff.trans (by rw [(SlaveBoughtToBeFreed.consequence b).2]) (BoughtToBeFreed.textualCase b).2.symm

/-! Deu.23.18 |  | Which combinations reverse the wording of the verse?
Index the two payments and their objects in the same order. Crossing one pair changes the index on one side alone. -/
theorem reversals (a b : Bool) : AshiAndTheTwoPermittedReversals.citedPair a b = false ↔ a ≠ b :=
  (AshiAndTheTwoPermittedReversals.textualCase a b).2

/-! Deu.23.18 |  | Do the two readings exclude exactly the same pairs from the altar?
The first index marks hire and the second marks the first named recipient. The two stated pairs are forbidden. Reversing the objects produces the other two cases. -/
theorem altar (h z : Bool) : TwoNotFour.forbiddenForAltar h z = true ↔ ¬ (AshiAndTheTwoPermittedReversals.citedPair h z = false) := by
  exact (TwoNotFour.textualCase h z).2.trans (Iff.trans (by cases h <;> cases z <;> decide) (not_congr (AshiAndTheTwoPermittedReversals.textualCase h z).2.symm))

/-! Deu.23.21 |  | Does late delivery by itself invalidate the offering?
Ben Azzai contrasts an offering invalidated by improper intent with a delayed vow. Holding the delay fixed isolates the effect of improper intent. -/
theorem delay (p : Bool) : BenAzzaiOnItAndTheLateVow.notAccepted p true = true ↔ p = true := by
  obtain ⟨a,b⟩ := (BenAzzaiOnItAndTheLateVow.textualCase true).2
  cases p
  · rw [b]
  · rw [a]

/-! Deu.23.21 |  | How do the two accounts of Ben Azzai’s reading compare?
Both accounts address a late offering. The positive test for acceptance is the complement of the other account’s rejection test. -/
theorem accepted (p : Bool) : LateVowStillAccepted.accepted p true = true ↔ BenAzzaiOnItAndTheLateVow.notAccepted p true = false := by
  obtain ⟨a,b⟩ := (BenAzzaiOnItAndTheLateVow.textualCase true).2
  cases p
  · rw [LateVowStillAccepted.consequence.2.1,b]
    decide
  · rw [(LateVowStillAccepted.textualCase true).2,a]
    decide

/-! Deu.23.21 Pro.22.27 |  | Whose fault is a delay?
The discussion considers an analogy with the household effects of debt in Proverbs. Ben Azzai locates responsibility for delay with the person who made the vow, leaving the offering itself clear of that fault. -/
theorem vower (v d : Bool) : SinInYouNotInYourWife.bearsSin v d = true ↔ v = true ∧ d = true := by
  obtain ⟨a,b⟩ := (SinInYouNotInYourWife.textualCase d).2
  cases v
  · simp [a]
  · simp [b]

/-! Deu.23.24 |  | Which tasks count as work in the vineyard?
The broader reading names no particular task. Work with the hands alone or the feet alone suffices, while the narrower reading requires both. -/
theorem labor (h f : Bool) : HandsAndFeetOfTheLaborer.mayEat h f false = true ↔ h = true ∨ f = true :=
  (HandsAndFeetOfTheLaborer.consequence h f).2

/-! Deu.23.24 |  | What does the second mention of standing grain contribute?
The discussion uses one occurrence for attached produce and applies the remaining occurrence to detached produce. Two mentions leave exactly one for that extension. -/
theorem produce (n : Nat) : WorkerEatingFromDetachedProduce.spareMentions 2 = n ↔ n = 1 := by
  rw [(WorkerEatingFromDetachedProduce.textualCase 2).2.1,eq_comm]

/-! Deu.24.1 |  | When do Abaye and Rava agree in the preliminary comparison?
Keep all other requirements fixed. The comparison isolates whether consummation is possible, without assuming that the opening inference survives later objections. -/
theorem betrothal (i : Bool) : (AbayeRavaBetrothalTest.survives Talmud.Catalog.«abaye» i ↔ AbayeRavaBetrothalTest.survives Talmud.Catalog.«rava» i) ↔ i = true :=
  (AbayeRavaBetrothalTest.textualCase i).2

/-! Deu.24.1 |  | How does the monetary threshold change the result?
The discussion compares the minimum values recognized by the two schools. In the modeled cases only the stricter reading combined with a sub-dinar value fails. -/
theorem value (h d : Bool) : ConsecratedRedeemedOnPeruta.valid h d = false ↔ h = false ∧ d = false :=
  (ConsecratedRedeemedOnPeruta.consequence h d).2

/-! Deu.24.1 |  | What does the example of a spoiled meal distinguish?
Hold the other proposed grounds absent. The House of Hillel accepts this example and the House of Shammai rejects it in their readings of the divorce passage. -/
theorem dish (h : Bool) : DivorceForBurntDishOrAnotherWoman.mayDivorce (if h then 1 else 0) false true false = true ↔ h = true := by
  obtain ⟨a,_,b⟩ := DivorceForBurntDishOrAnotherWoman.textualCase.2
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte, a]
  · simp only [↓reduceIte, b]

/-! Deu.24.1 |  | What premise supports the proposed one-witness inference?
The argument initially transfers a proposed rule for later testimony to the earlier case. The discussion then tests this inference against the scriptural analogy. This models the proposal alone. -/
theorem oneWitness (l : Bool) : OneWitnessInference.earlierByOne l = true ↔ l = true :=
  (OneWitnessInference.textualCase l).2

/-! Deu.24.1 |  | When does Rava’s additional condition make a difference?
If an independent requirement already fails, changing this condition cannot repair the case. The difference appears only when the other conditions hold and permitted consummation is impossible. -/
theorem filter (o p : Bool) : RavaBetrothalFilter.effective Talmud.Catalog.«rava» o p ≠ o ↔ o = true ∧ p = false :=
  (RavaBetrothalFilter.textualCase o p).2

/-! Deu.24.1 |  | Which of the two cited witness counts can lose one member?
The analogy cites two and three. Of those two counts, only three still gives a cited count after subtracting one. This arithmetic sets no upper limit on testimony. -/
theorem counts (n : Nat) : YohananBenNuriAndTheTwoWitnessCounts.cited n ∧ YohananBenNuriAndTheTwoWitnessCounts.cited (n - 1) ↔ n = 3 :=
  (YohananBenNuriAndTheTwoWitnessCounts.consequence n).2

/-! Deu.24.2 Lev.21.7 |  | What happens if permission extends to just one man?
Rabbi Yannai’s account distinguishes Rabbi Eliezer from the Rabbis. The two readings differ over whether this limited permission establishes divorce. -/
theorem oneMan (b : Bool) : PermittedToOneMan.divorcedEliezer false true = b ↔ PermittedToOneMan.divorcedRabbis false true = !b := by
  obtain ⟨a,c⟩ := PermittedToOneMan.textualCase.2
  rw [a,c]
  cases b <;> decide

/-! Deu.24.2 |  | Who is excluded by the phrase about another man?
In the case under discussion the woman became forbidden to her husband. The interpretation excludes his brother from the permission to marry another man. -/
theorem levir (y : Bool) : ToAnotherManAndNotToTheYavam.mayMarry true y = true ↔ y = false := by
  obtain ⟨a,b,_⟩ := (ToAnotherManAndNotToTheYavam.textualCase y).2
  cases y
  · rw [b]
    decide
  · rw [a]
    decide

/-! Deu.24.3 |  | What does the comparison of death with divorce add?
The discussion reads the second husband’s death beside his divorce. Its inference about release depends on rejecting the proposal that the other man is the first husband’s brother. -/
theorem release (l : Bool) : AnotherManNotTheLevir.provesRelease l = true ↔ l = false :=
  (AnotherManNotTheLevir.textualCase l).2

/-! Deu.24.4 |  | Does the citation establish a permanent restriction by Torah law?
The discussion treats the citation as support for a rabbinic rule. In the hypothetical comparison the stronger conclusion would require a Torah prohibition. -/
theorem lasting (t : Bool) : DivorceOfAYevamaIsRabbinic.forbiddenForever true t = true ↔ t = true := by
  obtain ⟨a,b⟩ := DivorceOfAYevamaIsRabbinic.consequence.2
  cases t
  · rw [a]
  · rw [b]

/-! Deu.24.4 |  | Which stage governs Rava’s reading of liability?
The discussion distinguishes betrothal from consummation. In this part of Rava’s argument the result follows the latter even when the first flag changes. -/
theorem stages (b c : Bool) : LashesForBetrothalAndConsummation.ravaFlogged b c = true ↔ c = true := by
  obtain ⟨a,d⟩ := (LashesForBetrothalAndConsummation.consequence b).2
  cases c
  · rw [d]
  · rw [a]

/-! Deu.24.5 |  | How far does the first year’s exemption extend?
The discussion reads the second clause as extending the newly married man’s exemption to every form of the service under consideration. -/
theorem year (f : Bool) : FearfulAndFainthearted.serves f = false ↔ f = true :=
  (FearfulAndFainthearted.textualCase f).2

/-! Deu.24.8 |  | What distinction does the example of ordinary activity preserve?
The discussion compares an ordinary activity that affects a mark indirectly with an act directed at the mark. It is a distinction in the legal reading of the passage. -/
theorem ordinary (d : Bool) : IndirectRemovalOfTheSpot.allowed d true = true ↔ d = false := by
  cases d
  · rw [IndirectRemovalOfTheSpot.consequence.2]
    decide
  · rw [(IndirectRemovalOfTheSpot.textualCase true).2]
    decide

/-! Deu.24.10 |  | Why does the discussion count two separate prohibitions?
The creditor’s entry into a home and the taking of a millstone concern distinct commands. The count reaches two only if both occur. -/
theorem millstones (e m : Bool) : MillstonesAndTwoProhibitions.prohibitions e m = 2 ↔ e = true ∧ m = true :=
  (MillstonesAndTwoProhibitions.consequence e m).2

/-! Deu.24.10 |  | What does a command to return a pledge presuppose?
Rava generally denies legal effect to a prohibited act. Here the explicit direction to give the pledge back presupposes an effective taking, supplying an exception. -/
theorem returnRule (v : Bool) : PledgeReturnedByVerse.pledgeKept true v = true ↔ v = true := by
  obtain ⟨a,b⟩ := PledgeReturnedByVerse.consequence.2
  cases v
  · rw [b]
  · rw [a]

/-! Deu.24.12 |  | When does the duty to return the pledge before sleep apply?
The discussion reads the condition about poverty as a limit on the lender’s permission to keep the pledge overnight. -/
theorem overnight (p : Bool) : SleepingWithThePledge.maySleepWithPledge p = true ↔ p = false :=
  (SleepingWithThePledge.textualCase p).2

/-! Deu.24.13 |  | Does the time of taking the pledge matter?
The discussion infers an interest in a later pledge from the description of its return as righteousness. The argument excludes a pledge taken when the loan was made. -/
theorem acquisition (t s : Bool) : CreditorAcquiresLaterPledge.acquires t s = true ↔ t = true ∧ s = false := by
  cases s
  · simp [(CreditorAcquiresLaterPledge.textualCase t).2]
  · simp [(CreditorAcquiresLaterPledge.consequence t).2]

/-! Deu.24.13 Exo.22.26 |  | Why can two garments have different return times?
The two passages are read together. A garment for daytime must be available during the day, while a covering for sleeping must be available by night. -/
theorem garment (d n : Bool) : DayGarmentAndNightGarment.neededNow d n = true ↔ d = !n :=
  (DayGarmentAndNightGarment.consequence d n).2

/-! Deu.24.13 |  | What distinguishes the pledge from mere use of the borrower’s property?
The reply invokes Rabbi Yitzḥak’s account of acquisition. The modeled exception to cancellation depends on that interest in the pledge. -/
theorem possession (h : Bool) : PledgeHeldBySeizure.cancelled h = false ↔ h = true :=
  (PledgeHeldBySeizure.textualCase h).2

/-! Deu.24.16 |  | When does checking only upward lineage miss a distinction?
The objection to Mar’s interpretation turns on two directions of legally recognized kinship. A test for absence of upward links alone misses a remaining link to descendants. -/
theorem lineage (up down : Bool) : (!up) ≠ MarLineageObjection.noLinks up down ↔ up = false ∧ down = true :=
  (MarLineageObjection.textualCase up down).2

end Bible.PledgeAgreements

import Bible.Catalog
import VerifiedTalmud.WhenceTheWorldDrinks
import VerifiedTalmud.BloodOfTheSlain
import VerifiedTalmud.BloodPouredLikeWaterNotForImmersion
import VerifiedTalmud.SlaughterhouseLiquidsAndBlood
import VerifiedTalmud.BloodPouredLikeWater
import VerifiedTalmud.SacredBloodAndSlaughterhouseLiquids
import VerifiedTalmud.BloodletBloodLikeALimb
import VerifiedTalmud.BothReadOneVerseOnBlood
import VerifiedTalmud.HoweverIsForMotherAndOffspring
import VerifiedTalmud.ImpureAndPureInOneDish
import VerifiedTalmud.ImpureTitheWithinYourGates
import VerifiedTalmud.LotWhoSeparatedFromAbraham
import VerifiedTalmud.TwoLamentationsGlosses
import VerifiedTalmud.EmittedWithoutSensationStillDefiles
import VerifiedTalmud.PuritySpellingCounts
import VerifiedTalmud.NearInMouthAndHeart
import VerifiedTalmud.ZebulunAndTheHiddenTreasures

namespace Bible.DeuAgreements
open Talmud

/-! Deu.11.10 Deu.11.11 | egypt | When do the two readings of rain give the same answer?
Deuteronomy contrasts irrigating a garden in Egypt with a land receiving rain from above. The discussion asks about the ultimate source. Eliezer selects the ocean condition and Yehoshua the upper waters. Their verdicts agree exactly when those two inputs agree. -/
theorem rain (ocean above : Bool) :
    WhenceTheWorldDrinks.wateredFrom ocean above true =
    WhenceTheWorldDrinks.wateredFrom ocean above false ↔ ocean = above := by
  obtain ⟨a,b⟩ := (WhenceTheWorldDrinks.textualCase ocean above).2
  rw [a,b]

/-! Deu.12.16 Deu.12.24 |  | Do the three rulings about susceptibility agree on every case?
The repeated comparison to water underlies a distinction between ordinary and sacrificial blood. Apply the same two flags to all three discussions. Both rulings on the right agree with the first, including the cases outside the analogy. -/
theorem ordinary (poured sacred : Bool) :
    BloodPouredLikeWater.enables poured sacred = true ↔
    SlaughterhouseLiquidsAndBlood.makesSusceptible poured sacred = true ∧
    SacredBloodAndSlaughterhouseLiquids.enables poured sacred = true := by
  refine (BloodPouredLikeWater.textualCase poured sacred).2.trans ?_
  obtain ⟨ordinary,offering⟩ := (SacredBloodAndSlaughterhouseLiquids.textualCase poured).2
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨SlaughterhouseLiquidsAndBlood.consequence.2,ordinary⟩
  · rintro ⟨h,k⟩
    cases sacred
    · exact ⟨by cases poured <;> first | rfl | contradiction, rfl⟩
    · exact False.elim (Bool.false_ne_true (offering.symm.trans k))

/-! Deu.12.16 |  | How does the alternative reading distinguish two sources of blood?
In this account of Rabbi Shimon’s position, the slain animal counts only in the absence of the ritual slaughter condition. The discussion assigns the cited verse to the question of benefit instead of using it to settle susceptibility. Keep the two questions distinct. -/
theorem slain (killed slaughter benefit susceptibility : Bool) :
    (BloodOfTheSlain.rendersSusceptible killed slaughter = true ∧
     BloodOfTheSlain.verseTeaches benefit susceptibility = true) ↔
    (killed = true ∧ slaughter = false) ∧ (benefit = true ∧ susceptibility = false) :=
  and_congr (BloodOfTheSlain.textualCase killed slaughter).2
    (BloodOfTheSlain.consequence benefit susceptibility).2

/-! Deu.12.16 Lev.11.36 |  | Does comparison with water extend to immersion?
The comparison has consequences for covering. The two exclusions in the discussion of immersion leave actual water as the deciding condition, even when a liquid has received the name water. -/
theorem limits (wild water named : Bool) :
    (BloodPouredLikeWaterNotForImmersion.needsCover true wild = false ∧
     BloodPouredLikeWaterNotForImmersion.purifies water named 2 = true) ↔ water = true := by
  rw [(BloodPouredLikeWaterNotForImmersion.textualCase wild).2]
  cases water
  · rw [(BloodPouredLikeWaterNotForImmersion.consequence named).2]
    decide
  · exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

/-! Deu.12.23 Deu.12.24 |  | Which premise makes the comparison to a limb work?
Fix the substance as blood and its source as a living animal. In these two readings the remaining test is whether the blood carries the life. Neither reading depends on whether the liquid resembles water. -/
theorem life (vital : Bool) :
    BloodletBloodLikeALimb.forbiddenLikeLimb true vital = true ↔
    BothReadOneVerseOnBlood.bloodForbidden true vital = true := by
  cases vital
  · rw [(BloodletBloodLikeALimb.consequence true).2]
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by contradiction⟩
  · rw [(BloodletBloodLikeALimb.textualCase true).2.1]
    exact ⟨fun _ => rfl, (BothReadOneVerseOnBlood.consequence true true).2⟩

/-! Deu.15.22 Deu.15.23 |  | Why does permission for both diners leave a restriction?
One discussion distinguishes the shared meal from second tithe. A second distinguishes the redeemed offering from impure tithe. Given an impure diner, the two additional tests must both pass before the joint permission follows. -/
theorem diners (tithe redeemed impureFood : Bool) :
    (ImpureAndPureInOneDish.mayEat true tithe = true ∧
     ImpureTitheWithinYourGates.eatTogether redeemed impureFood = true) ↔
    tithe = false ∧ redeemed = true ∧ impureFood = false := by
  rw [(ImpureTitheWithinYourGates.consequence redeemed impureFood).2]
  cases tithe
  · rw [ImpureAndPureInOneDish.consequence.2.2]; simp
  · rw [ImpureAndPureInOneDish.textualCase.2.1]
    simp

/-! Deu.15.23 |  | Why read a second restriction into “its blood”?
The interpretation turns on whether a literal repetition adds anything. Holding the literal starting point fixed, the alternative code for fat is selected precisely when the literal sense would be redundant. -/
theorem repetition (redundant : Bool) :
    HoweverIsForMotherAndOffspring.bloodMeans true redundant = 1 ↔ redundant = true := by
  obtain ⟨repeatCase,newCase,_⟩ := HoweverIsForMotherAndOffspring.consequence.2
  cases redundant
  · rw [newCase]
    decide
  · rw [repeatCase]; decide

/-! Deu.23.3 Deu.23.4 | lot abraham moab ammon | Whose separation does the homily recall?
The discussion identifies the ancestor of Ammon and Moab as Lot. Replacing the person from whom he separated with Abraham preserves exactly the same relation in the two catalogues. This concerns the homily’s identification. -/
theorem separation (p : Talmud.Person) :
    LotWhoSeparatedFromAbraham.separatedFrom Bible.Catalog.lot = p ↔ Bible.Catalog.abraham = p := by
  have h : LotWhoSeparatedFromAbraham.separatedFrom Bible.Catalog.lot =
      Bible.Catalog.abraham := LotWhoSeparatedFromAbraham.textualCase.2
  rw [h]

/-! Deu.23.3 Deu.23.4 | moab ammon | Which gloss contains the citation about the assembly?
The passage about the missing welcome supplies context for the restriction cited in the first gloss. Filter the speakers by their position. This identifies the earlier speaker separately from Rav’s later example. -/
theorem gloss (speaker : Talmud.Person) :
    speaker ∈ ((TwoLamentationsGlosses.readings.filter fun x => x.2 < 30).map Prod.fst) ↔
    speaker = Talmud.Catalog.«rabbi-yonatan» := by
  rw [TwoLamentationsGlosses.consequence.2.1]
  simp

/-! Deu.23.10 Deu.23.11 |  | What does the discussion count as the event preceding washing?
In Shmuel’s ruling the occurrence itself decides this test. The additional flag for the manner of the event leaves that decision unchanged. This is the preliminary question before the verse specifies the time of return. -/
theorem event (manner occurred : Bool) :
    EmittedWithoutSensationStillDefiles.defilesFor Talmud.Catalog.«shmuel-(amora)» manner occurred = true ↔
    occurred = true := by
  rw [(EmittedWithoutSensationStillDefiles.consequence manner occurred).2]

/-! Deu.23.10 Deu.23.11 |  | How much does one spelling change the count?
The two spellings in the discussion of purity differ by one letter. Measuring the excess over the short word gives the same difference. The count is for the Hebrew expressions in the discussion. -/
theorem spelling (n : Nat) :
    PuritySpellingCounts.extra Talmud.Catalog.«rav-pappa» + n =
      PuritySpellingCounts.extra Talmud.Catalog.«ravina-(i)» ↔ n = 1 := by
  rw [PuritySpellingCounts.counts.1,PuritySpellingCounts.counts.2.1]
  omega

/-! Deu.30.11 Deu.30.12 Deu.30.13 Deu.30.14 |  | What replaces a journey beyond the sea?
The command is placed in the mouth and heart. The imported reading requires speech and intention together. Neither condition alone suffices in this model. -/
theorem near (speech intent : Bool) :
    NearInMouthAndHeart.near speech intent = true ↔ speech = true ∧ intent = true := by
  obtain ⟨spoken,silent⟩ := (NearInMouthAndHeart.textualCase intent).2
  cases speech
  · rw [silent]
    simp
  · rw [spoken]
    simp

/-! Deu.33.18 Deu.33.19 | zebulun issachar | Does taking the treasures of Zebulun’s shore assure a profit?
The blessing speaks of sea and sand. The discussion names three treasures and adds a condition on trade. For goods taken from Zebulun, the imported model makes payment necessary and sufficient for profit. -/
theorem shore (paid : Bool) :
    (ZebulunAndTheHiddenTreasures.inPassage Bible.Catalog.zebulun = true ∧
     ZebulunAndTheHiddenTreasures.profits true paid = true) ↔ paid = true := by
  obtain ⟨names,rule⟩ := ZebulunAndTheHiddenTreasures.consequence paid
  exact ⟨fun h => rule.mp h.2, fun h => ⟨names.1,rule.mpr h⟩⟩

end Bible.DeuAgreements

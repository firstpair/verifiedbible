import VerifiedTalmud.FormedLikeAHuman
import VerifiedTalmud.SeaJourneyReports
import VerifiedTalmud.WomanAndTheCommandToMultiply
import VerifiedTalmud.FishEatenFreely
import VerifiedTalmud.YishmaelAndAkivaOnTheRepeatedQuestion
import VerifiedTalmud.LeviathanPair
import VerifiedTalmud.EggOfAnImpureBird
import VerifiedTalmud.AdulterersWhoseSinReachesTheFish
import VerifiedTalmud.FishOutOfWater
import VerifiedTalmud.FourRegrets
import VerifiedTalmud.JerusalemRaisedThreeParasangs

namespace Bible.MarineAgreements
open Talmud

/-! Gen.1.21 Gen.2.7 |  | Which word makes the comparison with the human possible?
The discussion distinguishes creating the great sea creatures from forming the human. With the human side fixed, the imported verbal comparison succeeds exactly when the other description also uses forming. This tests a rule of comparison, not the nature of a creature. -/
theorem formation (formed : Bool) :
    FormedLikeAHuman.comparable formed true = true ↔ formed = true := by
  rw [(FormedLikeAHuman.consequence formed true).2]
  exact ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-! Gen.1.21 |  | When does counting the two descriptions give precisely two creatures?
The commentary reads the plural as a pair. Assume each description contributes at least one distinct creature. The imported count gives two when each contributes one. Conversely, with those lower bounds there is no other split of two. -/
theorem pair (a b : Nat) (first : 0 < a) (second : 0 < b) :
    a + b = 2 ↔ a = 1 ∧ b = 1 := by
  constructor
  · omega
  · exact fun h => (SeaJourneyReports.consequence a b).2 h.1 h.2

/-! Gen.1.26 Gen.1.27 Gen.1.28 |  | Where do the two views of the command to multiply differ?
The blessing includes dominion over fish. The dispute concerns the command to multiply within that blessing. In the imported model the two positions agree on an obligation precisely in the male case. -/
theorem scope (male : Bool) :
    (WomanAndTheCommandToMultiply.commanded male false = true ↔
     WomanAndTheCommandToMultiply.commanded male true = true) ↔ male = true := by
  rw [(WomanAndTheCommandToMultiply.textualCase male false).2,
      (WomanAndTheCommandToMultiply.textualCase male true).2]
  simp

/-! Num.11.5 | moses | What must hold for the literal fish reading in this dispute?
The speakers recall what they ate. The discussion asks whether that expression is euphemistic. The literal interpretation in the imported test requires both relying on the verb and declining the euphemism. -/
theorem memory (verb euphemism : Bool) : FishEatenFreely.fishReading verb euphemism = true ↔
    verb = true ∧ euphemism = false := by
  cases verb
  · rw [(FishEatenFreely.textualCase euphemism).2.2]; simp
  · rw [(FishEatenFreely.consequence euphemism).2]; simp

/-! Num.11.22 | moses | Can the two occurrences of the question overlap in the cited discussion?
Moses asks about the flocks and the fish. The commentary repeats four words from the first alternative around a transition. The imported positions bound the first phrase before the second. Thus testing whether a position lies in the first four-word interval gives the same answer even if we explicitly exclude the second interval. -/
theorem question (i : Nat) :
    let h := YishmaelAndAkivaOnTheRepeatedQuestion.hits
    (h.headD 0 ≤ i ∧ i < h.headD 0 + 4) ↔
    (h.headD 0 ≤ i ∧ i < h.headD 0 + 4 ∧ i < h.getLast?.getD 0) := by
  have facts := YishmaelAndAkivaOnTheRepeatedQuestion.textualCase.2
  dsimp only
  exact ⟨fun u => ⟨u.1, u.2, Nat.lt_trans (Nat.lt_of_lt_of_le u.2 facts.2.1) facts.2.2⟩,
    fun u => ⟨u.1, u.2.1⟩⟩

/-! Isa.27.1 | leviathan | Does the pair model require both conditions for offspring?
The two descriptions of Leviathan are interpreted as a pair in the discussion. Taking the complement of its failure test shows that neither condition alone suffices. These flags belong to the commentary. -/
theorem leviathan (a b : Bool) : LeviathanPair.canBreed a b = true ↔ a = true ∧ b = true := by
  have failure := (LeviathanPair.consequence a b).2
  rw [← Bool.not_eq_false, failure]
  simp

/-! Lam.4.3 |  | Why does the way a bird name is written matter in the commentary?
The lament contrasts nursing sea creatures with an ostrich. The discussion of the ostrich expression supplies two flags, bird classification and word division. Given the latter, the classification alone decides this branch of the imported test. -/
theorem ostrich (impure : Bool) : EggOfAnImpureBird.eggForbidden impure true = true ↔ impure = true := by
  rw [(EggOfAnImpureBird.textualCase impure true).2]; simp

/-! Hos.4.2 Hos.4.3 | hosea | Why does the commentator distinguish Hosea’s fish from the flood generation?
Hosea extends the consequences to fish. The Talmud comparison treats the flood generation as an exception. Splitting on that case gives a single criterion for the scope of this decree. -/
theorem reach (sins flood : Bool) :
    AdulterersWhoseSinReachesTheFish.decreeReachesFish sins flood = true ↔
    sins = true ∧ flood = false := by
  cases flood
  · rw [(AdulterersWhoseSinReachesTheFish.textualCase sins).2]; simp
  · rw [(AdulterersWhoseSinReachesTheFish.consequence sins).2]; simp

/-! Hab.1.14 | habakkuk | What is required to carry the fish analogy over to the life of study?
The commentary compares remaining in the sea with remaining in Torah and commandments. State the correspondence as a premise. Under it, the failure of the life condition in the analogy is equivalent to leaving that practice. -/
theorem element (water practice : Bool) (analogy : water = practice) :
    FishOutOfWater.alive water = false ↔ practice = false := by
  rw [← Bool.not_eq_true, (FishOutOfWater.textualCase water).2, analogy]
  simp

/-! Isa.23.13 Isa.52.5 Job.12.6 Mic.4.6 | isaiah tyre | How does the Chaldean citation fit the count of four?
Isaiah supplies two texts in the first paragraph, including the Chaldean passage from the oracle of Tyre. Given those two, the imported four-item count leaves exactly two items in the second paragraph. -/
theorem four (total second : Nat) (count : total = 1 + 1 + 1 + 1) :
    second = total - 2 ↔ second = 2 := by
  have four := (FourRegrets.textualCase 1 1 1 1).2 rfl rfl rfl rfl
  have rest := (FourRegrets.consequence total 2).2 (count.trans four) rfl
  rw [rest]

/-! Isa.60.8 Isa.60.9 | jerusalem isaiah | What cloud height suffices under the raised-city reading?
Isaiah juxtaposes clouds and ships. The city height of three parasangs belongs to the commentary. If a cloud already has height h, the least additional height follows by truncated subtraction. -/
theorem cloud (h extra : Nat) :
    JerusalemRaisedThreeParasangs.cloudReaches (h + extra)
      (JerusalemRaisedThreeParasangs.raisedBy JerusalemRaisedThreeParasangs.jerusalemArea) ↔
    3 - h ≤ extra := by
  rw [(JerusalemRaisedThreeParasangs.consequence (h + extra)).2]
  omega

end Bible.MarineAgreements

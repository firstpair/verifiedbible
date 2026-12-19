import Bible.Catalog
import VerifiedTalmud.ContinuityInTheThreeVerses
import VerifiedTalmud.MeribBaalAndMephibosheth
import VerifiedTalmud.DoubledGreetingForSagesAsKings
import VerifiedTalmud.EstherClothingRoot
import VerifiedTalmud.HornetAndMarten
import VerifiedTalmud.SongFromServiceThatNeedsService
import VerifiedTalmud.WhatIsInGodsTefillin
import VerifiedTalmud.BenaiahThenJoabAndTheLyre
import VerifiedTalmud.PriestFirstInSanctity
import VerifiedTalmud.LeperAtTheNicanorGate
import VerifiedTalmud.KingsLeftOffTheList

namespace Bible.ChroniclesAgreements
open Talmud

/-! 1Ch.1.27 Exo.6.26 1Sa.17.14 | abraham david moses aaron | What does continuity across two descriptions require?
Megillah reads the paired designations as preserving a quality. Matching two negative reports would miss the praise. The quality must hold at both endpoints. -/
theorem continuity (early late : Bool) :
    ContinuityInTheThreeVerses.preserved early late = true ↔ early = true ∧ late = true := by
  rw [(ContinuityInTheThreeVerses.textualCase early late).2]
  cases early <;> cases late <;> decide

/-! 1Ch.8.34 | mephibosheth | Does the father change when the name changes?
Shabbat identifies Merib Baal with Mephibosheth. Both names lead to Jonathan in the imported family record. The equivalence compares father lookups for any proposed result. -/
theorem names (p : Talmud.Person) :
    (MeribBaalAndMephibosheth.bearer "מריב בעל").bind MeribBaalAndMephibosheth.father = some p ↔
    (MeribBaalAndMephibosheth.bearer "מפיבשת").bind MeribBaalAndMephibosheth.father = some p := by
  rw [MeribBaalAndMephibosheth.textualCase.2.1, MeribBaalAndMephibosheth.textualCase.2.2]

/-! 1Ch.12.18 | david | How many greetings does the doubled peace supply?
The discussion reads the repeated wish of peace to David as the pattern for greeting a king. Use one ordinary greeting as the unit. -/
theorem greetings (count : Nat) :
    count = DoubledGreetingForSagesAsKings.greetingCount true ↔ count = 2 * DoubledGreetingForSagesAsKings.greetingCount false := by
  rw [DoubledGreetingForSagesAsKings.consequence.2]

/-! 1Ch.12.18 Est.5.1 | david esther | What is shared between Esther’s clothing and the spirit clothing Amasai?
Megillah compares two differently inflected verbs. The discussion removes two initial letters from the first and takes three letters of the second. Those operations recover the same root. -/
theorem clothing (root : List Char) :
    EstherClothingRoot.estherVerb.drop 2 = root ↔ EstherClothingRoot.spiritVerb.take 3 = root := by
  rw [EstherClothingRoot.consequence.2.1]

/-! 1Ch.12.18 Est.5.1 | esther | What does the parallel with the spirit add to the reading of royalty?
Fix the wording about royalty. The argument that Esther is clothed in a spirit then turns on accepting the comparison with the wording in Chronicles. -/
theorem royalty (spirit : Bool) :
    HornetAndMarten.prophetess spirit true = true ↔ spirit = true := by
  obtain ⟨yes,no⟩ := (HornetAndMarten.textualCase true).2
  cases spirit
  · rw [no]
  · rw [yes]

/-! 1Ch.15.22 Psa.80.3 | david | When does accompanying another service make song a Temple service?
The discussion asks which service accompanies another service. Fix accompaniment and vary whether the activity belongs to Temple work. -/
theorem music (work : Bool) :
    SongFromServiceThatNeedsService.songIsService true work = true ↔ work = true := by
  rw [(SongFromServiceThatNeedsService.textualCase work).2]

/-! 1Ch.17.21 | david | What makes the praise reciprocal?
The discussion places the description of Israel as one nation alongside Israel’s declaration of God’s oneness. Its mutual praise requires both statements. -/
theorem praise (nation oneness : Bool) :
    WhatIsInGodsTefillin.mutualPraise nation oneness = true ↔ nation = true ∧ oneness = true := by
  exact (WhatIsInGodsTefillin.consequence nation oneness).2

/-! 1Ch.18.17 | david | Who appears first in the order of consultation?
The discussion places Benaiah before Joab. Compare a proposed first adviser with the head of the imported list. This ordering belongs to the discussion of counsel. -/
theorem adviser (p : Talmud.Person) :
    BenaiahThenJoabAndTheLyre.counsel.head? = some p ↔ some Talmud.Catalog.«beniyahu» = some p := by
  rw [BenaiahThenJoabAndTheLyre.textualCase.2.1]

/-! 1Ch.23.13 | aaron moses | Who is singled out for sanctity in this comparison?
Among the brothers Moses and Aaron the verse sets Aaron apart. Check both choices in the imported predicate. -/
theorem priest (chooseAaron : Bool) :
    PriestFirstInSanctity.setApart (if chooseAaron then Catalog.aaron else Catalog.moses) = true ↔ chooseAaron = true := by
  unfold Catalog.aaron Catalog.moses
  obtain ⟨yes,no⟩ := PriestFirstInSanctity.textualCase.2
  cases chooseAaron <;> simp only [Bool.false_eq_true, ite_false, ite_true, yes, no]

/-! 1Ch.28.19 | david solomon | Does a fixed written plan allow an extra opening?
In the Nicanor Gate discussion the prescribed plan prevents adding an opening. Fix that premise and test the proposal. -/
theorem plan (extra : Bool) :
    LeperAtTheNicanorGate.pishpashAllowed true extra = true ↔ extra = false := by
  rw [(LeperAtTheNicanorGate.consequence extra).2]
  cases extra <;> decide

/-! 1Ch.29.23 | solomon | Why is Solomon treated separately in the list of kings?
The discussion assigns Solomon the first reason for omission, a distinction involving the higher and lower realms. Compare the reason code with any proposed index. -/
theorem kings (reason : Nat) :
    KingsLeftOffTheList.excludedFor Catalog.solomon = reason ↔ reason = 1 := by
  unfold Catalog.solomon
  rw [KingsLeftOffTheList.textualCase.2.1]
  exact eq_comm

end Bible.ChroniclesAgreements

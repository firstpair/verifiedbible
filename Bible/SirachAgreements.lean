import VerifiedTalmud.FloodGenerationErasedTwice
import Bible.Catalog
import VerifiedTalmud.BenSiraGoodSayings
import VerifiedTalmud.ShmuelRegimenReprise
import VerifiedTalmud.AllTheDaysOfThePoorAreTerrible
import VerifiedTalmud.MasterOfMishnahAndGemara

namespace Bible.SirachAgreements
open Talmud

/-! Sir.26.1 Sir.26.2 Sir.26.3 Sir.50.29 | jesus-ben-sirach | What does the saying about double the time imply?
The Douay text speaks of years and a good wife. The saying in the discussion uses days and a beautiful wife. Compare the arithmetic within either unit. The new total doubles exactly when it is at least the original and the increase equals the original. This formalizes a figure of speech. -/
theorem double (original total : Nat) :
    total = 2 * original ↔
    BenSiraGoodSayings.inPassage Bible.Catalog.«jesus-ben-sirach» = true ∧
    original ≤ total ∧ total - original = original := by
  obtain ⟨names, increase⟩ := BenSiraGoodSayings.textualCase original total
  exact ⟨fun h => ⟨names.2.1, increase h⟩, fun ⟨_,_,_⟩ => by omega⟩

/-! Pro.15.15 Sir.50.29 | jesus-ben-sirach | What does the addition about nights change?
The discussion cites the poor person’s days in Proverbs and attributes an extension to nights to Ben Sira. The only case left outside the description is night without the extension. Sirach 50 supplies the author’s name in the English edition. -/
theorem nights (night extend : Bool) :
    BenSiraGoodSayings.bad night extend = false ↔ night = true ∧ extend = false :=
  (BenSiraGoodSayings.consequence night extend).2

/-! Pro.15.15 Sir.50.29 | jesus-ben-sirach | Where does the Sira attribution occur relative to the repeated saying?
The other discussion positions the reference to Sira between two occurrences of a saying of Shmuel. The number two counts repetitions of the saying. -/
theorem attribution (count : Nat) :
    (ShmuelRegimenReprise.hits.length = count ∧
     ShmuelRegimenReprise.inPassage Bible.Catalog.«jesus-ben-sirach» = true ∧
     ShmuelRegimenReprise.hits.headD 0 < 16 ∧
     16 < ShmuelRegimenReprise.hits.reverse.headD 0) ↔ count = 2 := by
  obtain ⟨people, positions⟩ := ShmuelRegimenReprise.consequence
  rw [ShmuelRegimenReprise.textualCase.2]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, people.2.2.1, positions⟩⟩

/-! Pro.15.15 |  | How does the first reading classify a scholar who studies both?
The interpretation assigns the continual feast to a master of Mishnah under a qualification about Talmud study. Here mastery of Mishnah is held fixed. -/
theorem feast (talmud : Bool) :
    AllTheDaysOfThePoorAreTerrible.alwaysFeast true talmud = true ↔ talmud = false := by
  rw [(AllTheDaysOfThePoorAreTerrible.consequence talmud).2]
  cases talmud <;> decide

/-! Pro.15.15 |  | Can the two assignments of the difficult lot both apply to the same category?
One reading selects the master of Gemara. The other reverses the assignment. Within this two-category model each reading selects exactly those left out by the other. -/
theorem reversal (gemara : Bool) :
    MasterOfMishnahAndGemara.hardLot gemara false = true ↔
    ¬ MasterOfMishnahAndGemara.hardLot gemara true = true := by
  rw [(MasterOfMishnahAndGemara.textualCase gemara).2,
      (MasterOfMishnahAndGemara.consequence gemara).2]
  cases gemara <;> decide

/-! Gen.7.23 Wis.10.4 Sir.44.17 Sir.44.18 | noah | How does the commentary count two erasures in one flood narrative?
The discussion assigns two expressions in Genesis to this world and the world to come. The count measures interpretations of the two expressions. Wisdom and Sirach describe survival through a single flood. -/
theorem erasures (n : Nat) :
    FloodGenerationErasedTwice.erasures 1 1 = n ↔ n = 2 := by
  rw [(FloodGenerationErasedTwice.textualCase 1 1).2 rfl rfl]
  exact eq_comm

end Bible.SirachAgreements

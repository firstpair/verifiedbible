import Bible.Catalog
import VerifiedTalmud.SeaOfTenCubitsAndThirtyAround
import VerifiedTalmud.SolomonsSeaAndOneHundredFiftyBaths
import VerifiedTalmud.SolomonAndTheFourGroupsBelowTheSea
import VerifiedTalmud.HiramCraftLineage
import VerifiedTalmud.MountainsBeforeSinai
import VerifiedTalmud.TwoEvilsAgainstTwentyFour
import VerifiedTalmud.ZipporahReadings

namespace Bible.BasinAgreements
open Talmud

/-! 1Ki.7.13 1Ki.7.14 1Ki.7.40 1Ki.7.45 2Ch.4.16 | hiram-h2438h solomon tyre | Which continuity does the account of the craftsman illustrate?
Kings describes brass work by both the father and Hiram. The discussion treats the craft as the criterion, independent of the tribal descriptions. -/
theorem craft (changes : Bool) :
    HiramCraftLineage.keeps changes = true ↔ changes = false :=
  (HiramCraftLineage.textualCase changes).2

/-! 1Ki.7.23 2Ch.4.2 | molten-sea solomon | Can the width be recovered from the cord?
The imported rule divides the stated circumference by three. Restrict the inverse calculation to the width and cord named here. This is a reading of the integer measurements. -/
theorem cord (d : Nat) :
    SeaOfTenCubitsAndThirtyAround.widthFromCircumference 30 = d ↔
    SeaOfTenCubitsAndThirtyAround.circumference d = 30 := by
  have width := SeaOfTenCubitsAndThirtyAround.textualCase.2.2
  have length := SeaOfTenCubitsAndThirtyAround.consequence.2.1
  rw [width]
  constructor
  · rintro rfl
    exact length
  · intro h
    unfold SeaOfTenCubitsAndThirtyAround.circumference at h
    omega

/-! 1Ki.7.26 2Ch.4.5 | molten-sea solomon | What alternatives does the discussion offer for the rim?
The comparison to a lily prompts the thin-brim explanation. The discussion also considers an internal measurement. Each is sufficient within the imported model. -/
theorem brim (inside thin : Bool) :
    SolomonsSeaAndOneHundredFiftyBaths.ratioHolds inside thin = true ↔
      inside = true ∨ thin = true := by
  obtain ⟨a,b,c⟩ := SolomonsSeaAndOneHundredFiftyBaths.textualCase.2
  cases inside <;> cases thin
  · rw [c]; decide
  · simp [a]
  · simp [b]
  · decide

/-! 1Ki.7.26 | molten-sea solomon | What multiplier takes the Kings count to the discussion’s volume?
Use the discussion’s 150 ritual baths of forty se’a each. Under the assumption of a uniform integer multiplier, exactly three se’a per unit takes the Kings figure of 2,000 to that total. -/
theorem volume (factor : Nat) :
    2000 * factor = 150 * 40 ↔ factor = 3 := by
  have total := (SolomonsSeaAndOneHundredFiftyBaths.consequence 150 40).2 rfl rfl
  rw [total]
  omega

/-! 1Ki.7.25 2Ch.4.4 1Ki.7.44 2Ch.4.15 Jer.52.20 | molten-sea solomon | How many supports face east if the other sides each have three?
Use the total in the inventory and the three counts in the description. The eastern group is forced even before assuming four equal groups. -/
theorem east (e : Nat) :
    SolomonAndTheFourGroupsBelowTheSea.count 3 3 3 e = 12 ↔ e = 3 :=
  (SolomonAndTheFourGroupsBelowTheSea.textualCase e).2

/-! 1Ki.7.25 2Ch.4.4 | molten-sea solomon | Does the equal-group calculation give the same eastern count?
The two formulations have different starting premises. Compose both equivalences through the shared answer of three. -/
theorem groups (k : Nat) :
    SolomonAndTheFourGroupsBelowTheSea.count k k k k = 12 ↔
    SolomonAndTheFourGroupsBelowTheSea.count 3 3 3 k = 12 :=
  (SolomonAndTheFourGroupsBelowTheSea.consequence k).2.trans (east k).symm

/-! Jer.2.13 | jeremiah israel | How can the discussion compare two evils with a list of twenty-four?
Jeremiah names abandoning the fountain and digging broken cisterns. The Talmud discussion introduces weight as a different count. Its arithmetic compares a single weight of twenty-four with twice that weight. -/
theorem weight (n : Nat) :
    n = TwoEvilsAgainstTwentyFour.counted 2 24 ↔
    n = 2 * TwoEvilsAgainstTwentyFour.counted 1 24 := by
  obtain ⟨a,b⟩ := TwoEvilsAgainstTwentyFour.consequence.2
  rw [a,b]

/-! Jer.38.7 | ebed-melech zedekiah zipporah | Whose name does the discussion supply in its comparison?
Jeremiah’s narrative distinguishes the petitioner and the king. The commentary makes a comparison with Zipporah and supplies Zedekiah in its second interpretation. Check the two names in that reading without merging the narrative roles. -/
theorem comparison :
    ZipporahReadings.identifies Bible.Catalog.zedekiah ZipporahReadings.mk[43]? = true ↔
    ZipporahReadings.identifies Bible.Catalog.zipporah ZipporahReadings.mk[17]? = true := by
  have h := ZipporahReadings.contrast
  exact ⟨fun _ => h.1, fun _ => h.2.2.1⟩

/-! Jer.46.18 | tabor-mount carmel jeremiah | How does the discussion use the two mountains?
The verse compares Tabor among mountains with Carmel beside the sea. In the commentary a brief visit for Torah suffices. With that premise absent, the remaining condition is teaching and reading there. -/
theorem mountains (visit study : Bool) :
    MountainsBeforeSinai.established visit study = true ↔ visit = true ∨ study = true := by
  obtain ⟨yes,no⟩ := (MountainsBeforeSinai.textualCase study).2
  cases visit
  · rw [no]; simp
  · simp [yes]

end Bible.BasinAgreements

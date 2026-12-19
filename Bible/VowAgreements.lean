import Bible.Catalog
import VerifiedTalmud.UnfitMarriagePlowAndSalt
import VerifiedTalmud.DriverBehindHisAnimal
import VerifiedTalmud.LearnedFromIdolatryOrFromTheWordAleha
import VerifiedTalmud.MunbazAndErrorAboutTheOffering
import VerifiedTalmud.TimnaAndTheMockedVerses
import VerifiedTalmud.DonkeyFirstbornNotHorsesOrCamels
import VerifiedTalmud.ResponsibilityForRedemptionMoney
import VerifiedTalmud.YosefAndAbayeSeparateTwoFeaturesOfRedemption
import VerifiedTalmud.BathingAndAffliction
import VerifiedTalmud.FigsAndGrapesInOneVow
import VerifiedTalmud.NullifyingVowsInAdvance
import VerifiedTalmud.StewardCannotAnnulHerVows
import VerifiedTalmud.ZealotsAndYoungPriests
import VerifiedTalmud.PrivateAndProclaimed
import VerifiedTalmud.ThreeCampsForTheImpure
import VerifiedTalmud.OneNaziriteItemSufficesForTheRabbis
import VerifiedTalmud.AhazFailedInference

namespace Bible.VowAgreements
open Talmud

/-! Neh.7.61 | tel-melah tel-harsha | What does the later interpretation count in the two place names?
Nehemiah lists places of origin for people unable to establish their descent. A later wordplay invokes plowing and sowing with salt. Counting each action once fixes the size of that pair without treating the wordplay as geography. -/
theorem places (count : Nat) : 1 + 1 = count ↔ count = 2 := by
  have pair := (UnfitMarriagePlowAndSalt.consequence 1 1).2 rfl rfl
  exact ⟨fun h => h.symm.trans pair,fun h => pair.trans h.symm⟩

/-! Num.15.29 | israel | Why distinguish the driver from the animal when classifying an unwitting act?
The argument from one law compares an act done personally with one attributed to an animal. In the rule for an offering, both unwitting action and personal performance matter. -/
theorem driver (unwitting personal : Bool) :
    DriverBehindHisAnimal.offering unwitting personal = true ↔ unwitting = true ∧ personal = true := by
  obtain ⟨no,yes⟩ := (DriverBehindHisAnimal.consequence unwitting).2
  cases personal
  · rw [no]
    simp
  · rw [yes]
    simp

/-! Num.15.29 | israel | Which missing condition blocks the inference to a court’s liability?
The analogy tests the consequence of a deliberate violation and the offering for an unwitting one. The imported joint requirement excludes a case as soon as either condition fails. -/
theorem court (deliberate offering : Bool) :
    LearnedFromIdolatryOrFromTheWordAleha.courtLiable deliberate offering = false ↔ deliberate = false ∨ offering = false := by
  rw [← Bool.not_eq_true,(LearnedFromIdolatryOrFromTheWordAleha.textualCase deliberate offering).2]
  cases deliberate <;> cases offering <;> decide

/-! Num.15.22 Num.15.30 | moses | Can a mistake about the offering count when the prohibition was known?
Hold knowledge of the prohibition fixed. The other view excludes an unwitting act in that setting. Munbaz’s reading can still count a mistake about the offering, so that mistake separates their verdicts. -/
theorem mistake (offeringError : Bool) :
    MunbazAndErrorAboutTheOffering.unwitting false true offeringError ≠ MunbazAndErrorAboutTheOffering.unwitting true true offeringError ↔
      offeringError = true := by
  rw [(MunbazAndErrorAboutTheOffering.consequence offeringError).2.1]
  cases offeringError <;> decide

/-! Gen.30.14 Gen.36.22 Gen.36.29 Num.15.30 | timna reuben lotan | How is the list of passages questioned by the speaker divided?
The discussion of the high-handed act turns to three examples from Genesis. Two concern Timna. With the total fixed, the remaining count is the single line about Reuben. -/
theorem examples (reuben : Nat) : 2 + reuben = 3 ↔ reuben = 1 := by
  constructor
  · omega
  · exact (TimnaAndTheMockedVerses.textualCase 2 reuben).2 rfl

/-! Num.18.15 |  | Which animal identifies the special case in Rabbi Yosei’s reading?
The reading compares the repeated language about redemption with the line about a donkey. Within the animals considered here, the requirement under this reading identifies the donkey. -/
theorem firstborn (donkey : Bool) :
    DonkeyFirstbornNotHorsesOrCamels.mustRedeem donkey true = true ↔ donkey = true := by
  obtain ⟨no,yes⟩ := (DonkeyFirstbornNotHorsesOrCamels.textualCase true).2
  cases donkey
  · rw [no]
  · rw [yes]

/-! Num.18.15 |  | Does setting aside redemption money complete the obligation?
Distinguish the moment of separation from delivery. For either value of the first condition the imported result depends on whether the priest received the money. -/
theorem payment (reserved delivered : Bool) :
    ResponsibilityForRedemptionMoney.obligationDone reserved delivered = true ↔ delivered = true := by
  cases delivered
  · rw [(ResponsibilityForRedemptionMoney.textualCase reserved).2]
  · rw [(ResponsibilityForRedemptionMoney.consequence reserved).2]

/-! Num.18.15 |  | Does a shared rule of responsibility settle a separate question about benefit?
The discussion separates liability and benefit in comparing two redemption cases. Once the responsibility coordinate is shared, equality of the full descriptions still requires agreement on benefit. -/
theorem transfer (liability x y : Bool) :
    YosefAndAbayeSeparateTwoFeaturesOfRedemption.transferred liability x = YosefAndAbayeSeparateTwoFeaturesOfRedemption.transferred liability y ↔ x = y := by
  have h := (YosefAndAbayeSeparateTwoFeaturesOfRedemption.textualCase liability x y).2
  exact Classical.not_not.symm.trans ((not_congr h).trans Classical.not_not)

/-! Num.30.14 |  | Can a later discomfort distinguish the rule for a vow from the rule for a fast?
The discussion considers the example of going without bathing. The vow test can include delayed discomfort while the fast test asks about the present. The two diverge precisely when the effect comes only later. -/
theorem delay (now later : Bool) :
    BathingAndAffliction.afflictionForVow now later ≠ BathingAndAffliction.afflictionForFast now ↔ now = false ∧ later = true := by
  cases later
  · cases now <;> decide
  · rw [(BathingAndAffliction.consequence now).2]
    cases now <;> decide

/-! Num.30.14 |  | What if only the figs or only the grapes are addressed?
The example treats both fruits as parts of one vow. In the imported reading, upholding one part suffices while annulment needs both. The two tests differ exactly when one part alone is addressed. -/
theorem fruit (figs grapes : Bool) :
    FigsAndGrapesInOneVow.upheld figs grapes ≠ FigsAndGrapesInOneVow.annulled figs grapes ↔ figs ≠ grapes := by
  cases figs
  · cases grapes
    · rw [(FigsAndGrapesInOneVow.consequence false).2.2]
      decide
    · decide
  · rw [(FigsAndGrapesInOneVow.consequence grapes).2.1]
    cases grapes <;> decide

/-! Num.30.14 |  | When can a pronouncement made in advance have effect?
The positions agree that advance ratification fails. Only advance annulment on Rabbi Eliezer’s reading succeeds. Solve for the act and the authority together. -/
theorem advance (ratify eliezer : Bool) :
    NullifyingVowsInAdvance.advanceEffect ratify eliezer = true ↔ ratify = false ∧ eliezer = true := by
  obtain ⟨no,yes,other⟩ := (NullifyingVowsInAdvance.textualCase eliezer).2
  cases ratify
  · cases eliezer
    · rw [other]
      decide
    · rw [yes]
      decide
  · rw [no]
    simp

/-! Num.30.14 |  | Which case distinguishes the two views about a steward?
Both readings recognize the husband’s own act. Delegation to a steward supplies the case where Rabbi Yoshiya and the alternative reading differ. -/
theorem steward (personal : Bool) :
    StewardCannotAnnulHerVows.annuls personal true = StewardCannotAnnulHerVows.annuls personal false ↔ personal = true := by
  cases personal
  · rw [(StewardCannotAnnulHerVows.textualCase true).2.1,(StewardCannotAnnulHerVows.consequence true).2.1]
  · rw [(StewardCannotAnnulHerVows.textualCase true).2.2,(StewardCannotAnnulHerVows.textualCase false).2.2]

/-! Num.4.20 Num.4.7 |  | Which vessels does the comparison identify as sacred?
The discussion uses the list of service vessels to interpret the term in the later verse. Within this test the negative case follows from absence of that service role. -/
theorem vessels (service : Bool) :
    ZealotsAndYoungPriests.sacred service = false ↔ service = false := by
  rw [← Bool.not_eq_true,(ZealotsAndYoungPriests.consequence service).2]

/-! Exo.36.6 Num.5.14 | moses | Which of the two Hebrew verbs is the proclamation in the camp?
Rabbi Meir juxtaposes the private episode in Numbers with the public announcement by Moses in Exodus. Select the second verb from that comparison. The selected string is the form in the proclamation. -/
theorem proclamation (word : String) :
    (PrivateAndProclaimed.comparison Talmud.Catalog.«rabbi-meir» Catalog.moses)[1]? = some word ↔
      word = "ויעבירו" := by
  unfold Catalog.moses
  rw [PrivateAndProclaimed.verbs.1]
  simp [eq_comm]

/-! Num.5.2 Num.5.3 |  | Does the count of camps identify the reading?
The discussion asks how many camps are distinguished by the plural. Rabbi Yehuda counts two and the competing reading counts three. Test whether either view can produce the other’s number. -/
theorem camps (yehuda : Bool) : ThreeCampsForTheImpure.campsFor yehuda = 2 ↔ yehuda = true := by
  cases yehuda
  · exact iff_of_false (fun h => absurd ((ThreeCampsForTheImpure.consequence 2).2 h) (by decide)) (by decide)
  · exact iff_of_true ((ThreeCampsForTheImpure.textualCase _).2 rfl) rfl

/-! Num.6.3 Num.6.4 | nazirites | Why does a vow concerning only one item separate the two readings?
Rabbi Shimon requires the full set. The other reading accepts a single item. The two tests agree precisely when the vow covers the full set in this comparison. -/
theorem items (allItems : Bool) :
    OneNaziriteItemSufficesForTheRabbis.nazirite allItems false = OneNaziriteItemSufficesForTheRabbis.nazirite allItems true ↔ allItems = true := by
  cases allItems
  · rw [(OneNaziriteItemSufficesForTheRabbis.textualCase false).2.1,(OneNaziriteItemSufficesForTheRabbis.textualCase true).2.2.1]
    decide
  · rw [(OneNaziriteItemSufficesForTheRabbis.textualCase false).2.2.2,(OneNaziriteItemSufficesForTheRabbis.textualCase true).2.2.2]

/-! 2Ch.28.23 Pro.29.9 | damascus syria | How can the prediction attributed to Ahaz fail?
Ahaz reasons from the help he attributes to the gods of Damascus to the help he expects for himself. The reading associated with Proverbs separates that prediction from the observed outcome. Failure needs both a positive prediction and an absent result. -/
theorem prediction (premise outcome : Bool) :
    AhazFailedInference.defeated premise true outcome = true ↔
      ¬ (AhazFailedInference.predicted premise true = true → outcome = true) := by
  constructor
  · exact (AhazFailedInference.consequence premise true outcome).2
  · rw [(AhazFailedInference.textualCase premise outcome).2]
    cases premise <;> cases outcome <;> decide

end Bible.VowAgreements

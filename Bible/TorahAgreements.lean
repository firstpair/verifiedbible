import Bible.Catalog
import VerifiedTalmud.BarrelOfHoneyAndTheSnake
import VerifiedTalmud.TwoSourcesForInvitation
import VerifiedTalmud.PharaohAndTheThreeStagesOfTheDecree
import VerifiedTalmud.ProudManNotAcceptedAtHome
import VerifiedTalmud.BlessingTheNewMoon
import VerifiedTalmud.EsauFieldAndIshmaelRepentance
import VerifiedTalmud.AdulterersWhoseSinReachesTheFish
import VerifiedTalmud.DryLandAndTheBoilingFlood
import VerifiedTalmud.HeadOfAStillbirth
import VerifiedTalmud.EyesDimmedAndWitnessesWithin

namespace Bible.TorahAgreements
open Talmud

/-! Gen.7.22 |  | Does “on dry land” include the fish?
The discussion contrasts Hosea’s list of offenses with the flood narrative. Its model extends a decree to fish for the listed offenses while excluding the flood generation. The dry-land qualification does real work in this reading. -/
theorem fish (listed flood : Bool) :
    AdulterersWhoseSinReachesTheFish.decreeReachesFish listed flood = true ↔
    listed = true ∧ flood = false := by
  cases flood
  · rw [(AdulterersWhoseSinReachesTheFish.textualCase listed).2]
    simp
  · rw [(AdulterersWhoseSinReachesTheFish.consequence listed).2]
    simp

/-! Gen.7.22 |  | Does the reported loss of life imply that the land was inundated?
The two readings admit either local flooding or heat reaching dry ground. Under the hypothesis of no local flood, the imported model predicts the loss exactly in the second case. This checks the logic of the proposed explanation. -/
theorem dry (heat : Bool) :
    DryLandAndTheBoilingFlood.diedInLand false heat = true ↔ heat = true := by
  cases heat
  · rw [DryLandAndTheBoilingFlood.textualCase.2.2.2]
  · rw [DryLandAndTheBoilingFlood.consequence.2]

/-! Gen.7.22 |  | Which words in the flood account enter the discussion of firstborn status?
The discussion uses the phrase about the breath of life. In Shmuel’s legal model, once the first head has emerged the remaining condition for exemption of the following birth is viability. The model records the reading of this phrase in Bekhorot. -/
theorem breath (viable : Bool) :
    HeadOfAStillbirth.exemptsFollowing true viable = true ↔ viable = true := by
  rw [(HeadOfAStillbirth.consequence viable).2]

/-! Gen.8.21 |  | How many witnesses does the argument about the inner inclination invoke?
The discussion first cites the inclination of the heart, then asks who could testify. Compare the soul and the two accompanying angels as alternative answers. In these two cases the count identifies which answer is being given. -/
theorem witnesses (angels : Bool) :
    EyesDimmedAndWitnessesWithin.witnessesWithin angels (!angels) = 2 ↔ angels = true := by
  obtain ⟨two,one⟩ := EyesDimmedAndWitnessesWithin.consequence.2
  cases angels
  · change EyesDimmedAndWitnessesWithin.witnessesWithin false true = 2 ↔ false = true
    rw [one]
    decide
  · change EyesDimmedAndWitnessesWithin.witnessesWithin true false = 2 ↔ true = true
    rw [two]
    decide

/-! Exo.1.22 | pharaoh-h6547i nile | Why do two distinct transition words introduce three stages?
The account in Sotah repeats a marker while explaining the widening scope of Pharaoh’s decree at the river. Counting occurrences gives three stages. Counting distinct markers drops exactly one. -/
theorem stages (omitted : Nat) :
    PharaohAndTheThreeStagesOfTheDecree.stages.eraseDups.length + omitted =
    PharaohAndTheThreeStagesOfTheDecree.stages.length ↔ omitted = 1 := by
  obtain ⟨all,distinct,_⟩ := PharaohAndTheThreeStagesOfTheDecree.textualCase.2
  rw [all,distinct]
  omega

/-! Exo.15.2 |  | How does the demonstrative at the sea reappear in the discussion of the moon?
The discussion links “this” in the song to “this month” and credits the comparison to Rabbi Yoḥanan through Rabbi Asi. In the imported attribution map a student and his teacher lead to the same named source. -/
theorem moon (source : Talmud.Person) :
    BlessingTheNewMoon.teacherOf Talmud.Catalog.«rabbi-assi» = source ↔
    BlessingTheNewMoon.teacherOf Talmud.Catalog.«rabbi-yochanan-b-napacha» = source := by
  obtain ⟨student,teacher⟩ := BlessingTheNewMoon.consequence.2
  rw [student,teacher]

/-! Exo.15.2 | esau | What part does “this is my God” play in the five-part reading of Esau?
The interpreter pairs the demonstrative in Esau’s speech with the one in the song and counts a denial among five charges. With one unit for each of the other four, the count reaches five precisely if the disputed reading contributes one. Counting the claims does not establish their historical truth. -/
theorem charges (denial : Nat) :
    (EsauFieldAndIshmaelRepentance.inPassage Bible.Catalog.esau = true ∧
      1 + 1 + denial + 1 + 1 = 5) ↔ denial = 1 := by
  obtain ⟨names,count⟩ := EsauFieldAndIshmaelRepentance.textualCase 1 1 denial 1 1
  constructor
  · rintro ⟨_,total⟩
    omega
  · exact fun h => ⟨names.1,count rfl rfl h rfl rfl⟩

/-! Exo.15.13 |  | How does the song’s holy dwelling enter the example of a scholar’s cloak?
The discussion reads the dwelling as a place of admission and applies the image to a person wearing a scholar’s cloak. Given that outward sign, the model tests the person’s own qualification. -/
theorem dwelling (scholar : Bool) :
    ProudManNotAcceptedAtHome.admitted true scholar = true ↔ scholar = true := by
  rw [(ProudManNotAcceptedAtHome.consequence scholar).2.1]

/-! Deu.3.25 | moses | What does the interpretation of Lebanon contribute to the argument about the city?
The discussion identifies Lebanon with the sanctuary and reads the mighty one in a second verse as a king. Under these interpretive premises, with the siege already given, the imported condition on the city’s surrender reduces to kingship. -/
theorem mountain (king : Bool) :
    BarrelOfHoneyAndTheSnake.handedOver king true = true ↔ king = true :=
  (BarrelOfHoneyAndTheSnake.textualCase king).2

/-! Deu.3.25 | moses | What do the two explanations of the meal blessing have in common?
Both teachings appeal to the good mountain when speaking of Jerusalem. The imported register locates the gloss on the first blessing once in each paragraph. Their combined occurrence count leaves exactly one additional occurrence after the first. -/
theorem blessing (further : Nat) :
    ((TwoSourcesForInvitation.paragraph5.drop 38).take 4 =
       (TwoSourcesForInvitation.paragraph6.drop 32).take 4 ∧
     1 + further = TwoSourcesForInvitation.hits.length) ↔ further = 1 := by
  rw [TwoSourcesForInvitation.textualCase.2.1]
  exact ⟨fun h => Nat.add_left_cancel h.2, fun h => ⟨by decide, by omega⟩⟩

end Bible.TorahAgreements

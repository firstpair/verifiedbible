import VerifiedTalmud.LineageAndPresence
import VerifiedTalmud.ScholarsBuildPeace
import VerifiedTalmud.NoFullLaughterInThisWorld
import VerifiedTalmud.TwentyOneDaysOfThePrince
import VerifiedTalmud.GrandchildrenAndPeace
import VerifiedTalmud.InfantsBeneathTheField
import VerifiedTalmud.VersesForTheMusafBenediction
import VerifiedTalmud.NoSportSinceTheTemple
import VerifiedTalmud.BrainsOnOneStone
import VerifiedTalmud.AdamsDustFromAllTheEarth
import VerifiedTalmud.AdamSpokeAramaic
import VerifiedTalmud.MessiahAndTheStoreOfSouls
import VerifiedTalmud.ReshLakishSandBound
import VerifiedTalmud.DoubleFruitAndDoubleFace
import VerifiedTalmud.VigilanceInEveningAndMorning
import VerifiedTalmud.DonkeySeizedByAGentile
import VerifiedTalmud.LentilsForThePoorOfNobleHabits
import VerifiedTalmud.RainIsLivelihood
import VerifiedTalmud.NoCursingTheHereticAtTheMomentOfAnger
import VerifiedTalmud.YehudaHaNasiAndTheTwoActsOfMercy
import VerifiedTalmud.CountingTheStarsAndTheTeeth
import VerifiedTalmud.PowerAndWrathContrasts
import VerifiedTalmud.BedtimeShemaSayings
import VerifiedTalmud.TenKingshipVerses
import VerifiedTalmud.BabyloniaAndSamariaNeighbors
import VerifiedTalmud.BlossomAndFragrance
import VerifiedTalmud.RecitationOpinions

namespace Bible.FinalPsalmAgreements
open Talmud

/-! Psa.121.4 Jer.31.1 |  | Why does the reading move from tribes to families?
The commentary connects the testimony of the tribes with Jeremiah’s language about families. Its account of the divine presence requires both Israel and the stated lineage condition. -/
theorem tribes (i p : Bool) : LineageAndPresence.rests i p = true ↔ i = true ∧ p = true :=
  (LineageAndPresence.consequence i p).2

/-! Psa.121.7 Psa.121.8 |  | Who builds the peace sought for Jerusalem?
The prayer for peace within the walls is read alongside the wordplay that turns children into builders. This reading identifies the builders with scholars of Torah. -/
theorem builders (s b : Bool) : ScholarsBuildPeace.increasesPeace s b = true ↔ s = true ∧ b = true :=
  (ScholarsBuildPeace.textualCase s b).2

/-! Psa.125.2 |  | When is the mouth filled with laughter?
The reading attends to the word then. In this world the account reserves full laughter for the moment when the nations acknowledge the great things done for Israel. -/
theorem laughter (a : Bool) : NoFullLaughterInThisWorld.laughterPermitted true a = true ↔ a = true := by
  cases a
  · rw [(NoFullLaughterInThisWorld.textualCase true).2.1]
  · rw [(NoFullLaughterInThisWorld.textualCase true).2.2]

/-! Psa.126.2 |  | How long does the prince serve before the appeal about those who rise early?
The narrative places Gabriel’s appeal after a period of twenty-one days. Dividing that period into complete seven-day weeks gives three. -/
theorem weeks (w : Nat) : w * 7 = 21 ↔ w = 3 := by
  refine ⟨(TwentyOneDaysOfThePrince.textualCase 21 w).2 rfl, ?_⟩
  rintro rfl
  rfl

/-! Psa.127.6 |  | Why does peace follow the blessing of grandchildren?
The two readings connect surviving descendants with the absence of two possible disputes. One concerns levirate marriage and the other concerns succession. -/
theorem descendants (d : Bool) : (GrandchildrenAndPeace.levirateArises d = false ∧ GrandchildrenAndPeace.heirsQuarrel d = false) ↔ d = true :=
  (GrandchildrenAndPeace.consequence d).2

/-! Psa.128.3 Ezk.16.7 |  | How can the children reappear after the field is plowed?
The account combines the psalm’s plowing image with Ezekiel’s picture of growth. Once the children have been hidden by the ground, visibility depends on their emergence. -/
theorem field (e : Bool) : InfantsBeneathTheField.visible true e = true ↔ e = true :=
  (InfantsBeneathTheField.consequence e).2

/-! Psa.133.1 |  | When is the song of ascents used for the additional service?
With the additional service fixed, the discussion singles out the Sabbath for the invitation to bless the Lord. -/
theorem ascents (s : Bool) : VersesForTheMusafBenediction.songOfAscents true s = true ↔ s = true := by rw [(VersesForTheMusafBenediction.textualCase s).2]

/-! Psa.136.5 Isa.42.14 Psa.136.1 |  | Does the oath by the rivers of Babylon settle the question of divine laughter?
The speaker vows to remember Jerusalem. The discussion asks whether a verse addresses laughter and whether it applies for all time. The vow of remembrance fails the first test. -/
theorem memory (s t : Bool) : NoSportSinceTheTemple.proved s t = true ↔ s = true ∧ t = true :=
  (NoSportSinceTheTemple.textualCase s t).2

/-! Psa.136.8 |  | How far apart are the two reports attached to the lament over Babylon?
The discussion gives two measurements for the same stone. Keeping both in kav allows a comparison of the reports without combining their quantities. -/
theorem reports (n : Nat) : 9 - 4 = n ↔ n = 5 := by
  rw [((BrainsOnOneStone.consequence 4 9).2 rfl rfl).1,eq_comm]

/-! Psa.138.16 |  | How does the speaker’s unformed body come to represent all lands?
Rabbi Meir connects the eyes that see the unformed body with eyes surveying the whole earth. In his reading the second image supports the claim about the origin of Adam’s dust. -/
theorem dust (e : Bool) : AdamsDustFromAllTheEarth.fromAllLands true e = true ↔ e = true := by rw [(AdamsDustFromAllTheEarth.textualCase e).2]

/-! Psa.138.17 |  | Which language does the discussion attribute to Adam?
Rav Yehuda reports a reading in Rav’s name that treats the psalm’s wording as evidence for Aramaic. The register uses one as the code for that language. -/
theorem language (n : Nat) : AdamSpokeAramaic.languageOf Catalog.«adam» = n ↔ n = 1 := by
  rw [AdamSpokeAramaic.textualCase.2.1,eq_comm]

/-! Psa.138.17 |  | Is an empty store of souls sufficient in the model?
The discussion links the generations shown to Adam with the coming of the son of David. The model keeps the exhaustion of the store separate from all other readiness conditions. -/
theorem souls (e r : Bool) : MessiahAndTheStoreOfSouls.sonOfDavidComes e r = true ↔ e = true ∧ r = true := by
  cases e
  · rw [(MessiahAndTheStoreOfSouls.textualCase r).2.1]; simp
  · rw [(MessiahAndTheStoreOfSouls.textualCase r).2.2]; simp

/-! Psa.138.18 |  | Can the righteous outnumber the sand if the whole people cannot?
The objection tests a literal headcount. If the righteous are a subset and their number exceeds the sand by a positive amount, the whole people must exceed the sand by at least that much. -/
theorem sand (j p s k : Nat) (sub : j ≤ p) (pos : 0 < k) (excess : j = s + k) : ¬ ReshLakishSandBound.figurativeBound j p s ↔ p - s ≥ k := by
  have h := (ReshLakishSandBound.consequence j p s k).2 sub pos excess
  exact ⟨fun _ => h.1, fun _ => h.2⟩

/-! Psa.138.5 |  | How does the reading count front and back?
The interpretation counts the two directions named in the psalm separately. Each contributes one to the reading of a double face. -/
theorem faces (n : Nat) : 1 + 1 = n ↔ n = 2 := by
  rw [(DoubleFruitAndDoubleFace.consequence 1 1).2 rfl rfl,eq_comm]

/-! Psa.140.2 |  | What happens when the second time of prayer changes?
The verse about the evening offering enters a comparison of prayer times. Keeping the afternoon fixed, either evening or morning adds one more occasion for vigilance. -/
theorem prayer (n : Nat) : VigilanceInEveningAndMorning.guarded true true false = n ↔ VigilanceInEveningAndMorning.guarded true false true = n := by
  rw [VigilanceInEveningAndMorning.textualCase.2,VigilanceInEveningAndMorning.consequence.2]

/-! Psa.143.8 |  | Which facts change the seller’s duty when a donkey is seized?
The discussion of an unreliable claim distinguishes recognition of the animal from seizure of the rider too. Under the first view either circumstance removes the seller’s duty in this model. -/
theorem claim (r s : Bool) : DonkeySeizedByAGentile.mustRescue false r s = true ↔ r = false ∧ s = false := by
  cases r
  · cases s
    · rw [(DonkeySeizedByAGentile.textualCase false false).2.1]; decide
    · rw [(DonkeySeizedByAGentile.textualCase false true).2.2.2]; decide
  · rw [(DonkeySeizedByAGentile.textualCase true s).2.2.1]; simp

/-! Psa.144.15 |  | Why does the discussion emphasize food in its season?
The account of a poor man accustomed to rich food asks what provision fits his need. The result describes the outcome of this particular story. -/
theorem food (p : Bool) : LentilsForThePoorOfNobleHabits.survives true p = true ↔ p = false := by
  cases p
  · rw [(LentilsForThePoorOfNobleHabits.consequence true).2]; decide
  · rw [LentilsForThePoorOfNobleHabits.textualCase.2]; decide

/-! Psa.144.16 Ezk.37.13 Psa.146.8 |  | Should livelihood be counted separately from rain?
Rabbi Yohanan lists rain, childbirth and resurrection. Another count adds livelihood. The open hand in the psalm describes provision, and the later song about rain and grass illustrates why rain can already stand for livelihood. -/
theorem keys (a : Bool) : RainIsLivelihood.keys 3 a = 4 ↔ a = true := by
  cases a
  · rw [(RainIsLivelihood.consequence 3).2]; decide
  · rw [(RainIsLivelihood.textualCase 3).2 rfl]; decide

/-! Psa.144.9 Pro.17.26 |  | How does mercy constrain a wish for punishment?
The psalm’s mercy over all works is read alongside the warning in Proverbs. The model singles out causing the punishment of another person. -/
theorem mercy (c o : Bool) : NoCursingTheHereticAtTheMomentOfAnger.causingPunishmentWrong c o = true ↔ c = true ∧ o = true :=
  (NoCursingTheHereticAtTheMomentOfAnger.textualCase c o).2

/-! Psa.144.9 |  | What contrast joins the two stories of Rabbi Yehuda HaNasi?
One episode lacks compassion and the other shows it. In the binary account the corresponding onset and cessation of suffering determine a unique reversal. This represents only the two reported episodes. -/
theorem compassion (f : Bool → Bool) : YehudaHaNasiAndTheTwoActsOfMercy.sequenceFits f ↔ f = Bool.not :=
  (YehudaHaNasiAndTheTwoActsOfMercy.textualCase f).2

/-! Psa.146.4 |  | What defeats the proposed human count of the stars?
The discussion contrasts the divine count with two obstacles for an observer. In this analogy either motion or concealment prevents a count. -/
theorem stars (r h : Bool) : CountingTheStarsAndTheTeeth.countable r h = true ↔ r = false ∧ h = false := by
  cases r
  · cases h
    · rw [CountingTheStarsAndTheTeeth.consequence.2.2]; decide
    · rw [CountingTheStarsAndTheTeeth.consequence.2.1]; decide
  · rw [(CountingTheStarsAndTheTeeth.textualCase h).2]; simp

/-! Psa.146.5 |  | When do two descriptions of displayed power differ?
The discussion distinguishes a time of war from a time of peace. Its classification changes exactly when the setting changes. -/
theorem power (a b : Bool) : PowerAndWrathContrasts.showsPower a ≠ PowerAndWrathContrasts.showsPower b ↔ a ≠ b :=
  (PowerAndWrathContrasts.textualCase a b).2

/-! Psa.149.5 Psa.149.6 Job.5.7 Pro.23.5 |  | How does the report preserve alternative attributions?
The songs on the bed and praise in the throat introduce a teaching about reciting the Shema. The attribution gives Mar Zutra or Rav Ashi as alternatives, with exactly one chosen. -/
theorem bedtime (z a : Bool) : BedtimeShemaSayings.said z a = true ↔ (z = true ∧ a = false) ∨ (z = false ∧ a = true) :=
  (BedtimeShemaSayings.textualCase z a).2

/-! Psa.150.3 |  | How does the count of praises compare with the kingship verses?
The trumpet enters a discussion of ten praises corresponding to ten verses of kingship. The alternative sets of ten agree in number even though they draw on different texts. -/
theorem praises (k d m n : Nat) (a : k = 10) (b : d = 10) (c : m = 10) : k = n ↔ m = n := by
  have h := (TenKingshipVerses.consequence k d m).2 a b c
  rw [h.1,h.2]

/-! Psa.150.6 |  | What does the short divine name at the end of the psalm signify here?
The reading associates the two letters of the closing name with the period after the destruction of the Temple. The model contrasts two letters with four. -/
theorem letters (d : Bool) : BabyloniaAndSamariaNeighbors.lettersUsed d = 2 ↔ d = true := by
  cases d
  · rw [BabyloniaAndSamariaNeighbors.textualCase.2.2]; decide
  · rw [BabyloniaAndSamariaNeighbors.textualCase.2.1]; decide

/-! Psa.150.6 |  | Why connect breath with a blessing over fragrance?
The final call to every breathing being is read as praise for enjoyment by the soul. The discussion distinguishes fragrance from bodily nourishment. -/
theorem fragrance (s b : Bool) : BlossomAndFragrance.isFragrance s b = true ↔ s = true ∧ b = false :=
  (BlossomAndFragrance.consequence s b).2

/-! Psa.150.6 |  | Whose ruling does Rava explain with the last line of Psalms?
Rav Huna and Rav Hisda give opposite judgments about reciting the Shema under the circumstances discussed. Rava quotes the final four Hebrew words in support of Rav Huna’s permission. -/
theorem recitation (w : List String) : RecitationOpinions.support Catalog.«rava» Catalog.«rav-huna» = w ∧ (RecitationOpinions.ruling Catalog.«rav-huna»).head? = some "מותר" ↔ w = ["כל","הנשמה","תהלל","יה"] := by
  rw [RecitationOpinions.explanation.1,RecitationOpinions.polarity.2.1]
  simp [eq_comm]

end Bible.FinalPsalmAgreements

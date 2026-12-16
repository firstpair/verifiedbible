import VerifiedTalmud.SaltAndSufferingCovenant
import VerifiedTalmud.LakishAndRavaOnTeachingAnotherChild
import VerifiedTalmud.WithThemLikeOnThem
import VerifiedTalmud.ThreeCondemnedActs
import VerifiedTalmud.DaysAndYearsOfDeath
import VerifiedTalmud.TroublesThatClash
import VerifiedTalmud.HamanEstherMordecaiInTheTorah
import VerifiedTalmud.HiddenFaceDream
import VerifiedTalmud.RavasWifeTheDaughterOfRavChisda
import VerifiedTalmud.TorahWillNotBeForgotten
import VerifiedTalmud.GodOfFaithfulnessAndWithoutIniquity
import VerifiedTalmud.RabbiThreeCitations
import VerifiedTalmud.CommandedByRabbinicLaw
import VerifiedTalmud.HanukkahCommandSource
import VerifiedTalmud.GrapeYieldLowerBound
import VerifiedTalmud.SilverMultipliedAndGoldForBaal
import VerifiedTalmud.PlagueInTheCityGatherYourFeet
import VerifiedTalmud.SighOverTwoHundred
import VerifiedTalmud.FestivalsOrWitnessesReading
import VerifiedTalmud.IWoundAndIHeal
import VerifiedTalmud.RevivalBeforeHealing
import VerifiedTalmud.BuriedInTheLandAsUnderTheAltar
import VerifiedTalmud.TwoVengeances
import VerifiedTalmud.DreamsOfForbiddenUnions
import VerifiedTalmud.MinorsTrustedByTheirSkills
import VerifiedTalmud.TeachingAndInheritance
import VerifiedTalmud.TorahAnInheritanceForUs
import VerifiedTalmud.JudahAndReubenAdmitted
import VerifiedTalmud.JudahReleaseRequirement
import VerifiedTalmud.TeachingInBothWorlds
import VerifiedTalmud.WhyReubenConfessed
import VerifiedTalmud.CowHornShofar
import VerifiedTalmud.SabbathDelightDishes

namespace Bible.SongOfMosesAgreements
open Talmud

/-! Deu.29.1 Lev.2.13 |  | What permits the analogy between salt and suffering?
The discussion connects the two passages through the word covenant. The comparison needs both the shared term and the effect ascribed to salt in the source case. -/
theorem salt (s e : Bool) : SaltAndSufferingCovenant.cleanses s e = true ↔ s = true ∧ e = true :=
  (SaltAndSufferingCovenant.consequence s e).2

/-! Deu.29.9 Gen.12.5 |  | Which comparison about teaching uses a different verb form?
The three comparisons concern teaching another person’s child. The first and last share a singular verb. Removing those two leaves the plural comparison about words of Torah at word position 26, counting from zero. -/
theorem similes (n : Nat) : LakishAndRavaOnTeachingAnotherChild.readings.filter (fun i => !LakishAndRavaOnTeachingAnotherChild.sameVerb.contains i) = [n] ↔ n = 26 := by
  rw [LakishAndRavaOnTeachingAnotherChild.consequence.2]
  simp [eq_comm]

/-! Deu.29.17 |  | Does proximity to an idol settle the status of an object?
The reading treats an object found with the idol like one found on it. In both settings the restriction also depends on whether the object serves as adornment. -/
theorem ornament (o w : Bool) : WithThemLikeOnThem.foundForbidden o w = true ↔ o = true ∧ w = true := by
  obtain ⟨a,b⟩ := (WithThemLikeOnThem.consequence w).2
  cases o
  · simp [a]
  · simp [b]

/-! Deu.29.19 |  | How many examples fall outside the marriage arrangements?
The discussion applies the warning to three acts. Two concern proposed marriages. Removing those two leaves one further example. -/
theorem acts (n : Nat) : 3 - 2 = n ↔ n = 1 := by
  rw [(ThreeCondemnedActs.consequence 3 2).2 rfl rfl,eq_comm]

/-! Deu.31.14 |  | How does the discussion count five days?
The paragraph assigns one day to its first term and two to each of two plural terms. This is the arithmetic behind its reading of the approaching days of Moses. -/
theorem days (n : Nat) : 1 + 2 + 2 = n ↔ n = 5 := by
  rw [(DaysAndYearsOfDeath.textualCase 1 2 2).2 rfl rfl rfl,eq_comm]

/-! Deu.31.17 |  | Which two marks identify the troubles in the discussion?
The interpretation combines the hiding of the divine face with the description of being consumed. Either mark on its own falls short of the paired description. -/
theorem troubles (h d : Bool) : TroublesThatClash.ofThem h d = true ↔ h = true ∧ d = true :=
  (TroublesThatClash.consequence h d).2

/-! Deu.31.18 |  | Where does the discussion hear an echo of Esther’s name?
The repeated Hebrew verb for hiding prompts a play on Esther’s name. The comparison identifies the book containing the allusion, without treating Esther as a character in Moses’ address. -/
theorem esther (book : String) : HamanEstherMordecaiInTheTorah.hintBook Talmud.Catalog.«esther» = book ↔ book = "Deuteronomy" := by
  rw [HamanEstherMordecaiInTheTorah.consequence.2.1,eq_comm]

/-! Deu.31.18 Isa.51.16 |  | Can a message still reach someone when the divine face is hidden?
The first reply leaves communication in a dream open during concealment. The comment on Isaiah offers a separate consolation. The equivalence models only the first reply. -/
theorem dream (d : Bool) : HiddenFaceDream.addressed true d = true ↔ d = true :=
  (HiddenFaceDream.textualCase d).2

/-! Deu.31.21 |  | What leaves hope in the comparison with a servant?
The discussion pictures a servant suffering at a master’s hands. With the trouble already given, the remaining question is whether the master continues to provide food. -/
theorem sustenance (f : Bool) : RavasWifeTheDaughterOfRavChisda.hopeForSlave true f = true ↔ f = true := by
  rw [(RavasWifeTheDaughterOfRavChisda.consequence f).2]

/-! Deu.31.21 |  | Can a ruling be hard to find while the teaching survives?
The discussion reconciles the promise of remembrance with a failure to find a clear ruling in one place. When the teaching is remembered, the scattering of its rulings explains the difficulty. -/
theorem memory (s : Bool) : TorahWillNotBeForgotten.findsClearRuling false s = false ↔ s = true := by
  cases s
  · rw [(TorahWillNotBeForgotten.textualCase false).2.1]
    decide
  · rw [(TorahWillNotBeForgotten.consequence false).2]
    decide

/-! Deu.32.4 |  | How does the discussion treat a small good deed?
One side of the interpretation concerns a person otherwise described as wicked. The account allows a reward here for the minor commandment fulfilled. -/
theorem faithfulness (m : Bool) : GodOfFaithfulnessAndWithoutIniquity.rewardedHere true m = true ↔ m = true := by
  obtain ⟨a,b⟩ := (GodOfFaithfulnessAndWithoutIniquity.consequence true).2
  cases m
  · rw [b]
  · rw [a]

/-! Deu.32.4 |  | Why count three utterances when two quote the same verse?
The first two speakers use the same biblical location. The daughter’s quotation from Jeremiah follows both. The third opening thus comes after the first and before Rabbi’s comment. -/
theorem citations (n : Nat) : RabbiThreeCitations.thirdVerse = n ↔ RabbiThreeCitations.thirdVerse = n ∧ RabbiThreeCitations.firstVerse < n ∧ n < RabbiThreeCitations.commentAt := by
  obtain ⟨a,b,c⟩ := RabbiThreeCitations.textualCase.2
  exact ⟨fun h => h ▸ ⟨rfl,Nat.lt_trans a b,c⟩, And.left⟩

/-! Deu.32.7 |  | What supports the wording of a blessing over a rabbinic practice?
The discussion asks why the speaker may say that the practice was commanded. For a rabbinic duty the response requires a scriptural ground for heeding the Sages. -/
theorem command (h : Bool) : CommandedByRabbinicLaw.maySayCommanded true h = true ↔ h = true :=
  (CommandedByRabbinicLaw.textualCase h).2

/-! Deu.32.7 |  | Do the two accounts agree about a practice without a direct command?
With direct prescription absent, the account of the Hanukkah blessing appeals to the authority of the Sages. Compare the test for a rabbinic practice under that same premise. -/
theorem lights (s : Bool) : HanukkahCommandSource.commanded false s = true ↔ CommandedByRabbinicLaw.maySayCommanded true s = true := by
  exact Iff.trans (by rw [(HanukkahCommandSource.consequence s).2]) (CommandedByRabbinicLaw.textualCase s).2.symm

/-! Deu.32.14 |  | When do two grapes yield exactly sixty jars in the image?
The discussion pictures a yield of at least thirty jars per grape. If two yields add to the lower bound, neither can exceed its individual minimum. The calculation stays within the image. -/
theorem yield (a b : Nat) (ha : 30 ≤ a) (hb : 30 ≤ b) : a+b = 60 ↔ a = 30 ∧ b = 30 := by
  exact ⟨(GrapeYieldLowerBound.consequence a b).2 ha hb,by omega⟩

/-! Deu.32.15 |  | When are both suggested causes of wrongdoing absent?
The account sets the satiety of Jeshurun beside the abundance of gold in Hosea. The model considers those two proposed causes alone. -/
theorem abundance (s g : Bool) : SilverMultipliedAndGoldForBaal.causeOfSin s g = false ↔ s = false ∧ g = false :=
  (SilverMultipliedAndGoldForBaal.textualCase s g).2

/-! Deu.32.25 Isa.26.20 |  | Does daylight change the reading of Isaiah’s chambers?
The second citation extends the discussion of an afflicted city to daytime. Holding the time fixed at day isolates the condition used in the ancient teaching. -/
theorem chambers (a : Bool) : PlagueInTheCityGatherYourFeet.mayGoOut a true = true ↔ a = false := by
  rw [(PlagueInTheCityGatherYourFeet.textualCase a true).2]
  cases a <;> decide

/-! Deu.32.30 1Ki.15.5 |  | Why does the account speak of a shortfall of two hundred?
The discussion compares eight hundred with the thousand in the song. It invokes the exception concerning Uriah in Kings to explain the gap. The arithmetic establishes only its size. -/
theorem difference (n : Nat) : SighOverTwoHundred.shortfall 1000 800 = n ↔ n = 200 := by
  rw [SighOverTwoHundred.textualCase.2,eq_comm]

/-! Deu.32.35 |  | What if the discussion has support for both spellings?
The two spellings lead to different scriptural citations. When both citations are available, either choice has support. The choice alone cannot distinguish them by that test. -/
theorem spelling (t : Bool) : FestivalsOrWitnessesReading.supported true true t = true ↔ FestivalsOrWitnessesReading.supported true true (!t) = true := by
  exact ⟨fun _ => (FestivalsOrWitnessesReading.textualCase (!t)).2,fun _ => (FestivalsOrWitnessesReading.textualCase t).2⟩

/-! Deu.32.39 |  | What joins the person who dies to the person restored to life?
Rava compares the two clauses of the verse. The argument needs one recipient of wounding and healing and an analogy extending that identity to death and life. -/
theorem samePerson (s a : Bool) : IWoundAndIHeal.sameOneRevived s a = true ↔ s = true ∧ a = true := by
  obtain ⟨x,y⟩ := (IWoundAndIHeal.consequence a).2
  cases s
  · simp [y]
  · cases a
    · simp [x]
    · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => IWoundAndIHeal.textualCase.2⟩

/-! Deu.32.39 |  | When must revival occupy the intervening stage?
The discussion places restoration to life before healing. With three strictly ordered stages, a gap of two between the endpoints forces both steps to be consecutive. -/
theorem stages (d r h : Nat) (ordered : RevivalBeforeHealing.stages d r h) : h = d+2 ↔ r = d+1 ∧ h = r+1 :=
  (RevivalBeforeHealing.consequence d r h).2 ordered

/-! Deu.32.43 Exo.20.24 |  | How does the altar of earth enter the reading about burial?
Rav Anan compares the words for earth and land. With the altar of earth as the fixed premise, the analogy applies to burial in the land. -/
theorem earth (a : Bool) : BuriedInTheLandAsUnderTheAltar.atoned a true = true ↔ a = true := by
  rw [(BuriedInTheLandAsUnderTheAltar.textualCase a).2]

/-! Deu.33.2 |  | What remains after one of two mentions is assigned?
The discussion assigns one of two occurrences to a beneficial purpose. Counting each occurrence once leaves exactly one for the other purpose. -/
theorem twoMentions (b : Nat) : 1 + b = 2 ↔ b = 1 := by
  exact ⟨fun h => (TwoVengeances.textualCase 1 b).2 h rfl,fun h => (TwoVengeances.consequence 1 b).2 rfl h⟩

/-! Deu.33.4 Pro.2.3 |  | What distinguishes the two symbolic readings?
The discussion associates one dream image with understanding in Proverbs and another with Torah as an inheritance. The imported table codes the first result as ten and the second as twenty. -/
theorem signs (n : Nat) : DreamsOfForbiddenUnions.dreamSign 1 = n ↔ DreamsOfForbiddenUnions.dreamSign 2 = n + 10 := by
  rw [DreamsOfForbiddenUnions.textualCase.2.1,DreamsOfForbiddenUnions.textualCase.2.2]
  omega

/-! Deu.33.4 |  | What makes a child ready for this part of training?
The passage lists duties alongside the skills a child has learned, including the first verse to teach. In the palm branch example the relevant skill is knowing how to wave it. -/
theorem skills (w : Bool) : MinorsTrustedByTheirSkills.lulavObligation true w = true ↔ w = true := by
  obtain ⟨a,b,_⟩ := (MinorsTrustedByTheirSkills.textualCase w).2
  cases w
  · rw [b]
  · rw [a]

/-! Deu.33.4 |  | Why compare withholding instruction to denying an inheritance?
Rav treats the student as an heir to a specific teaching. In this analogy withholding that teaching deprives the student of a share. -/
theorem heir (t : Bool) : TeachingAndInheritance.denied true t = true ↔ t = false :=
  (TeachingAndInheritance.textualCase t).2

/-! Deu.33.4 |  | How can the list of seven duties retain its count?
The discussion asks whether an additional restriction is already included in a named category. The list stays at seven exactly when no separate item is added. -/
theorem seven (e : Nat) : TorahAnInheritanceForUs.counted 7 e = 7 ↔ e = 0 :=
  (TorahAnInheritanceForUs.consequence e).2

/-! Deu.33.6 Gen.38.26 Job.15.19 |  | What connects Judah’s admission with the blessing of Reuben?
The discussion reads their admissions together and invokes Job on open acknowledgment. When shame does not hold a speaker back, the modeled conclusion depends on admitting the act. -/
theorem admission (a : Bool) : JudahAndReubenAdmitted.inheritsWorldToCome a false = true ↔ a = true := by
  obtain ⟨x,y⟩ := (JudahAndReubenAdmitted.textualCase false).2
  cases a
  · rw [y]
  · rw [x]

/-! Deu.33.6 |  | Where do two proposed rules for a conditional ban disagree?
Rav requires a separate release. A rule allowing fulfillment alone to end the ban differs from his in the case where the condition was fulfilled but no release was given. -/
theorem release (r f : Bool) : (JudahReleaseRequirement.persists true r ∧ ¬ (r = false ∧ f = false)) ↔ r = false ∧ f = true :=
  (JudahReleaseRequirement.consequence r f).2

/-! Deu.33.6 Pro.11.25 |  | What continues from one world to the next?
The interpretation of the blessing alongside Proverbs connects teaching in this life with the privilege of teaching in the world to come. -/
theorem worlds (t : Bool) : TeachingInBothWorlds.teachesThere t = true ↔ t = true :=
  (TeachingInBothWorlds.textualCase t).2

/-! Deu.33.7 |  | Why did Reuben speak when nobody’s life was immediately at stake?
The discussion contrasts Judah’s intervention on Tamar’s behalf with Reuben’s wish to clear his brothers of suspicion. Without the first motive the second supplies the reason to speak. -/
theorem brothers (c : Bool) : WhyReubenConfessed.confessionProper false c = true ↔ c = true :=
  (WhyReubenConfessed.consequence c).2

/-! Deu.33.17 |  | Which horn separates the two opinions about the shofar?
The explanation appeals to the name given to the horn of an ox. In the comparison the two opinions differ only for the cow’s horn. -/
theorem horn (c : Bool) : CowHornShofar.fitFirst c ≠ CowHornShofar.fitYose c ↔ c = true :=
  (CowHornShofar.textualCase c).2

/-! Deu.33.29 Gen.13.17 Gen.26.3 Gen.28.14 |  | How does a small preparation enter the discussion of Sabbath delight?
After comparing the inheritances promised to the patriarchs, the discussion asks what counts as delight. It allows either the named dishes or something small prepared in honor of the Sabbath. -/
theorem delight (f s : Bool) : SabbathDelightDishes.delight f s = false ↔ f = false ∧ s = false :=
  (SabbathDelightDishes.textualCase f s).2

end Bible.SongOfMosesAgreements

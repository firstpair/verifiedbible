import Bible.Catalog
import VerifiedTalmud.HonorFearAndCurseLikeHeavens
import VerifiedTalmud.SinnersAtGehennaGate
import VerifiedTalmud.SaltAndSufferingCovenant
import VerifiedTalmud.HandfulSaltedRemaindersEaten
import VerifiedTalmud.CleaveExclusions
import VerifiedTalmud.DivorceForBurntDishOrAnotherWoman
import VerifiedTalmud.NotBothInLevirateMarriage
import VerifiedTalmud.KnotOfTefillinShown
import VerifiedTalmud.MeirAudibleShema
import VerifiedTalmud.WholeSectionNeedsIntent
import VerifiedTalmud.OneWitnessInference

namespace Bible.MarkAgreements

open Talmud

/-! Mrk.7.10 Mrk.7.11 Mrk.7.12 Mrk.7.13 Exo.20.12 | moses | Can the comparison based on the command to honour be extended to striking?
Mark appeals to the command attributed to Moses in a dispute about provision for parents. The Talmud model asks about a word shared with a command concerning God. Compare honour, act zero, and striking, act three. Only the first can satisfy the test. They give the same result exactly when the shared term is absent. -/
theorem parents (common : Bool) :
    HonorFearAndCurseLikeHeavens.equatedWithGod 0 common = HonorFearAndCurseLikeHeavens.equatedWithGod 3 common ↔ common = false := by
  rw [(HonorFearAndCurseLikeHeavens.textualCase common).2,(HonorFearAndCurseLikeHeavens.consequence common).2]

/-! Mrk.9.43 Mrk.9.45 Mrk.9.47 Isa.66.24 |  | Is the repeated line from Isaias used without distinction in the imported discussion?
The warnings repeat the image of the fire. The cited Gemara distinguishes two classes in reconciling statements about repentance. Within the imported model one class has a negative result for repentance and the other is exempted from the fire. This tests the classification used there and makes no assignment of the people addressed by Mark. -/
theorem fire (ofIsrael : Bool) :
    SinnersAtGehennaGate.repents ofIsrael = false ↔ SinnersAtGehennaGate.fireRules ofIsrael = true := by
  rw [(SinnersAtGehennaGate.textualCase ofIsrael).2]
  cases ofIsrael
  · decide
  · rw [SinnersAtGehennaGate.consequence.2]
    decide

/-! Mrk.9.48 Mrk.9.49 Lev.2.13 |  | What must a comparison based on the salt of the covenant preserve?
Mark moves from fire and salted offerings to the savour of salt. The discussion of Leviticus compares the covenant of salt with suffering. Even if one grants the effect ascribed to salt, the imported inference also needs the common word. Its failure is equivalent to the loss of at least one of these premises. -/
theorem salt (shared effect : Bool) :
    SaltAndSufferingCovenant.cleanses shared effect = false ↔ shared = false ∨ effect = false := by
  have h := (SaltAndSufferingCovenant.consequence shared effect).2
  cases shared <;> cases effect <;> simp_all

/-! Mrk.9.48 Lev.2.13 | aaron | Can the use of a vessel in the salted offering be extended from approach to burning?
For the meal offering the Talmud discussion separates delivering the handful in a service vessel from burning it. The remaining portion is assigned to Aaron and his sons once the handful has been offered. The proof tests both movements and the condition on the remainder. These are details of the offering and give no extra commands to Mark’s listeners. -/
theorem offering (offered : Bool) :
    HandfulSaltedRemaindersEaten.inVessel 0 = true ∧ HandfulSaltedRemaindersEaten.inVessel 1 = false ∧
  HandfulSaltedRemaindersEaten.remainderTo Catalog.aaron offered = true ↔ offered = true := by
  have movement := HandfulSaltedRemaindersEaten.textualCase.2
  have portion : HandfulSaltedRemaindersEaten.remainderTo Catalog.aaron offered = offered := (HandfulSaltedRemaindersEaten.consequence offered).2
  rw [portion]
  exact ⟨fun h => h.2.2,fun h => ⟨movement.1,movement.2,h⟩⟩

/-! Mrk.10.6 Mrk.10.7 Mrk.10.8 Mrk.10.9 Gen.2.24 |  | What does a literal reading of “father” add in the interpretation of Genesis?
Mark quotes leaving father and mother and cleaving to a wife to reason about union. In the imported discussion of exclusions, the literal option repeats what is taken to follow already from cleaving. Testing for redundancy gives the converse of the test for a new teaching. -/
theorem cleave (literal : Bool) : CleaveExclusions.addsTeaching literal = false ↔ literal = true := by
  have h := (CleaveExclusions.consequence literal).2
  cases literal <;> simp_all

/-! Mrk.10.2 Mrk.10.3 Mrk.10.4 Mrk.10.5 Deu.24.1 | moses jesus | Why does the bare mention of a bill of divorce leave the grounds unsettled?
The question put to Jesus recalls the permission attributed to Moses. The imported positions interpret the language in Deuteronomy differently. With the burnt dish as the only circumstance, the first view excludes what the second permits. Under the third view, finding someone more attractive suffices even when the other two circumstances are absent. -/
theorem bill (dish : Bool) :
    DivorceForBurntDishOrAnotherWoman.mayDivorce 0 false dish false ≠ DivorceForBurntDishOrAnotherWoman.mayDivorce 1 false dish false ∧
  DivorceForBurntDishOrAnotherWoman.mayDivorce 2 false dish true = true ↔ dish = true := by
  rw [(DivorceForBurntDishOrAnotherWoman.consequence false dish).2]
  cases dish
  · decide
  · have h := DivorceForBurntDishOrAnotherWoman.textualCase.2
    rw [h.1,h.2.2]
    decide

/-! Mrk.12.18 Mrk.12.19 Mrk.12.20 Mrk.12.21 Mrk.12.22 Mrk.12.23 Deu.25.5 | moses sadducee | How does the case of two possible unions differ from a succession of seven brothers?
Mark’s question concerns seven successive marriages to one woman. The imported reading of the same law presents one brother with two women. When at least one of the two is chosen in that case, permission in the model requires the choices to differ. The two flags describe that single decision, so applying them to different generations of the story would change the question. -/
theorem succession (first second : Bool) :
    ((first = true ∨ second = true) ∧ NotBothInLevirateMarriage.allowed first second = true) ↔ first ≠ second := by
  have h := (NotBothInLevirateMarriage.consequence first second).2
  cases first <;> cases second <;> simp_all

/-! Mrk.12.26 Mrk.12.27 Exo.3.6 | abraham isaac israel moses | Which part of the verse about the bush supplies the actions in the reward comparison?
Mark cites the designation of God by the names of the three patriarchs. The Talmud discussion takes the next part of the verse, where Moses hides his face, fears and refrains from looking. Its three rewards follow from these three actions. The agreement of the two counts does not pair a reward with a patriarch. -/
theorem face (rewards : Nat) :
    let names := [Catalog.abraham,Catalog.isaac,Catalog.israel]
  rewards = names.length ↔ KnotOfTefillinShown.inPassage Catalog.moses = true ∧
  (KnotOfTefillinShown.words.drop 4).take 3 = ["ויסתר","משה","פניו"] ∧ rewards = 3 := by
  have text := KnotOfTefillinShown.textualCase 3 rewards
  constructor
  · intro h
    exact ⟨text.1.2.2.1,text.1.2.2.2.2.1,text.2 rfl h⟩
  · exact fun h => h.2.2

/-! Mrk.12.28 Mrk.12.29 Mrk.12.30 Mrk.12.31 Mrk.12.32 Mrk.12.33 Deu.6.4 Deu.6.5 Deu.6.6 | israel | When do the two tests of hearing and attention in the recited Shema agree?
The answer to the scribe opens with the address to Israel and love with the whole heart. The imported discussion of the words being on the heart compares hearing one’s recitation with giving it attention. For a recitation already uttered, the two tests agree exactly when the two flags agree. This compares emphases and makes no ruling on validity. -/
theorem hear (heard focused : Bool) :
    MeirAudibleShema.testFor Talmud.Catalog.«rabbi-elazar-b-azaryah» heard focused = MeirAudibleShema.testFor Talmud.Catalog.«rabbi-meir» heard focused ↔ heard = focused := by
  have diff := (MeirAudibleShema.textualCase heard focused).2
  exact ⟨fun h => Classical.byContradiction (fun k => diff.mpr k h),fun h => Classical.byContradiction (fun k => diff.mp k h)⟩

/-! Mrk.12.29 Mrk.12.30 Deu.6.4 Deu.6.5 Deu.6.6 | israel | Where do the two readings of the scope of attention part company?
The address to Israel and the command to love are successive verses in Deuteronomy. On the whole-section reading attention applies to both. Restricting it to the opening verse makes a difference precisely outside that verse. This is a question about recitation, distinct from ranking the commandments in Mark. -/
theorem scope (inOpening : Bool) :
    WholeSectionNeedsIntent.needsIntent false inOpening ≠ WholeSectionNeedsIntent.needsIntent true inOpening ↔ inOpening = false := by
  rw [(WholeSectionNeedsIntent.textualCase inOpening).2]
  cases inOpening <;> decide

/-! Mrk.14.55 Mrk.14.56 Mrk.14.57 Mrk.14.58 Mrk.14.59 Deu.19.15 |  | Does meeting a numerical witness threshold remove the problem of inconsistent testimony?
Mark describes numerous witnesses whose reports fail to agree. The imported analogy carries over the count of two from the verse on testimony. Holding that count fixed meets the numerical threshold. A test requiring both plurality and agreement therefore reduces to agreement alone. The example compares conditions and does not identify the two legal proceedings. -/
theorem agreement (count : Nat)
    (same : count = 2)
    (agree : Prop) : 1 < count ∧ agree ↔ agree := by
  exact and_iff_right ((OneWitnessInference.consequence 2 count).2 rfl same)

end Bible.MarkAgreements

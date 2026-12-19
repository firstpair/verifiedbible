import Bible.Catalog
import VerifiedTalmud.ShewbreadForDavid
import VerifiedTalmud.RepentanceTearsTheDecree
import VerifiedTalmud.OneWitnessInference
import VerifiedTalmud.DivorceForBurntDishOrAnotherWoman
import VerifiedTalmud.TogetherAndBrothersInLevirateMarriage
import VerifiedTalmud.HonorFearAndCurseLikeHeavens
import VerifiedTalmud.GivingMeansMoneyForInjury
import VerifiedTalmud.TwoPlannedOneCreated
import VerifiedTalmud.BloodlettingForAFather
import VerifiedTalmud.EstherInTheHouseOfIdols

namespace Bible.MatthewAgreements

open Talmud

/-! Mat.5.38 Mat.5.39 Mat.5.40 Lev.24.19 Lev.24.20 |  | Which features does the imported compensation reading require for the rule quoted before the examples of cheek and cloak?
Matthew quotes eye for eye and tooth for tooth before discussing the hearer’s response to injury. On Leviticus the school of Rabbi Yishmael construes the language of giving as money in the redundant clause. The test below varies those two textual features. It addresses the measure of compensation, leaving the subsequent response a separate question. -/
theorem injury (giving extra : Bool) :
    GivingMeansMoneyForInjury.isMoney giving extra = true ↔ giving = true ∧ extra = true := by
  cases giving
  · rw [(GivingMeansMoneyForInjury.textualCase extra).2.2]
    simp
  · cases extra
    · rw [(GivingMeansMoneyForInjury.consequence true).2.2.2]
      decide
    · exact iff_of_true (GivingMeansMoneyForInjury.textualCase true).2.1 ⟨rfl,rfl⟩

/-! Mat.12.3 Mat.12.4 1Sa.21.4 1Sa.21.5 1Sa.21.6 | david | In the cited case of David, is removal from the table the only condition in the Talmud model?
Matthew recalls David and his hungry companions. Samuel specifies loaves removed from before the Lord. The imported argument allows these and also records David’s request for loaves placed that day. The second flag is material exactly when the first is absent. This is a model of the particular request and supplies no general permission to take sacred bread. -/
theorem davidBread (removed today : Bool) :
    ShewbreadForDavid.mayGive removed today = true ↔ removed = true ∨ today = true := by
  cases removed
  · cases today
    · decide
    · exact iff_of_true ShewbreadForDavid.consequence.2 (.inr rfl)
  · exact iff_of_true (ShewbreadForDavid.textualCase today).2 (.inl rfl)

/-! Mat.13.14 Mat.13.15 Isa.6.10 | isaiah | Does the reading of healing in Isaiah require that repentance precede a sentence?
Matthew quotes Isaias on hearing, understanding, turning and being healed. The imported discussion of the same clause takes a sentence already passed as something needing healing. Its result about repentance holds on either side of the sentence. This equivalence tests that timing question within the imported model. -/
theorem healing (repents beforeSentence : Bool) :
    RepentanceTearsTheDecree.decreeTorn repents beforeSentence = true ↔ repents = true := by
  cases repents
  · exact Iff.rfl
  · exact iff_of_true (RepentanceTearsTheDecree.textualCase beforeSentence).2 rfl

/-! Mat.15.3 Mat.15.4 Mat.15.5 Mat.15.6 Exo.20.12 |  | Which comparison about parents depends on the shared wording of the commandment?
The dispute concerns honouring parents and withholding help. The imported comparison of Exodus with commands concerning God follows the shared verb for honour, numbered zero. Striking, numbered three, is excluded by the same model. Pairing the two tests isolates what the shared wording contributes. -/
theorem honour (sameWord : Bool) :
    HonorFearAndCurseLikeHeavens.equatedWithGod 0 sameWord = true ∧ HonorFearAndCurseLikeHeavens.equatedWithGod 3 sameWord = false ↔ sameWord = true := by
  rw [(HonorFearAndCurseLikeHeavens.textualCase sameWord).2,(HonorFearAndCurseLikeHeavens.consequence sameWord).2]
  simp

/-! Mat.18.15 Mat.18.16 Deu.19.15 |  | When does the second stage of the rebuke reach the witness count in Deuteronomy?
Start with the one who went alone. Adding one or two gives two or three. The imported analogy transfers the lower count of two from the witness verse, thereby excluding one. Use that inference for the lower case and retain the upper bound from the Gospel instruction. No ruling about the separate dispute in the imported paragraph is assumed. -/
theorem witnesses (companions : Nat) :
    companions = 1 ∨ companions = 2 ↔ 1 < 1 + companions ∧ 1 + companions ≤ 3 := by
  constructor
  · rintro (h | h)
    · exact ⟨(OneWitnessInference.consequence 2 (1 + companions)).2 rfl (by omega),by omega⟩
    · omega
  · omega

/-! Mat.19.4 Mat.19.5 Mat.19.6 Gen.1.27 Gen.2.24 |  | Do all references to two and one count the same thing?
Matthew puts creation beside the joining of two as one flesh. The imported discussion of Genesis distinguishes two in the plan from one in the act. For its two possible counts the difference from the act is one precisely on the plan reading. The arithmetic comparison keeps creation and marriage as separate subjects. -/
theorem counts (plan act count : Nat)
    (two : plan = 2)
    (one : act = 1)
    (scope : count = plan ∨ count = act) : count - act = 1 ↔ count = 2 := by
  have gap := (TwoPlannedOneCreated.textualCase plan act).2 two one
  have choice := (TwoPlannedOneCreated.consequence plan act count).2 two one scope
  constructor
  · intro h
    exact choice.mpr (by omega)
  · intro h
    exact (show count = plan by omega).symm ▸ gap

/-! Mat.5.31 Mat.5.32 Mat.19.7 Mat.19.8 Mat.19.9 Deu.24.1 | moses | Does mentioning a certificate determine which grounds are accepted?
Matthew distinguishes the question about Moses’ certificate from the answer about grounds. For the verse in Deuteronomy, the imported dispute tests a burnt dish alone. Beit Shammai excludes it, Beit Hillel accepts it and the third view also accepts it. This compares the scope of the three views without identifying the Gospel with a school. -/
theorem certificate (view : Nat)
    (school : view ≤ 2) :
    DivorceForBurntDishOrAnotherWoman.mayDivorce view false true false = true ↔ view ≠ 0 := by
  have casesOf := DivorceForBurntDishOrAnotherWoman.textualCase.2
  have options : view = 0 ∨ view = 1 ∨ view = 2 := by omega
  rcases options with h | h | h <;> subst view
  · rw [casesOf.1]
    decide
  · exact iff_of_true casesOf.2.2 (by decide)
  · decide

/-! Mat.22.23 Mat.22.24 Mat.22.25 Mat.22.26 Mat.22.27 Mat.22.28 Deu.25.5 | sadducee moses | What additional facts about each brother would the imported reading ask for?
The Sadducees’ example invokes Moses and seven brothers. For Deuteronomy, the imported interpretation tests coexistence and a common father. With childlessness already assumed, failure of either test blocks this model’s preliminary condition. Counting seven men by itself does not evaluate either test. -/
theorem brothers (together commonFather : Bool) :
    TogetherAndBrothersInLevirateMarriage.leviratePossible together commonFather = false ↔ together = false ∨ commonFather = false := by
  cases together
  · exact iff_of_true (TogetherAndBrothersInLevirateMarriage.textualCase commonFather).2 (.inl rfl)
  · cases commonFather
    · exact iff_of_true (TogetherAndBrothersInLevirateMarriage.consequence true).2 (.inr rfl)
    · decide

/-! Mat.22.39 Lev.19.18 |  | How can the command of neighbour love figure in an argument about a wound?
Matthew names the command from Leviticus as the second great commandment. In the imported application to care for a father, Rav Mattana invokes that command. Within the model of a wound, the purpose of healing changes liability. It is this specific distinction that the equivalence records. -/
theorem neighbour (healing : Bool) : BloodlettingForAFather.liable true healing = false ↔ healing = true := by
  cases healing
  · rw [BloodlettingForAFather.consequence.2.2]
    decide
  · exact iff_of_true (BloodlettingForAFather.textualCase true).2 rfl

/-! Mat.27.46 Psa.21.2 | jesus esther | Where does the cited cry end and the interpretation in Megillah begin?
Matthew gives the cry of Jesus as Eli, Eli, lamma sabacthani and supplies its meaning. The same question opens the Douay verse in Psalm 21, Hebrew 22:2. Rabbi Levi’s account applies the psalm to Esther. At zero-based offset 18 the imported paragraph gives four Hebrew words. The next nine words begin the separate questions attributed to Esther. The boundary keeps that interpretation distinct from the quotation. -/
theorem cry (boundary : Nat) :
    let words := EstherInTheHouseOfIdols.words
  let cry := ["אלי","אלי","למה","עזבתני"]
  boundary = 22 ↔ boundary = 18 + cry.length ∧ (words.drop 18).take cry.length = cry ∧
  (words.drop boundary).take 9 = ["שמא","אתה","דן","על","שוגג","כמזיד","ועל","אונס","כרצון"] := by
  constructor
  · intro h
    subst boundary
    exact ⟨rfl,by decide,EstherInTheHouseOfIdols.textualCase.1.2⟩
  · exact fun h => h.1

end Bible.MatthewAgreements

import VerifiedTalmud.DanielFourWithoutBlemish
import VerifiedTalmud.GabrielPleadsForDaniel
import VerifiedTalmud.TwentyOneDaysOfThePrince
import VerifiedTalmud.LimbsCommonToAll
import VerifiedTalmud.LeviInTheVillagesHalitza
import VerifiedTalmud.DanielSawTheVisionAlone
import VerifiedTalmud.TwoIdolsInTheSanctuary
import VerifiedTalmud.TeachingInBothWorlds
import VerifiedTalmud.EliezerAndTheOrderOfTheTwoProofTexts
import VerifiedTalmud.DreamsFromTheHeartsThoughts
import VerifiedTalmud.PharaohOfMosesDays
import VerifiedTalmud.AdviceToAWickedKing
import VerifiedTalmud.MeritSuspendsThreeNineTwelve
import VerifiedTalmud.NebuchadnezzarOnAMaleLion
import VerifiedTalmud.ShegalAndTheWine
import VerifiedTalmud.CrownOfTorahUse
import VerifiedTalmud.KingsLeftOffTheList
import VerifiedTalmud.LionBearAndWickedRulerOverPurim

namespace Bible.DanielAgreements
open Talmud

/-! Dan.1.4 Dan.1.6 Dan.1.7 | daniel hananiah mishael azariah | How many companions does the count of four imply?
The discussion applies the description of the chosen youths to Daniel and three companions. With Daniel counted once, the companion count and the total determine each other. -/
theorem company (companions : Nat) : 1 + companions = 4 ↔ companions = 3 := by
  exact ⟨fun h => by omega, (DanielFourWithoutBlemish.textualCase 1 companions).2 rfl⟩

/-! Dan.2.28 Dan.2.29 Dan.2.30 | daniel nebuchadnezzar | What is the role of waking thoughts in the reading of the dream?
The discussion cites the thoughts of the king’s heart. Its rule requires both a waking thought and the absence of the condition that nobody imagines such a thing. -/
theorem thoughts (thought unimaginable : Bool) :
    DreamsFromTheHeartsThoughts.shown thought unimaginable = true ↔
    thought = true ∧ unimaginable = false := by
  obtain ⟨blocked,ordinary⟩ := (DreamsFromTheHeartsThoughts.consequence thought).2
  cases unimaginable
  · simp only [ordinary, and_true]
  · rw [blocked]; simp

/-! Dan.4.14 | nebuchadnezzar pharaoh | How is the citation about the lowliest ruler used in the discussion of Pharaoh?
The commentary applies Daniel’s description to a ruler from another narrative. In its conventional measures the aggregate of three cubits and a span is twenty-one handbreadths. This is a calculation within the commentary, not a historical measurement. -/
theorem height (count : Nat) : count = PharaohOfMosesDays.height 6 3 ↔ count = 21 := by
  rw [PharaohOfMosesDays.textualCase.2]

/-! Dan.4.24 | daniel nebuchadnezzar | Which exceptions does the discussion allow when giving counsel?
The imported discussion starts with Daniel’s advice to Nebuchadnezzar. Its later rule allows either of two exceptions. This checks the disjunction separately from the narrative fact that Daniel gave advice. -/
theorem advice (a b : Bool) : AdviceToAWickedKing.mayAdvise a b = true ↔ a = true ∨ b = true := by
  obtain ⟨x,y,z⟩ := (AdviceToAWickedKing.consequence b).2
  cases a
  · cases b
    · rw [z]; simp
    · rw [y]; simp
  · rw [x]; simp

/-! Dan.4.24 Dan.4.25 Dan.4.26 Dan.4.27 | daniel nebuchadnezzar | Which duration in the teaching matches the twelve months in Daniel?
The passage supplies a twelve-month interval. Of the three durations recorded in the discussion only the third is that long. This correspondence alone establishes no cause for the delay. -/
theorem delay (months : Nat) :
    MeritSuspendsThreeNineTwelve.months Catalog.«rabbi-yishmael-b-elisha» = some months ↔
    months = 12 := by
  rw [MeritSuspendsThreeNineTwelve.textualCase.2.2.2]; simp [eq_comm]

/-! Dan.4.33 | nebuchadnezzar | What is the count in the commentary on the king’s restored greatness?
The commentator illustrates the added greatness by a lion and a serpent. With one lion the illustrated total of two requires exactly one serpent. The two creatures belong to the elaboration. -/
theorem beasts (serpents : Nat) : NebuchadnezzarOnAMaleLion.beastsRidden 1 serpents = 2 ↔ serpents = 1 := by
  refine ⟨?_, (NebuchadnezzarOnAMaleLion.textualCase 1 serpents).2 rfl⟩
  unfold NebuchadnezzarOnAMaleLion.beastsRidden; omega

/-! Dan.5.23 | belshazzar | What makes the proposed reading of shegal consistent with drinking wine?
The discussion tests an alternative meaning against the report that the drinkers drank wine. Fix that proposed animal reading. The imported objection then depends on the absence of training. -/
theorem wine (trained : Bool) : ShegalAndTheWine.consistent true trained = false ↔ trained = false := by
  rw [(ShegalAndTheWine.textualCase true trained).2]; simp

/-! Dan.5.30 | belshazzar | Which authority is named in the discussion that cites the king’s death?
The quoted verse occurs within an argument about using holy things. Check the first attribution in the imported chain. This is a claim about the transmitters of the interpretation. -/
theorem report (p : Talmud.Person) : CrownOfTorahUse.source Catalog.«rabbi-abahu» = some p ↔
    p = Catalog.«rabbi-hanina-b-gamliel» := by
  rw [CrownOfTorahUse.textualCase.2]; simp [eq_comm]

/-! Dan.6.1 Dan.6.25 Est.1.1 | darius-h1867i ahasuerus | Why does an address to all peoples leave a numerical question about Darius?
The discussion compares the 120 governors of Daniel with the 127 provinces of Esther. Under its one-governor-per-province assumption, seven fewer than 127 determines 120. A universal salutation by itself would not establish the count. -/
theorem governors (held : Nat) : 127 - held = 7 ↔ held = 120 := by
  exact ⟨fun h => by omega, (KingsLeftOffTheList.consequence 127 held).2 rfl⟩

/-! Dan.7.5 | daniel | How many features does the discussion draw from the bear image?
The sea vision supplies the bear. The commentary enumerates four comparisons. With the first three counted once each, its total of four is equivalent to a single final comparison. -/
theorem bear (last : Nat) : LionBearAndWickedRulerOverPurim.bearTraits 1 1 1 last = 4 ↔ last = 1 := by
  refine ⟨?_, (LionBearAndWickedRulerOverPurim.textualCase 1 1 1 last).2 rfl rfl rfl⟩
  unfold LionBearAndWickedRulerOverPurim.bearTraits; omega

/-! Dan.10.7 | daniel | How does seeing the vision differ from being present?
The companions react to the event without seeing what Daniel saw. Restrict the imported test to Daniel and the companions treated as prophets in the discussion. Seeing is assigned to Daniel alone. -/
theorem alone (companion : Bool) : DanielSawTheVisionAlone.sawVision true companion = true ↔ companion = false := by
  obtain ⟨yes,no⟩ := (DanielSawTheVisionAlone.textualCase true).2
  cases companion
  · rw [yes] <;> simp
  · rw [no] <;> simp

/-! Dan.10.12 Dan.10.20 | daniel gabriel | How does the discussion connect Gabriel’s plea to Daniel’s words?
The commentary attributes the speech to Gabriel and requires both pleading and citing the words. Given the plea, the remaining requirement is precisely the citation. The attribution belongs to the discussion. -/
theorem plea (cites : Bool) : GabrielPleadsForDaniel.admitted true cites = true ↔ cites = true := by
  rw [(GabrielPleadsForDaniel.textualCase true cites).2]; simp

/-! Dan.10.2 Dan.10.13 | michael daniel | When do the three weeks and the twenty-one days have equal duration?
At seven days per week the reported delay determines the same duration as the mourning. Equal lengths do not establish equal starting dates. -/
theorem weeks (weeks : Nat) : weeks * 7 = 21 ↔ weeks = 3 := by
  exact ⟨(TwentyOneDaysOfThePrince.textualCase 21 weeks).2 rfl, fun h => by omega⟩

/-! Dan.10.16 | daniel | What is being tested when the discussion quotes Daniel’s description of pain?
The discussion tests whether a word for pain establishes the presence of a particular limb. Its rule concerns a feature common to everyone. Under that rule exclusion corresponds to failure of the commonality condition. No anatomical conclusion follows from Daniel’s words alone. -/
theorem term (common : Bool) : LimbsCommonToAll.tent common ≠ true ↔ common ≠ true := by
  exact not_congr (LimbsCommonToAll.textualCase common).2

open LeviInTheVillagesHalitza

/-! Dan.10.21 | daniel | Which words distinguish Levi’s question from the legal answer that follows?
Daniel supplies the phrase about the writing of truth. The answer to the separate legal difficulties asks twice what is written. Compare the two excerpts at their different positions in the imported text. The quotation itself supplies no legal ruling. -/
theorem written (question answer : List String) : (question = (paragraph9.drop 20).take 2 ∧
    answer = (LeviInTheVillagesHalitza.words.drop 63).take 8) ↔
    question = ["בכתב", "אמת"] ∧ answer = ["מי", "כתיב", "וחלצה", "ביד", "ומי", "כתיב", "וירקה", "רוק"] := by
  have h : (paragraph9.drop 20).take 2 = ["בכתב", "אמת"] := by decide
  rw [h, (LeviInTheVillagesHalitza.consequence false).1.2]

/-! Dan.9.27 Dan.12.11 | daniel | How does including the plural expression affect the count?
The commentary compares singular and plural expressions. Keeping the singular citation fixed, including the plural changes the count from one to two. -/
theorem desolation (plural : Bool) : TwoIdolsInTheSanctuary.idols true plural = 2 ↔ plural = true := by
  cases plural
  · rw [TwoIdolsInTheSanctuary.textualCase.2] <;> simp
  · rw [TwoIdolsInTheSanctuary.consequence.2.1] <;> simp

/-! Dan.12.2 Dan.12.3 | daniel | How does the discussion connect teaching in the two worlds?
The interpretation links the resurrection passage with teaching. The imported rule transfers the teaching predicate in both directions. Its negative form follows by negating the equivalence. -/
theorem worlds (here : Bool) : TeachingInBothWorlds.teachesThere here ≠ true ↔ here ≠ true := by
  exact not_congr (TeachingInBothWorlds.textualCase here).2

/-! Dan.12.5 Dan.12.6 Dan.12.7 | daniel | How many parallel openings occur in the debate quoting the man over the river?
The discussion uses the oath in a sequence of responses. The imported search identifies two opening positions. Test the exact number without interpreting the oath as a calendar date. -/
theorem turns (count : Nat) : EliezerAndTheOrderOfTheTwoProofTexts.turns.length = count ↔ count = 2 := by
  rw [EliezerAndTheOrderOfTheTwoProofTexts.textualCase.2.1]; simp [eq_comm]

end Bible.DanielAgreements

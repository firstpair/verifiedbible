import Bible.Catalog
import VerifiedTalmud.BlessingBeforeAndAfter
import VerifiedTalmud.ComfortingOnTheSecondDay
import VerifiedTalmud.PresenceExiledWithIsrael
import VerifiedTalmud.RainForOneSustenanceForMany
import VerifiedTalmud.ResurrectionFromTorahProphetsWritings

namespace Bible.BlessingsAndReturn

open Talmud

/-! Deu.32.3 Deu.8.10 |  | Which way round do the two explicit blessings go?
Berakhot 21a reads the invocation before Torah study and the blessing after a meal as the two explicit cases. Exchanging the two times changes both to cases requiring inference. -/
theorem whenToBless (studyAfter mealAfter : Bool) :
    (BlessingBeforeAndAfter.explicitVerse false studyAfter = true ∧
      BlessingBeforeAndAfter.explicitVerse true mealAfter = true) ↔
    (BlessingBeforeAndAfter.explicitVerse false mealAfter = false ∧
      BlessingBeforeAndAfter.explicitVerse true studyAfter = false) := by
  rw [(BlessingBeforeAndAfter.textualCase _).2,(BlessingBeforeAndAfter.consequence _ _).2,
      (BlessingBeforeAndAfter.consequence _ _).2]
  cases studyAfter <;> cases mealAfter <;> decide

/-! Deu.32.19 |  | On what day does the visitor offer the verse about sons and daughters?
The visit in Ketubot 8b follows the day of the child’s death. Counting that as day one fixes the day of the address. The two words are taken from the quotation in the address. The check concerns the occasion and words of the speech. -/
theorem consolation (day : Nat)
    (kin : List String) :
    ((day = 1 + 1 ∧ 1 < day) ∧ (ComfortingOnTheSecondDay.paragraph4.drop 49).take 2 = kin) ↔
    day = 2 ∧ kin = ["בניו","ובנותיו"] := by
  have w : (ComfortingOnTheSecondDay.paragraph4.drop 49).take 2 = ["בניו","ובנותיו"] := rfl
  rw [w]
  constructor
  · exact fun h => ⟨((ComfortingOnTheSecondDay.textualCase 1 day).2 rfl h.1.1).1,h.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨rfl,((ComfortingOnTheSecondDay.textualCase 1 2).2 rfl rfl).2⟩,rfl⟩

/-! Deu.30.3 1Sa.2.27 Isa.43.14 | egypt babylon | Which reading of the verb supports a return together from both exiles?
Megillah 29a cites Egypt and Babylon before it asks whether the Presence returns with Israel. Its contrast between ושב and והשיב fixes the required verb. If presence accompanied each exile, the model distinguishes the two forms even where the English has “bring back”. -/
theorem returnFromExile (form : String)
    (went : Catalog.Entry → Bool)
    (egypt : went Catalog.egypt = true)
    (babylon : went Catalog.babylon = true) :
    ((∀ land ∈ [Catalog.egypt,Catalog.babylon],
          PresenceExiledWithIsrael.returnsWithThem (decide (form = "ושב")) (went land) = true) ∧
      form ≠ "והשיב") ↔ form = "ושב" := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,egypt,babylon,
      (PresenceExiledWithIsrael.consequence _).2,decide_eq_true_eq]
  exact ⟨fun h => h.1.1,by rintro rfl; exact ⟨⟨rfl,rfl,fun _ => trivial⟩,by decide⟩⟩

/-! Deu.28.12 Exo.16.4 | moses | When does the singular request for rain give a different result from the plural promise of bread?
Taanit 9a sets the singular לך beside the plural לכם in the promise to Moses. Allow requests by one person, by a group, by both or by neither. The two answers in this reading diverge only for the solitary request. -/
theorem rainAndBread (one many : Bool) :
    RainForOneSustenanceForMany.rainGranted one many ≠ RainForOneSustenanceForMany.sustenanceGranted one many ↔
    one = true ∧ many = false := by
  cases one <;> cases many
  · rw [(RainForOneSustenanceForMany.consequence false).2]
    decide
  · decide
  · rw [(RainForOneSustenanceForMany.textualCase false).2,(RainForOneSustenanceForMany.consequence true).2]
    decide
  · rw [(RainForOneSustenanceForMany.textualCase true).2]
    decide

/-! Deu.31.16 | moses | Which reading lets the word “rise” serve as evidence about Moses?
The Douay text attaches rising to the people. Sanhedrin 90b considers its attachment to Moses and the objection that the people could be the subject. Even if Moses is a possible subject, the argument from this word succeeds only if the alternative is excluded. -/
theorem rising (possible : Talmud.Person → Bool)
    (people : Bool) :
    (ResurrectionFromTorahProphetsWritings.inPassage Catalog.moses = true ∧
      ResurrectionFromTorahProphetsWritings.proves (possible Catalog.moses) people = true) ↔
    possible Catalog.moses = true ∧ people = false := by
  have h := ResurrectionFromTorahProphetsWritings.consequence (possible Catalog.moses)
  have m : ResurrectionFromTorahProphetsWritings.inPassage Catalog.moses = true := h.1.2.1
  rw [m]
  cases people
  · cases possible Catalog.moses <;> decide
  · rw [h.2]
    simp

end Bible.BlessingsAndReturn

import Bible.Catalog
import VerifiedTalmud.BookOfTheUpright
import VerifiedTalmud.YasharAsTheBookOfPatriarchs
import VerifiedTalmud.BookOfJasharAsJudges

namespace Bible.BookOfTheJust

def title (k : Catalog.Entry) := if k = Catalog.jashar then ["ספר","הישר"] else []

/-! Jos.10.13 2Sa.1.18 Gen.49.8 | jashar | What accompanies the common book title in the argument about the bow?
The discussion quotes the standing of the sun and the instruction to teach Judah the bow. Both name the same book. The first explanation reads the patriarchs as the upright. For the allusion in the blessing of Judah the argument requires both hand and nape. -/
theorem bow (hand nape : Bool) :
    ((Talmud.YasharAsTheBookOfPatriarchs.paragraph1.drop 15).take 2 = title Catalog.jashar ∧
       (Talmud.BookOfTheUpright.paragraph11.drop 13).take 2 = title Catalog.jashar ∧
       Talmud.YasharAsTheBookOfPatriarchs.bookOfYashar true true = true ∧
       Talmud.BookOfTheUpright.alludesToBow hand nape = true) ↔
      hand = true ∧ nape = true := by
  have identity := (Talmud.YasharAsTheBookOfPatriarchs.textualCase true).2.1
  rw [and_iff_right (by decide), and_iff_right (by decide), and_iff_right identity]
  exact (Talmud.BookOfTheUpright.consequence hand nape).2

/-! 2Sa.1.18 Jdg.17.6 Jdg.3.2 Jdg.1.1 Jdg.1.2 | jashar | How does the alternative identification with Judges change the argument?
The alternative cites what was right in each man’s eyes and the teaching of war. It links Judah to the answer to the question of who goes up first. In this reading both Judah and the need to teach are required for the inference about the bow. -/
theorem judges (judah teach : Bool) :
    ((Talmud.BookOfJasharAsJudges.paragraph14.drop 11).take 2 = title Catalog.jashar ∧
       Talmud.BookOfJasharAsJudges.taughtBow judah teach = true) ↔
      judah = true ∧ teach = true := by
  rw [and_iff_right (by decide)]
  obtain ⟨yes,no⟩ := (Talmud.BookOfJasharAsJudges.textualCase teach).2
  cases judah
  · rw [no]
    simp
  · cases teach
    · rw [(Talmud.BookOfJasharAsJudges.consequence true).2]
      decide
    · rw [yes]
      decide

end Bible.BookOfTheJust

import Bible.Catalog

namespace Bible.DayOrWeek

def forms (k : Catalog.Entry) := if k = Catalog.sabbath then ["σαββατου","σαββατων","σαββατον","σαββατω"] else []

/-! Mat.28.1 Mrk.16.1 Mrk.16.2 Mrk.16.9 Luk.24.1 Jhn.20.1 Jhn.20.19 | sabbath | Does a Greek ending by itself distinguish sabbath from week in the resurrection accounts?
Matthew repeats the same written form across the transition from the end of the sabbath to the first day of the week. Mark first uses a singular form for the sabbath past and later uses that form for the first day of the week. Luke and both John notices share the same three-word phrase. -/
theorem ending :
    let matthew := ["οψε","δε","σαββατων","τη","επιφωσκουση","εις","μιαν","σαββατων"]
    let mark := [["διαγενομενου","του","σαββατου"],["της","μιας","σαββατων"],["πρωι","πρωτη","σαββατου"]]
    let luke := ["μια","των","σαββατων"]
    let john := [["μια","των","σαββατων"],["μια","των","σαββατων"]]
    matthew.filter (forms Catalog.sabbath).contains = ["σαββατων","σαββατων"] ∧
      mark.filterMap List.getLast? = ["σαββατου","σαββατων","σαββατου"] ∧
      john = List.replicate 2 luke ∧ luke.getLast? = matthew.getLast? := by
  decide

/-! Luk.18.12 Act.20.7 1Co.16.2 | sabbath | Do twice a week and the first day of the week describe the same schedule?
The prayer in Luke mentions fasting twice. Acts dates the gathering at Troas and the letter instructs a setting aside on the first day. If the pattern is repeated for whole weeks, there are twice as many fasts as first days. Acts supplies an instance of a gathering, not a count of every week. -/
theorem weekly (weeks : Nat)
    (fasts firstDays : Catalog.Entry → Nat)
    (twice : fasts Catalog.sabbath = 2*weeks)
    (once : firstDays Catalog.sabbath = weeks) :
    fasts Catalog.sabbath = 2 * firstDays Catalog.sabbath ∧
      (fasts Catalog.sabbath = firstDays Catalog.sabbath ↔ weeks = 0) := by
  omega

/-! Luk.18.12 Act.20.7 1Co.16.2 Heb.4.9 | sabbath | Which of these expressions uses another noun for the remaining rest?
Luke’s fasting statement and the two first-day clauses use forms of the word for sabbath in an expression for the week. Hebrews reads σαββατισμος. The term shares the first six letters with the selected forms and has its own ending. -/
theorem rest :
    let calendar := ["σαββατου","σαββατων","σαββατων"]
    let rest := "σαββατισμος"
    calendar.all (forms Catalog.sabbath).contains = true ∧ rest ∉ forms Catalog.sabbath ∧
      calendar.all (fun s => s.toList.take 6 == rest.toList.take 6) = true := by
  decide

end Bible.DayOrWeek

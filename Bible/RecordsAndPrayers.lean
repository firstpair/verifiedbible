import Bible.Catalog
import VerifiedTalmud.MeribBaalAndMephibosheth
import VerifiedTalmud.JehoiakimTwoYearsOlder
import VerifiedTalmud.EzraMagnifiesTheName
import VerifiedTalmud.SolomonsAppealForDavidsSake
import VerifiedTalmud.HezekiahTeachingManasseh

namespace Bible.RecordsAndPrayers

open Talmud

/-! 1Ch.3.15 2Ki.23.30 2Ki.23.31 2Ki.23.34 2Ki.23.36 2Ch.21.3 2Ch.36.1 2Ch.36.2 2Ch.36.3 2Ch.36.4 2Ch.36.5 | josiah jehoiakim jehoahaz-h3059h | Which of Josias’s sons is first in the Talmud’s accession order?
The comparison identifies Johanan with Joachaz for this passage. He heads the order of reign even though Joakim’s recorded age at accession exceeds his by two. The figures are ages at separate events. -/
theorem firstToReign (person : Talmud.Person)
    (gap : Nat) :
    (JehoiakimTwoYearsOlder.reignOrder.head? = some person ∧
    JehoiakimTwoYearsOlder.ageGap 25 23 = gap ∧
    JehoiakimTwoYearsOlder.inPassage Catalog.josiah = true ∧ JehoiakimTwoYearsOlder.inPassage Catalog.jehoiakim = true) ↔
    person = Catalog.«jehoahaz-h3059h» ∧ gap = 2 := by
  have order : JehoiakimTwoYearsOlder.reignOrder.head? = some Catalog.«jehoahaz-h3059h» := JehoiakimTwoYearsOlder.consequence.2.1
  have ages := JehoiakimTwoYearsOlder.textualCase
  rw [order,ages.2,show JehoiakimTwoYearsOlder.inPassage Catalog.josiah = true from ages.1.2.2.1,
      show JehoiakimTwoYearsOlder.inPassage Catalog.jehoiakim = true from ages.1.2.1]
  simp [eq_comm]

/-! 1Ch.3.17 1Ch.3.18 1Ch.3.19 Ezr.3.2 Ezr.3.8 Hag.1.1 Hag.1.12 | zerubbabel pedaiah shealtiel | Can a single father field reproduce both forms for Zorobabel?
The list in Chronicles names Phadaia. Esdras and Aggeus name Salathiel. One single-valued field cannot reproduce both readings with the two directory keys. Separate source fields retain the evidence without deciding what kind of descent each author intended. -/
theorem paternity (chronicles ezra haggai : Talmud.Person → Talmud.Person)
    (c : chronicles Catalog.zerubbabel = Catalog.pedaiah)
    (e : ezra Catalog.zerubbabel = Catalog.shealtiel)
    (h : haggai Catalog.zerubbabel = Catalog.shealtiel) :
    ezra Catalog.zerubbabel = haggai Catalog.zerubbabel ∧
    ¬ ∃ father : Talmud.Person → Talmud.Person, father Catalog.zerubbabel = chronicles Catalog.zerubbabel ∧ father Catalog.zerubbabel = ezra Catalog.zerubbabel := by
  rw [c,e,h]
  refine ⟨rfl,?_⟩
  rintro ⟨_,a,b⟩
  exact (by decide : Catalog.pedaiah ≠ Catalog.shealtiel) (a.symm.trans b)

/-! 1Ch.16.35 1Ch.16.36 Neh.8.6 | ezra | When can both readings of the blessing of Esdras hold together?
Rav reads the magnification of the name through explicit pronunciation. Rav Giddel cites the blessing from eternity to eternity in Chronicles. Requiring both readings amounts to requiring both features. The model keeps the people’s response separate. -/
theorem fromEternity (explicitName duration amen : Bool) :
    (EzraMagnifiesTheName.inPassage Catalog.ezra = true ∧
      (EzraMagnifiesTheName.reading Talmud.Catalog.rav explicitName duration &&
       EzraMagnifiesTheName.reading Talmud.Catalog.«rav-giddel» explicitName duration) = true ∧ amen = true) ↔
    explicitName = true ∧ duration = true ∧ amen = true := by
  have q := EzraMagnifiesTheName.consequence explicitName duration
  rw [show EzraMagnifiesTheName.inPassage Catalog.ezra = true from q.1.1,q.2]
  simp [and_assoc]

/-! 2Ch.6.12 2Ch.6.14 2Ch.6.41 2Ch.6.42 2Ch.7.1 | solomon david | Can the response to Solomon’s appeal be reproduced with the two names reversed?
The Talmud counts twenty-four appeals, two further steps and the appeal invoking David. Its numbered stage is a feature of that model. Chronicles gives the prayer and the response. With Solomon speaking and David invoked, no reverse order succeeds at any stage. -/
theorem rememberDavid (stage other : Nat) :
    (SolomonsAppealForDavidsSake.answered Catalog.solomon Catalog.david stage ∧
      ¬ SolomonsAppealForDavidsSake.answered Catalog.david Catalog.solomon other) ↔ stage = 27 := by
  constructor
  · intro h
    have t := (SolomonsAppealForDavidsSake.textualCase _ _ _).2 h.1
    omega
  · rintro rfl
    have h : SolomonsAppealForDavidsSake.answered Catalog.solomon Catalog.david 27 := ⟨rfl,rfl,rfl⟩
    exact ⟨h,(SolomonsAppealForDavidsSake.consequence _ _ _ other).2 h⟩

/-! 2Ch.32.33 2Ch.33.9 2Ch.33.10 2Ch.33.11 2Ch.33.12 2Ch.33.13 Pro.25.1 | hezekiah manasseh-h4519h | How can the earlier failure to listen be distinguished from the later change of course?
The discussion contrasts teaching with its effect on Manasses. Set the earlier response to false as in the warning. To have both the counterexample and the later return requires teaching and the later change. The two responses have separate arguments. -/
theorem laterReturn (taught returned : Bool) :
    (HezekiahTeachingManasseh.inPassage Catalog.hezekiah = true ∧
      HezekiahTeachingManasseh.inPassage Catalog.«manasseh-h4519h» = true ∧
      HezekiahTeachingManasseh.refutes taught false = true ∧ returned = true) ↔
    taught = true ∧ returned = true := by
  have q := HezekiahTeachingManasseh.consequence taught
  rw [show HezekiahTeachingManasseh.inPassage Catalog.hezekiah = true from q.1.1,
      show HezekiahTeachingManasseh.inPassage Catalog.«manasseh-h4519h» = true from q.1.2.1,q.2]
  simp

/-! 1Ch.8.33 1Ch.8.34 1Ch.9.39 1Ch.9.40 2Sa.4.4 2Sa.9.6 | jonathan saul | Whose grandson does the Talmud find under both names for Jonathan’s son?
Both registers use Meribbaal, and Samuel gives Miphiboseth. The shared model assigns Jonathan as father and Saul as grandfather for each Hebrew name. A query for the father cannot return the grandfather. -/
theorem twoNames (word : String)
    (form : word = "מריב בעל" ∨ word = "מפיבשת")
    (p : Talmud.Person) :
    (((MeribBaalAndMephibosheth.bearer word).bind MeribBaalAndMephibosheth.father).bind
      MeribBaalAndMephibosheth.father = some p ∧
     (MeribBaalAndMephibosheth.bearer word).bind MeribBaalAndMephibosheth.father ≠ some p ∧
     (MeribBaalAndMephibosheth.bearer word).bind MeribBaalAndMephibosheth.father = some Catalog.jonathan) ↔ p = Catalog.saul := by
  obtain ⟨grand,different⟩ := (MeribBaalAndMephibosheth.consequence word).2 form
  have parent : (MeribBaalAndMephibosheth.bearer word).bind MeribBaalAndMephibosheth.father = some Catalog.jonathan := by
    rcases form with rfl | rfl
    · exact MeribBaalAndMephibosheth.textualCase.2.1
    · exact MeribBaalAndMephibosheth.textualCase.2.2
  constructor
  · intro h
    exact Option.some.inj (h.1.symm.trans grand)
  · rintro rfl
    exact ⟨grand,different,parent⟩

end Bible.RecordsAndPrayers

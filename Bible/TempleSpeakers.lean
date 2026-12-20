import Bible.Catalog
import Bible.Haggai

namespace Bible.TempleSpeakers

/-! Hag.1.1 Hag.1.3 Hag.1.12 Hag.1.13 Hag.1.14 Hag.2.2 Hag.2.3 Hag.2.4 Hag.2.5 Ezr.3.2 Zec.6.11 | zerubbabel judah joshua-h3091j haggai shealtiel jehozadak | How do the names of the two leaders identify the hearers across the two appeals to build?
The two pairs of names put the governor first in Haggai and the high priest first in Ezra. Match the son of Salathiel and the son of Josedec regardless of order. The remnant joins them without receiving either office. -/
theorem leaders (governs : Talmud.Person → Talmud.Person → Prop)
    (priest : Talmud.Person → Prop)
    (obey : Talmud.Person → Talmud.Person → Prop)
    (work : Talmud.Person → Prop)
    (governor : governs Catalog.zerubbabel Catalog.judah)
    (holy : priest Catalog.«joshua-h3091j»)
    (heard : obey Catalog.zerubbabel Catalog.haggai ∧ obey Catalog.«joshua-h3091j» Catalog.haggai)
    (began : work Catalog.zerubbabel ∧ work Catalog.«joshua-h3091j») :
    let appeal := [(Catalog.zerubbabel,Catalog.shealtiel),(Catalog.«joshua-h3091j»,Catalog.jehozadak)]
    let altar := [(Catalog.«joshua-h3091j»,Catalog.jehozadak),(Catalog.zerubbabel,Catalog.shealtiel)]
    appeal.reverse = altar ∧ ∀ p ∈ appeal, obey p.1 Catalog.haggai ∧ work p.1 ∧ (governs p.1 Catalog.judah ∨ priest p.1) := by
  refine ⟨by decide,?_⟩
  intro p h
  simp at h
  rcases h with rfl | rfl
  · exact ⟨heard.1,began.1,.inl governor⟩
  · exact ⟨heard.2,began.2,.inr holy⟩

/-! Hag.1.1 Hag.2.1 Hag.2.2 Hag.2.11 Hag.2.14 Hag.2.15 Hag.2.21 | darius haggai | Can two messages on day twenty-four be counted as one because the date is identical?
The work starts on day twenty-four of month six. Later, Haggai questions the priests and receives a second word on day twenty-four of month nine. The four events selected here include the opening address, the start of work and the two messages in month nine. They occupy three distinct dates. -/
theorem calendar (start : Nat)
    (began : start = 24) :
    let year := (Catalog.darius,2)
    let days := [(year,6,1,some Catalog.haggai),(year,6,start,none),(year,9,24,some Catalog.haggai),(year,9,24,some Catalog.haggai)]
    start - 1 = 23 ∧ (days.map (fun d => (d.1,d.2.1,d.2.2.1))).eraseDups.length = 3 ∧
    ((days.filter (fun d => d.2.2.2 == some Catalog.haggai)).filter (fun d => d.2.2.1 == start)).length = 2 := by
  rw [began]
  decide

/-! Hag.2.5 Hag.2.6 Hag.2.21 Hag.2.22 Hag.2.23 Hag.2.24 | egypt zerubbabel judah gentile | How do the exodus, the fall of thrones and the signet enter the appeal to work?
The covenant is recalled from the departure out of Egypt. The governor of Judah is urged to act and promised the signet even while the strength of the nations is overthrown. Keep political stability separate from the pledge to him. -/
theorem signet (promise : Catalog.Entry → Talmud.Person → Prop)
    (governs : Talmud.Person → Talmud.Person → Prop)
    (stands : Catalog.Entry → Prop)
    (chosen courage : Talmud.Person → Prop)
    (pledge : promise Catalog.egypt Catalog.zerubbabel)
    (title : governs Catalog.zerubbabel Catalog.judah)
    (charge : ∀ p, promise Catalog.egypt p → courage p)
    (overthrow : ¬ stands Catalog.gentile)
    (token : chosen Catalog.zerubbabel) :
    ∃ g, governs g Catalog.judah ∧ courage g ∧ chosen g ∧ ¬ (chosen g → stands Catalog.gentile) := by
  exact ⟨_,title,charge _ pledge,token,fun h => overthrow (h token)⟩

/-! Hag.1.1 Hag.1.12 Hag.2.3 Hag.2.24 1Ch.3.17 1Ch.3.18 1Ch.3.19 Ezr.3.2 Mat.1.12 | zerubbabel pedaiah shealtiel | Can a single rule that every son formula names the same immediate parent account for these passages?
Haggai and Ezra call Zorobabel the son of Salathiel. Chronicles assigns his birth to Phadaia, while Matthew’s line passes from Salathiel to Zorobabel. A single immediate-parent function cannot have both values. This leaves the significance of each formula open. -/
theorem descent (father : Talmud.Person → Talmud.Person)
    (born : father Catalog.zerubbabel = Catalog.pedaiah) :
    let lines := [(Catalog.shealtiel,Catalog.zerubbabel),(Catalog.pedaiah,Catalog.zerubbabel)]
    (lines.map Prod.snd).eraseDups = [Catalog.zerubbabel] ∧ ¬ ∀ pair ∈ lines, father pair.2 = pair.1 := by
  refine ⟨by decide,fun h => ?_⟩
  have other : father Catalog.zerubbabel = Catalog.shealtiel := h (Catalog.shealtiel,Catalog.zerubbabel) (by decide)
  exact (by decide : Catalog.pedaiah ≠ Catalog.shealtiel) (born.symm.trans other)

end Bible.TempleSpeakers

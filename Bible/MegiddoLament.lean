import Bible.Catalog
import VerifiedTalmud.TwoMourningsInTheTargum

namespace Bible.MegiddoLament

open Talmud

/-! Zec.12.11 2Ki.23.29 2Ch.35.20 2Ch.35.22 2Ch.35.23 2Ch.35.24 2Ch.35.25 | neco ahab josiah | Which one of the two kings mourned in the Targum is linked to Nechao by the imported proof?
Zechariah names the lamentation of Adadremmon in the plain of Mageddon. The Targum quoted in Megillah supplies Ahab and Josiah. Among those two entries only Josiah has a named killer in the imported table. The absence of an entry for Ahab says nothing about the identity of his killer elsewhere. -/
theorem twoKings (p : Talmud.Person) :
    p ∈ Talmud.TwoMourningsInTheTargum.mourned ∧ Talmud.TwoMourningsInTheTargum.slainBy p = some Catalog.neco ↔
    p ≠ Catalog.ahab ∧ p = Catalog.josiah := by
  have list : Talmud.TwoMourningsInTheTargum.mourned = [Catalog.ahab,Catalog.josiah] := rfl
  obtain ⟨_,j,a⟩ := TwoMourningsInTheTargum.consequence.2
  constructor
  · rintro ⟨h,k⟩
    rw [list] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · have clash : (none : Option Talmud.Person) = some Catalog.neco := a.symm.trans k
      cases clash
    · exact ⟨by decide,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨by rw [list]; simp,j⟩

/-! Zec.12.11 2Ki.23.29 2Ki.23.30 2Ch.35.20 2Ch.35.21 2Ch.35.22 2Ch.35.23 2Ch.35.24 2Ch.35.25 | neco egypt euphrates carchemish josiah megiddo hadad-rimmon jerusalem | Where do Kings and Chronicles agree on the meeting with Nechao, and where do their accounts diverge?
The Egyptian campaign heads toward the Euphrates. Both accounts name Mageddo and the return to Jerusalem. Kings reports Josiah slain at Mageddo and carried dead. Chronicles describes a wound, a change of chariot and death after the return. The ordered events can agree on burial without settling the timing of death. -/
theorem journeys (goes : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (camp : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (meets : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (campaign : goes Catalog.neco Catalog.egypt Catalog.euphrates)
    (war : camp Catalog.neco Catalog.carchemish Catalog.euphrates)
    (meeting : meets Catalog.josiah Catalog.neco Catalog.megiddo)
    (plain : region Catalog.«hadad-rimmon» = Catalog.megiddo) :
    let kings := [("death",Catalog.megiddo),("burial",Catalog.jerusalem)]
    let chronicles := [("wound",Catalog.megiddo),("death",Catalog.jerusalem),("burial",Catalog.jerusalem)]
    goes Catalog.neco Catalog.egypt Catalog.euphrates ∧ camp Catalog.neco Catalog.carchemish Catalog.euphrates ∧ meets Catalog.josiah Catalog.neco (region Catalog.«hadad-rimmon») ∧
    kings.getLast? = chronicles.getLast? ∧ kings.find? (fun x => x.1 == "death") ≠ chronicles.find? (fun x => x.1 == "death") := by
  refine ⟨campaign,war,?_,by decide,by decide⟩
  rw [plain]
  exact meeting

/-! Zec.12.11 2Ch.35.24 2Ch.35.25 | judah jerusalem jeremiah josiah israel | If Jeremiah composed a lament, does that restrict the singing to him?
The passage in Chronicles names Judah and Jerusalem as mourners and Jeremiah in particular. It also mentions the singing men and women and a custom in Israel. Take even one singer distinct from the named mourner. A custom of repeating the lament makes room for both. -/
theorem singers (laments repeats : Talmud.Person → Talmud.Person → Prop)
    (mourns : Talmud.Person → Catalog.Entry → Prop)
    (custom : Talmud.Person → Prop)
    (community : mourns Catalog.judah Catalog.jerusalem)
    (poet : laments Catalog.jeremiah Catalog.josiah)
    (practice : custom Catalog.israel)
    (choir : ∃ s, s ≠ Catalog.jeremiah ∧ repeats s Catalog.josiah) :
    mourns Catalog.judah Catalog.jerusalem ∧ custom Catalog.israel ∧ laments Catalog.jeremiah Catalog.josiah ∧
    ¬ ∀ s, repeats s Catalog.josiah → s = Catalog.jeremiah := by
  obtain ⟨s,other,song⟩ := choir
  exact ⟨community,practice,poet,fun only => other (only s song)⟩

end Bible.MegiddoLament

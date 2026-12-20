import Bible.Catalog

namespace Bible.Susanna

inductive Tree where
  | mastic | holm
  deriving DecidableEq

def agrees (actual testimony : Tree) : Prop := actual = testimony

/-! Dan.13.1 Dan.13.2 Dan.13.3 Dan.13.4 Dan.13.28 Dan.13.29 Dan.13.30 Dan.13.63 | joakim-babylon babylon judah susanna-babylon helcias-babylon moses susanna | Which Susanna is identified by the hearing?
Joakim lives in Babylon and receives the Jews at his home. His wife is Helcias’s daughter, instructed in the law of Moses. Her personal record differs from that of the woman named in Luke. These family roles say nothing about whether her father lived with the couple. -/
theorem names (home : Talmud.Person → Catalog.Entry)
    (visits wife daughter lawOf : Talmud.Person → Talmud.Person → Prop)
    (house : home Catalog.«joakim-babylon» = Catalog.babylon)
    (guests : visits Catalog.judah Catalog.«joakim-babylon»)
    (married : wife Catalog.«susanna-babylon» Catalog.«joakim-babylon»)
    (parent : daughter Catalog.«susanna-babylon» Catalog.«helcias-babylon»)
    (learned : lawOf Catalog.«susanna-babylon» Catalog.moses) :
    Catalog.«susanna-babylon» ≠ Catalog.susanna ∧ daughter Catalog.«susanna-babylon» Catalog.«helcias-babylon» ∧
    lawOf Catalog.«susanna-babylon» Catalog.moses ∧ ∃ h, wife Catalog.«susanna-babylon» h ∧ home h = Catalog.babylon ∧ visits Catalog.judah h := by
  exact ⟨by decide,parent,learned,_,married,house,guests⟩

/-! Dan.13.5 Dan.13.6 Dan.13.7 Dan.13.8 Dan.13.9 Dan.13.10 Dan.13.11 Dan.13.12 Dan.13.13 Dan.13.14 | joakim-babylon babylon susanna-babylon | Were the two elders still acting independently after their return?
Their earlier silence ends when each explains his purpose and they agree to act together. On a definition of independence that excludes prior consultation, agreement after consultation defeats independence. -/
theorem concert (home : Talmud.Person → Catalog.Entry)
    (eldersMetAbout independentReports : Talmud.Person → Talmud.Person → Prop)
    (whereAt : home Catalog.«joakim-babylon» = Catalog.babylon)
    (rule : ∀ a b, independentReports a b → ¬ eldersMetAbout a b)
    (meeting : eldersMetAbout Catalog.«joakim-babylon» Catalog.«susanna-babylon») :
    ∃ h, home h = Catalog.babylon ∧ ¬ independentReports h Catalog.«susanna-babylon» := by
  exact ⟨_,whereAt,fun h => rule _ _ h meeting⟩

/-! Dan.13.15 Dan.13.16 Dan.13.17 Dan.13.18 Dan.13.19 Dan.13.20 Dan.13.21 Dan.13.36 Dan.13.37 Dan.13.38 Dan.13.39 Dan.13.40 | susanna-babylon | Does sending the maids away establish the motive alleged by the elders?
The account gives an errand as the reason for the departure. In a case with that errand and no alleged meeting, the departure is compatible with innocence. The same observation cannot force the accusation. -/
theorem garden (errand away meeting : Prop) (sent : errand → away) (task : errand) (absent : ¬ meeting) :
    away ∧ ¬ (away → meeting) := by
  exact ⟨sent task, fun h => absent (h (sent task))⟩

/-! Dan.13.20 Dan.13.21 Dan.13.22 Dan.13.23 Dan.13.24 | susanna-babylon | Why does Susanna refuse despite the threat?
Represent the two consequences she anticipates by a preference ordering. She regards doing wrong as worse than suffering the accusation. A choice required to take the lesser cost therefore excludes compliance. -/
theorem choice (cost : Talmud.Person → Bool → Nat)
    (prefer : cost Catalog.«susanna-babylon» false < cost Catalog.«susanna-babylon» true)
    (comply : Bool) :
    cost Catalog.«susanna-babylon» comply ≤ cost Catalog.«susanna-babylon» false ↔ comply = false := by
  cases comply <;> simp [Nat.not_le_of_gt prefer]

/-! Dan.13.24 Dan.13.25 Dan.13.26 Dan.13.27 Dan.13.31 Dan.13.32 Dan.13.33 Dan.13.34 Dan.13.35 Dan.13.41 Dan.13.42 Dan.13.43 | susanna-babylon | What could the servants have witnessed directly?
They arrive in response to cries and hear the subsequent account. If the alleged event precedes the cries, it precedes their arrival, whatever the authority of the speakers. -/
theorem timing (event arrival : Nat)
    (cry : Talmud.Person → Nat)
    (a : event < cry Catalog.«susanna-babylon»)
    (b : cry Catalog.«susanna-babylon» ≤ arrival) :
    event < arrival ∧ event ≠ arrival := by
  omega

/-! Dan.13.41 Dan.13.42 Dan.13.43 Dan.13.44 Dan.13.45 Dan.13.46 Dan.13.47 Dan.13.48 Dan.13.49 Dan.13.50 Dan.13.51 Dan.13.52 Dan.13.53 | susanna-babylon daniel israel | Which step is missing when Daniel interrupts the verdict?
Daniel challenges a judgment made without examination. Model proper review as requiring an examination. The elders’ status can be present while that requirement fails. -/
theorem review (calls : Talmud.Person → Talmud.Person → Prop)
    (authorityInCase examined proper : Talmud.Person → Prop)
    (a : authorityInCase Catalog.«susanna-babylon»)
    (missing : ¬ examined Catalog.«susanna-babylon»)
    (requiresTest : ∀ p, proper p → examined p)
    (addresses : calls Catalog.daniel Catalog.israel) :
    calls Catalog.daniel Catalog.israel ∧ ¬ (∀ p, authorityInCase p → proper p) := by
  exact ⟨addresses,fun rule => missing (requiresTest _ (rule _ a))⟩

/-! Dan.13.51 Dan.13.52 Dan.13.53 Dan.13.54 Dan.13.55 Dan.13.56 Dan.13.57 Dan.13.58 Dan.13.59 | daniel susanna-babylon | Under what condition can both witnesses be right about the tree?
Assume the same event and a single tree identifying its location. A common tree fits the two reports exactly when their answers agree. No assessment of either speaker’s character enters this step. -/
theorem consistency (first second : Tree) : (∃ t, agrees t first ∧ agrees t second) ↔ first = second := by
  constructor
  · rintro ⟨t, h, k⟩; exact Eq.trans (Eq.symm h) k
  · intro h; exact ⟨first, rfl, h⟩

/-! Dan.13.54 Dan.13.55 Dan.13.56 Dan.13.57 Dan.13.58 Dan.13.59 Dan.13.60 Dan.13.61 | daniel susanna-babylon | What follows from the answers mastic and holm?
Apply the consistency test to the two actual answers. They cannot both fit the same single tree. Each answer is individually possible. The contradiction alone does not identify which person lied. -/
theorem trees  : (¬ ∃ t, agrees t .mastic ∧ agrees t .holm) ∧
    (∃ t, agrees t .mastic) ∧ (∃ t, agrees t .holm) := by
  rw [consistency]; exact ⟨by decide, ⟨.mastic,rfl⟩, ⟨.holm,rfl⟩⟩

/-! Dan.13.60 Dan.13.61 Dan.13.62 Dan.13.63 Dan.13.64 | daniel susanna-babylon moses | Does rejecting the testimony by itself establish deliberate false witness?
The narrative separately reports the conclusion about intent. Distinguish inconsistent reports from intentional falsehood. A rule requiring both does not apply from inconsistency alone when intent is absent. -/
theorem judgment (exposesConflictInCase : Talmud.Person → Talmud.Person → Prop)
    (law : Talmud.Person → Talmud.Person → Prop)
    (maliciousTestimonyAgainst : Talmud.Person → Prop)
    (conflict : exposesConflictInCase Catalog.daniel Catalog.«susanna-babylon»)
    (applied : law Catalog.moses Catalog.«susanna-babylon») :
    (exposesConflictInCase Catalog.daniel Catalog.«susanna-babylon» ∧ law Catalog.moses Catalog.«susanna-babylon» ∧ maliciousTestimonyAgainst Catalog.«susanna-babylon») ↔
    maliciousTestimonyAgainst Catalog.«susanna-babylon» := by
  exact ⟨fun h => h.2.2,fun h => ⟨conflict,applied,h⟩⟩

end Bible.Susanna

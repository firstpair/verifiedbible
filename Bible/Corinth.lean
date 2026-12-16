import Bible.Catalog

namespace Bible.Corinth

/-! 1Co.1.10 1Co.1.11 1Co.1.12 1Co.1.13 | chloe paul apollos peter jesus | Why does Chloe’s report matter to the appeal for unity?
Take the slogans as competing claims of allegiance. Two people naming different leaders suffice to contradict the proposed agreement on a single leader. -/
theorem slogans {Person Leader : Type} (claims : Person → Leader) (a b : Person)
    (paul apollo : Leader) (apart : paul ≠ apollo)
    (first : claims a = paul) (second : claims b = apollo) :
    ¬ ∃ common, ∀ x, claims x = common := by
  rintro ⟨_, h⟩
  exact apart (first.symm.trans ((h a).trans ((h b).symm.trans second)))

/-! 1Co.1.13 1Co.1.14 1Co.1.15 1Co.1.16 | paul crispus gaius caius jesus | Does performing a baptism give the rite Paul’s name?
Crispus provides a counterexample under Paul’s rhetorical denial. The agent and the name invoked are separate roles. -/
theorem agent (performed invoked : Talmud.Person → Prop)
    (crispus : performed Catalog.crispus) (denial : ¬ invoked Catalog.crispus) :
    ¬ ∀ p, performed p → invoked p := by
  intro rule
  exact denial (rule _ crispus)

inductive Recipient where
  | individual (who : Talmud.Person)
  | household (head : Talmud.Person)

def first : List Recipient := [.individual Catalog.crispus, .individual Catalog.gaius]
def revised := first ++ [.household Catalog.stephanas]

/-! 1Co.1.14 1Co.1.15 1Co.1.16 | paul crispus caius gaius stephanus stephanas | What changes when Paul remembers a household?
Caius is the spelling here for Gaius. Count the household of Stephanus as one list entry and leave its membership unspecified. -/
theorem revision : first.length = 2 ∧ revised.length = 3 ∧
    (∀ r, r ∈ first → r ∈ revised) ∧
    Recipient.household Catalog.stephanas ∉ first ∧
    Recipient.household Catalog.stephanas ∈ revised := by
  simp [revised, first]

/-! 1Co.1.14 1Co.1.16 | crispus gaius stephanas paul | Is the head count determined even if the household size is known?
Assume the two named individuals are distinct and outside that household. The last clause leaves further baptisms open. Two possible counts satisfy the same lower bound. -/
theorem openCount (household : Nat) (occupied : 0 < household) :
    ∃ a b : Nat, 3 ≤ a ∧ a < b ∧ a = 2 + household ∧ b = 2 + household + 1 := by
  exact ⟨2 + household, 2 + household + 1, by omega, by omega, rfl, rfl⟩

/-! 1Co.1.14 1Co.1.16 1Co.1.17 | paul crispus | Does Paul’s account of his commission rule out his reported actions?
Test the proposed rule that carrying out a task requires it to be the purpose for which one was sent. The reported instance and the denial of that purpose refute the rule. -/
theorem mission (sent acted : Prop) (purpose : ¬sent) (instanceOfAct : acted) :
    ¬ (acted → sent) := fun rule => purpose (rule instanceOfAct)

/-! 1Co.12.12 1Co.12.13 1Co.12.14 | paul jesus | Can members of one body remain distinct?
The common destination of baptism makes the body assignment constant. With two distinct members that assignment cannot distinguish the members. -/
theorem body {Member Body : Type} (belongs : Member → Body) (one : Body)
    (same : ∀ m, belongs m = one) (a b : Member) (different : a ≠ b) :
    ¬ ∀ x y, belongs x = belongs y → x = y := by
  intro rule
  exact different (rule a b ((same a).trans (same b).symm))

/-! 1Co.1.16 1Co.16.15 1Co.16.16 1Co.16.17 1Co.16.18 | stephanas stephanus fortunatus achaicus paul | How does the appeal move from one household to other workers?
The closing request covers everyone who shares the work. Apply that criterion to the three visitors on the stated premise that their service meets it. -/
theorem workers (serves acknowledge : Talmud.Person → Prop)
    (appeal : ∀ x, serves x → acknowledge x)
    (service : serves Catalog.stephanas ∧ serves Catalog.fortunatus ∧ serves Catalog.achaicus) :
    ∀ x ∈ [Catalog.stephanas, Catalog.fortunatus, Catalog.achaicus], acknowledge x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact appeal _ service.1
  · exact appeal _ service.2.1
  · exact appeal _ service.2.2

end Bible.Corinth

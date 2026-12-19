import Bible.Catalog

namespace Bible.FirstCorinthFirstfruits

/-! 1Co.15.20 1Co.15.21 1Co.15.22 | adam jesus | Does the parallel itself equate the two stated domains?
Paul places death through a man beside resurrection through a man. Each “all” is associated with a phrase, in Adam or in Christ. On a reading restricted to those domains, a person in both meets both conclusions. The proof does not supply or deny a separate claim that the domains coincide. -/
theorem adam (inPerson : Nat → Talmud.Person → Prop)
    (dies madeAlive : Nat → Prop)
    (first : ∀ n, inPerson n Catalog.adam → dies n)
    (second : ∀ n, inPerson n Catalog.jesus → madeAlive n) :
    ∀ n, inPerson n Catalog.adam ∧ inPerson n Catalog.jesus → dies n ∧ madeAlive n := by
  exact fun n h => ⟨first n h.1,second n h.2⟩

/-! 1Co.15.20 1Co.15.21 1Co.15.22 1Co.15.23 1Co.15.24 | jesus | Which event is first in the order Paul gives?
Paul places Christ as firstfruits before those who belong to him at his coming, then speaks of the end and handing over the kingdom. Taking “then” and “afterwards” as strict order on event positions puts the handover after both. The order has no unit of elapsed time. -/
theorem sequence (rising : Talmud.Person → Nat)
    (coming handover : Nat)
    (fruit : rising Catalog.jesus < coming)
    (next : coming < handover) :
    rising Catalog.jesus < handover ∧ 2 ≤ handover - rising Catalog.jesus := by
  omega

/-! 1Co.15.24 1Co.15.25 1Co.15.26 Psa.109.1 |  | What does calling death the last enemy entail for a remaining adversary?
The reign continues until the enemies are underfoot. Under the description of death as the last enemy destroyed, each enemy's defeat is no later than death's. If any such defeat is still future, then so is that last one. This inference gives no calendar date. -/
theorem lastEnemy (enemy : Nat → Prop)
    (defeat : Nat → Nat)
    (death now : Nat)
    (last : ∀ x, enemy x → defeat x ≤ defeat death)
    (remains : ∃ x, enemy x ∧ now < defeat x) : now < defeat death := by
  obtain ⟨x,h,r⟩ := remains
  exact Nat.lt_of_lt_of_le r (last x h)

/-! 1Co.15.26 1Co.15.27 1Co.15.28 Psa.8.8 |  | How does the explicit exception change the scope of “all things”?
The words about subjection echo the Psalm. Paul expressly excepts the one who subjects all things and then speaks of the Son’s own subjection to him. When considering subjects distinct from the Son, the exception means a universal statement over the remaining domain does not imply an unrestricted one. Reversing the relation gives a different assertion. -/
theorem exception (subjectTo : Nat → Nat → Prop)
    (father son : Nat)
    (apart : son ≠ father)
    (rule : ∀ x, x ≠ father → x ≠ son → subjectTo x son)
    (excepted : ¬ subjectTo father son)
    (closing : subjectTo son father) :
    ¬ (∀ x, x ≠ son → subjectTo x son) ∧ subjectTo son father ∧ ∀ x, x ≠ son → (subjectTo x son ↔ x ≠ father) := by
  refine ⟨fun h => excepted (h _ apart.symm),closing,?_⟩
  intro x hx
  exact ⟨fun s e => excepted (e ▸ s),fun n => rule x n hx⟩

/-! 1Co.15.29 |  | What does the question about baptism for the dead require as a premise?
The text refers to a practice and asks about its purpose if the dead never rise. Distinguish the existence of the practice from its intelligibility on the premise in question. Only the latter, with the asserted dependence on resurrection, rules out a denial. The argument does not determine how the practice was carried out. -/
theorem baptism (practice purpose resurrection : Prop)
    (report : practice)
    (question : ¬ resurrection → ¬ purpose) :
    (purpose → resurrection) ∧ (¬ resurrection → practice ∧ ¬ purpose) := by
  grind

/-! 1Co.15.29 1Co.15.30 1Co.15.31 1Co.15.32 Isa.22.13 | jesus ephesus | How does the question about Ephesus parallel the question about baptism?
Paul adds hourly danger, a daily dying associated with his readers in Christ, and a conditional about fighting beasts at Ephesus. He then echoes Isaiah's invitation to eat and drink. For the proposed fight to bring the benefit being considered, the denial of resurrection must fail. No actual combat is inferred from the conditional. -/
theorem danger (boastsIn : Talmud.Person → Prop)
    (foughtAt profits : Catalog.Entry → Prop)
    (resurrection : Prop)
    (report : boastsIn Catalog.jesus)
    (question : foughtAt Catalog.ephesus → ¬ resurrection → ¬ profits Catalog.ephesus) :
    boastsIn Catalog.jesus ∧ (foughtAt Catalog.ephesus ∧ profits Catalog.ephesus → resurrection) := by
  grind

/-! 1Co.15.32 1Co.15.33 1Co.15.34 |  | Why is the invitation to eat and drink followed by a warning?
The quoted maxim is followed by a warning about corrupting associations and an appeal to wake and avoid sin. Paul points to some who lack knowledge of God. The existence of that group rules out dismissing the warning on the ground that everyone already knows. -/
theorem wake (knows : Nat → Prop)
    (report : ∃ n, ¬ knows n) : ¬ ∀ n, knows n := by
  obtain ⟨n,h⟩ := report
  exact fun all => h (all n)

end Bible.FirstCorinthFirstfruits

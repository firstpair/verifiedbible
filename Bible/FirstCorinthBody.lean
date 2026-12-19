import Bible.Catalog
import Bible.Comparisons

namespace Bible.FirstCorinthBody

/-! 1Co.6.1 1Co.6.2 1Co.6.3 1Co.6.4 1Co.6.5 |  | How can the greater judgment answer the claim that no judge can be found within?
Paul contrasts taking an ordinary matter outside with the prospect of judging the world and angels. Given a member competent for the greater case, the downward rule from the earlier comparison supplies a witness for the lesser case. This says nothing about who has actually been appointed. -/
theorem competence (member : Nat → Prop)
    (canJudge : Nat → Nat → Prop)
    (earth angels : Nat)
    (rank : earth ≤ angels)
    (rule : ∀ p i j, i ≤ j → canJudge p j → canJudge p i)
    (greater : ∃ p, member p ∧ canJudge p angels) : ∃ p, member p ∧ canJudge p earth := by
  obtain ⟨p,m,h⟩ := greater
  exact ⟨p,m,Comparisons.disputes (canJudge p) angels earth rank (rule p) h⟩

/-! 1Co.6.4 1Co.6.5 1Co.6.6 1Co.6.7 1Co.6.8 |  | Would moving the suit inside the community answer every criticism?
The argument first targets the choice of a judge and then faults the very existence of lawsuits between brothers. Paul goes further by charging actual wrongdoing. Even where an outside hearing has been avoided, the separate objection to bringing suit still applies. -/
theorem venue (suit outside wrong fault : Prop)
    (settledInside : suit ∧ ¬ outside)
    (objection : suit → fault)
    (charge : wrong) : wrong ∧ fault ∧ ¬ (¬ outside → ¬ fault) := by
  grind

/-! 1Co.6.8 1Co.6.9 1Co.6.10 1Co.6.11 | jesus | Why must the warning and the report of washing be read with their times attached?
The warning concerns the listed behavior. Paul says some once belonged to that description, then speaks of washing, sanctification and justification in the name of Jesus. The overlap he asserts is between a past description and present gifts. Projecting the former into the present needs an extra premise. -/
theorem change (former washed sanctified : Nat → Prop)
    (justifiedIn : Nat → Talmud.Person → Prop)
    (past : ∃ n, former n)
    (now : ∀ n, washed n ∧ sanctified n ∧ justifiedIn n Catalog.jesus) :
    ∃ n, former n ∧ washed n ∧ sanctified n ∧ justifiedIn n Catalog.jesus := by
  obtain ⟨n,h⟩ := past
  exact ⟨n,h,now n⟩

/-! 1Co.6.12 |  | Which two tests survive the claim that all things are lawful?
Paul first distinguishes benefit from permission and then rejects coming under anything's power. The first limit yields a permitted but unprofitable case. The second rules out an enslaving choice even if it appeared profitable. -/
theorem mastery (lawful benefits rulesOver choose : Nat → Prop)
    (claim : ∀ x, lawful x)
    (limit : ∃ x, ¬ benefits x)
    (refusal : ∀ x, choose x → ¬ rulesOver x) :
    (∃ x, lawful x ∧ ¬ benefits x) ∧ ∀ x, benefits x → rulesOver x → ¬ choose x := by
  obtain ⟨n,h⟩ := limit
  exact ⟨⟨n,claim n,h⟩,fun x _ r c => refusal x c r⟩

/-! 1Co.6.13 1Co.6.14 1Co.6.15 | jesus | Where does the comparison of food and the body reach its limit?
The relation of food to the belly leads to a statement about the end of both. Paul then speaks of the body in relation to the Lord and of resurrection. If the end inferred from the food analogy excluded raising the body, the stated promise would block transferring that inference. -/
theorem analogy (endOfFood bodyEndsUnraised raised : Prop)
    (memberOf : Talmud.Person → Prop)
    (food : endOfFood)
    (body : memberOf Catalog.jesus)
    (promise : raised)
    (meaning : bodyEndsUnraised → ¬ raised) :
    memberOf Catalog.jesus ∧ ¬ (endOfFood → bodyEndsUnraised) := by
  grind

/-! 1Co.6.15 1Co.6.16 1Co.6.17 Gen.2.24 | jesus | What two kinds of union does the argument distinguish?
The account of two in one flesh supplies the bodily consequence of joining. Paul then describes attachment to the Lord as one spirit. If making Christ's members parties to the first union is excluded, the application of the one-flesh rule blocks the proposed act. The spirit clause describes the other union. -/
theorem union (memberOf joinedTo : Talmud.Person → Prop)
    (joins oneBody oneSpirit : Prop)
    (membership : memberOf Catalog.jesus)
    (flesh : joins → oneBody)
    (refusal : memberOf Catalog.jesus → ¬ oneBody)
    (relation : joinedTo Catalog.jesus)
    (spirit : joinedTo Catalog.jesus → oneSpirit) : oneSpirit ∧ ¬ joins := by
  grind

/-! 1Co.6.18 1Co.6.19 1Co.6.20 |  | What reason does Paul give for directing the command to the body itself?
The warning concerns a wrong against one's own body. The temple image adds indwelling and the purchase image denies self-ownership. Under the closing appeal these two premises together ground an obligation to glorify God bodily. -/
theorem ownership (indwelling temple bought selfOwned honorInBody : Prop)
    (presence : indwelling)
    (image : indwelling → temple)
    (price : bought)
    (transfer : bought → ¬ selfOwned)
    (appeal : temple → ¬ selfOwned → honorInBody) : ¬ selfOwned ∧ honorInBody := by
  grind

end Bible.FirstCorinthBody

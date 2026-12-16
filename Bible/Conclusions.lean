namespace Bible.Conclusions

/-! Exo.16.22 Exo.16.26 Exo.16.29 | moses | How does the extra provision make a day without gathering possible?
Assume equal daily needs and preservation through the night. The surplus after Friday’s consumption covers the Sabbath. -/
theorem provision (daily supply : Nat) (double : supply = 2 * daily) :
    supply - daily = daily := by omega

/-! Jdg.2.1 Jdg.2.2 | israel | What does a failure to keep the joint condition establish?
Read disobedience as failure of the conjunction. The accusation alone leaves open which of the two requirements was violated. -/
theorem joint (league removed : Prop) (breach : ¬ (¬ league ∧ removed)) :
    league ∨ ¬ removed := by
  by_cases h : league
  · exact Or.inl h
  · exact Or.inr (fun r => breach ⟨h, r⟩)

/-! 2Ch.32.15 2Ch.32.20 2Ch.32.21 | hezekiah sennacherib | Does the failure of earlier nations entail the failure of Jerusalem?
A counterexample to the envoy’s generalization distinguishes the earlier cases from the new one. False labels earlier cases and true labels Jerusalem. -/
theorem siege : ¬ (∀ delivered : Bool → Prop, ¬ delivered false → ¬ delivered true) := by
  intro general
  exact general (fun city => city = true) (by decide) rfl

/-! Ezr.6.12 Ezr.6.13 | darius | Does execution of the decree follow from its issuance alone?
The narrative supplies compliance as a separate premise. Applied to each task, it rules out any neglected command. -/
theorem decree {α : Type} (ordered done : α → Prop) (comply : ∀ x, ordered x → done x) :
    ¬ ∃ x, ordered x ∧ ¬ done x := by
  rintro ⟨x, h, missed⟩
  exact missed (comply x h)

/-! Jdt.10.12 Jdt.10.13 | judith-douay holofernes | What conclusion does Judith present to the guards?
Follow her stated reasoning from the reported danger to departure and the proposed audience. A reported plan carries no guarantee of its truth or success. -/
theorem speech (danger flee audience : Prop) (report : danger)
    (motive : danger → flee) (plan : flee → audience) : flee ∧ audience :=
  ⟨motive report, plan (motive report)⟩

/-! Hos.6.4 Hos.6.5 Hos.6.6 | hosea | Why does the image of disappearing dew precede rebuke?
The reading assumes that the mercy sought must endure and that its absence calls forth prophetic correction. -/
theorem dew (fleeting enduring rebuke : Prop) (cloud : fleeting)
    (vanishes : fleeting → ¬ enduring) (correct : ¬ enduring → rebuke) : rebuke :=
  correct (vanishes cloud)

/-! Rom.9.15 Rom.9.16 | paul moses | Does human effort suffice under the appeal to mercy?
Paul’s reading makes mercy necessary and allows effort without mercy. The latter premise is needed to exclude sufficiency. -/
theorem mercy {α : Type} (effort mercy receives : α → Prop)
    (need : ∀ x, receives x → mercy x) (independent : ∃ x, effort x ∧ ¬ mercy x) :
    ¬ (∀ x, effort x → receives x) := by
  obtain ⟨x, works, no⟩ := independent
  exact fun rule => no (need x (rule x works))

/-! Rom.11.4 Rom.11.5 | paul elijah | What does the analogy of the remnant preserve?
The analogy transfers nonemptiness to the present. It does not assign a present count of seven thousand. -/
theorem remnant (earlier present : Nat) (answer : earlier = 7000)
    (analogy : 0 < earlier → 0 < present) : present ≠ 0 := by
  have h := analogy (by omega)
  omega

/-! 2Co.4.11 2Co.4.12 | paul jesus | How can death and life be at work simultaneously?
The pronouns distinguish speakers from recipients. The interpretive premise links the manifestation in the speakers to benefit for the recipients. -/
theorem recipients (risk manifest benefit : Prop) (exposed : risk)
    (purpose : risk → manifest) (fruit : manifest → benefit) : risk ∧ benefit :=
  ⟨exposed, fruit (purpose exposed)⟩

/-! Gal.4.28 Gal.4.30 Gal.4.31 | paul sarah hagar | How does the conclusion about freedom use the exclusion from inheritance?
Read the two maternal figures as the alternatives in the allegory. The status of heirs excludes one branch. -/
theorem inheritance (bound free heir : Prop) (cases : bound ∨ free)
    (exclude : bound → ¬ heir) (promise : heir) : ¬ bound ∧ free := by
  have no : ¬ bound := fun b => exclude b promise
  exact ⟨no, cases.resolve_left no⟩

end Bible.Conclusions

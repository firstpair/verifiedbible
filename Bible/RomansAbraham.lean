import Bible.Catalog

namespace Bible.RomansAbraham

/-! Rom.4.1 Rom.4.2 Rom.4.3 Gen.15.6 Gen.17.5 | abraham | Why can Paul say Abraham when the cited sentence says Abram?
Genesis uses Abram at the reckoning of faith. The later change of name identifies the bearer as Abraham. Paul uses that later name in the question about works and in his citation. Transporting the earlier report across the identification preserves both belief and the reckoning to justice. -/
theorem twoNames (earlier : Talmud.Person)
    (believed credited : Talmud.Person → Prop)
    (changeName : earlier = Catalog.abraham)
    (recorded : believed earlier ∧ credited earlier) :
    believed Catalog.abraham ∧ credited Catalog.abraham := by
  exact changeName ▸ recorded

/-! Rom.4.2 Rom.4.3 Rom.4.4 Rom.4.5 |  | How does the wage illustration distinguish the ground of a credit?
The worker’s reward is reckoned as a debt. Paul sets beside it a person who believes without presenting work for payment. If the second credit is by grace and debt and grace are exclusive as grounds of the payment, credit alone cannot establish that payment was owed. -/
theorem debt (works believes debt grace credited : Nat → Prop)
    (w b : Nat)
    (worker : works w)
    (other : ¬ works b ∧ believes b)
    (wage : ∀ n, works n → debt n)
    (gift : ∀ n, ¬ works n → believes n → grace n ∧ credited n)
    (distinct : ∀ n, grace n → ¬ debt n) : debt w ∧ ∃ n, credited n ∧ ¬ debt n := by
  obtain ⟨free,credit⟩ := gift b other.1 other.2
  exact ⟨wage _ worker,_,credit,distinct _ free⟩

/-! Rom.4.6 Rom.4.7 Rom.4.8 Psa.31.1 Psa.31.2 | david | How far does Paul carry the second blessing from the psalm?
Both readings speak of forgiveness, covering and the absence of a charge of sin. The psalm goes on to mention freedom from guile. Paul’s citation stops with non-imputation. Projecting the psalm’s fuller description gives the cited properties without treating the shorter list as a test for guilelessness. -/
theorem david (attributed : Talmud.Person → Prop)
    (forgiven covered uncharged guileless : Prop)
    (source : attributed Catalog.david)
    (fullText : forgiven ∧ covered ∧ uncharged ∧ guileless) :
    attributed Catalog.david ∧ forgiven ∧ covered ∧ uncharged := by
  exact ⟨source,fullText.1,fullText.2.1,fullText.2.2.1⟩

/-! Rom.4.9 Rom.4.10 Rom.4.11 Gen.15.6 Gen.17.10 Gen.17.11 Gen.17.24 | abraham | Which event does Paul put first in the case of Abraham?
The question is about Abraham’s standing when the credit was given. Genesis reports belief and reckoning before it records circumcision at ninety-nine. Paul calls the later sign a seal of the earlier justice of faith. Under this ordering a prior sign cannot have been a prerequisite for that instance of credit. -/
theorem sequence (reckoning sign age : Talmud.Person → Nat)
    (beforeSign : reckoning Catalog.abraham < sign Catalog.abraham)
    (years : age Catalog.abraham = 99) :
    age Catalog.abraham < 100 ∧ ¬ (∀ p, sign p ≤ reckoning p) := by
  constructor
  · omega
  · intro h
    exact Nat.not_le_of_lt beforeSign (h _)

/-! Rom.4.11 Rom.4.12 Rom.4.16 | abraham | Who can claim the fatherhood described in the passage?
Paul extends the relation to believers without circumcision and to those who follow Abraham’s steps. If a follower from each side satisfies the respective conditions, the same fatherhood reaches both. The argument keeps the two people distinct by their relation to the sign. -/
theorem fatherhood (marked trusts follows : Nat → Prop)
    (father : Talmud.Person → Nat → Prop)
    (a b : Nat)
    (first : ¬ marked a ∧ trusts a)
    (second : marked b ∧ follows b)
    (unmarked : ∀ n, ¬ marked n → trusts n → father Catalog.abraham n)
    (markedPath : ∀ n, marked n → follows n → father Catalog.abraham n) :
    a ≠ b ∧ father Catalog.abraham a ∧ father Catalog.abraham b := by
  grind

/-! Rom.4.13 Rom.4.14 Rom.4.15 Rom.4.16 | abraham | What would be lost if inheritance were restricted to those of the law?
Paul argues that this restriction would empty faith and invalidate the promise to Abraham. He wants a promise secure for the whole seed, including those who share Abraham’s faith. Its asserted security excludes the proposed restriction. The reasoning does not turn belonging to the law into a disqualification. -/
theorem inheritance (onlyLaw voidFaith : Prop)
    (secure : Talmud.Person → Prop)
    (cost : onlyLaw → voidFaith ∧ ¬ secure Catalog.abraham)
    (firm : secure Catalog.abraham) : ¬ onlyLaw := by
  exact fun h => (cost h).2 firm

/-! Rom.4.15 |  | Which converse can be recovered from the statement about absence of law?
From absence of law implying absence of transgression, the contrapositive makes law necessary for transgression. The same conditional allows law to be present without an offence. Thus it gives no implication from presence of law alone to an actual transgression. -/
theorem transgression (law offence : Prop)
    (rule : ¬ law → ¬ offence) : (offence → law) ∧ ∃ l t : Prop, (¬ l → ¬ t) ∧ l ∧ ¬ t := by
  exact ⟨by grind,True,False,by simp⟩

/-! Rom.4.16 Rom.4.17 Rom.4.18 Rom.4.19 Gen.15.5 Gen.17.5 Gen.17.24 | abraham sarah | What does the comparison with the stars add to the title father of many nations?
Paul combines the declaration of fatherhood with the promise about seed given under the stars. He recognizes the obstacle of age and Sarah’s condition. The age of ninety-nine at the sign fits the description of nearly a hundred. The comparison with the stars supplies no exact count here. -/
theorem hope (years : Talmud.Person → Nat)
    (obstacle promised : Talmud.Person → Prop)
    (recorded : years Catalog.abraham = 99)
    (body : obstacle Catalog.sarah)
    (word : promised Catalog.abraham) :
    years Catalog.abraham + 1 = 100 ∧ obstacle Catalog.sarah ∧ promised Catalog.abraham := by
  refine ⟨?_,body,word⟩
  omega

/-! Rom.4.19 Rom.4.20 Rom.4.21 Rom.4.22 |  | What connects the promise with the reckoning in the presence of an obstacle?
The argument relies on Abraham’s conviction that the one who promises can perform. Confidence in this power and the bodily obstacle appear together. The model traces the reckoning through faith without requiring removal of the obstacle before belief. -/
theorem confidence (obstacle convinced strong credited : Prop)
    (given : obstacle ∧ convinced)
    (confidence : convinced → strong)
    (therefore : strong → credited) : credited ∧ ¬ (strong → ¬ obstacle) := by
  grind

/-! Rom.4.22 Rom.4.23 Rom.4.24 Rom.4.25 | jesus | Why record the earlier credit for later readers?
Paul explicitly extends the written account to his readers. Belief in the one who raised Jesus supplies the condition he names for them. The closing pair assigns the delivery to sins and the rising to justification. The application retains the condition on the readers while distinguishing the two events. -/
theorem application (trustsRaiserOf delivered raised : Talmud.Person → Prop)
    (credited : Prop)
    (events : delivered Catalog.jesus ∧ raised Catalog.jesus)
    (application : trustsRaiserOf Catalog.jesus → credited) :
    ∃ p, delivered p ∧ raised p ∧ (¬ credited → ¬ trustsRaiserOf p) := by
  exact ⟨_,events.1,events.2,fun h t => h (application t)⟩

end Bible.RomansAbraham

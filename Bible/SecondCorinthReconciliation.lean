import Bible.Catalog
import Bible.Conditions

namespace Bible.SecondCorinthReconciliation

/-! 2Co.5.1 2Co.5.2 2Co.5.3 2Co.5.4 2Co.5.5 |  | Does longing for a new dwelling amount to a wish to be unclothed?
The writer moves from an earthly dwelling to an eternal one, then to the image of clothing. The desired condition is being clothed upon, so that life absorbs mortality. The gift of the Spirit as pledge accompanies that hope. The express rejection of nakedness excludes equating the two desires. -/
theorem clothing (earthDissolves eternal clothedDesired nakedDesired pledge : Prop)
    (promise : earthDissolves → eternal)
    (desire : clothedDesired ∧ ¬ nakedDesired)
    (gift : pledge) :
    pledge ∧ (earthDissolves → eternal) ∧ ¬ (clothedDesired → nakedDesired) := by
  grind

/-! 2Co.5.6 2Co.5.7 2Co.5.8 2Co.5.9 |  | Which aim remains fixed across the two conditions of presence and absence?
Paul describes walking by faith while absent from the Lord and preferring presence with him. He gives the same aim of pleasing him for either case. An exhaustive division between presence and absence therefore establishes the aim even if a reader has not resolved which condition holds. -/
theorem aim (present seeksToPlease : Prop)
    (near : present → seeksToPlease)
    (far : ¬ present → seeksToPlease) : seeksToPlease := by
  by_cases p : present
  · exact near p
  · exact far p

/-! 2Co.5.9 2Co.5.10 2Co.5.11 | jesus | What is individual about a judgment that includes everyone?
Everyone is to appear before the judgment seat of Christ. The return to each is tied to that person's deeds. If two persons have differing assessments of their deeds, the rule assigns them distinct returns even before the same judge. The extra condition on the assessments is needed. -/
theorem seat (appearsBefore : Nat → Talmud.Person → Prop)
    (assessment received : Nat → Nat)
    (a b : Nat)
    (allAppear : ∀ n, appearsBefore n Catalog.jesus)
    (rule : ∀ n, received n = assessment n)
    (different : assessment a ≠ assessment b) :
    appearsBefore a Catalog.jesus ∧ appearsBefore b Catalog.jesus ∧ received a ≠ received b := by
  exact ⟨allAppear a,allAppear b,fun e => different ((rule a).symm.trans (e.trans (rule b)))⟩

/-! 2Co.5.11 2Co.5.12 2Co.5.13 |  | Why is the provision of an answer distinguished from self-commendation?
The writers say they provide an occasion for the readers to answer those who boast in appearance, while disclaiming a new self-commendation. Their words also distinguish what is directed to God from what serves the readers. One answer made available to the readers is enough to test the supposed equivalence. -/
theorem commendation (answer selfPraise servesReaders : Prop)
    (offer : answer)
    (denial : ¬ selfPraise)
    (use : answer → servesReaders) : servesReaders ∧ ¬ (answer ↔ selfPraise) := by
  grind

/-! 2Co.5.14 2Co.5.15 | jesus | What is universal in the premise and what is restricted to the living in the purpose?
Paul reasons from the death of Christ for all to a conclusion about all. He then addresses the way those who live are to live. Index the conclusion by everyone and the purpose by a further condition. Applying both to a living person keeps the scope of the purpose explicit. -/
theorem forAll (diedFor : Talmud.Person → Nat → Prop)
    (liveFor : Nat → Talmud.Person → Prop)
    (dead living : Nat → Prop)
    (act : ∀ n, diedFor Catalog.jesus n)
    (judgment : (∀ n, diedFor Catalog.jesus n) → ∀ n, dead n)
    (purpose : ∀ n, diedFor Catalog.jesus n → living n → liveFor n Catalog.jesus) :
    ∀ n, living n → dead n ∧ liveFor n Catalog.jesus := by
  exact fun n h => ⟨judgment act n,purpose n (act n) h⟩

/-! 2Co.5.16 2Co.5.17 | jesus | What is excluded when the old is said to have passed away?
Paul contrasts a past manner of knowing Christ with his present one, then describes the new creation in Christ. Apply the earlier renewal argument at an arbitrary person. Retention of the old in the specified sense conflicts with the description, and membership yields the positive condition of newness as well. -/
theorem renewal (inPerson : Nat → Talmud.Person → Prop)
    (old fresh : Nat → Prop)
    (rule : ∀ n, inPerson n Catalog.jesus → ¬ old n ∧ fresh n) :
    ∀ n, (old n → ¬ inPerson n Catalog.jesus) ∧ (inPerson n Catalog.jesus → fresh n) := by
  exact fun n => ⟨Conditions.renewal _ _ _ (rule n),fun h => (rule n h).2⟩

/-! 2Co.5.18 2Co.5.19 2Co.5.20 | jesus | How can the reconciled become bearers of an appeal for reconciliation?
The writers say they have received reconciliation through Christ and the ministry of reconciliation. They then call themselves ambassadors for Christ. If both the reconciliation and the commission belong to one person, that person can be both recipient and messenger. No premise makes every recipient a commissioned ambassador. -/
theorem embassy (reconciledBy represents : Nat → Talmud.Person → Prop)
    (entrusted : Nat → Prop)
    (writers : ∃ n, reconciledBy n Catalog.jesus ∧ entrusted n)
    (mission : ∀ n, entrusted n → represents n Catalog.jesus) :
    ∃ n, reconciledBy n Catalog.jesus ∧ represents n Catalog.jesus := by
  obtain ⟨n,h,g⟩ := writers
  exact ⟨n,h,mission _ g⟩

/-! 2Co.5.19 2Co.5.20 2Co.5.21 | jesus | Why does the last sentence need two predicates concerning sin?
After the appeal made on Christ's behalf, the one described as knowing no sin is also said to have been made sin for others. Identifying these predicates would turn the pair of assertions into a contradiction. The distinction does not decide the further interpretation of the second expression. -/
theorem distinction (knewSin madeSinForUs : Talmud.Person → Prop)
    (first : ¬ knewSin Catalog.jesus)
    (second : madeSinForUs Catalog.jesus) : ¬ ∀ p, madeSinForUs p ↔ knewSin p := by
  exact fun rule => first ((rule _).mp second)

end Bible.SecondCorinthReconciliation

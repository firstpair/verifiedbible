import Bible.Catalog

namespace Bible.RomansOlive

/-! Rom.11.1 Rom.11.2 | paul israel abraham tribe-benjamin benjamin | How can Paul himself serve as a witness against total rejection?
Paul identifies himself as an Israelite, a descendant of Abraham and a member of the tribe of Benjamin. Treating his own case as one retained member suffices to refute a universal rejection. The register distinguishes Benjamin from the tribe bearing his name. -/
theorem self (descends : Talmud.Person → Talmud.Person → Prop)
    (tribeOf : Talmud.Person → Catalog.Entry)
    (namedFor : Catalog.Entry → Talmud.Person)
    (kept : Talmud.Person → Prop)
    (identity : descends Catalog.paul Catalog.israel ∧ descends Catalog.paul Catalog.abraham)
    (tribe : tribeOf Catalog.paul = Catalog.«tribe-benjamin»)
    (name : namedFor Catalog.«tribe-benjamin» = Catalog.benjamin)
    (witness : kept Catalog.paul) :
    namedFor (tribeOf Catalog.paul) = Catalog.benjamin ∧ descends Catalog.paul Catalog.abraham ∧ ¬ (∀ p, descends p Catalog.israel → ¬ kept p) := by
  exact ⟨by rw [tribe,name],identity.2,fun h => h _ identity.1 witness⟩

/-! Rom.11.2 Rom.11.3 Rom.11.4 Rom.11.5 1Ki.19.10 1Ki.19.14 1Ki.19.18 | elijah israel baal | How much does the reply to Elijah establish about the present remnant?
Elijah describes himself as left alone when pleading against Israel. The answer gives seven thousand who had not bowed to Baal. This count defeats the claim that only one remains. Paul transfers the existence of a remnant to his own time. The analogy alone does not transfer the exact number. -/
theorem alone (reports : Talmud.Person → Talmud.Person → Nat)
    (unbowed : Catalog.Entry → Nat)
    (plea : reports Catalog.elijah Catalog.israel = 1)
    (answer : unbowed Catalog.baal = 7000) :
    reports Catalog.elijah Catalog.israel < unbowed Catalog.baal ∧ ∃ now : Nat, 0 < now ∧ now ≠ unbowed Catalog.baal := by
  exact ⟨by omega,2,by omega⟩

/-! Rom.11.5 Rom.11.6 Rom.11.7 | israel | Can election by grace be treated as payment for works in the same respect?
Paul describes the present remnant according to grace. He excludes works as the ground on which that grace is given. He then distinguishes those who obtained what Israel sought from the rest. Applying the first exclusion to a member of the remnant provides a case of attainment without a claim of payment. -/
theorem grace (sought : Talmud.Person → Prop)
    (remnant grace wages obtained : Nat → Prop)
    (goal : sought Catalog.israel)
    (existsMember : ∃ n, remnant n)
    (choice : ∀ n, remnant n → grace n ∧ obtained n)
    (exclusion : ∀ n, grace n → ¬ wages n) :
    sought Catalog.israel ∧ ∃ n, obtained n ∧ ¬ wages n := by
  obtain ⟨n,h⟩ := existsMember
  exact ⟨goal,n,(choice n h).2,exclusion n (choice n h).1⟩

/-! Rom.11.7 Rom.11.8 Rom.11.9 Rom.11.10 Deu.29.4 Isa.29.10 Psa.68.23 Psa.68.24 | david | Which image connects the two citations about insensibility?
Eyes that do not see and ears that do not hear accompany the spirit of insensibility. The words attributed to David move from the table as snare to darkened eyes and a bent back. Sight links the descriptions. Hearing and the table enter at different points. -/
theorem eyes (attributed : Talmud.Person → Prop)
    (first second : Nat → Prop)
    (eyes ears table back : Nat)
    (source : attributed Catalog.david)
    (earlier : first eyes ∧ first ears)
    (later : second table ∧ second eyes ∧ second back) :
    attributed Catalog.david ∧ first ears ∧ second table ∧ second back ∧ ∃ image, first image ∧ second image := by
  exact ⟨source,earlier.2,later.1,later.2.2,_,earlier.1,later.2.1⟩

/-! Rom.11.11 Rom.11.12 Rom.11.13 Rom.11.14 Rom.11.15 | paul gentile | Why does Paul speak of his own ministry to Gentiles in an argument about his kin?
The benefit reaching Gentiles supplies the occasion for emulation. Paul honours his ministry in the hope of saving some of his kin. Formalizing emulation as a hoped-for means keeps the stated aim distinct from a report that everyone has already responded. -/
theorem emulation (apostleTo : Talmud.Person → Catalog.Entry → Prop)
    (benefit : Catalog.Entry → Prop)
    (hopesForEmulation aim : Prop)
    (service : apostleTo Catalog.paul Catalog.gentile)
    (effect : benefit Catalog.gentile)
    (occasion : benefit Catalog.gentile → hopesForEmulation)
    (hope : apostleTo Catalog.paul Catalog.gentile → hopesForEmulation → aim) :
    hopesForEmulation ∧ aim := by
  exact ⟨occasion effect,hope service (occasion effect)⟩

/-! Rom.11.16 Rom.11.17 Rom.11.18 |  | Which way does support run after a wild branch is grafted in?
The analogy begins with firstfruit and lump, then turns to root and branches. The graft shares in the richness of the olive. Paul answers boasting by explicitly reversing the proposed direction of support. Sharing the nourishment does not make the graft the support of the root. -/
theorem root (supports : Nat → Nat → Prop)
    (shares : Nat → Prop)
    (root graft : Nat)
    (part : shares graft)
    (direction : supports root graft ∧ ¬ supports graft root) :
    root ≠ graft ∧ ¬ (∀ n, shares n → supports n root) := by
  refine ⟨?_,fun h => direction.2 (h _ part)⟩
  intro h
  subst graft
  exact direction.2 direction.1

/-! Rom.11.19 Rom.11.20 Rom.11.21 Rom.11.22 |  | Why does present standing give no unconditional guarantee to the graft?
The addressee stands by faith. The warning concerns continued participation in goodness and the consequence of failing to continue. If the branch is retained, the warning requires continuance. Merely citing the earlier graft does not remove this condition. -/
theorem standing (stood continues cut : Prop)
    (graft : stood)
    (warning : ¬ continues → cut) :
    stood ∧ (¬ cut → continues) ∧ (¬ continues → ¬ (stood → ¬ cut)) := by
  grind

/-! Rom.11.22 Rom.11.23 Rom.11.24 |  | What condition distinguishes a broken branch from one that stays broken?
Paul says God can graft the natural branches in again and connects that prospect to leaving unbelief. The example of a wild graft supports the claim of ability. Given ability and the stated condition, a refusal to allow any regrafting conflicts with even one branch leaving unbelief. -/
theorem returning (natural abandons grafted : Nat → Prop)
    (able : Prop)
    (power : able)
    (promise : ∀ n, natural n → abandons n → able → grafted n) :
    ¬ (∀ n, natural n → ¬ grafted n) ∨ ¬ (∃ n, natural n ∧ abandons n) := by
  by_cases h : ∃ n, natural n ∧ abandons n
  · obtain ⟨n,a,b⟩ := h
    exact Or.inl (fun no => no n a (promise n a b power))
  · exact Or.inr h

/-! Rom.11.25 Rom.11.26 Rom.11.27 Isa.59.20 Isa.59.21 Isa.27.9 | gentile israel jerusalem | How do the partial blindness and the promise of deliverance differ in scope?
The blindness in Israel is qualified as partial and given a limit in relation to the Gentiles. Paul then speaks of all Israel, deliverance out of Sion and removal of sins. Isaiah 59 here describes the redeemer coming to Sion. Both passages name the same place while assigning it different roles. The model distinguishes partial blindness now from the promised scope of salvation. -/
theorem sion (people blind saved : Talmud.Person → Nat → Prop)
    (fullness : Catalog.Entry → Nat)
    (fromPlace toPlace : Catalog.Entry → Prop)
    (now : Nat)
    (timing : now < fullness Catalog.gentile)
    (part : ∃ n, people Catalog.israel n ∧ ¬ blind Catalog.israel n)
    (promise : ∀ n, people Catalog.israel n → saved Catalog.israel n)
    (direction : fromPlace Catalog.jerusalem ∧ toPlace Catalog.jerusalem) :
    now ≠ fullness Catalog.gentile ∧ (∃ p, fromPlace p ∧ toPlace p) ∧ ∃ n, saved Catalog.israel n ∧ ¬ blind Catalog.israel n := by
  obtain ⟨n,h,b⟩ := part
  exact ⟨Nat.ne_of_lt timing,⟨_,direction⟩,n,promise n h,b⟩

/-! Rom.11.28 Rom.11.29 |  | How can the same people be described as enemies and beloved?
Paul attaches the first description to the gospel in relation to the addressees. He attaches the second to election for the fathers’ sake and invokes the enduring call. Indexing the descriptions by their stated respects prevents drawing opposite conclusions in the same respect. -/
theorem respects (enemy beloved : Nat → Prop)
    (gospel election : Nat)
    (first : enemy gospel)
    (second : beloved election)
    (exclusive : ∀ n, enemy n → ¬ beloved n) : gospel ≠ election := by
  exact fun eq => exclusive _ (eq ▸ first) second

/-! Rom.11.30 Rom.11.31 Rom.11.32 |  | How does the shift from past to present serve the comparison of mercy?
The addressees’ earlier unbelief and mercy now received supply the example for a second group’s present unbelief and prospect of mercy. The former case already disproves a rule that earlier unbelief excludes any later mercy. The statement of purpose for all need not assign one date to both groups. -/
theorem mercy (unbelieving mercy : Nat → Nat → Prop)
    (audience other past now : Nat)
    (order : past < now)
    (earlier : unbelieving audience past)
    (gift : mercy audience now)
    (current : unbelieving other now) :
    unbelieving other now ∧ ¬ (∀ n a b, a < b → unbelieving n a → ¬ mercy n b) := by
  exact ⟨current,fun h => h audience past now order earlier gift⟩

/-! Rom.11.33 Rom.11.34 Rom.11.35 Rom.11.36 Isa.40.13 Job.41.2 |  | What does the doxology deny about human claims on God?
After speaking of unsearchable judgments Paul asks about a counsellor and about a prior gift requiring repayment. Isaiah and Job supply corresponding questions. Under their negative answers, neither proposed ground for priority gives a human claimant standing. The depth here describes wisdom. -/
theorem counsel (taught advanced : Nat → Prop)
    (noTeacher : ¬ ∃ n, taught n)
    (noCreditor : ¬ ∃ n, advanced n) : ¬ ∃ n, taught n ∨ advanced n := by
  rintro ⟨n,h | h⟩
  · exact noTeacher ⟨_,h⟩
  · exact noCreditor ⟨_,h⟩

end Bible.RomansOlive

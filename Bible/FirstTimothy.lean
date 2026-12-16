namespace Bible.FirstTimothy

/-! 1Ti.1.3 1Ti.1.4 1Ti.1.5 | paul timothy ephesus macedonia | What distinguishes the aim of the charge from a distraction?
Timothy is asked to remain at Ephesus. The letter contrasts disputes over genealogies with the love that the charge aims to foster. On the stated test, multiplying questions alone cannot count as achieving the aim. -/
theorem charge (disputes love achieved : Prop) (aim : achieved → love) :
    disputes ∧ ¬ love → ¬ achieved := by exact fun h a => h.2 (aim a)

/-! 1Ti.1.8 1Ti.1.9 | paul timothy | Does praise for lawful use of the law endorse every use?
One lawful use may be good while another use is neither lawful nor good. A two-case model satisfies the conditional and refutes the unrestricted conclusion. -/
theorem lawful : ∃ lawfulUse good : Bool → Prop,
    (∀ x, lawfulUse x → good x) ∧ (∃ x, lawfulUse x) ∧ ¬ (∀ x, good x) := by
  exact ⟨fun x => x = true,fun x => x = true,fun _ h => h,⟨true,rfl⟩,fun h => Bool.noConfusion (h false)⟩

/-! 1Ti.1.13 1Ti.1.14 1Ti.1.15 1Ti.1.16 | paul jesus | What is the difference between the reason for mercy and its purpose?
The letter connects past ignorance in unbelief to mercy in Paul’s own case. It gives the display of patience to future believers as a purpose. These premises concern this example and do not quantify over all wrongdoers. -/
theorem patience (ignorant unbelieving mercy exampleForOthers : Prop)
    (reason : ignorant ∧ unbelieving → mercy) (purpose : mercy → exampleForOthers)
    (i : ignorant) (u : unbelieving) : mercy ∧ exampleForOthers := by
  have m := reason ⟨i,u⟩
  exact ⟨m,purpose m⟩

/-! 1Ti.1.18 1Ti.1.19 1Ti.1.20 | timothy paul hymenaeus alexander | Do the two names exhaust the people described as shipwrecked in faith?
Hymeneus and Alexander are identified as members of the group. Model the names by two distinct positions. A third position may also belong without contradicting either identification. The model leaves the historical total open. -/
theorem shipwreck : ∃ group : Fin 3 → Prop,
    group 0 ∧ group 1 ∧ ¬ (∀ p, group p → p = 0 ∨ p = 1) := by
  refine ⟨fun _ => True,True.intro,True.intro,?_⟩
  intro all
  have impossible := all 2 True.intro
  exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)) impossible

/-! 1Ti.2.1 1Ti.2.2 1Ti.2.3 1Ti.2.4 | timothy | Do the named rulers exhaust those for whom prayer is requested?
The general request covers all people. Singling out kings and those in authority cannot exclude someone who has neither role. -/
theorem intercession {Person : Type} (king authority prayFor : Person → Prop)
    (all : ∀ p, prayFor p) (p : Person) : (king p ∨ authority p → prayFor p) ∧
    (¬ king p ∧ ¬ authority p → prayFor p) := by
  exact ⟨fun _ => all p,fun _ => all p⟩

/-! 1Ti.2.8 | timothy | Does a change of place remove the restriction on anger and contention?
Apply the same stated standard at any location. Either anger or contention conflicts with the conjunction the letter requires. -/
theorem place {Location : Type} (fits angry quarrels : Location → Prop)
    (standard : ∀ l, fits l → ¬ angry l ∧ ¬ quarrels l)
    (l : Location) : angry l ∨ quarrels l → ¬ fits l := by
  exact fun h f => h.elim (standard l f).1 (standard l f).2

/-! 1Ti.2.15 |  | Can the conditional be reduced to a claim about childbearing alone?
The clause also names continuance in faith, love, sanctification and sobriety. In a truth assignment with only childbearing affirmed, the conditional can hold while its conclusion is false. This tests a proposed simplification without settling the identity of the subject. -/
theorem continuance : ∃ birth faith love holiness sobriety saved : Prop,
    (birth ∧ faith ∧ love ∧ holiness ∧ sobriety → saved) ∧ birth ∧ ¬ saved := by
  exact ⟨True,False,False,False,False,False,fun h => h.2.1,True.intro,id⟩

/-! 1Ti.3.1 1Ti.3.2 1Ti.3.6 1Ti.3.7 | timothy | Does aspiring to a good work establish eligibility?
The passage commends the work but separately requires a good reputation outside the community and excludes a novice. Either defect can disqualify someone who desires good work. -/
theorem oversight (aspires goodWork eligible novice reputation : Prop)
    (commend : aspires → goodWork) (conditions : eligible → ¬ novice ∧ reputation)
    (a : aspires) (defect : novice ∨ ¬ reputation) : goodWork ∧ ¬ eligible := by
  exact ⟨commend a,fun e => defect.elim (conditions e).1 (fun n => n (conditions e).2)⟩

/-! 1Ti.3.14 1Ti.3.15 | paul timothy | Does preparing instructions for a delay predict a delay?
The writer hopes to arrive soon and supplies guidance should he be delayed. That combination is consistent with timely arrival. -/
theorem arrival : ∃ hopesSoon delayed guidance : Prop,
    hopesSoon ∧ (delayed → guidance) ∧ guidance ∧ ¬ delayed := by
  exact ⟨True,False,True,True.intro,fun _ => True.intro,True.intro,id⟩

/-! 1Ti.4.9 1Ti.4.10 | paul | Is enduring reproach incompatible with hope?
Hope is given as the motive for continuing the work. In this report both hope and reproach occur, so reproach cannot establish absence of hope. -/
theorem labour (hope works reviled : Prop) (reason : hope → works)
    (trust : hope) (cost : reviled) : works ∧ ¬ (reviled → ¬ hope) := by
  exact ⟨reason trust,fun h => h cost trust⟩

/-! 1Ti.5.3 1Ti.5.4 1Ti.5.8 1Ti.5.16 | timothy | How is provision for relatives connected to relief for others?
Household provision is intended to leave the community able to assist those without support. State that resource premise explicitly. The rebuke for neglect is separate from the intended effect of provision. -/
theorem support (family provides available neglect rebuke : Prop)
    (capacity : family ∧ provides → available) (warning : neglect → rebuke)
    (f : family) : (provides → available) ∧ (¬ rebuke → ¬ neglect) := by
  exact ⟨fun p => capacity ⟨f,p⟩,fun n h => n (warning h)⟩

/-! 1Ti.5.11 1Ti.5.12 1Ti.5.13 1Ti.5.14 | timothy | Is the warning about a broken commitment a condemnation of every marriage?
The stated ground for censure is setting aside an earlier commitment. A case of marriage without that breach and without censure is consistent with this warning and the following recommendation. -/
theorem commitment : ∃ married breach censured : Prop,
    (breach → censured) ∧ married ∧ ¬ breach ∧ ¬ censured := by
  exact ⟨True,False,False,id,True.intro,id,id⟩

/-! 1Ti.5.19 1Ti.5.20 1Ti.5.21 | timothy jesus | Can favour toward either side waive the witness requirement?
The letter calls for two or three witnesses before receiving an accusation against an elder. Apply the same lower bound to either side. A single witness does not meet it, and the bound itself implies no verdict. -/
theorem witnesses (accept : Bool → Nat → Prop)
    (rule : ∀ side n, accept side n → n = 2 ∨ n = 3) :
    ∀ side n, n < 2 → ¬ accept side n := by
  intro side n few h
  have count := rule side n h
  omega

/-! 1Ti.5.22 1Ti.5.24 1Ti.5.25 | timothy | Is the first appearance of a deed necessarily its only chance to be seen?
The passage distinguishes what is manifest already from what becomes known later. Given eventual disclosure, absence of present evidence leaves the later alternative. -/
theorem manifest (now later : Prop) (disclosure : now ∨ later) :
    ¬ now → later := by exact Or.resolve_left disclosure

/-! 1Ti.6.1 1Ti.6.2 | timothy | What inference from shared belief does the letter reject?
Within the relationship addressed by the letter, shared faith is offered as a reason for service. Treating that same fact as permission for contempt conflicts with the stated instruction. This formalizes the address without endorsing slavery. -/
theorem brothers (believing service contempt : Prop)
    (instruction : believing → service ∧ ¬ contempt) (b : believing) :
    service ∧ ¬ (believing → contempt) := by
  exact ⟨(instruction b).1,fun h => (instruction b).2 (h b)⟩

/-! 1Ti.6.3 1Ti.6.4 1Ti.6.5 | timothy jesus | Which premises trigger the warning about disputes?
The passage joins contrary teaching to rejection of sound words before describing pride and disputes. If a contrary teacher avoids the described disputes, the conjunction cannot hold under this characterization. -/
theorem disputes (contrary rejects proud quarrels : Prop)
    (description : contrary ∧ rejects → proud ∧ quarrels)
    (c : contrary) (quiet : ¬ quarrels) : ¬ rejects := by
  exact fun r => quiet (description ⟨c,r⟩).2

end Bible.FirstTimothy

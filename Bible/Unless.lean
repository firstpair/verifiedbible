namespace Bible.Unless

/-! Gen.30.15 Gen.30.16 | rachel leah | Does Leah’s complaint mean that her husband was taken on condition of the mandrakes?
The complaint adds one grievance to another. The subsequent exchange is a separate agreement linking the mandrakes with the evening visit. -/
theorem mandrakes (earlier transfer visit : Prop) (complaint : earlier)
    (bargain : transfer → visit) (given : transfer) : earlier ∧ visit :=
  ⟨complaint, bargain given⟩

/-! Gen.31.42 Psa.93.17 Psa.118.92 | israel | Does the possibility of ruin without help amount to certain ruin?
Jacob says perhaps and the psalms speak of near or possible loss. Two possible outcomes without help suffice to refute the leap to necessity. -/
theorem possibleLoss {World : Type} (help loss : World → Prop)
    (risk : ∃ w, ¬ help w ∧ loss w) (alternative : ∃ w, ¬ help w ∧ ¬ loss w) :
    (∃ w, ¬ help w ∧ loss w) ∧ ¬ (∀ w, ¬ help w → loss w) := by
  obtain ⟨x, absent, safe⟩ := alternative
  exact ⟨risk, fun certain => safe (certain x absent)⟩

/-! Gen.43.3 Gen.43.4 Gen.43.5 | judah joseph benjamin israel | Why does Judah decline the journey without Benjamin?
Joseph’s condition denies an audience. The decision to stay also needs Judah’s judgment that a journey without an audience is pointless. -/
theorem journey (sent audience go : Prop) (condition : ¬ sent → ¬ audience)
    (purpose : go → audience) (refusal : ¬ sent) : ¬ go :=
  fun trip => condition refusal (purpose trip)

/-! Gen.43.9 Gen.44.32 | judah benjamin israel | Which failure activates Judah’s personal liability?
Judah repeats his own undertaking. Keeping the two parts of the return together shows why completing only the journey would not discharge it. -/
theorem liability (back restored liable : Prop)
    (pledge : ¬ (back ∧ restored) → liable) (incomplete : ¬ back ∨ ¬ restored) : liable :=
  pledge (fun both => incomplete.elim (fun h => h both.1) (fun h => h both.2))

/-! Exo.33.15 Exo.33.16 | moses | What does the proposed sign distinguish from the favor itself?
Moses asks for presence as evidence. The argument leaves open the possibility that favor exists without being recognized. -/
theorem recognition (presence recognized favor : Prop)
    (sign : ¬ presence → ¬ recognized) (absent : ¬ presence) (gift : favor) :
    favor ∧ ¬ recognized :=
  ⟨gift, sign absent⟩

/-! Lev.16.2 Lev.16.3 | moses aaron | Does either offering alone meet the stated prerequisites for entry?
Entry here means permitted entry. Only two prerequisites are examined, so no converse is assumed. -/
theorem entry (allowed calf ram : Prop) (rule : allowed → calf ∧ ram)
    (missing : ¬ calf ∨ ¬ ram) : ¬ allowed :=
  fun a => missing.elim (fun h => h (rule a).1) (fun h => h (rule a).2)

/-! Num.22.32 Num.22.33 | balaam | What contrast does the angel’s counterfactual draw?
The two lives are distinct. Under the stated alternative, the survival of the animal would not entail the survival of its rider. -/
theorem rider (turn riderLives animalLives : Prop)
    (alternative : ¬ turn → ¬ riderLives ∧ animalLives) (noTurn : ¬ turn) :
    animalLives ∧ ¬ (animalLives → riderLives) :=
  ⟨(alternative noTurn).2, fun same => (alternative noTurn).1 (same (alternative noTurn).2)⟩

/-! Jdg.11.25 Jdg.11.26 | jephthah balak | Which objections could distinguish the present claim from Balak’s precedent?
Model Jephthah’s challenge as a demand for superior standing or a prior contest. The completeness of those alternatives is a premise of his appeal. -/
theorem precedent (claim superior contested : Prop) (challenge : claim → superior ∨ contested)
    (parity : ¬ superior) (undisputed : ¬ contested) : ¬ claim :=
  fun c => (challenge c).elim parity undisputed

/-! 1Sa.19.11 1Sa.19.12 | michal david saul | Does Michol’s warning itself guarantee the outcome of departure?
The warning rules out one combination. Two Boolean cases show that departure is consistent with either outcome under the warning alone. -/
theorem warning :
    ∃ left : Bool, left = true ∧ ∀ lives : Bool, (left = false → lives = false) := by
  exact ⟨true, rfl, fun _ h => by contradiction⟩

/-! 1Sa.26.10 1Sa.26.11 | david saul | What is common to the alternatives David lists?
David declines personal agency. Each alternative is modeled as compatible with the refusal, without predicting which one will occur. -/
theorem alternatives (a b c refrain : Prop) (possible : a ∨ b ∨ c)
    (first : a → refrain) (second : b → refrain) (third : c → refrain) : refrain :=
  possible.elim first (fun rest => rest.elim second third)

/-! 2Sa.3.9 2Sa.3.10 | abner david | What would count as breach of Abner’s oath?
The transfer and establishment describe the joint undertaking. Invoking a penalty does not establish that a breach has occurred. -/
theorem oath (transfer establish breach : Prop)
    (terms : breach ↔ ¬ (transfer ∧ establish)) :
    ¬ breach ↔ transfer ∧ establish := by
  rw [terms]
  exact ⟨Classical.byContradiction, fun h no => no h⟩

/-! 2Sa.5.6 2Sa.5.7 | david jerusalem | What can the reported capture establish against the Jebusites’ boast?
Read the report as successful entry. If the boast is retained as a strict conditional, its exception must hold. The report alone leaves the truth of the boast open. -/
theorem boast (entered exception : Prop) (capture : entered) :
    (entered → exception) ↔ exception :=
  ⟨fun rule => rule capture, fun h _ => h⟩

/-! 2Sa.7.18 2Sa.7.19 | david | Does the additional promise replace the favor already received?
David marvels at two gifts. The phrase adds a future promise to an existing favor, so removing the promise from the account would still leave the earlier favor. -/
theorem house (past future : Prop) (already : past) (promise : future) :
    (past ∧ future) ∧ ¬ (past → ¬ future) :=
  ⟨⟨already, promise⟩, fun denial => denial already promise⟩

/-! Tob.7.10 | tobias-younger sara-raguel raguel-tob | Which actions does Tobias postpone pending the promise?
Both eating and drinking are deferred until the petition is granted and the promise made. Either action therefore presupposes the promise. -/
theorem meal (eats drinks grant promise : Prop)
    (vow : ¬ (grant ∧ promise) → ¬ eats ∧ ¬ drinks)
    (act : eats ∨ drinks) : promise := by
  apply Classical.byContradiction
  intro no
  exact act.elim (vow (fun h => no h.2)).1 (vow (fun h => no h.2)).2

/-! Est.2.14 | esther | Can royal desire alone authorize a return?
The order naming the woman is a separate requirement. Its absence excludes authorization even given the king’s desire. -/
theorem summons (desire named allowed : Prop) (rule : allowed → desire ∧ named)
    (wants : desire) (noOrder : ¬ named) : desire ∧ ¬ allowed :=
  ⟨wants, fun h => noOrder (rule h).2⟩

/-! Psa.126.1 |  | How are the builder and the watchman parallel?
Each undertaking needs the corresponding divine aid. Success in either case excludes absence of the relevant aid. -/
theorem guard (built kept builds keeps : Prop)
    (house : ¬ builds → ¬ built) (city : ¬ keeps → ¬ kept)
    (success : built ∧ kept) : builds ∧ keeps := by
  exact ⟨Classical.byContradiction (fun h => house h success.1),
         Classical.byContradiction (fun h => city h success.2)⟩

/-! Pro.4.16 |  | How do the two descriptions of lost sleep reinforce each other?
Read the parallel clauses about the same wrongdoers and the same night. Both descriptions then constrain the conditions of their rest. -/
theorem sleep (rest evil stumble : Prop) (one : rest → evil) (two : rest → stumble) :
    rest → evil ∧ stumble :=
  fun r => ⟨one r, two r⟩

/-! Pro.18.2 |  | What sort of advice would this listener reject?
The characterization restricts what is received. Agreement with a prior opinion does not establish that the advice is wise. -/
theorem advice {α : Type} (received agrees : α → Prop) (rule : ∀ x, received x → agrees x)
    (counsel : α) (newIdea : ¬ agrees counsel) : ¬ received counsel :=
  fun r => newIdea (rule counsel r)

/-! Sir.7.6 |  | Why should vulnerability to pressure deter an applicant for judgment?
The reading treats courage under pressure as part of the ability demanded by the counsel. -/
theorem judge (fit strong afraid : Prop) (requirement : fit → strong)
    (risk : afraid → ¬ strong) (fear : afraid) : ¬ fit :=
  fun h => risk fear (requirement h)

/-! Sir.27.4 |  | Does the warning promise security to everyone who is diligent?
A case with diligence and loss satisfies the warning while contradicting the proposed assurance. -/
theorem diligence : ¬ (∀ care loss : Prop, (¬ care → loss) → care → ¬ loss) :=
  fun assurance => assurance True True (fun _ => trivial) trivial trivial

/-! Isa.5.8 Isa.5.9 Isa.5.10 | isaiah | What scale of shortfall illustrates the oracle?
The oath-like wording announces desolation. The following example compares seed and harvest in bushels, keeping the area example separate. -/
theorem shortfall (seed yieldCount : Nat) (sown : seed = 30) (reaped : yieldCount = 3) :
    10 * yieldCount = seed ∧ seed - yieldCount = 27 := by omega

/-! Dan.2.5 Dan.2.6 | daniel | Would an interpretation alone meet the king’s demand?
The demand has two components. Giving a meaning while omitting the dream still falls under the announced sanction. -/
theorem dream (report meaning sanction : Prop)
    (decree : ¬ (report ∧ meaning) → sanction) (partialAnswer : meaning ∧ ¬ report) : sanction :=
  decree (fun h => partialAnswer.2 h.1)

/-! Dan.6.4 Dan.6.5 | daniel | Why do the officials turn to the subject of Daniel’s religion?
Given the two kinds of complaint considered, elimination of misconduct in office leaves only the religious category. -/
theorem accusation (complaint office religion : Prop) (scope : complaint → office ∨ religion)
    (faithful : ¬ office) : complaint → religion :=
  fun h => (scope h).resolve_left faithful

/-! 1Ma.3.53 |  | What dependence is expressed by the question about standing?
The appeal treats aid as necessary. The prayer makes no claim here that aid alone would suffice. -/
theorem stand (aid standFirm : Prop) (question : ¬ aid → ¬ standFirm)
    (stood : standFirm) : aid :=
  Classical.byContradiction (fun h => question h stood)

/-! 1Ma.6.26 1Ma.6.27 |  | What does the report predict if the appeal goes unanswered?
Keep both predicted consequences. Failure of either would challenge the report’s joint forecast under the stated condition. -/
theorem forecast (response escalation inability : Prop)
    (report : ¬ response → escalation ∧ inability)
    (counter : ¬ escalation ∨ ¬ inability) : response :=
  Classical.byContradiction (fun h =>
    counter.elim (fun a => a (report h).1) (fun b => b (report h).2))

/-! 1Ma.7.35 2Ma.14.33 | machabeus | Do the parallel oaths have identical conditions?
One account mentions a peaceful return as well as the unmet demand. A missing return separates the triggers even if the demand is unmet in both accounts. -/
theorem oaths (demand returnInPeace : Prop) (unmet : ¬ demand) (absent : ¬ returnInPeace) :
    ¬ (¬ demand ∧ returnInPeace) ∧ ¬ demand :=
  ⟨fun h => absent h.2, unmet⟩

/-! Mat.5.20 | jesus | Does equality meet the stated standard?
Use an ordered score only to express the strict comparison. Matching the benchmark leaves the requirement unmet. -/
theorem threshold (actual benchmark : Nat) (enter : Prop)
    (rule : enter → actual > benchmark) (equal : actual = benchmark) : ¬ enter := by
  intro h
  have := rule h
  omega

/-! Mat.12.29 Mrk.3.27 | jesus | What temporal order is common to the two versions of the parable?
Represent the two events by their positions in the story. The word first rules out simultaneous occurrence in either account. -/
theorem order (firstEvent laterEvent : Nat) (prior : firstEvent < laterEvent) :
    firstEvent ≠ laterEvent ∧ ¬ laterEvent < firstEvent := by omega

/-! Mat.18.3 Mat.18.4 | jesus | How does humility enter the example of the child?
Treat humility as the feature of likeness specified by the next verse. Entry then requires both turning and humility. -/
theorem child (enter turn likeChild humble : Prop)
    (condition : enter → turn ∧ likeChild) (likeness : likeChild → humble) :
    enter → turn ∧ humble :=
  fun e => ⟨(condition e).1, likeness (condition e).2⟩

/-! Mat.24.22 Mrk.13.20 | jesus | Does shortening alone imply universal preservation?
Both passages exclude any survivors in the absence of shortening. A two-person counterexample shows why the converse with universal scope fails. -/
theorem shortened :
    ¬ (∀ (short : Prop) (saved : Bool → Prop),
      (¬ short → ∀ p, ¬ saved p) → short → ∀ p, saved p) := by
  intro claim
  have h := claim True (fun p => p = true) (fun no => (no trivial).elim) trivial false
  contradiction

/-! Mrk.7.4 | jesus | When does the reported custom constrain a meal?
The narrative describes a practice on return from the market. Preserve that setting as an explicit restriction. -/
theorem market (returned washed ate : Prop) (practice : returned → ¬ washed → ¬ ate)
    (meal : ate) : ¬ returned ∨ washed := by
  by_cases h : returned
  · exact Or.inr (Classical.byContradiction (fun no => practice h no meal))
  · exact Or.inl h

/-! Luk.9.13 Luk.9.14 Luk.9.16 Luk.9.17 | jesus | Which assumption behind the suggestion of buying food is challenged by the outcome?
On the narrative reading that no purchase intervened, everyone ate anyway. This rules out treating purchase as necessary given the initial stock. -/
theorem provision (smallStock bought fed : Prop) (initial : smallStock)
    (noPurchase : ¬ bought) (outcome : fed) : ¬ (smallStock → fed → bought) :=
  fun necessary => noPurchase (necessary initial outcome)

/-! Luk.13.2 Luk.13.3 Luk.13.4 Luk.13.5 | jesus | Does the repeated warning single out the victims as worse sinners?
The two examples reject a comparative judgment while the conditional warning ranges over the audience. Its scope includes any listener regardless of rank. -/
theorem warningScope {α : Type} (repent perish : α → Prop)
    (warningToAll : ∀ x, ¬ repent x → perish x) (x y : α)
    (both : ¬ repent x ∧ ¬ repent y) : perish x ∧ perish y :=
  ⟨warningToAll x both.1, warningToAll y both.2⟩

/-! Jhn.3.2 Jhn.9.32 Jhn.9.33 | jesus nicodemus | How do Nicodemus and the man whose sight was restored argue from signs?
Each speaker regards divine support as necessary for the observed act. The argument depends on that premise, independently of which sign is cited. -/
theorem signs {α : Type} (observed : α → Prop) (supported : Prop)
    (rule : ¬ supported → ∀ sign, ¬ observed sign) (witness : ∃ sign, observed sign) :
    supported := by
  obtain ⟨sign, done⟩ := witness
  exact Classical.byContradiction (fun no => rule no sign done)

/-! Jhn.3.3 Jhn.3.5 | jesus nicodemus | What does the second answer add to the first?
Keep seeing distinct from entering. On the reading that entry involves seeing, an entrant satisfies both formulations of the birth requirement. -/
theorem birth (see enter reborn waterSpirit : Prop)
    (first : see → reborn) (second : enter → waterSpirit)
    (bridge : enter → see) : enter → reborn ∧ waterSpirit :=
  fun e => ⟨first (bridge e), second e⟩

/-! Jhn.3.27 Jhn.6.66 | john jesus | How does the gift requirement restrict a claim to have received something?
Model coming as one instance of receiving a capacity. The general rule then specializes to the case of coming. -/
theorem gift {α : Type} (received given : α → Prop) (rule : ∀ x, received x → given x)
    (capacity : α) (comes : Prop) (instanceOf : comes → received capacity) :
    ¬ given capacity → ¬ comes :=
  fun absent c => absent (rule capacity (instanceOf c))

/-! Jhn.4.48 Jhn.4.49 Jhn.4.50 Jhn.4.51 | jesus | Can the remark about signs be read as an exceptionless rule about prior sight?
Take the official’s belief on the journey as preceding confirmation of this healing. That timing challenges the unrestricted reading. -/
theorem official (believed confirmed : Nat) (earlier : believed < confirmed) :
    ¬ confirmed ≤ believed := by omega

/-! Jhn.7.50 Jhn.7.51 | nicodemus jesus | What does Nicodemus say must precede a judgment?
The procedural question places hearing and knowledge before judgment. Either missing element defeats a claim of proper judgment. -/
theorem hearing (judged heard informed : Prop) (law : judged → heard ∧ informed)
    (failure : ¬ heard ∨ ¬ informed) : ¬ judged :=
  fun j => failure.elim (fun h => h (law j).1) (fun h => h (law j).2)

/-! Jhn.12.24 Jhn.12.25 | jesus | How do the two alternatives for the grain relate to fruitfulness?
Read remaining alone as excluding fruit. With this interpretive premise the two clauses give an equivalence. -/
theorem grain (dies alone fruit : Prop) (single : ¬ dies → alone)
    (exclusive : alone → ¬ fruit) (growth : dies → fruit) : fruit ↔ dies :=
  ⟨fun f => Classical.byContradiction (fun no => exclusive (single no) f), growth⟩

/-! Jhn.15.4 Jhn.15.5 | jesus | Which part of the branch analogy gives a necessary condition?
The branch and disciple have corresponding dependencies. The next verse adds a reciprocal indwelling premise for abundance. -/
theorem vine (attached stays branchFruit discipleFruit indwelling abundant : Prop)
    (branch : branchFruit → attached) (disciple : discipleFruit → stays)
    (promise : stays → indwelling → abundant) (both : branchFruit ∧ discipleFruit) :
    attached ∧ stays ∧ (indwelling → abundant) :=
  ⟨branch both.1, disciple both.2, promise (disciple both.2)⟩

/-! Jhn.19.10 Jhn.19.11 | jesus | Does delegated power alone rank responsibility?
The reply traces authority to a grant. The comparison of responsibility requires an additional moral premise linking that grant to the two agents. -/
theorem authority (power granted : Prop) (delegate other : Nat)
    (source : power → granted) (exercise : power)
    (comparison : granted → delegate < other) : other ≠ delegate :=
  Nat.ne_of_gt (comparison (source exercise))

/-! Act.8.30 Act.8.31 Act.8.35 | philip jesus | Does reading the text by itself guarantee understanding?
The traveler is already reading when he requests a guide. His stated need for guidance rules out a universal implication from reading alone. -/
theorem guide (reads understands guided : Prop) (reading : reads)
    (need : understands → guided) (waiting : ¬ guided) : ¬ (reads → understands) :=
  fun sufficient => waiting (need (sufficient reading))

/-! Rom.9.27 Rom.9.29 Isa.1.9 | paul isaiah | How does survival of a remnant bear on the comparison with the cities?
Take preservation of a remnant as excluding the fate described by Isaiah. The counterfactual then requires the seed to have been left. -/
theorem seed (left fate remnant : Prop) (oracle : ¬ left → fate)
    (survival : remnant → ¬ fate) (some : remnant) : left :=
  Classical.byContradiction (fun no => survival some (oracle no))

/-! Rom.10.13 Rom.10.14 Rom.10.15 | paul | What is the chain of prerequisites behind calling on the Lord?
Read the successive questions as dependencies for the same proclamation. Trace them from invocation back to sending. -/
theorem sent (call believe hear preach send : Prop)
    (faith : call → believe) (news : believe → hear)
    (speaker : hear → preach) (mission : preach → send) :
    ¬ send → ¬ call :=
  fun no c => no (mission (speaker (news (faith c))))

/-! 1Co.14.5 1Co.14.6 1Co.14.7 | paul | What must a beneficial address convey?
The exception about interpretation and the list of four forms of intelligible speech serve distinct roles. Excluding all four rules out the proposed benefit. -/
theorem intelligible (benefit revelation knowledge prophecy teaching : Prop)
    (list : benefit → revelation ∨ knowledge ∨ prophecy ∨ teaching)
    (a : ¬ revelation) (b : ¬ knowledge) (c : ¬ prophecy) (d : ¬ teaching) : ¬ benefit :=
  fun h => (list h).elim a (fun rest => rest.elim b (fun pair => pair.elim c d))

/-! 1Co.14.5 1Co.14.13 | paul | Does interpretation guarantee that tongues outrank prophecy?
The exception lifts the stated comparison. Equal ranks with interpretation give a counterexample to automatic reversal. -/
theorem interpretation : ¬ (∀ p t : Nat, ∀ interpreted : Prop,
    (¬ interpreted → p > t) → interpreted → t > p) := by
  intro rule
  have h := rule 1 1 True (fun no => (no trivial).elim) trivial
  omega

/-! 1Co.15.1 1Co.15.2 | paul | What alternatives remain if the stated outcome is missing?
Separate holding fast from the qualification about believing in vain. A missing outcome requires failure of at least one condition under this reading. -/
theorem perseverance (hold vain saved : Prop) (promise : hold → ¬ vain → saved)
    (missing : ¬ saved) : ¬ hold ∨ vain := by
  by_cases h : hold
  · exact Or.inr (Classical.byContradiction (fun sincere => missing (promise h sincere)))
  · exact Or.inl h

/-! 2Co.13.5 | paul jesus | How does self-examination bear on the exception?
Model the exception as failure of the test. An absence of the expected recognition would defeat the claim to have passed. -/
theorem examination (failed recognize : Prop) (appeal : ¬ failed → recognize)
    (absent : ¬ recognize) : failed :=
  Classical.byContradiction (fun pass => absent (appeal pass))

/-! 2Th.2.2 2Th.2.3 | paul | Why does one missing prerequisite undermine the announcement?
Take the incomplete sentence in context as a claim about the day’s arrival. Both preceding events are required by this reading. -/
theorem announcement (arrived revolt revealed : Prop)
    (sequence : arrived → revolt ∧ revealed) (missing : ¬ revolt ∨ ¬ revealed) : ¬ arrived :=
  fun day => missing.elim (fun no => no (sequence day).1) (fun no => no (sequence day).2)

/-! Heb.6.13 Heb.6.14 Heb.6.15 | abraham | Does the oath formula impose an additional condition on Abraham?
Read the opening word as an emphatic pledge. The paired promises give both blessings without a new antecedent. -/
theorem blessing (bless multiply : Prop) (oath : bless ∧ multiply) :
    ¬ (¬ bless ∨ ¬ multiply) :=
  fun no => no.elim (fun a => a oath.1) (fun b => b oath.2)

end Bible.Unless

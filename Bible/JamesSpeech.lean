namespace Bible.JamesSpeech

/-! Jas.3.1 Jas.3.2 |  | Why does the warning apply to teachers too?
If everyone makes mistakes and teachers face stricter judgment, selecting a teacher cannot remove the first premise. -/
theorem teachers {Person : Type} (teacher errs strict : Person → Prop)
    (all : ∀ p, errs p) (warning : ∀ p, teacher p → strict p) :
    ∀ p, teacher p → errs p ∧ strict p := fun p t => ⟨all p, warning p t⟩

/-! Jas.3.2 Jas.3.3 Jas.3.4 Jas.3.5 Jas.3.6 |  | What does the helm refute about size and influence?
The image of a small helm directing a large ship gives a counterexample to the proposed universal bound on the size of whatever an instrument directs. -/
theorem helm {Thing : Type} (size : Thing → Nat) (directs : Thing → Thing → Prop)
    (rudder ship : Thing) (small : size rudder < size ship) (turn : directs rudder ship) :
    ¬ ∀ a b, directs a b → size b ≤ size a := by
  intro bound
  exact Nat.not_le_of_lt small (bound rudder ship turn)

/-! Jas.3.7 Jas.3.8 |  | Does taming the creatures extend to the tongue?
The two claims force a distinction between what belongs to the class of tamed creatures and the tongue. -/
theorem taming {Thing Person : Type} (creature : Thing → Prop) (tames : Person → Thing → Prop)
    (tongue : Thing) (animals : ∀ x, creature x → ∃ p, tames p x)
    (speech : ∀ p, ¬ tames p tongue) : ¬ creature tongue := by
  intro h
  obtain ⟨p,hp⟩ := animals tongue h
  exact speech p hp

/-! Jas.3.9 Jas.3.10 Jas.3.11 Jas.3.12 |  | Where does the spring analogy break down?
A spring with one consistent output cannot produce both sweet and bitter water. A mouth from which blessing and cursing both proceed fails the corresponding consistency test. -/
theorem spring {Source Quality : Type} (gives : Source → Quality → Prop)
    (source : Source) (sweet bitter : Quality) (distinct : sweet ≠ bitter)
    (first : gives source sweet) (second : gives source bitter) :
    ¬ ∀ x y, gives source x → gives source y → x = y :=
  fun uniform => distinct (uniform sweet bitter first second)

/-! Jas.3.13 Jas.3.14 Jas.3.15 Jas.3.16 |  | Which claim does bitter rivalry undermine?
The same premise about envy and rivalry excludes a heavenly origin for this conduct and accounts for disorder. -/
theorem rivalry (envy strife above disorder : Prop)
    (exclude : envy ∧ strife → ¬ above) (result : envy ∧ strife → disorder) :
    envy → strife → disorder ∧ ¬ above := fun e s => ⟨result ⟨e,s⟩, exclude ⟨e,s⟩⟩

/-! Jas.3.17 Jas.3.18 |  | Can a claim to wisdom survive the absence of mercy or peace?
The list includes peace and mercy as necessary traits. The inference uses just those two and leaves the other traits open. -/
theorem wisdom (above peace mercy : Prop) (traits : above → peace ∧ mercy) :
    ¬ peace ∨ ¬ mercy → ¬ above := by
  intro missing h
  exact missing.elim (fun p => p (traits h).1) (fun m => m (traits h).2)

/-! Jas.4.1 Jas.4.2 Jas.4.3 |  | Does failure to receive imply that no one asked?
James distinguishes failing to ask from asking for a selfish end. The latter case refutes the inference from an empty hand to the absence of a request. -/
theorem requests (ask selfish receive : Prop)
    (misdirected : ask ∧ selfish) (denied : ask → selfish → ¬ receive) :
    ¬ (¬ receive → ¬ ask) :=
  fun claim => claim (denied misdirected.1 misdirected.2) misdirected.1

/-! Jas.4.4 Jas.4.5 Jas.4.6 |  | What is incompatible with the friendship described here?
The letter treats friendship with the world in this sense as enmity with God. Apply that implication to a person who rejects enmity. -/
theorem allegiance (world enemy : Prop) (rule : world → enemy) :
    ¬ enemy → ¬ world := fun loyal friend => loyal (rule friend)

/-! Jas.4.6 Jas.4.7 Jas.4.8 Jas.4.9 Jas.4.10 Pro.3.34 | satan | What follows from the parallel calls to resist, approach and be humble?
Each imperative has its own promised consequence. Combining them requires all three premises. The proverb supplies the separate link from humility to grace. -/
theorem approach (resist approach humble flee near grace raised : Prop)
    (a : resist → flee) (b : approach → near) (c : humble → grace) (d : humble → raised) :
    resist ∧ approach ∧ humble → flee ∧ near ∧ grace ∧ raised :=
  fun ⟨r,p,h⟩ => ⟨a r,b p,c h,d h⟩

/-! Jas.4.11 Jas.4.12 Jas.4.13 |  | Why is judging a neighbour incompatible with doing the law in this argument?
Judging a brother is taken to put the speaker in judgment over the law. The letter contrasts that role with obedience. -/
theorem judge (neighbour law doer : Prop) (step : neighbour → law) (roles : law → ¬ doer) :
    doer → ¬ neighbour := fun obey condemn => roles (step condemn) obey

/-! Jas.4.13 Jas.4.14 Jas.4.15 Jas.4.16 |  | Can the merchants infer a year of trading from their conditional plan?
A plan guarded by continued life and permission is compatible both with trading and with never making the trip. -/
theorem tomorrow (trade : Bool → Bool → Prop)
    (plan : trade true true) (life : ∀ a b, trade a b → a = true) :
    (∃ alive allowed, trade alive allowed) ∧ ¬ (∀ alive allowed, trade alive allowed) :=
  ⟨⟨true,true,plan⟩, fun claim => Bool.false_ne_true (life false true (claim false true))⟩

/-! Jas.4.17 |  | What does the rule about omission require?
When someone knows the good to do, denying culpability for this omission rules out leaving it undone. No inference about an ignorant person is needed. -/
theorem omission (knows done sin : Prop) (rule : knows → ¬ done → sin) :
    knows → ¬ sin → ¬ ¬ done := fun k innocent missing => innocent (rule k missing)

/-! Jas.5.1 Jas.5.2 Jas.5.3 Jas.5.4 Jas.5.5 Jas.5.6 Deu.24.14 Deu.24.15 | sabaoth | Can a lavish feast reduce the wages still owed?
Keep a separate ledger for labour. If the harvesters received less than their hire, adding any amount spent on feasts to both sides of the ledger leaves exactly the same shortfall. -/
theorem wages (owed paid feast : Nat) (fraud : paid < owed) :
    0 < owed - paid ∧ (owed + feast) - (paid + feast) = owed - paid := by omega

/-! Jas.5.7 Jas.5.8 |  | Does receiving the early rain end the farmer’s wait?
Model readiness as having received both rains. During the interval after the early rain but before the latter, the condition still fails. -/
theorem farmer (early late now : Nat) (first : early ≤ now) :
    ¬ (early ≤ now ∧ late ≤ now) ↔ now < late := by omega

/-! Jas.5.9 Jas.5.10 Jas.5.11 Job.42.10 | job | Can suffering alone disprove that someone is blessed?
James appeals to those who endured and cites Job. Under his premise about endurance, one suffering example defeats a universal exclusion. -/
theorem patience {Person : Type} (suffers endures blessed : Person → Prop)
    (job : Person) (witness : suffers job ∧ endures job)
    (rule : ∀ p, endures p → blessed p) : ¬ ∀ p, suffers p → ¬ blessed p :=
  fun exclude => exclude job witness.1 (rule job witness.2)

inductive Reply where
  | plain (answer : Bool)
  | sworn (answer : Bool)

def meaning : Reply → Bool
  | .plain b | .sworn b => b

def plain (r : Reply) := Reply.plain (meaning r)

/-! Jas.5.12 |  | Can one remove the oath without changing the answer?
Model an oath as an addition to either assent or denial. Reducing a reply to a plain answer preserves its meaning and leaves no further oath to remove. -/
theorem plainAnswer (r : Reply) :
    meaning (plain r) = meaning r ∧ plain (plain r) = plain r ∧
    (∀ b, plain r ≠ .sworn b) := by
  cases r <;> simp [plain,meaning]

/-! Jas.5.13 Jas.5.14 Jas.5.15 Jas.5.16 |  | Are the instructions for sadness and illness exclusive?
The instructions give separate conditions. A person meeting both is addressed by both counsels, without any assumption that all illness entails sadness. -/
theorem prayer (sad sick pray summon : Prop)
    (a : sad → pray) (b : sick → summon) :
    sad ∧ sick → pray ∧ summon := fun h => ⟨a h.1,b h.2⟩

/-! Jas.5.17 Jas.5.18 1Ki.17.1 1Ki.18.42 1Ki.18.45 | elijah | How long does James place between the two prayers?
James supplies three years and six months. Using twelve months per year for this comparison, the return of rain comes forty-two months after the beginning of the drought. -/
theorem drought (start finish : Nat) :
    finish = start + 3 * 12 + 6 ↔ finish - start = 42 := by omega

/-! Jas.5.19 Jas.5.20 |  | Does noticing the error suffice for the final promise?
Only the conjunction of an error and a successful return triggers both promised consequences. If the first consequence is absent, a person known to have erred cannot have returned under this rule. -/
theorem returnToTruth (err turned saved covered : Prop)
    (rule : err ∧ turned → saved ∧ covered) (wandered : err) :
    (turned → saved ∧ covered) ∧ (¬ saved → ¬ turned) :=
  ⟨fun t => rule ⟨wandered,t⟩, fun n t => n (rule ⟨wandered,t⟩).1⟩

end Bible.JamesSpeech

namespace Bible.Comparisons

-- The ordering in each argument belongs to its speaker. Its direction must
-- be stated separately from the fact that one of the cases is known.
def Preserved (p : Nat → Prop) := ∀ a b, a ≤ b → p a → p b

/-! Gen.32.28 | israel | What assumption takes the argument from Jacob’s struggle to human opponents?
Take the first encounter as the harder test. A capacity sufficient for that test is sufficient for the lesser one. The ordering is a premise of this reading. -/
theorem jacob (ability harder human : Nat) (success : harder ≤ ability)
    (order : human ≤ harder) : human ≤ ability := Nat.le_trans order success

/-! Exo.5.5 | pharaoh moses | What would make Pharaoh’s forecast a strict increase?
Express the number under rest as the present number plus an extra amount. An already large population alone supplies no positive increment. -/
theorem rest (present extra : Nat) : present < present + extra ↔ 0 < extra := by omega

/-! Deu.31.27 | moses | What makes rebellion in Moses’ presence evidence for rebellion after his death?
Assume the loss of restraint preserves a tendency to rebel. Prove the prediction and identify the cost of denying it. -/
theorem absence (rebels : Nat → Prop) (present absent : Nat)
    (lessRestraint : present ≤ absent) (now : rebels present) :
    (Preserved rebels → rebels absent) ∧ (¬rebels absent → ¬Preserved rebels) :=
  ⟨fun rule => rule _ _ lessRestraint now, fun no rule => no (rule _ _ lessRestraint now)⟩

/-! 1Sa.14.29 1Sa.14.30 | jonathan saul | What is the gap between Jonathan’s own experience and his claim about the people?
Distinguish individual relief from a counterfactual about the group. A rule transferring the effect across the group is an additional premise. -/
theorem honey (individual group : Prop) (tasted : individual) :
    ((individual → group) ↔ group) ∧ ¬(∀ p : Prop, individual → p) :=
  ⟨⟨fun f => f tasted, fun h _ => h⟩, fun every => every False tasted⟩

/-! 1Sa.23.3 1Sa.23.4 | david keilah | How do the men transfer their fear to Ceila?
Model fear by a threshold and suppose the second situation is at least as alarming. A conclusion about fear leaves the later outcome open. -/
theorem fear (here there threshold : Nat) (afraid : threshold ≤ here)
    (order : here ≤ there) : threshold ≤ there ∧ ¬there < threshold := by omega

/-! 2Sa.4.10 2Sa.4.11 | david saul ish-bosheth | What does David’s comparison of the two reports require?
Model David’s judgement of responsibility as a threshold. The comparison transfers responsibility to the graver case without deciding what the consequence ought to be. -/
theorem reports (report act bound : Nat) (h : bound ≤ report) (worse : report < act) :
    bound < act := Nat.lt_of_le_of_lt h worse

/-! 2Sa.12.18 2Sa.12.20 2Sa.12.21 2Sa.12.22 2Sa.12.23 | david | Does David’s conduct support the servants’ prediction?
Use continued fasting as the observable test. The earlier fast and the later meal refute monotonicity of that behaviour when the child dies. -/
theorem meal (fasts : Nat → Prop) (before after : Nat) (later : before < after)
    (fast : fasts before) (ate : ¬fasts after) : ¬Preserved fasts :=
  fun rule => ate (rule _ _ (Nat.le_of_lt later) fast)

/-! 2Sa.16.11 | david absalom shimei | Why does David find Shimei’s words less surprising?
Take hostility from a close relative as at least as surprising as hostility from someone less close. Transfer only the bound on surprise. -/
theorem surprise (son outsider tolerance : Nat) (order : outsider ≤ son) :
    son ≤ tolerance → outsider ≤ tolerance := Nat.le_trans order

/-! 1Ki.8.27 2Ch.6.18 | solomon | What do the two temple prayers have in common?
Model containment by inclusion of possible locations. A point outside the greater region witnesses failure of containment in the smaller one. -/
theorem house {Point : Type} (temple heavens : Point → Prop)
    (inside : ∀ x, temple x → heavens x) (beyond : ∃ x, ¬heavens x) : ∃ x, ¬temple x :=
  let ⟨x,h⟩ := beyond
  ⟨x,fun t => h (inside x t)⟩

/-! Job.4.18 Job.4.19 | job eliphaz-h0464h | What step does Eliphaz take from the servants to dwellers in clay?
Treat the two comparisons as an ordering of vulnerability and assume the predicate is preserved in that direction. The ordering belongs to Eliphaz. -/
theorem clay (fallible : Nat → Prop) (servants mortals : Nat)
    (order : servants ≤ mortals) (rule : Preserved fallible) (h : fallible servants) :
    fallible mortals := rule _ _ order h

/-! Job.15.15 Job.15.16 | job eliphaz-h0464h | Which dependency does the second comparison by Eliphaz need?
Test the claim that purity of the lower case would require purity of the higher. The argument is conditional on the speaker’s premise. -/
theorem purity (human heavens : Prop) (requires : human → heavens)
    (lacking : ¬heavens) : ¬human := fun h => lacking (requires h)

/-! Job.25.5 Job.25.6 | job bildad | Could the conclusion about man follow just from the statement about stars?
Consider both possible values of human purity while keeping the claim about stars false. This identifies the missing comparison premise. -/
theorem stars (stars : Prop) (h : ¬stars) :
    (∃ human : Prop, human ∧ ¬stars) ∧ (∃ human : Prop, ¬human ∧ ¬stars) :=
  ⟨⟨True,True.intro,h⟩,⟨False,id,h⟩⟩

/-! Pro.11.31 |  | When is the second case covered by the same standard of recompense?
Use one threshold for accountability and assume the second case ranks at least as high. The ordering gives a lower bound without an exact amount. -/
theorem recompense (just sinner floor : Nat) (a : floor ≤ just)
    (b : just ≤ sinner) : floor ≤ sinner ∧ sinner - floor = (sinner - just) + (just - floor) := by omega

/-! Pro.15.11 |  | What does the image of hidden depths imply for human hearts?
Use a visibility order in which anything concealed in a heart would also escape the deeper search. The premise excludes any such exception. -/
theorem hearts {Person : Type} (known : Person → Prop) (depths : Prop)
    (allDepths : depths) (comparison : ∀ p, ¬known p → ¬depths) :
    ∀ p, known p := fun p => Classical.byContradiction (fun n => comparison p n allDepths)

/-! Sir.10.34 |  | Does honour in prosperity guarantee honour in poverty?
Model only the stated transfer from poverty to wealth. A counterexample demonstrates why the reverse direction needs a separate premise. -/
theorem honour : ¬∀ poor rich : Prop, (poor → rich) → rich → poor :=
  fun all => all False True (fun _ => True.intro) True.intro

/-! Isa.32.13 | isaiah | What allows the image of thorns to extend to houses of joy?
Use the predicted spread to the land and suppose the houses lie inside the affected region. It is the universal scope, beyond one observed patch, that supports the conclusion. -/
theorem thorns {Site : Type} (land houses grows : Site → Prop)
    (region : ∀ x, land x → grows x) (included : ∀ x, houses x → land x) :
    ∀ x, houses x → grows x := fun x h => region x (included x h)

/-! Ezk.15.4 Ezk.15.5 | ezekiel | Can burning make this vine suitable for the proposed work?
Use a minimum strength for the task. Assume the fire cannot increase that strength. -/
theorem vine (whole burned need : Nat) (weak : whole < need) (fire : burned ≤ whole) :
    burned < need := Nat.lt_of_le_of_lt fire weak

/-! Mat.6.30 Luk.12.28 | jesus | How do the two sayings about grass reason about provision?
Represent the care given to grass and the care expected for the hearer on one ordered scale. The comparison transfers provision without fixing a quantity. -/
theorem grass (provided : Nat → Prop) (grass hearer : Nat)
    (order : grass ≤ hearer) (rule : Preserved provided) :
    provided grass → provided hearer := rule grass hearer order

/-! Mat.7.11 Luk.11.13 | jesus | How do the conclusions about good gifts and the Spirit differ?
Luke names a specific gift. Assuming that gift is good, the specific promise implies the general one. The converse would need to identify the gift. -/
theorem gifts {Gift : Type} (given good : Gift → Prop) (spirit : Gift)
    (specific : given spirit) (quality : good spirit) : ∃ g, given g ∧ good g :=
  ⟨spirit,specific,quality⟩

/-! Mat.10.24 Mat.10.25 | jesus | Does membership of the household guarantee exemption from the insult?
The comparison assumes that the household is exposed when the master is. Under that assumption an exempt member contradicts the report. -/
theorem household {Member : Type} (insulted : Member → Prop) (master : Member)
    (exposure : ∀ m, insulted master → insulted m) (report : insulted master) :
    ¬∃ m, ¬insulted m := fun ⟨m,h⟩ => h (exposure m report)

/-! Rom.11.12 | paul | Does an increase in blessing determine its amount?
Read the expectation as a strict increase. Two distinct larger values always satisfy that comparison, so the increase is not uniquely specified. -/
theorem fullness (first : Nat) : ∃ a b : Nat, first < a ∧ first < b ∧ a ≠ b :=
  ⟨first + 1,first + 2,by omega,by omega,by omega⟩

/-! Rom.11.23 Rom.11.24 | paul | What is the force of the comparison between the two grafts?
Treat the first graft as the harder case. Transfer the ability to perform the second while preserving the distinction between ability and actual grafting. -/
theorem olive (capacity wild natural : Nat) (done : wild ≤ capacity)
    (easier : natural ≤ wild) : natural ≤ capacity ∧ capacity - wild ≤ capacity - natural := by omega

/-! 1Co.6.2 1Co.6.3 | paul | How does jurisdiction over the greater case bear on ordinary disputes?
Accept a rule that jurisdiction extends downwards in the stated ordering. The conclusion concerns competence to judge. -/
theorem disputes (canJudge : Nat → Prop) (angels earthly : Nat)
    (below : earthly ≤ angels) (down : ∀ i j, i ≤ j → canJudge j → canJudge i)
    (given : canJudge angels) : canJudge earthly := down _ _ below given

/-! Phm.1.15 Phm.1.16 | paul philemon onesimus | What additional relationship enters Paul’s appeal?
Model two grounds of relationship. The letter attributes both to Philemon. Count the grounds separately, without assigning a number to affection. -/
theorem grounds (ordinary spiritual : Prop) (a : ordinary) (b : spiritual) :
    (ordinary ∧ spiritual) ∧ ¬(ordinary ↔ ¬spiritual) :=
  ⟨⟨a,b⟩,fun exclusive => exclusive.mp a b⟩

/-! Heb.9.13 Heb.9.14 | jesus | What comparison carries the reasoning from outward cleansing to conscience?
A stronger means may face a more demanding task. Specify that its increase covers the difference in requirements. Mere strength alone would leave a gap. -/
theorem cleansing (first second body conscience : Nat) (enough : body ≤ first)
    (stronger : first ≤ second) (covers : conscience - body ≤ second - first) :
    conscience ≤ second := by omega

/-! Heb.10.28 Heb.10.29 | moses jesus | Can a strict comparison determine how much worse the second case is?
Take the author’s comparison as a strict relation between two grades of seriousness. Show the lower bound and leave the exact degree open. -/
theorem seriousness (first second : Nat) (higher : first < second) :
    first + 1 ≤ second ∧ 0 < second - first := by omega

end Bible.Comparisons

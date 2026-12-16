namespace Bible.Conditions

/-! Deu.11.13 Deu.11.14 | moses | Which missing rains would contradict fulfilment of the condition?
Take the described obedience as a single premise. Keep early and late rain distinct, with both promised under that premise. -/
theorem rains (obey early late : Prop) (promise : obey → early ∧ late) :
    ¬early ∨ ¬late → ¬obey := fun missing h =>
  missing.elim (fun no => no (promise h).1) (fun no => no (promise h).2)

/-! 1Sa.6.3 |  | What does the advice against returning the ark empty require?
The stated rule concerns a return with a gift. A gift by itself supplies no premise that the ark was actually returned. -/
theorem return_gift (returned gift : Prop) :
    (returned → gift) ↔ ¬(returned ∧ ¬gift) :=
  ⟨fun h p => p.2 (h p.1), fun h r => Classical.byContradiction (fun n => h ⟨r,n⟩)⟩

/-! 1Sa.6.9 1Sa.6.12 |  | How does the chosen road settle the observers’ two-way test?
The observers assign opposite explanations to the two possible routes. This verifies their decision rule. Its reliability as a causal test remains an assumption. -/
theorem road (toward attributed : Prop) (yes : toward → attributed)
    (no : ¬toward → ¬attributed) : attributed ↔ toward :=
  ⟨fun h => Classical.byContradiction (fun n => no n h),yes⟩

/-! 1Sa.12.14 | samuel saul | What does the joint conclusion about ruler and people imply?
The verse names both parties in the conclusion. Failure of either consequence rules out the conjunction of the stated conditions. -/
theorem followers (conditions people king : Prop) (h : conditions → people ∧ king)
    (oneFails : ¬people ∨ ¬king) : ¬conditions := rains conditions people king h oneFails

/-! 2Sa.10.11 1Ch.19.12 | joab abishai | Can a reciprocal pledge be read in only one direction?
The two records pair a condition for each brother with help from the other. Express joint compliance as the absence of either unmet call. -/
theorem reciprocal (a b helpA helpB : Prop) :
    ((a → helpA) ∧ (b → helpB)) ↔ ¬((a ∧ ¬helpA) ∨ (b ∧ ¬helpB)) := by
  rw [return_gift,return_gift,not_or]

/-! 2Sa.19.6 | joab david absalom | Does sorrow over Absalom settle Joab’s counterfactual?
Separate observed grief from a preference in an unobserved alternative. Two assignments agree on grief and differ on the judgement attributed to David. -/
theorem grief (mourns : Prop) (h : mourns) :
    ∃ a b : Prop, (mourns ∧ a) ∧ (mourns ∧ ¬b) ∧ ¬(a ↔ b) :=
  ⟨True,False,⟨h,True.intro⟩,⟨h,id⟩,fun e => e.mp True.intro⟩

/-! 1Ki.11.38 | ahijah jeroboam david | Does receiving the kingdom alone establish the condition on Jeroboam’s house?
Distinguish the two promised benefits. Model a grant in the absence of obedience while the conditional promise still holds. -/
theorem grant : ∃ obey house land : Prop, (obey → house ∧ land) ∧ land ∧ ¬obey :=
  ⟨False,False,True,False.elim,True.intro,id⟩

/-! 1Ki.18.21 | elijah | What is needed to exclude indecision under Elijah’s challenge?
Assume the two alternatives exhaust the choices. The challenge gives a duty under each. The conclusion concerns what the rule requires. -/
theorem alternatives (a b followA followB : Prop) (all : a ∨ b)
    (x : a → followA) (y : b → followB) : followA ∨ followB :=
  all.elim (fun h => .inl (x h)) (fun h => .inr (y h))

/-! Job.9.24 | job | What premise would turn Job’s question into a deduction by elimination?
Specify an exhaustive choice and exclude every alternative to the speaker’s proposed explanation. -/
theorem who_else (proposed other : Prop) (exhaustive : proposed ∨ other)
    (none : ¬other) : proposed := exhaustive.resolve_right none

/-! Job.34.16 | job elihu | Does Elihu’s appeal let us infer lack of understanding from silence?
An obligation to listen differs from the act of speaking. A silent person can understand and comply. -/
theorem listening : ∃ understands hears speaks : Prop,
    (understands → hears) ∧ understands ∧ hears ∧ ¬speaks :=
  ⟨True,True,False,id,True.intro,True.intro,id⟩

/-! Psa.18.14 |  | What can be inferred from the prayer about dominion?
Read the promise as a sufficient condition for innocence. Its contrapositive requires the negation of innocence, without treating the converse as given. -/
theorem dominion (ruled innocent : Prop) (promise : ¬ruled → innocent)
    (no : ¬innocent) : ruled := Classical.byContradiction (fun h => no (promise h))

/-! Wis.6.22 |  | How does the wish to reign connect with the counsel to love wisdom?
Separate the desired end, the recommended means and the duty to pursue that means. Assume someone accepts the practical counsel. -/
theorem counsel (desire accepts pursue : Prop) (rule : desire → accepts → pursue)
    (goal : desire) : ¬pursue → ¬accepts := fun no yes => no (rule goal yes)

/-! Jer.22.3 Jer.22.4 Jer.22.5 | jeremiah david | What if the two conditions predict incompatible futures for the house?
Assume the continuing royal entry and the desolation in the warning are incompatible over the same period. Under both branches the first outcome characterizes obedience. -/
theorem gates (obey entry ruin : Prop) (positive : obey → entry)
    (negative : ¬obey → ruin) (exclusive : ruin → ¬entry) :
    entry ↔ obey := road obey entry positive (fun no => exclusive (negative no))

/-! Jer.30.6 | jeremiah | Can the observed posture identify its cause?
The comparison supplies an appearance shared by two situations. A visible sign together with an excluded explanation refutes the claim that the sign always entails that explanation. -/
theorem posture (sign proposed : Prop) (seen : sign) (excluded : ¬proposed) :
    ¬(sign → proposed) := fun rule => excluded (rule seen)

/-! Jer.31.35 Jer.31.36 | jeremiah israel | Does an ordinary conditional alone guarantee the nation’s continuance?
A material conditional from failed ordinances to failed continuity permits the consequent even when the antecedent is false. The rhetorical assurance requires more than that connective. -/
theorem ordinances : ¬∀ orderFails nationFails : Prop,
    (orderFails → nationFails) → ¬orderFails → ¬nationFails :=
  fun all => all False True False.elim id True.intro

/-! Hos.12.11 | hosea | What does the conditional judgement about the offerings exclude?
The speaker connects the charge of idolatry with the futility of the offering. Under this reading an effective offering would rebut the charge. -/
theorem offering (charge effective : Prop) (rule : charge → ¬effective) :
    effective → ¬charge := fun h c => rule c h

/-! Mat.6.23 Luk.11.36 | jesus | Can a body with one dark part count as wholly light in the comparison?
Model whole light as light in every part. Treat darkness as its negation for each part. -/
theorem light {Part : Type} (lit : Part → Prop) :
    (∀ p, lit p) ↔ ¬∃ p, ¬lit p :=
  ⟨fun all ⟨p,no⟩ => no (all p), fun no p => Classical.byContradiction (fun h => no ⟨p,h⟩)⟩

/-! Mat.12.25 Mat.12.26 | jesus satan | How does the divided kingdom argument test the accusation?
Take self-expulsion to imply division, and division to exclude a standing kingdom. Use the assumed standing of the kingdom to reject the initial proposal. -/
theorem division (self divided stands : Prop) (split : self → divided)
    (fall : divided → ¬stands) (survives : stands) : ¬self :=
  fun h => fall (split h) survives

/-! Mat.12.28 | jesus | Does the stated sign make its converse automatic?
The proposed source of the act implies the arrival of the kingdom. An arrival with that source unasserted is consistent with the one-way rule. -/
theorem sign : ¬∀ source arrived : Prop, (source → arrived) → arrived → source :=
  fun all => all False True False.elim True.intro

/-! Mat.21.26 Mat.21.27 Mrk.11.31 Mrk.11.32 Luk.20.5 Luk.20.6 | jesus john | Why do the questioners decline both proposed answers?
Each of the two replies has a consequence the speakers want to avoid. This explains their dilemma while leaving the truth of either answer open. -/
theorem dilemma (first second objection crowd : Prop)
    (a : first → objection) (b : second → crowd)
    (avoidA : ¬objection) (avoidB : ¬crowd) : ¬(first ∨ second) :=
  fun reply => (alternatives _ _ _ _ reply a b).elim avoidA avoidB

/-! Mat.22.43 Mat.22.44 Mat.22.45 | jesus david | Which additional premise makes the two titles inconsistent?
The conflict appears only on a rule excluding a descendant from being called lord. The titles themselves are represented by independent predicates. -/
theorem titles (son lord : Prop) (both : son ∧ lord) : ¬(son → ¬lord) :=
  fun rule => rule both.1 both.2

/-! Luk.12.25 Luk.12.26 | jesus | What does the least example contribute to the argument about anxiety?
Assume that if anxiety could accomplish a greater task it could accomplish the least. The observed inability rules out all the greater tasks under this assumption. -/
theorem least (possible : Nat → Prop) (down : ∀ n, possible n → possible 0)
    (leastFails : ¬possible 0) : ¬∃ n, possible n :=
  fun ⟨n,h⟩ => leastFails (down n h)

/-! Luk.13.8 Luk.13.9 | jesus | Is the fig tree’s future settled at the time of the request?
Retain the further interval and the condition on fruit. Before that interval has elapsed the stipulated joint test for removal cannot hold. -/
theorem fig (now deadline : Nat) (fruit : Prop) (early : now < deadline) :
    ¬(deadline ≤ now ∧ ¬fruit) := fun test => Nat.not_le_of_lt early test.1

/-! Luk.16.10 Luk.16.11 | jesus | Is fidelity in the smaller matter necessary for greater trust?
Treat the question as a rule excluding entrustment when fidelity is absent. This gives a necessary condition, leaving sufficiency open. -/
theorem entrusted (faithful trusted : Prop) :
    (¬faithful → ¬trusted) ↔ (trusted → faithful) :=
  ⟨fun rule h => Classical.byContradiction (fun no => rule no h), fun f n t => n (f t)⟩

/-! Jhn.6.62 Jhn.6.63 | jesus | Does the unfinished question about ascent state the listeners’ reaction?
The verse poses a hypothetical without completing the response. Hold the proposed sight fixed and exhibit two logically possible reactions. -/
theorem ascent (see : Prop) (given : see) :
    (∃ troubled : Prop, see ∧ troubled) ∧ (∃ troubled : Prop, see ∧ ¬troubled) :=
  ⟨⟨True,given,True.intro⟩,⟨False,given,id⟩⟩

/-! Jhn.13.14 Jhn.13.15 | jesus | How does the washing of feet become an obligation to one another?
Model the example as a rule applying to any two distinct disciples. Apply it in both directions to a given pair. -/
theorem feet {Disciple : Type} (owe : Disciple → Disciple → Prop)
    (patternRule : ∀ a b, a ≠ b → owe a b) (a b : Disciple) (distinct : a ≠ b) :
    owe a b ∧ owe b a := ⟨patternRule a b distinct,patternRule b a (Ne.symm distinct)⟩

/-! Act.11.17 | peter jesus | Why does Peter reject a distinction between the two gifts?
Assume the same gift carries the same decision about admission. Transport the first decision along the reported equality. -/
theorem equal_gifts {Gift : Type} (welcomed : Gift → Prop) (a b : Gift)
    (same : a = b) (first : welcomed a) : welcomed b := same ▸ first

/-! Rom.2.26 | paul | Can the outward condition alone be necessary under Paul’s example?
Suppose an uncircumcised keeper of the law is counted as the question proposes. This is a counterexample to requiring the outward sign in every credited case. -/
theorem counted (sign keeps credited : Prop) (withoutSign : ¬sign)
    (practice : keeps) (rule : keeps → credited) : ¬(credited → sign) :=
  fun necessity => withoutSign (necessity (rule practice))

/-! Rom.7.16 | paul | What does doing the unwanted act show on the stated reading?
The conclusion concerns agreement with the law. Separate that judgement from the desire to do the act. -/
theorem unwilling (doAct want consent : Prop) (fact : doAct ∧ ¬want)
    (inference : doAct ∧ ¬want → consent) : consent ∧ ¬want :=
  ⟨inference fact,fact.2⟩

/-! 1Co.14.11 | paul | What is reciprocal about failure to understand the voice?
Under Paul’s condition both speakers are strangers to one another. This yields symmetry of that relation for the pair in question. -/
theorem voice (understand a b : Prop) (rule : ¬understand → a ∧ b)
    (missing : ¬understand) : a ↔ b :=
  ⟨fun _ => (rule missing).2,fun _ => (rule missing).1⟩

/-! 1Co.15.29 | paul | What assumption gives the question about baptism for the dead its force?
Take the practice to be meaningful and suppose denial of resurrection deprives it of meaning. The model draws no conclusion about which practice the verse describes. -/
theorem practice (rise meaning : Prop) (loss : ¬rise → ¬meaning)
    (purpose : meaning) : rise := (entrusted rise meaning).mp loss purpose

/-! 2Co.2.2 | paul | Who can restore joy under the restriction in the question?
Assume that anyone bringing joy belongs to the group Paul has grieved. If someone does bring joy, the two groups intersect. -/
theorem joy {Person : Type} (grieved consoles : Person → Prop)
    (only : ∀ x, consoles x → grieved x) (hope : ∃ x, consoles x) :
    ∃ x, grieved x ∧ consoles x :=
  let ⟨x,h⟩ := hope
  ⟨x,only x h,h⟩

/-! 2Co.5.17 | paul jesus | Which old condition would contradict the description of renewal?
Represent the passing of the old and arrival of the new as a joint conclusion. Retaining the old contradicts its first component. -/
theorem renewal (inChrist old fresh : Prop) (rule : inChrist → ¬old ∧ fresh)
    (retained : old) : ¬inChrist := fun h => (rule h).1 retained

/-! Gal.2.17 | paul jesus | Does finding sin among seekers make Christ its minister?
The speaker explicitly rejects the proposed consequence. A seeker and a finding of sin are logically compatible with denial of the attribution. -/
theorem attribution (seek found : Prop) (h : seek ∧ found) :
    ∃ minister : Prop, seek ∧ found ∧ ¬minister := ⟨False,h.1,h.2,id⟩

/-! Gal.2.21 | paul jesus | What rules out justification by law within Paul’s argument?
The proposed basis would render Christ’s death vain. Add the speaker’s rejection of that consequence. -/
theorem grace (byLaw vain : Prop) (conditional : byLaw → vain) (no : ¬vain) :
    ¬byLaw := fun h => no (conditional h)

/-! Gal.3.29 | paul jesus abraham | What two statuses are assigned to those belonging to Christ?
Use the statement’s paired conclusion. The absence of either status contradicts the paired conclusion. -/
theorem heirs (belongs seed heir : Prop) (rule : belongs → seed ∧ heir) :
    (¬seed ∨ ¬heir) → ¬belongs := rains belongs seed heir rule

/-! Gal.5.11 | paul | What would continued persecution imply about the disputed preaching?
Assume the proposed preaching would remove the offence and that this particular persecution requires the offence. The second premise identifies the cause that the question presupposes. -/
theorem persecution (preach offence opposed : Prop) (removes : preach → ¬offence)
    (cause : opposed → offence) (continues : opposed) : ¬preach :=
  fun p => removes p (cause continues)

/-! Col.2.20 | paul jesus | Why does the writer question submission to the decrees?
Understand the question as denying a continuing obligation after the described release. This concerns the asserted obligation, independently of voluntary conduct. -/
theorem decrees (released bound : Prop) (rule : released → ¬bound) :
    ¬(released ∧ bound) := fun both => rule both.1 both.2

/-! Heb.7.11 | melchizedek aaron | Why is the need for another order significant?
Assume that perfection through the first priesthood would make a further one unnecessary. The argument uses a need for another order as its second premise. -/
theorem priesthood (perfect another : Prop) (ifEnough : perfect → ¬another)
    (necessary : another) : ¬perfect := fun h => ifEnough h necessary

/-! Heb.8.4 | jesus | What does the earthly counterfactual imply for the priestly office asserted here?
Hold the meaning of the office fixed in both clauses. Exclusion on earth and the asserted office rule out locating that office on earth. -/
theorem office (earthly priest : Prop) (condition : earthly → ¬priest)
    (office : priest) : ¬earthly := fun e => condition e office

/-! Heb.12.8 |  | What role does participation play in the comparison with sons?
The stated exclusion makes participation necessary for being counted a son. No reverse implication about every participant is assumed. -/
theorem participation (share son : Prop) (excludes : ¬share → ¬son) :
    son → share := (entrusted share son).mp excludes

/-! Jas.2.8 Jas.2.9 |  | Why does partiality challenge the claim of fulfilling the royal law?
Take doing well and the specific judgement against partiality to be incompatible in this action. Connect the condition with the following verse. -/
theorem partiality (fulfil well biased : Prop) (good : fulfil → well)
    (wrong : biased → ¬well) : ¬(fulfil ∧ biased) :=
  fun h => wrong h.2 (good h.1)

/-! Rev.3.3 | jesus | Does the warning give a way to calculate the hour?
Failure to watch entails surprise and ignorance of the hour. A known hour would require watchfulness, while watchfulness alone gives no numerical date. -/
theorem watchful (watch surprise knows : Prop) (warning : ¬watch → surprise ∧ ¬knows) :
    (knows → watch) ∧ (¬watch → surprise) :=
  ⟨fun k => Classical.byContradiction (fun n => (warning n).2 k),fun n => (warning n).1⟩

end Bible.Conditions

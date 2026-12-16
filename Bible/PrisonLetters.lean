namespace Bible.PrisonLetters

/-! Php.1.12 Php.1.13 Php.1.18 | paul | Does a difference in motives prevent a common result?
Paul describes the effect of his imprisonment and distinguishes motives for preaching. In the two cases he gives, the same proclamation supplies a reason for joy. That shared result does not identify the motive. -/
theorem proclamation (occasion sincere preached rejoice : Prop)
    (a : occasion → preached) (b : sincere → preached) (joy : preached → rejoice) :
    occasion ∨ sincere → rejoice := by exact fun h => joy (h.elim a b)

/-! Php.1.22 Php.1.23 Php.1.24 | paul | How can departure be better while remaining is more necessary?
The comparison shifts from Paul’s own desire to the needs of the community. If the two evaluations run in opposite directions, they cannot be the very same ranking. -/
theorem choice (personal community : Bool → Nat)
    (depart : personal false < personal true) (remain : community true < community false) :
    personal ≠ community := by
  intro same
  rw [same] at depart
  omega

/-! Php.1.27 Php.2.12 | paul | Does conduct depend on whether Paul is present?
The charge embraces a visit and an absence. The second passage recalls obedience in both circumstances. Testing both Boolean cases exhausts this distinction. -/
theorem present (steadfast : Bool → Prop) :
    (∀ present, steadfast present) ↔ steadfast true ∧ steadfast false := by
  constructor
  · exact fun h => ⟨h true,h false⟩
  · intro h p
    cases p
    · exact h.2
    · exact h.1

/-! Php.2.1 Php.2.2 | paul | Does agreeing in judgment exhaust the request for unity?
The opening appeals lead to a request for a common mind and shared love. Even when agreement is granted, shared love remains part of the request. -/
theorem unity (agreement love : Prop) (mind : agreement) :
    (agreement ∧ love) ↔ love := by exact ⟨And.right,fun h => ⟨mind,h⟩⟩

/-! Php.2.16 Php.2.17 | paul | Can costly service coexist with joy?
The writer hopes his labor will bear fruit. The following conditional explicitly permits joy even in sacrifice. In that case sacrifice cannot entail the absence of joy. -/
theorem offering (sacrifice joy : Prop) (promise : sacrifice → joy)
    (given : sacrifice) : ¬ (sacrifice → ¬ joy) := by exact fun h => h given (promise given)

/-! Php.2.19 Php.2.23 Php.2.27 Php.2.28 | paul timothy epaphroditus | Why send one messenger promptly while waiting to send another?
Timothy’s proposed departure awaits news of Paul’s circumstances. Epaphroditus has recovered and his return is urged for the community’s joy. If he leaves before the news, the two trips have different departure times. -/
theorem messengers (news timothy epaphroditus : Nat) (wait : news ≤ timothy)
    (prompt : epaphroditus < news) : epaphroditus < timothy := by omega

/-! Php.3.4 Php.3.7 Php.3.8 | paul | How can the same credentials be counted first as gain and then as loss?
Record the earlier and later valuations separately. Any credential once valued positively and later negatively shows the valuations cannot coincide everywhere. -/
theorem credentials (Item : Type) (earlier later : Item → Int) (x : Item)
    (gain : earlier x > 0) (loss : later x < 0) : earlier ≠ later := by
  intro h
  rw [h] at gain
  omega

/-! Php.3.11 Php.3.12 Php.3.13 Php.3.15 | paul | Does pursuing the goal imply already having attained it?
The writer explicitly combines pursuit with a denial of attainment. Reading the later address to the mature as already having reached the goal would require a further premise. -/
theorem race (pursue attained : Prop) (running : pursue) (unfinished : ¬ attained) :
    ¬ (pursue → attained) := by exact fun h => unfinished (h running)

/-! Php.3.20 Php.4.1 Php.4.8 | paul | What does the final appeal ask readers to consider?
After urging steadfastness the letter names several qualities for attention. If anything true or just merits attention, something possessing both qualifies by either route. The combined rule also covers cases possessing just one. -/
theorem attention (Item : Type) (truth justice attend : Item → Prop)
    (a : ∀ x, truth x → attend x) (b : ∀ x, justice x → attend x) :
    ∀ x, truth x ∨ justice x → attend x := by exact fun x h => h.elim (a x) (b x)

/-! Col.1.9 Col.1.10 | paul | Does the prayer assert its own fulfillment?
The writers have heard a report and pray for knowledge that will bear fruit. One can affirm the report and prayer without yet asserting that the requested knowledge has been received. -/
theorem prayer : ∃ heard prayed received : Prop,
    heard ∧ (heard → prayed) ∧ prayed ∧ ¬ received := by
  exact ⟨True,True,False,trivial,id,trivial,id⟩

/-! Col.1.16 Col.1.19 Col.1.20 |  | How wide is the comparison between creation and reconciliation?
Both passages name heaven and earth. Restrict attention to things in either domain. If each claim applies throughout that scope, every item in it falls under both claims. -/
theorem scope (Thing : Type) (heaven earth created reconciled : Thing → Prop)
    (a : ∀ x, heaven x ∨ earth x → created x)
    (b : ∀ x, heaven x ∨ earth x → reconciled x) :
    ∀ x, heaven x ∨ earth x → created x ∧ reconciled x := by
  exact fun x h => ⟨a x h,b x h⟩

/-! Col.1.22 Col.1.23 | paul | What does a conditional promise establish?
The letter connects presentation without blame to continuing in faith. Given the conditional, failure of the stated outcome rules out the condition. The implication alone does not establish its converse. -/
theorem continueFaith (continues presented : Prop) (promise : continues → presented) :
    ¬ presented → ¬ continues := by exact fun h c => h (promise c)

/-! Col.2.6 Col.2.8 |  | Which teaching is the warning directed against?
The text contrasts walking according to Christ with teaching measured only by human tradition. If the disputed teaching lacks the stated standard, adopting it cannot satisfy a requirement that all accepted teaching meet that standard. -/
theorem teaching (Teaching : Type) (accepted measured : Teaching → Prop)
    (rule : ∀ t, accepted t → measured t) (t : Teaching) (fails : ¬ measured t) :
    ¬ accepted t := by exact fun h => fails (rule t h)

/-! Col.2.16 Col.2.17 |  | Does the warning cover both food and calendar observance?
The list includes eating, drinking and specified days. A prohibition on judgment over either category is equivalent to a prohibition in each separately. -/
theorem calendar (food days : Prop) : ¬ (food ∨ days) ↔ ¬ food ∧ ¬ days := by
  exact ⟨fun h => ⟨fun f => h (.inl f),fun d => h (.inr d)⟩,fun h a => a.elim h.1 h.2⟩

/-! Col.3.5 Col.3.12 Col.3.13 |  | Does putting away harmful conduct complete the positive charge?
The letter also calls for mercy, patience and forgiveness. Where a complaint exists, the conditional direction to forgive becomes a definite obligation. -/
theorem complaint (ceased complaint forgive : Prop) (a : ceased) (b : complaint)
    (rule : complaint → forgive) : ceased ∧ forgive := by exact ⟨a,rule b⟩

/-! Col.3.21 |  | Does a warning about discouragement explain every instance of it?
Even if provocation leads to discouragement, the warning leaves other causes possible. The effect can be present in a model where this cause is absent. -/
theorem discouraged : ∃ provoke discouraged : Prop,
    (provoke → discouraged) ∧ discouraged ∧ ¬ provoke := by
  exact ⟨False,True,fun _ => trivial,trivial,id⟩

/-! Col.4.10 | mark barnabas | Is Mark’s arrival required to be certain before giving instructions?
The instruction concerns what to do should Mark come. It can be issued without affirming his arrival. If he does come, the direction requires receiving him. -/
theorem mark (arrives receive : Prop) (h : arrives) :
    (arrives → receive) ↔ receive := by exact ⟨fun f => f h,fun r _ => r⟩

/-! Php.1.20 Php.1.21 Php.1.22 Php.1.23 Php.1.24 | paul | Can uncertainty about life or death coexist with a settled hope?
Paul can weigh two outcomes differently while expecting Christ to be magnified in either. On the stated division into life and death, the common conclusion follows without a prediction about which outcome occurs. -/
theorem hope (life death magnified : Prop) (alternatives : life ∨ death)
    (living : life → magnified) (dying : death → magnified) : magnified := by
  exact alternatives.elim living dying

end Bible.PrisonLetters

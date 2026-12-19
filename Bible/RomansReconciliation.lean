import Bible.Catalog

namespace Bible.RomansReconciliation

/-! Rom.5.1 Rom.5.2 | jesus | What does the exhortation to peace share with the account of access to grace?
Paul addresses those justified by faith, calls them to peace through Jesus and says they have access through him to the grace in which they stand. In this reading the exhortation and the report have the same mediator. The argument records a call to peace without inferring that the hearers have all acted on it. -/
theorem access (justified standing : Prop)
    (calledToPeaceThrough accessThrough : Talmud.Person → Prop)
    (basis : justified)
    (appeal : justified → calledToPeaceThrough Catalog.jesus)
    (entry : accessThrough Catalog.jesus)
    (result : accessThrough Catalog.jesus → standing) :
    standing ∧ ∃ p, calledToPeaceThrough p ∧ accessThrough p := by
  exact ⟨result entry,_,appeal basis,entry⟩

/-! Rom.5.2 Rom.5.3 Rom.5.4 Rom.5.5 |  | How can tribulation lead back to the hope already mentioned?
Paul passes from tribulation to patience, from patience to trial and from trial to hope. He then grounds confidence against confusion in the love poured into the heart. Chaining the three steps establishes hope. The final assurance uses the additional premise about love. -/
theorem hope (trouble patience trial hope love confounded : Prop)
    (first : trouble → patience)
    (next : patience → trial)
    (last : trial → hope)
    (assurance : hope → love → ¬ confounded) : trouble → hope ∧ (love → ¬ confounded) := by
  intro h
  have reached := last (next (first h))
  exact ⟨reached,assurance reached⟩

/-! Rom.5.6 Rom.5.7 Rom.5.8 Rom.5.9 | jesus | How does the time of the death bear on the comparison with a good person?
Paul allows that someone might venture to die for a good person. The decisive example involves Jesus dying for people still described as weak and sinful. That example defeats a requirement that the recipients must already be just. The passage gives no numerical probability for the rarer acts it compares. -/
theorem timing (diesFor : Talmud.Person → Nat → Prop)
    (weak alreadyJust : Nat → Prop)
    (n : Nat)
    (condition : weak n ∧ ¬ alreadyJust n)
    (event : diesFor Catalog.jesus n) : weak n ∧ ¬ (∀ p x, diesFor p x → alreadyJust x) := by
  exact ⟨condition.1,fun h => condition.2 (h _ _ event)⟩

/-! Rom.5.9 Rom.5.10 Rom.5.11 | jesus | Which parts of the comparison concern the past, present and future?
The passage looks back to reconciliation of enemies through death, describes a gift now received through Jesus, and projects salvation through his life. Taking the first comparison as Paul’s stated premise yields the future conclusion. The temporal order places the death before that projected salvation. -/
theorem enemies (reconciledThrough : Talmud.Person → Prop)
    (death received saved : Talmud.Person → Nat)
    (gift : reconciledThrough Catalog.jesus)
    (before : death Catalog.jesus < received Catalog.jesus)
    (assurance : reconciledThrough Catalog.jesus → received Catalog.jesus < saved Catalog.jesus) :
    death Catalog.jesus < saved Catalog.jesus ∧ ¬ saved Catalog.jesus ≤ received Catalog.jesus := by
  have later := assurance gift
  omega

/-! Rom.5.12 Rom.5.13 Rom.5.14 | adam moses | Why mention the interval from Adam to Moses?
Paul places sin in the world before the law, distinguishes it from imputation, and says death reigned even over those whose transgression differed from Adam’s. A death in that interval counters the claim that every death required repetition of the same act. -/
theorem interval (era : Talmud.Person → Nat)
    (diesAt : Nat → Nat → Prop)
    (repeatsActOf : Nat → Talmud.Person → Prop)
    (n t : Nat)
    (span : era Catalog.adam ≤ t ∧ t < era Catalog.moses)
    (witness : diesAt n t ∧ ¬ repeatsActOf n Catalog.adam) :
    era Catalog.adam < era Catalog.moses ∧ ¬ (∀ x y, diesAt x y → repeatsActOf x Catalog.adam) := by
  exact ⟨by omega,fun h => witness.2 (h _ _ witness.1)⟩

/-! Rom.5.14 Rom.5.15 Rom.5.16 Rom.5.17 | adam jesus | Why does the analogy with Adam allow a difference in the number of offences?
One offence leads to condemnation. The gift through Jesus addresses many offences and leads to justification. Counting the agents on each side gives one in each case. Counting the offences dealt with gives different results. This comparison leaves the magnitude of grace unmeasured. -/
theorem many (agents offences : Talmud.Person → Nat)
    (singular : agents Catalog.adam = 1 ∧ agents Catalog.jesus = 1)
    (contrast : offences Catalog.adam = 1 ∧ 1 < offences Catalog.jesus) :
    agents Catalog.adam = agents Catalog.jesus ∧ offences Catalog.adam < offences Catalog.jesus := by
  omega

/-! Rom.5.17 Rom.5.18 Rom.5.19 | jesus | How is the general parallel connected to the people who reign in life?
The general comparison pairs one offence with one act of justice and disobedience with obedience. The earlier clause explicitly speaks of people receiving abundance of grace. Applying it to a recipient gives life through Jesus. The proof leaves open who receives the gift. -/
theorem recipients (receives : Nat → Prop)
    (reignsThrough : Nat → Talmud.Person → Prop)
    (promise : ∀ n, receives n → reignsThrough n Catalog.jesus) :
    ∀ n, ¬ reignsThrough n Catalog.jesus → ¬ receives n := by
  exact fun n absent gift => absent (promise n gift)

/-! Rom.5.20 Rom.5.21 | jesus | What follows from the claim that grace exceeded the increase of sin?
Paul speaks of a greater abundance where sin abounded and then of grace reigning through justice to life through Jesus. The greater degree implies abundance on the same scale. The passage supplies neither a ratio between the degrees nor an instruction to increase sin. -/
theorem abundance (sinAbounds graceAbounds : Prop)
    (reignsThrough : Talmud.Person → Prop)
    (surplus : sinAbounds → graceAbounds)
    (reign : graceAbounds → reignsThrough Catalog.jesus) :
    (sinAbounds → reignsThrough Catalog.jesus) ∧ (¬ reignsThrough Catalog.jesus → ¬ sinAbounds) := by
  grind

end Bible.RomansReconciliation

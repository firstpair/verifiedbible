namespace Bible.FirstPeter

/-! 1Pe.1.6 1Pe.1.7 1Pe.1.13 | peter jesus | Why does present sorrow leave room for the promised joy?
The letter places the trials in a short interval and directs hope toward the revelation of Christ. If grief occupies only times before a boundary and the occasion of joy is later, that occasion lies outside the interval. -/
theorem trial (grief : Nat → Prop) (limit revelation : Nat)
    (brief : ∀ t, grief t → t < limit) (later : limit ≤ revelation) :
    ¬ grief revelation := by
  exact fun h => Nat.not_lt_of_ge later (brief revelation h)

/-! 1Pe.1.15 1Pe.1.16 Lev.19.2 | peter | Where does the instruction to imitate holiness enter?
The quotation gives divine holiness as the reason for the command. To pass from the description to a duty, make the call to imitation explicit. The conclusion is an obligation and makes no claim that everyone has complied. -/
theorem exampleCall (holy duty : Prop) (description : holy)
    (imitation : holy → duty) : duty := by exact imitation description

/-! 1Pe.1.17 | peter | Does shared standing settle a judgment based on works?
The account describes impartial judgment by conduct. If the verdict is a function of works alone, equal works give equal verdicts for two people regardless of their standing. -/
theorem impartial (Person Works Verdict : Type) (works : Person → Works)
    (judge : Works → Verdict) (a b : Person) (same : works a = works b) :
    judge (works a) = judge (works b) := by exact congrArg judge same

/-! 1Pe.2.1 1Pe.2.2 1Pe.2.3 | peter | Is laying aside guile the whole direction?
The passage connects an earlier taste with the desire for nourishment. It joins the removal of harmful conduct to a positive desire aimed at growth. Granting the first leaves the second as a separate demand. -/
theorem milk (discard desire : Prop) (first : discard) :
    (discard ∧ desire) ↔ desire := by exact ⟨And.right,fun d => ⟨first,d⟩⟩

/-! 1Pe.2.6 1Pe.2.7 Isa.28.16 Psa.117.22 | peter | Do rejection and later honor concern the same stone?
The letter juxtaposes the choice of a cornerstone with rejection by the builders. The same stone can satisfy both descriptions when the evaluations belong to different parties. Equating their verdicts would give a contradiction. -/
theorem stone (Stone : Type) (builders chosen : Stone → Prop) (s : Stone)
    (reject : ¬ builders s) (honor : chosen s) : builders ≠ chosen := by
  intro same
  rw [same] at reject
  exact reject honor

/-! 1Pe.2.13 1Pe.2.14 | peter | Does the general direction extend to both offices?
The text names the king and governors sent by him. Applying one rule to either class yields each direction separately, and the two directions together cover the union. -/
theorem offices (Person : Type) (king governor due : Person → Prop) :
    (∀ p, king p ∨ governor p → due p) ↔
    (∀ p, king p → due p) ∧ (∀ p, governor p → due p) := by
  exact ⟨fun f => ⟨fun p k => f p (.inl k),fun p g => f p (.inr g)⟩,
    fun h p d => d.elim (h.1 p) (h.2 p)⟩

/-! 1Pe.2.19 1Pe.2.20 1Pe.2.21 1Pe.3.17 1Pe.3.18 | peter jesus | Can endurance alone explain the contrast?
The letter compares two people who both endure suffering. It distinguishes wrongdoing from doing good and then gives Christ as an example. A rule looking only at endurance cannot assign different verdicts in the two cases. -/
theorem endurance (judge : Bool → Prop) (first second : Bool) (same : first = second)
    (praised : judge first) (noPraise : ¬ judge second) : False := by
  exact noPraise (same ▸ praised)

/-! 1Pe.3.1 1Pe.3.2 | peter | What does the possibility of persuasion by conduct establish?
The suggested case is a person won by conduct without a word. If such a case occurs, an additional spoken appeal cannot be necessary in every instance of persuasion. The proposed possibility does not guarantee a response. -/
theorem conduct (Person : Type) (won spoken : Person → Prop) :
    (∃ p, won p ∧ ¬ spoken p) → ¬ ∀ p, won p → spoken p := by
  rintro ⟨p,w,s⟩ h
  exact s (h p w)

/-! 1Pe.3.12 1Pe.3.13 1Pe.3.14 | peter | Does the rhetorical question rule out every instance of suffering?
The next sentence explicitly considers suffering for justice. In that case it promises blessing. Such a case would defeat an absolute immunity claim while leaving the blessing intact. -/
theorem justice (good suffer blessed : Prop) (caseGiven : good ∧ suffer)
    (promise : good ∧ suffer → blessed) :
    blessed ∧ ¬ (good → ¬ suffer) := by
  exact ⟨promise caseGiven,fun h => h caseGiven.1 caseGiven.2⟩

/-! 1Pe.3.20 1Pe.3.21 | peter noah jesus | How far does the analogy with the flood extend?
The passage explicitly sets aside mere removal of dirt and appeals to conscience and resurrection. A model in which an ordinary washing occurs without that appeal distinguishes the outward event from the fuller description. -/
theorem baptism (washing conscience resurrection : Prop)
    (outward : washing) (absent : ¬ conscience) :
    ¬ (washing → conscience ∧ resurrection) := by
  exact fun h => absent (h outward).1

/-! 1Pe.4.1 1Pe.4.2 1Pe.4.6 | peter jesus | Does a judgment in one respect preclude life in another?
The passage distinguishes life in the flesh from life in the spirit. A rule forbidding life under the very description in which one is judged would force the two descriptions apart if judgment and life are both granted. -/
theorem respects (Mode : Type) (flesh spirit : Mode) (judged lives : Mode → Prop)
    (j : judged flesh) (l : lives spirit) (exclude : ∀ m, judged m → ¬ lives m) :
    flesh ≠ spirit := by
  exact fun h => exclude spirit (h ▸ j) l

/-! 1Pe.4.7 1Pe.5.8 | peter | Why is vigilance urged twice?
The approaching end and the image of a prowling adversary supply separate grounds for vigilance. If either ground is sufficient, one can infer the duty without deciding whether both are present. -/
theorem vigilance (near danger watch : Prop) (a : near → watch) (b : danger → watch) :
    near ∨ danger → watch := by exact fun h => h.elim a b

/-! 1Pe.4.12 1Pe.4.13 1Pe.4.14 1Pe.4.16 | peter jesus | What follows in the particular case of reproach for Christ’s name?
The passage distinguishes a trial, participation in suffering, and reproach for a particular reason. Given that specific reason, the promise of blessing and the direction against shame can both apply. -/
theorem reproach (named blessed avoidShame : Prop) (caseGiven : named)
    (promise : named → blessed) (charge : named → avoidShame) :
    blessed ∧ avoidShame := by exact ⟨promise caseGiven,charge caseGiven⟩

/-! 1Pe.4.17 1Pe.4.18 1Pe.4.19 | peter | What premise supports the argument from the harder case?
The questions move from judgment within the household to the position of others. Model difficulty on a common scale. If the latter case is at least as difficult, every lower bound established for the first carries over. No exact outcome is calculated. -/
theorem harder (first second threshold : Nat) (comparison : first ≤ second)
    (difficulty : threshold ≤ first) : threshold ≤ second := by
  exact Nat.le_trans difficulty comparison

/-! 1Pe.5.1 1Pe.5.2 1Pe.5.3 | peter | Is holding office enough to meet the charge to elders?
An elder is asked to care willingly and to lead by example. A title alone cannot meet the combined standard where either condition fails. -/
theorem elders (office willing exampleSet : Prop) (missing : ¬ willing ∨ ¬ exampleSet) :
    ¬ (office ∧ willing ∧ exampleSet) := by
  exact fun h => missing.elim (fun a => a h.2.1) (fun b => b h.2.2)

/-! 1Pe.5.5 1Pe.5.6 | peter | Does the promise identify an immediate time for exaltation?
The text names a due time. A promise of a later event is consistent with its absence now. Two distinct times supply a counterexample to the inference of immediate fulfillment. -/
theorem dueTime (now due : Nat) (later : now < due) :
    ∃ event : Nat → Prop, event due ∧ ¬ event now := by
  exact ⟨fun t => t = due,rfl,Nat.ne_of_lt later⟩

end Bible.FirstPeter

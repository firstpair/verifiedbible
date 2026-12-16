namespace Bible.Measures

/-! Deu.25.1 Deu.25.2 Deu.25.3 |  | Does a verdict by itself settle the further judgment?
The judges first decide the dispute. Verse 2 introduces another condition and verse 3 limits the result out of concern for the dignity of a brother. If the verdict stands but the combined test fails, it is the second condition that is absent. -/
theorem verdict (adverse eligible : Prop) :
    (adverse ∧ ¬(adverse ∧ eligible)) ↔ adverse ∧ ¬eligible := by
  exact ⟨fun ⟨a,n⟩ => ⟨a, fun e => n ⟨a,e⟩⟩, fun ⟨a,n⟩ => ⟨a, fun h => n h.2⟩⟩

/-! Deu.25.4 1Co.9.8 1Co.9.9 1Co.9.10 1Co.9.11 1Co.9.13 1Co.9.14 | moses paul | What premise carries the rule about the ox over to people who teach?
Paul takes the threshing rule as an instance of sharing in the fruits of labour. The analogy needs a premise that spiritual labour falls within this principle. With both premises stated, the right to material support follows. -/
theorem labour (ox work support : Prop) (law : ox) (analogy : ox → work → support)
    (sowing : work) : support := by
  exact analogy law sowing

/-! Deu.25.4 1Co.9.11 1Co.9.12 1Co.9.14 1Co.9.15 | paul | Does declining support show that Paul lacked the right to it?
Paul asserts a right while explaining why he did not exercise it. Together those claims give a counterexample to the inference from entitlement to use. -/
theorem decline (entitled used : Prop) (right : entitled) (waived : ¬used) :
    ¬(entitled → used) := by
  exact fun required => waived (required right)

/-! Deu.25.4 1Ti.5.17 1Ti.5.18 |  | What work is singled out by the second quotation of the ox rule?
First Timothy places the ox beside the labourer worthy of reward. If all who lead well deserve double honour, those who also labour in teaching are included. The narrower claim alone would leave other leaders undecided. -/
theorem teachers (Person : Type) (leads teaches honoured : Person → Prop)
    (rule : ∀ p, leads p → honoured p) : ∀ p, leads p ∧ teaches p → honoured p := by
  exact fun p h => rule p h.1

/-! Deu.25.5 Deu.25.6 Deu.25.7 |  | Does refusal erase the conditions that brought the family to the gate?
The passage begins with brothers dwelling together and a death without children. The brother’s refusal adds a further condition to the public appeal. It cannot supply either earlier premise. -/
theorem appeal (together childless refuses : Bool) :
    ((together && childless) && refuses) = true ↔
    together = true ∧ childless = true ∧ refuses = true := by
  simp [and_assoc]

/-! Deu.25.7 Deu.25.8 Deu.25.9 Deu.25.10 |  | Why ask the brother after the widow has already spoken?
Her report and his answer are distinct statements. Once she reports refusal, the two statements concur on refusal exactly when he confirms it before the elders. -/
theorem confirmation (report answer : Prop) (heard : report) :
    report ∧ answer ↔ answer := by
  exact ⟨And.right, fun a => ⟨heard,a⟩⟩

/-! Deu.25.11 Deu.25.12 |  | Is the wish to rescue someone enough to identify the case in these verses?
The ancient case describes a dispute, a purpose and a particular act. Holding the purpose fixed leaves the dispute and the act as separate requirements. This identifies the circumstances described in the text. -/
theorem rescue (dispute intent act : Prop) (purpose : intent) :
    dispute ∧ intent ∧ act ↔ dispute ∧ act := by
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,purpose,h.2⟩⟩

/-! Deu.25.13 Deu.25.14 Deu.25.15 Deu.25.16 |  | Does using one scale reading for both parties guarantee an accurate weight?
Two readings may agree and both differ from the standard. When the readings agree, checking one against the standard suffices to establish accuracy for both. -/
theorem accuracy (buy sell standard : Nat) (same : buy = sell) :
    (buy = standard ∧ sell = standard) ↔ buy = standard := by
  exact ⟨And.left, fun h => ⟨h,same.symm.trans h⟩⟩

/-! Deu.25.13 Deu.25.14 Deu.25.15 |  | Can a matching pair of measures still be wrong?
For every positive standard there is a smaller pair with identical readings. This separates the prohibition of unequal measures from the positive requirement of a true measure. -/
theorem shortfall (standard : Nat) (positive : 0 < standard) :
    ∃ buy sell : Nat, buy = sell ∧ buy < standard ∧ sell < standard := by
  exact ⟨standard-1,standard-1,rfl,by omega,by omega⟩

/-! Deu.25.15 Deu.25.16 |  | What happens to the difference over many transactions?
If one measure is short by a fixed amount, repeating it multiplies the discrepancy by the number of exchanges. A small difference does not disappear in the total. -/
theorem repeated (count given missing : Nat) :
    count * (given + missing) - count * given = count * missing := by
  rw [Nat.mul_add, Nat.add_sub_cancel_left]

/-! Deu.25.17 Deu.25.18 Deu.25.19 | amalek egypt | Does the future condition on rest postpone the command to remember?
The passage first recalls what happened to the exhausted travellers. It then places a later duty under a condition of rest in the land. When that condition has not arrived, the duty to remember still stands in the combined reading. -/
theorem memory (remember rest later : Prop) (waiting : ¬rest) :
    (remember ∧ (rest → later)) ↔ remember := by
  exact ⟨And.left, fun h => ⟨h,fun r => (waiting r).elim⟩⟩

end Bible.Measures

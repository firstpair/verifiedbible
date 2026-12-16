namespace Bible.Resettlement

/-! Neh.4.6 Neh.4.10 | nehemiah jerusalem | Can a continuous wall still require as much work again?
The report describes a joined wall at half height. Judah then describes exhausted workers and heaps of rubble. If the remaining lift costs as much as the first, a smaller remaining capacity falls short even before extra clearing is counted. -/
theorem remaining (first capacity clearing : Nat) (decline : capacity < first) :
    capacity < (2 * first - first) + clearing := by omega

/-! Neh.5.3 Neh.5.4 Neh.5.5 | nehemiah | Does one explanation for borrowing account for every household?
One group needs grain in famine. Another needs money for tribute. A household with enough grain can still face a shortfall when tax falls due. -/
theorem tribute (grain need money tax : Nat) (food : need ≤ grain) (shortfall : money < tax) :
    need - grain = 0 ∧ 0 < tax - money := by omega

/-! Neh.5.7 Neh.5.8 | nehemiah | How does selling people back into servitude undermine redemption?
Nehemiah asks why the community should have to redeem its own members again. Count people freed in the first round and those among them subsequently sold. Any repeat sale reduces the number still free from that group. -/
theorem redemption (freed soldAgain : Nat) (subset : soldAgain ≤ freed) :
    freed - soldAgain < freed ↔ 0 < soldAgain := by omega

/-! Neh.5.10 Neh.5.11 Neh.5.12 | nehemiah | Would restoring the fields alone keep the oath?
The lenders promise restoration and an end to collection. Even after returning the property, a renewed demand contradicts the second undertaking. -/
theorem oath (restored demanding : Prop) (returned : restored) :
    (restored ∧ ¬ demanding) ↔ ¬ demanding := by
  exact ⟨And.right, fun h => ⟨returned,h⟩⟩

/-! Neh.5.14 Neh.5.18 | nehemiah | What does forgoing the governor’s allowance spare the people?
The twentieth to the thirty-second year spans twelve years. At a fixed annual rate the amount left unclaimed is twelve times that rate. The daily table expenses do not establish the rate. -/
theorem allowance (rate years : Nat) (term : 20 + years = 32) :
    years * rate = 12 * rate := by
  have h : years = 12 := by omega
  rw [h]

/-! Neh.11.1 Neh.11.2 | nehemiah jerusalem | Is a tenth of the final population in Jerusalem?
The lottery applies to the remaining people after the leaders have settled. With equal lots and at least one resident leader, the city receives more than a tenth of the combined population. The blessing supplies no separate count of volunteers to add. -/
theorem lots (leaders share : Nat) (present : 0 < leaders) :
    (leaders + share) + 9 * share = leaders + 10 * share ∧
    leaders + 10 * share < 10 * (leaders + share) := by omega

end Bible.Resettlement

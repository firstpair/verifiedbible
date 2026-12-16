namespace Bible.Neighbour

/-! Lev.19.1 Lev.19.2 | moses | Does the command addressed to the whole congregation reach an individual member?
Moses is to address the entire congregation. Read the command as binding its members individually. The reason given is the holiness of the Lord. Under that reading no member can be carved out as an exception while retaining the universal address. -/
theorem address (Person : Type) (member obliged : Person → Prop) :
    (∀ p, member p → obliged p) ↔ ¬ ∃ p, member p ∧ ¬ obliged p := by
  constructor
  · exact fun h ⟨p,inGroup,outside⟩ => outside (h p inGroup)
  · exact fun h p m => Classical.byContradiction (fun n => h ⟨p,m,n⟩)

/-! Lev.19.5 Lev.19.6 Lev.19.7 Lev.19.8 |  | Where does the two-day allowance end?
Count the day of the offering as day one. For a portion of the peace offering, a day at or after the offering lies outside both permitted days exactly when the third day has begun. The following verses distinguish the duty concerning leftovers from the consequence of eating late. -/
theorem days (offering meal : Nat) (starts : offering ≤ meal) :
    ¬ (meal = offering ∨ meal = offering + 1) ↔ offering + 2 ≤ meal := by omega

/-! Lev.19.9 Lev.19.10 Rut.2.2 Rut.2.15 Rut.2.16 | ruth boaz | How does the request to leave extra grain differ from the ordinary rule?
Leviticus reserves gleanings for others. Boaz tells the workers to leave additional grain for Ruth. If one such ear would otherwise have been gathered, the new provision includes everything already reserved and at least one new item. -/
theorem ears (Ear : Type) (reserved extra : Ear → Prop)
    (addition : ∃ e, extra e ∧ ¬ reserved e) :
    (∀ e, reserved e → reserved e ∨ extra e) ∧
    ¬ (∀ e, reserved e ∨ extra e → reserved e) := by
  obtain ⟨e,h,outside⟩ := addition
  exact ⟨fun _ => Or.inl, fun all => outside (all e (.inr h))⟩

/-! Lev.19.11 Lev.19.12 Rom.13.9 Rom.13.10 |  | What premise lets one command reach several wrongs?
Paul gathers prohibitions under love of neighbour and says that love does no harm. To apply this to stealing or false testimony, one must also recognise those acts as harms. With those premises explicit, either act contradicts the proposed account of love. -/
theorem harms (love harm theft falseWitness : Prop) (care : love → ¬ harm)
    (taking : theft → harm) (lying : falseWitness → harm) :
    love → ¬ (theft ∨ falseWitness) :=
  fun l either => care l (either.elim taking lying)

/-! Lev.19.13 Deu.24.14 Deu.24.15 Jas.5.4 |  | Does a payment before sunset meet the later morning deadline?
Deuteronomy specifies payment before sunset in its case of the poor worker. Leviticus speaks of wages retained until morning. When the same payment is in view and sunset precedes that morning, meeting the earlier deadline suffices for the later one. James describes the grievance of workers whose pay was withheld. -/
theorem wages (paid sunset morning : Nat) (order : sunset < morning) :
    (paid < sunset → paid < morning) ∧
    (∃ t, t < morning ∧ ¬ t < sunset) :=
  ⟨fun early => Nat.lt_trans early order, sunset, order, Nat.lt_irrefl _⟩

/-! Lev.19.15 Lev.19.18 Jas.2.1 Jas.2.8 Jas.2.9 |  | What happens if wealth alone changes the verdict?
Leviticus excludes favour to either the poor or the powerful. James places partiality beside the command of love. Hold the evidence fixed and represent the effect of changing wealth by comparing two verdicts. A difference gives a counterexample to impartiality. -/
theorem impartial (Facts Verdict : Type) (decision : Facts → Bool → Verdict)
    (record : Facts) (different : decision record true ≠ decision record false) :
    ¬ (∀ facts rich poor, decision facts rich = decision facts poor) :=
  fun uniform => different (uniform record true false)

/-! Lev.19.17 Lev.19.18 |  | Can keeping silent about an injury by itself establish reconciliation?
The passage distinguishes correction, hatred, revenge and remembering an injury. Even if revenge is ruled out, retaining the grievance defeats the pair of restraints in verse 18. Silence alone supplies no premise about the grievance. -/
theorem grievance (revenge grudge : Prop) (restraint : ¬ revenge) :
    (¬ revenge ∧ ¬ grudge) ↔ ¬ grudge :=
  ⟨And.right, fun no => ⟨restraint,no⟩⟩

/-! Lev.19.18 Lev.19.33 Lev.19.34 Mat.22.39 | jesus egypt | Does the repeated measure of love extend to a stranger living in the land?
The Douay text uses “friend” in verse 18 and separately commands love for the resident stranger in verse 34. Combining the two obligations is equivalent to applying the same duty to everyone in either class. This leaves open who else might count as a neighbour. -/
theorem stranger (Person : Type) (friend resident care : Person → Prop) :
    ((∀ p, friend p → care p) ∧ (∀ p, resident p → care p)) ↔
    (∀ p, friend p ∨ resident p → care p) :=
  ⟨fun h p cases => cases.elim (h.1 p) (h.2 p),
   fun h => ⟨fun p f => h p (.inl f),fun p r => h p (.inr r)⟩⟩

/-! Lev.19.18 Luk.10.27 Luk.10.29 Luk.10.33 Luk.10.36 Luk.10.37 | jesus | How does the question change at the end of the Samaritan story?
The lawyer initially asks who is his neighbour. Jesus asks who acted as a neighbour to the injured traveller. The answer points to the person who showed mercy. If mercy distinguishes one of the three, a second candidate meeting that same test must be the same person. -/
theorem mercy (Traveller : Type) (showedMercy : Traveller → Prop)
    (helper : Traveller) (acted : showedMercy helper) (unique : ∀ p, showedMercy p → p = helper) :
    ∀ p, showedMercy p ↔ p = helper :=
  fun p => ⟨unique p, fun h => h.symm ▸ acted⟩

/-! Lev.19.20 Lev.19.21 Lev.19.22 |  | Which step mediates between the offering and forgiveness?
In this particular case the text places the priest’s prayer between bringing the offering and the statement about forgiveness. The implication can be composed when both steps are granted. It does not make every instance of forgiveness evidence for this particular offering. -/
theorem petition (offering prayer forgiveness : Prop)
    (priest : offering → prayer) (mercy : prayer → forgiveness) :
    offering → forgiveness :=
  fun brought => mercy (priest brought)

/-! Lev.19.23 Lev.19.24 Lev.19.25 |  | Can the year set apart for praise also be the fifth year?
Count from planting, beginning with one. The Douay text singles out the fourth year and names the fifth for eating. Within the first five years, the two singled-out years leave exactly the first three positions. -/
theorem fruit (year : Nat) (within : 1 ≤ year ∧ year ≤ 5) :
    (year ≠ 4 ∧ year ≠ 5) ↔ (year = 1 ∨ year = 2 ∨ year = 3) := by omega

/-! Lev.19.26 Lev.19.27 Lev.19.28 |  | Does the phrase about mourning govern every preceding clause?
In a narrow reading, the phrase about the dead qualifies the immediately associated action. A wider reading extends the qualification to the earlier prohibitions as well. If there is no mourning and an earlier prohibition is breached, the two readings yield different outcomes. This tests the scope assumption. -/
theorem scope (mourning earlier associated : Prop) (ordinary : ¬ mourning) (breach : earlier) :
    (earlier ∨ (mourning ∧ associated)) ∧ ¬ (mourning ∧ (earlier ∨ associated)) :=
  ⟨Or.inl breach,fun h => ordinary h.1⟩

/-! Lev.19.3 Lev.19.30 |  | Which obligation is repeated beside two different duties?
The chapter places Sabbath observance beside respect for parents and later beside reverence for the sanctuary. Satisfying both pairs requires that common obligation once together with the other two. -/
theorem sabbath (parents day sanctuary : Prop) :
    ((parents ∧ day) ∧ (day ∧ sanctuary)) ↔ (parents ∧ day ∧ sanctuary) :=
  ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

/-! Lev.19.35 Lev.19.36 Lev.19.37 |  | Can a single unfair weight disprove a claim of complete observance?
The closing instruction extends to all the judgments. If the rule about just weights is among them, failure on that rule alone supplies a counterexample to complete observance. -/
theorem weights (Rule : Type) (applies observed : Rule → Prop) (weight : Rule)
    (included : applies weight) (violation : ¬ observed weight) :
    ¬ (∀ r, applies r → observed r) :=
  fun all => violation (all weight included)

end Bible.Neighbour

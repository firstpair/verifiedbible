namespace Bible.LawAndHistory

inductive Gift where
  | flock | birds | flour
  deriving DecidableEq

def offering (canFlock canBirds : Bool) :=
  if canFlock then Gift.flock else if canBirds then .birds else .flour

/-! Lev.5.6 Lev.5.7 Lev.5.11 | moses | When is flour the prescribed offering?
Read the two concessions in sequence. Expense is the only constraint in this model. -/
theorem flour (a b : Bool) : offering a b = .flour ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

/-! Num.35.30 Deu.19.15 | moses | What does a minimum of two witnesses rule out?
Treat the count as a necessary condition of a finding. No claim is made that a given pair suffices on its own. -/
theorem single_witness (witnesses : Nat) (established : Prop)
    (minimum : established → 2 ≤ witnesses) (onlyOne : witnesses = 1) :
    ¬established := by
  intro h
  have := minimum h
  omega

/-! Deu.19.15 | moses | Does another witness preserve the numerical threshold?
This counts distinct eligible witnesses and leaves credibility and conflicting evidence open. -/
theorem additional_witness (n : Nat) : 2 ≤ n + 1 ↔ 1 ≤ n := by omega

/-! Jdg.7.3 Jdg.7.6 | gideon | How many of those remaining belonged to the second group at the water?
The two groups at the water partition the ten thousand who remained. -/
theorem at_the_water (first others : Nat) (total : first + others = 10000)
    (count : first = 300) : others = 9700 := by omega

/-! Rut.4.4 Rut.4.5 Rut.4.6 | ruth boaz | Why does the first kinsman yield his right?
Assume that taking the field carries the family obligation and that he declines that obligation. This models his reasoning about his own household. -/
theorem kinsman (field obligation : Prop) (terms : field → obligation)
    (declines : ¬obligation) : ¬field := fun take => declines (terms take)

/-! 1Sa.23.11 1Sa.23.12 1Sa.23.13 | david saul | Does the prediction about Ceila contradict David’s departure?
A conditional forecast need not be realized when its condition changes. This is a consistency witness with no stay and no surrender. -/
theorem ceila : ∃ stay surrender : Prop, (stay → surrender) ∧ ¬stay ∧ ¬surrender :=
  ⟨False,False,id,id,id⟩

/-! 2Sa.12.6 Exo.22.1 | david | What does fourfold restitution add to the original value?
The amount is measured in units of the same value. -/
theorem restitution (value paid : Nat) (fourfold : paid = 4 * value) :
    paid - value = 3 * value := by omega

/-! 1Ki.3.26 1Ki.3.27 | solomon | Which claimant fits Solomon’s test?
One of the two speaks for the child’s survival. Model the king’s judgment by the explicit behavioral assumption that the mother would make that plea. -/
theorem claimants (mother pleads : Bool → Prop) (one : mother true ∨ mother false)
    (care : ∀ x, mother x → pleads x) (second : ¬pleads false) :
    mother true ∧ ¬mother false :=
  have no : ¬mother false := fun h => second (care false h)
  ⟨one.resolve_right no,no⟩

/-! 2Ki.5.13 2Ki.5.14 | naaman jordan elisha | How do the servants reason from a greater task to a lesser one?
Their argument assumes willingness to perform a harder instruction extends to an easier instruction from the same prophet. -/
theorem naaman (willing : Nat → Prop) (wash great : Nat) (easier : wash < great)
    (accept : willing great) (down : ∀ i j, i ≤ j → willing j → willing i) :
    willing wash := down wash great (Nat.le_of_lt easier) accept

/-! 1Ch.21.24 1Ch.21.25 | david | Does the reported payment meet David’s requirement that the gift cost him something?
Use the price stated for the place in Chronicles. The separate transaction described in Samuel is outside the calculation. -/
theorem purchase (payment : Nat) (reported : payment = 600) : payment ≠ 0 := by omega

/-! 2Ch.1.10 2Ch.1.11 2Ch.1.12 | solomon | Was everything granted to Solomon something he asked for?
Take riches as a witness to the difference between the request and the grant. -/
theorem more_than_requested {α : Type} (asked given : α → Prop) (wealth : α)
    (unasked : ¬asked wealth) (grant : given wealth) : ¬∀ x, given x → asked x :=
  fun all => unasked (all wealth grant)

/-! Ezr.2.64 Ezr.2.65 Neh.7.66 Neh.7.67 | ezra nehemiah | What is the common total before counting singers separately?
Both lists give a congregation and a separate count of servants. Singers are not independently added to either subtotal. -/
theorem returnees (e n servants : Nat) (a : e = 42360) (b : n = 42360)
    (c : servants = 7337) : e + servants = 49697 ∧ e + servants = n + servants := by omega

/-! Neh.7.67 Ezr.2.65 | nehemiah ezra | How far apart are the counts of singers?
Preserve the distinct reports without inferring which individuals account for the difference. -/
theorem singers (ezra nehemiah : Nat) (a : ezra = 200) (b : nehemiah = 245) :
    nehemiah - ezra = 45 ∧ ezra < nehemiah := by omega

/-! Tob.6.2 Tob.6.3 Tob.6.4 | tobias-younger raphael | Can the initial fear and the successful landing both be true?
Distinguish the approach of the fish from its capture. Fear would rule out success only with an extra premise that fear prevents action. -/
theorem tobias (fear action landed : Prop) (afraid : fear) (acted : action)
    (report : action → landed) : fear ∧ landed ∧ ¬(fear → ¬action) :=
  ⟨afraid,report acted,fun blocks => blocks afraid acted⟩

/-! Jdt.8.10 Jdt.8.13 | judith-douay ozias-bethulia bethulia | Does the council’s five-day deadline exclude help later?
A later day can lie outside the council’s interval. This formalizes the gap Judith identifies between a deadline and the possibility of relief. -/
theorem deadline (today : Nat) :
    ∃ relief : Nat, today < relief ∧ ¬(relief ≤ today + 5) :=
  ⟨today + 6, by omega⟩

/-! Est.4.14 | esther | Does silence leave no path to deliverance?
Mordecai’s premise gives another route if Esther stays silent. A second premise explicitly supplies the outcome of a successful intervention. -/
theorem alternative (speak other rescued : Prop) (silent : ¬speak → other)
    (deliver : other → rescued) (successful : speak → rescued) : rescued := by
  by_cases h : speak
  · exact successful h
  · exact deliver (silent h)

/-! 1Ma.10.27 |  | What would a broken promise show about the offer of reward?
Treat the promised return for continued fidelity as a conditional commitment. The absence of the reward is tested against the conjunction of fidelity and fulfilment. -/
theorem promised_reward (faithful kept rewarded : Prop)
    (offer : kept → faithful → rewarded) (loyal : faithful) (unpaid : ¬rewarded) :
    ¬kept := fun h => unpaid (offer h loyal)

/-! 2Ma.12.43 2Ma.12.44 | machabeus | Why does the argument presuppose hope of resurrection?
Use the narrator’s conditional assessment of prayer for the dead and his judgment that the act had a purpose. -/
theorem hope (expects pointless : Prop) (argument : ¬expects → pointless)
    (purpose : ¬pointless) : expects := by
  by_cases h : expects
  · exact h
  · exact False.elim (purpose (argument h))

end Bible.LawAndHistory

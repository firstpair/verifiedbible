namespace Bible.BaptismQuestion

/-! Mat.3.7 Mat.3.8 Mat.3.9 Luk.3.7 Luk.3.8 | john abraham pharisee sadducee | Why does the appeal to Abraham miss John’s demand?
John addresses people approaching baptism and asks for fruit even from those who can claim descent. Apply the demand to one such person to test an exemption based on ancestry. -/
theorem fruit {P : Type} (comes descendant owesFruit : P → Prop)
    (call : ∀ p, comes p → owesFruit p)
    (hearer : ∃ p, comes p ∧ descendant p) :
    ¬ ∀ p, descendant p → ¬ owesFruit p := by
  obtain ⟨p, c, d⟩ := hearer
  exact fun exempt => exempt p d (call p c)

/-! Luk.3.10 Luk.3.11 Luk.3.12 Luk.3.13 | john | How does the answer to the tax collectors differ from the answer about coats?
Compare two examples of a response to John. Sharing one of two coats leaves one for the giver. The collector’s ceiling leaves no positive excess over the assessment. -/
theorem measures (coats charge appointed : Nat) (two : coats = 2)
    (limit : charge ≤ appointed) : coats - 1 = 1 ∧ charge - appointed = 0 := by omega

/-! Mat.3.11 Mrk.1.7 Mrk.1.8 Luk.3.15 Luk.3.16 | john jesus | Can John be the mightier one he describes?
The speaker contrasts his baptism in water with that of the one to come. Reading “mightier” as a strict comparison separates the two agents. -/
theorem mightier {P : Type} (rank : P → Nat) (speaker coming : P)
    (above : rank speaker < rank coming) : speaker ≠ coming := by
  rintro rfl
  exact Nat.lt_irrefl _ above

/-! Mat.3.7 Luk.7.29 Luk.7.30 | john pharisee | Is approaching John the same as receiving baptism?
Matthew describes an approach. Luke distinguishes responses. Construct an interpretation in which a person approaches and declines, so the accounts can coexist even if the groups overlap. -/
theorem approach : ∃ comes baptized : Bool → Prop,
    (∀ p, comes p) ∧ baptized true ∧ ¬ baptized false ∧ ¬ ∀ p, comes p → baptized p :=
  ⟨fun _ => True, fun p => p = true, fun _ => trivial, rfl, by decide,
    fun h => Bool.noConfusion (h false trivial)⟩

inductive Answer where
  | heaven
  | human
  | unknown
  deriving DecidableEq

def cost (challenge crowd : Bool) : Answer → Bool
  | .heaven => challenge
  | .human => crowd
  | .unknown => false

/-! Mat.21.23 Mat.21.24 Mat.21.25 Mat.21.26 Mat.21.27 Mrk.11.27 Mrk.11.28 Mrk.11.29 Mrk.11.30 Mrk.11.31 Mrk.11.32 Mrk.11.33 Luk.20.1 Luk.20.2 Luk.20.3 Luk.20.4 Luk.20.5 Luk.20.6 Luk.20.7 Luk.20.8 | john jesus | What answer avoids both objections to the origin of John’s baptism?
Model only the objections the speakers consider. Heaven brings a question about their unbelief and a human origin brings the crowd’s opposition. The remaining reply avoids those objections without resolving the origin. -/
theorem dilemma (a : Answer) : cost true true a = false ↔ a = .unknown := by
  cases a <;> decide

/-! Mat.21.25 Mat.21.26 Mrk.11.30 Mrk.11.31 Mrk.11.32 Luk.20.4 Luk.20.5 Luk.20.6 | john jesus | Does the dilemma still force the same reply if one objection disappears?
For each possible objection, the corresponding direct answer remains available exactly when that objection is absent. Both are necessary to exclude both direct answers. -/
theorem necessary (challenge crowd : Bool) :
    (∀ a, cost challenge crowd a = false → a = .unknown) ↔
      challenge = true ∧ crowd = true := by
  constructor
  · intro h
    cases challenge
    · exact False.elim (by have := h .heaven rfl; contradiction)
    cases crowd
    · exact False.elim (by have := h .human rfl; contradiction)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩ a
    exact (dilemma a).mp

/-! Mat.21.24 Mat.21.27 Mrk.11.29 Mrk.11.33 Luk.20.7 Luk.20.8 | jesus john | Does the conditional offer itself require silence after a nonanswer?
The speakers decline to give an origin. A promise to reply if they answer leaves both responses logically possible in that case. The refusal is a further event in the story. -/
theorem offer : ∃ answer : Prop, ¬ answer ∧ (answer → True) ∧ (answer → False) :=
  ⟨False, id, fun _ => trivial, id⟩

/-! Mrk.10.35 Mrk.10.36 Mrk.10.37 Mrk.10.38 Mrk.10.39 Mrk.10.40 Luk.12.50 | jesus james john-g2491h zebedee | Does sharing the cup and baptism settle who receives the seats?
Jesus predicts participation while reserving the seats for those for whom they are prepared. The stated restriction permits participation without assigning a seat. -/
theorem seats : ∃ cup baptism prepared seated : Prop,
    cup ∧ baptism ∧ (seated → prepared) ∧ ¬ seated :=
  ⟨True, True, False, False, trivial, trivial, id, id⟩

/-! Mat.28.18 Mat.28.19 Mat.28.20 Mrk.16.15 | jesus | Does a commission to all nations leave room for a nation excluded in advance?
Treat the command as a scope of responsibility and distinguish it from the eventual response. A single exclusion from the scope contradicts the universal commission. -/
theorem nations {Nation : Type} (included : Nation → Prop)
    (commission : ∀ n, included n) : ¬ ∃ n, ¬ included n := by
  rintro ⟨n,h⟩
  exact h (commission n)

/-! Mrk.16.16 | jesus | What case do the two clauses leave open?
For a believer who has not been baptized neither antecedent holds. With just those clauses, assigning either truth value to each outcome is consistent. -/
theorem unmentioned (believes baptized : Prop) (faith : believes) (absent : ¬ baptized) :
    ∀ saved condemned : Prop, (believes ∧ baptized → saved) ∧ (¬ believes → condemned) :=
  fun _ _ => ⟨fun h => False.elim (absent h.2), fun h => False.elim (h faith)⟩

end Bible.BaptismQuestion

import Bible.Catalog

namespace Bible.FirstCorinthConscience

/-! 1Co.8.1 1Co.8.2 1Co.8.3 |  | What changes when the direction of knowing is reversed?
Paul distinguishes claiming knowledge from knowing as one ought. He then says the person who loves God is known by God. In the case of someone who loves yet presumes to know, the latter relation holds while the claim to adequate knowledge fails. That is possible because the two relations have different subjects. -/
theorem knowledge (presumes loves knowsAright known : Nat → Prop)
    (limit : ∀ n, presumes n → ¬ knowsAright n)
    (relation : ∀ n, loves n → known n) :
    ∀ n, presumes n ∧ loves n → known n ∧ ¬ knowsAright n := by
  exact fun n h => ⟨relation n h.2,limit n h.1⟩

/-! 1Co.8.4 1Co.8.5 1Co.8.6 | jesus | How does the statement about many lords differ from the confession of one Lord?
The surrounding world has many called gods and lords. The confession names one God, the Father, as source and one Lord, Jesus Christ, through whom are all things. Two distinct bearers of the title cannot both meet the confessional test for the one Lord. No inference about a person's identity follows from the title alone. -/
theorem titles (calledLord lordForUs : Talmud.Person → Prop)
    (one : ∀ p, lordForUs p ↔ p = Catalog.jesus)
    (many : ∃ a b, calledLord a ∧ calledLord b ∧ a ≠ b) :
    lordForUs Catalog.jesus ∧ ¬ (∀ p, calledLord p → lordForUs p) := by
  obtain ⟨a,b,ha,hb,ne⟩ := many
  exact ⟨(one _).mpr rfl,fun h => ne (((one _).mp (h _ ha)).trans ((one _).mp (h _ hb)).symm)⟩

/-! 1Co.8.1 1Co.8.4 1Co.8.7 |  | Why is the scope of “we all have knowledge” important?
The opening formula is followed by a statement that knowledge is absent in some who still eat with regard to the idol. Taking both as direct assertions of the same predicate over precisely the same domain gives a contradiction. Restricting the first to the speakers would put a counterexample outside that circle. -/
theorem scope (speaker knows : Nat → Prop)
    (claim : ∀ n, speaker n → knows n)
    (exceptional : ∃ n, ¬ knows n) : ∃ n, ¬ speaker n ∧ ¬ knows n := by
  obtain ⟨n,h⟩ := exceptional
  exact ⟨n,fun s => h (claim n s),h⟩

/-! 1Co.8.7 1Co.8.8 1Co.8.9 |  | Can food leave one measure unchanged and still matter for another?
Eating yields no gain and abstaining no loss in the comparison about standing with God. Paul immediately raises a risk to the weak. Equal standing under the two choices cannot force equal risk. Give a concrete pair of assignments to separate the measures. -/
theorem food (standing : Bool → Nat)
    (equal : standing true = standing false) :
    ∃ risk : Bool → Nat, standing true = standing false ∧ risk false < risk true := by
  exact ⟨fun b => if b then 1 else 0,equal,by decide⟩

/-! 1Co.8.9 1Co.8.10 1Co.8.11 1Co.8.12 | jesus | How can one person's exercise of liberty injure another?
A weak observer sees a knowledgeable person at table in an idol's temple. Paul asks about emboldening that observer and describes wounding a brother for whom Christ died as sin against Christ. Under those intermediate conditions the chain reaches Jesus even when the person at table claims liberty. -/
theorem exampleSeen (sees emboldened injured : Prop)
    (diedForBrother sinAgainst : Talmud.Person → Prop)
    (sight : sees)
    (imitation : sees → emboldened)
    (danger : emboldened → injured)
    (cost : diedForBrother Catalog.jesus)
    (rule : injured → diedForBrother Catalog.jesus → sinAgainst Catalog.jesus) :
    injured ∧ sinAgainst Catalog.jesus := by
  have h := danger (imitation sight)
  exact ⟨h,rule h cost⟩

/-! 1Co.8.12 1Co.8.13 |  | What time span does the closing resolution cover if its condition is met?
The resolution never to eat flesh is introduced by a condition about causing a brother to stumble. With that condition supplied, an instance of later eating contradicts the resolution. The proof retains the condition even when quantifying over all later occasions. -/
theorem abstention (stumbles : Prop)
    (eats : Nat → Prop)
    (now : Nat)
    (vow : stumbles → ∀ n, now ≤ n → ¬ eats n) : stumbles → ¬ ∃ n, now ≤ n ∧ eats n := by
  rintro h ⟨n,later,meal⟩
  exact vow h n later meal

end Bible.FirstCorinthConscience

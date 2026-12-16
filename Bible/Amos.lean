namespace Bible.Amos

/-! Amo.1.3 Amo.1.6 Amo.1.9 Amo.1.11 Amo.1.13 Amo.2.1 Amo.2.4 Amo.2.6 | amos | Does “three and four” count seven separate offenses?
The formula recurs from Damascus through Israel. If the first three are included in the four, the distinct count is four. Seven requires disjoint lists. The language alone supplies no inventory of seven acts for each people. -/
theorem refrain (shared : Nat) (bound : shared ≤ 3) :
    (3 + 4 - shared = 4 ↔ shared = 3) ∧ (3 + 4 - shared = 7 ↔ shared = 0) := by omega

/-! Amo.1.6 Amo.1.9 | amos | How does the accusation against Tyre extend the one against Gaza?
Both charges speak of delivering a whole captive population to Edom. Tyre’s charge adds a forgotten covenant. The common allegation alone leaves the second point open. -/
theorem covenant (delivery forgotten : Prop) (common : delivery) :
    (delivery ∧ forgotten) ↔ forgotten := by exact ⟨And.right, fun h => ⟨common,h⟩⟩

/-! Amo.2.4 Amo.2.6 | amos | Can the same judgment identify which charge was made?
Judah is charged with rejecting the law and Israel with selling the just. Treat each accusation as sufficient for the stated judgment. Even where that judgment follows from selling the just, rejection of the law can remain an unproved premise. -/
theorem grounds : ∃ law sale verdict : Prop, (law → verdict) ∧ (sale → verdict) ∧ sale ∧ verdict ∧ ¬ law := by
  exact ⟨False, True, True, fun _ => trivial, id, trivial, trivial, id⟩

/-! Amo.3.4 Amo.3.5 | amos | Which direction do the questions about a lion and a bird support?
Read the questions as excluding a roar without prey and a bird’s capture without a fowler. Given both observations, denying either necessary condition contradicts the questions. -/
theorem signs (roar prey capture fowler : Prop) (lion : ¬ prey → ¬ roar)
    (bird : ¬ fowler → ¬ capture) (heard : roar) (seen : capture) : prey ∧ fowler :=
  ⟨Classical.byContradiction fun h => lion h heard, Classical.byContradiction fun h => bird h seen⟩

/-! Amo.3.10 Amo.3.11 Amo.3.12 | amos | Can a remnant survive the loss of Samaria’s wealth?
The indictment concerns wealth stored through injustice. The oracle announces loss of the houses and then describes a fragment rescued by a shepherd. A positive remnant is compatible with losing more than is recovered. -/
theorem fragment (before saved : Nat) (someSaved : 0 < saved) (small : 2 * saved < before) :
    0 < saved ∧ saved < before - saved := by omega

/-! Amo.5.6 Amo.5.14 | amos | Does an instruction to seek life establish its converse?
The calls to seek the Lord and seek good both point to life. Even if each call is read as a sufficient condition for life, life alone does not tell us which call someone followed. -/
theorem seek : ∃ lord good life : Prop, (lord → life) ∧ (good → life) ∧ life ∧ lord ∧ ¬ good := by
  exact ⟨True,False,True,id,fun _ => trivial,trivial,trivial,id⟩

/-! Amo.5.11 | amos | What breaks the inference from labor to enjoyment?
The warning grants the building of houses and planting of vineyards but denies the expected benefits. Either example defeats the corresponding claim that the work always secures its fruit. -/
theorem labor (build live plant drink : Prop) (houses : build ∧ ¬ live) (vines : plant ∧ ¬ drink) :
    ¬ (build → live) ∧ ¬ (plant → drink) :=
  ⟨fun f => houses.2 (f houses.1), fun g => vines.2 (g vines.1)⟩

/-! Amo.5.12 Amo.5.13 | amos | Does the silence of the prudent show that the gate is just?
The text names bribery and oppression and explains silence by the evil of the time. Under that explanation the presence of injustice and the silence of the prudent are compatible. -/
theorem silence (injustice evil silent : Prop) (gate : injustice) (time : evil)
    (prudence : evil → silent) : silent ∧ ¬ (silent → ¬ injustice) :=
  ⟨prudence time, fun h => h (prudence time) gate⟩

/-! Amo.5.16 Amo.5.17 | amos | Are the vineyards outside the lament?
The announcement includes every street and every vineyard. A location belongs to the scope of the lament on either ground. No premise about overlap is needed. -/
theorem lament (Place : Type) (street vineyard wailing : Place → Prop)
    (town : ∀ p, street p → wailing p) (fields : ∀ p, vineyard p → wailing p) :
    ∀ p, street p ∨ vineyard p → wailing p := by exact fun p h => h.elim (town p) (fields p)

/-! Amo.5.19 | amos | Why does escaping the lion fail to establish safety?
A bear follows the first escape. In the second example a serpent is encountered inside the house. Either danger rules out a conclusion that both have been avoided. -/
theorem escape (bear serpent : Prop) (encounter : bear ∨ serpent) :
    ¬ (¬ bear ∧ ¬ serpent) := by exact fun h => encounter.elim h.1 h.2

/-! Amo.5.22 Amo.5.23 Amo.5.24 | amos | Does making an offering ensure acceptance?
In this rebuke the conditional explicitly denies acceptance even if gifts are offered. Given an actual gift the denial supplies a counterexample to automatic acceptance. -/
theorem offering (gift accepted : Prop) (rebuke : gift → ¬ accepted) (given : gift) :
    ¬ (gift → accepted) := by exact fun h => rebuke given (h given)

/-! Amo.6.2 | amos | What would settle the comparison of territories?
The invitation to visit three places asks about the extent of their borders. To rule out a larger territory among the three comparisons one must check each. The question supplies no measurements. -/
theorem borders (a b c own : Nat) :
    ¬ (own < a ∨ own < b ∨ own < c) ↔ a ≤ own ∧ b ≤ own ∧ c ≤ own := by omega

/-! Amo.6.9 | amos | Is the survival of ten people a permanent exception?
The verse grants ten remaining in a house and then extends the loss to all ten. Count the two moments separately. -/
theorem house (remaining laterLoss : Nat) (first : remaining = 10) (second : laterLoss = 10) :
    remaining > 0 ∧ remaining - laterLoss = 0 := by omega

/-! Amo.7.13 Amo.7.14 Amo.7.15 Amo.7.16 Amo.7.17 | amos | Why does the appeal to the royal sanctuary fail to settle Amos’s commission?
The priest invokes royal authority to forbid speech. Amos invokes a commission to speak and answers the prohibition with a further oracle. Treating the orders as opposite duties makes simultaneous compliance impossible. -/
theorem orders (speaks : Prop) : ¬ (speaks ∧ ¬ speaks) := by exact fun h => h.2 h.1

/-! Amo.9.3 Amo.9.4 Amo.9.8 | amos | Can the warnings about sea and exile coexist with a surviving remnant?
The warnings deny safety to those in the named refuges. The later promise preserves a remnant. Under both premises any survivor must fall outside those cases. -/
theorem remnant (Person : Type) (sea exile survives : Person → Prop)
    (warning : ∀ p, sea p ∨ exile p → ¬ survives p) (promise : ∃ p, survives p) :
    ∃ p, survives p ∧ ¬ sea p ∧ ¬ exile p := by
  obtain ⟨p,h⟩ := promise
  exact ⟨p,h,fun s => warning p (.inl s) h,fun e => warning p (.inr e) h⟩

/-! Amo.9.11 Amo.9.12 | amos david | How far does the purpose of restoration extend?
The Douay reading joins a remnant of Edom with the nations called by the divine name. Membership in either description places a group within the stated purpose. The two descriptions may overlap. -/
theorem restoration (Group : Type) (edom named included : Group → Prop) :
    (∀ g, edom g ∨ named g → included g) ↔
    (∀ g, edom g → included g) ∧ (∀ g, named g → included g) :=
  ⟨fun h => ⟨fun g e => h g (.inl e),fun g n => h g (.inr n)⟩,
   fun h g e => e.elim (h.1 g) (h.2 g)⟩

end Bible.Amos

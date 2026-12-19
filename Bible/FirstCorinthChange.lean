import Bible.Catalog

namespace Bible.FirstCorinthChange

/-! 1Co.15.35 1Co.15.36 1Co.15.37 1Co.15.38 |  | What does the seed illustration answer about the body to come?
Paul answers a question about how and with what body by asking the hearer to consider grain. In the comparison death precedes quickening and the bare grain differs in form from the body given to that seed. Assigning the two forms to one seed refutes the claim that continuity requires identical form. -/
theorem seed (sown given death quickened : Nat → Nat)
    (seed : Nat)
    (first : death seed < quickened seed)
    (change : sown seed ≠ given seed) :
    death seed ≠ quickened seed ∧ ¬ (∀ x, sown x = given x) := by
  exact ⟨Nat.ne_of_lt first,fun h => change (h seed)⟩

inductive Flesh where
    | human | beast | bird | fish
    deriving DecidableEq

open Flesh

/-! 1Co.15.38 1Co.15.39 |  | Where do fish enter the argument about different bodies?
The examples move from plants to the flesh of humans, beasts, birds and fish. Count the four descriptions as kinds in the illustration. Fish supply a distinct fourth case. Removing them leaves the first three and loses one of Paul's comparisons. -/
theorem fish :
    [human,beast,bird,fish].Nodup ∧ [human,beast,bird,fish].length = 4 ∧ fish ∉ [human,beast,bird] := by
  decide

/-! 1Co.15.40 1Co.15.41 |  | Does one distinction between heaven and earth exhaust the differences in glory?
The passage first contrasts celestial and terrestrial bodies, then the sun, moon and stars, and finally one star with another. Two stars differing in glory already disprove any assignment of one fixed glory to everything classified as celestial. -/
theorem stars (celestial : Nat → Prop)
    (glory : Nat → Nat)
    (a b : Nat)
    (stars : celestial a ∧ celestial b)
    (variation : glory a ≠ glory b) : ¬ ∃ g, ∀ x, celestial x → glory x = g := by
  rintro ⟨g,h⟩
  exact variation ((h _ stars.1).trans (h _ stars.2).symm)

/-! 1Co.15.42 1Co.15.43 1Co.15.44 |  | Which changes are carried by the four paired descriptions?
Paul sets corruption against incorruption, dishonor against glory, weakness against power and the natural body against the spiritual. Represent the four later features by positions in a four-element index. If each is absent in sowing and present in rising, the descriptions differ at every position. -/
theorem contrasts (sown risen : Fin 4 → Prop)
    (before : ∀ i, ¬ sown i)
    (afterward : ∀ i, risen i) : (∀ i, ¬ (sown i ↔ risen i)) ∧ sown ≠ risen := by
  have h : ∀ i, ¬ (sown i ↔ risen i) := fun i e => before i (e.mpr (afterward i))
  exact ⟨h,fun e => h 0 (by rw [e])⟩

/-! 1Co.15.22 1Co.15.44 1Co.15.45 1Co.15.46 1Co.15.47 Gen.2.7 Gen.3.19 | adam jesus | Why does “last Adam” need to be distinguished from the first man?
The Genesis description of man as a living soul is applied to the first Adam. The letter distinguishes the last Adam as life-giving and orders natural before spiritual. On the reading connecting that second figure with Christ in verse 22, the two designations occupy different positions. Their shared title does not identify the two persons. -/
theorem twoAdams (position : Talmud.Person → Nat)
    (natural spiritual : Nat)
    (first : position Catalog.adam = natural)
    (last : position Catalog.jesus = spiritual)
    (order : natural < spiritual) :
    position Catalog.adam < position Catalog.jesus ∧ Catalog.adam ≠ Catalog.jesus := by
  have h : position Catalog.adam < position Catalog.jesus := by omega
  exact ⟨h,fun e => (Nat.ne_of_lt h) (congrArg position e)⟩

/-! 1Co.15.47 1Co.15.48 1Co.15.49 1Co.15.50 |  | What change is needed for the proposed inheritance?
The comparison of earthly and heavenly images leads into an exclusion. Corruption cannot inherit incorruption. If a person once corrupt inherits in the sense intended, that earlier condition cannot still hold at the point of inheritance. The premise concerns persistence of the condition. -/
theorem image (corrupt inherits : Nat → Prop)
    (before later : Nat)
    (earlier : corrupt before)
    (promise : inherits later)
    (limit : ∀ t, corrupt t → ¬ inherits t) : ¬ corrupt later ∧ before ≠ later := by
  grind

/-! 1Co.15.51 1Co.15.52 |  | Does “all rise” entail “all are changed” in the English wording?
English and Latin distinguish universal rising from a denial that all will be changed. The next verse speaks of “we” being changed. Take a two-member domain with one member in a narrower “we” to test the compatibility of those expressions. The model does not establish which people are in that group. -/
theorem scope :
    ∃ rises changes included : Bool → Prop, (∀ n, rises n) ∧ ¬ (∀ n, changes n) ∧ (∃ n, included n) ∧ (∀ n, included n → changes n) := by
  exact ⟨fun _ => True,fun b => b = true,fun b => b = true,fun _ => trivial,fun h => Bool.noConfusion (h false),⟨true,rfl⟩,fun _ h => h⟩

/-! 1Co.15.52 1Co.15.53 1Co.15.54 1Co.15.55 Isa.25.8 Hos.13.14 |  | What condition introduces the saying about death being swallowed up?
The trumpet is followed by raising and change. Paul speaks of the mortal putting on immortality, then invokes the victory over death and asks about its sting. Isaiah and Hosea supply parallel language about death. In the stated chain, the trumpet reaches the saying through the change, without giving a time for the trumpet. -/
theorem victory (trumpet changed immortal saying : Prop)
    (moment : trumpet → changed)
    (clothing : changed → immortal)
    (fulfilled : immortal → saying) : trumpet → immortal ∧ saying := by
  intro h
  have m := clothing (moment h)
  exact ⟨m,fulfilled m⟩

/-! 1Co.15.55 1Co.15.56 1Co.15.57 1Co.15.58 | jesus | How does the closing assurance answer the earlier warning about vanity?
The sting of death is named as sin and the power of sin as the law. Paul then gives thanks for victory through Jesus and urges steadfast labor on the assurance that it is not vain. Taking that assurance for work in the Lord rules out treating every instance of such labor as futile. -/
theorem labor (victoryThrough : Talmud.Person → Prop)
    (inLord vain : Nat → Prop)
    (thanks : victoryThrough Catalog.jesus)
    (assurance : victoryThrough Catalog.jesus → ∀ n, inLord n → ¬ vain n)
    (work : ∃ n, inLord n) : ¬ (∀ n, inLord n → vain n) := by
  obtain ⟨n,h⟩ := work
  exact fun all => assurance thanks n h (all n h)

end Bible.FirstCorinthChange

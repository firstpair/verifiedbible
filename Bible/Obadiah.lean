namespace Bible.Obadiah

/-! Oba.1.1 Oba.1.2 Oba.1.3 Oba.1.4 | obadiah-h5662r edom | Can height make Edom unreachable?
A summons goes out among the nations. Edom’s confidence rests on its place among the rocks. The answer extends even to a nest among the stars. If the descent reaches the highest proposed refuge, that refuge defeats the claim that height guarantees safety. -/
theorem nest {Place : Type} (high reached : Place → Prop) (nest : Place)
    (height : high nest) (answer : reached nest) : ¬ ∀ p, high p → ¬ reached p :=
  fun claim => claim nest height answer

/-! Oba.1.5 Oba.1.6 | obadiah-h5662r esau | What distinguishes the search of Esau from ordinary gleaning?
The comparison imagines grape gatherers leaving some fruit behind. Read the search of the hidden stores as exhaustive. Under that reading, finding even one untouched store would overturn the comparison’s premise. -/
theorem gleaning {Store : Type} (searched : Store → Prop) :
    (∀ s, searched s) ↔ ¬ ∃ s, ¬ searched s := by
  constructor
  · rintro all ⟨s,h⟩
    exact h (all s)
  · intro none s
    exact Classical.byContradiction fun h => none ⟨s,h⟩

/-! Oba.1.7 Oba.1.8 Oba.1.9 | obadiah-h5662r edom | What happens when the advisers are gone and the allies betray the city?
The passage names allies, wise men and warriors in succession. Taking betrayal, loss of counsel and fear as failures of these three sources of confidence excludes each route in the list. -/
theorem support (allies counsel courage : Prop)
    (betrayed : ¬ allies) (lost : ¬ counsel) (fear : ¬ courage) :
    ¬ (allies ∨ counsel ∨ courage) :=
  fun h => h.elim betrayed (fun rest => rest.elim lost fear)

/-! Oba.1.10 Oba.1.11 | obadiah-h5662r edom jerusalem | How does standing apart count as joining the strangers?
Obadiah addresses a brother and then counts the onlooker among those who took Jerusalem. The special premise is solidarity owed to a relative in distress. The conclusion concerns responsibility even when the onlooker took no goods personally. -/
theorem brother (kin apart liable took : Prop) (duty : kin → apart → liable)
    (relation : kin) (stood : apart) (emptyHanded : ¬ took) :
    liable ∧ ¬ (liable → took) :=
  ⟨duty relation stood, fun only => emptyHanded (only (duty relation stood))⟩

/-! Oba.1.12 Oba.1.13 Oba.1.14 | obadiah-h5662r edom | Is refraining from plunder enough to keep the warnings?
The prohibitions extend from delight at a brother’s calamity through entry and plunder to blocking or handing over fugitives. Even if nothing is taken, closing the escape route violates the combined requirement. -/
theorem crossing (gloat enter loot block betray : Prop) (spared : ¬ loot) (closed : block) :
    ¬ loot ∧ ¬ (¬ gloat ∧ ¬ enter ∧ ¬ loot ∧ ¬ block ∧ ¬ betray) :=
  ⟨spared, fun kept => kept.2.2.2.1 closed⟩

/-! Oba.1.15 Oba.1.16 | obadiah-h5662r edom | Does the wider warning leave Edom outside its scope?
The address moves from repayment to the nations drinking in turn. If the rule covers every nation, the first addressee remains subject to it as a member of that class. -/
theorem cup {People : Type} (nation drinks : People → Prop) (edom : People)
    (included : nation edom) (all : ∀ p, nation p → drinks p) : drinks edom :=
  all edom included

/-! Oba.1.17 Oba.1.18 | obadiah-h5662r esau | Why do rescue and the image of stubble describe different outcomes?
The text places survivors on Zion and describes the end of the house of Esau. If one group has a survivor and another has none, identifying the two groups yields a contradiction. -/
theorem survivors {House : Type} (remains : House → Prop) (a b : House)
    (saved : remains a) (gone : ¬ remains b) : a ≠ b :=
  fun same => gone (same ▸ saved)

/-! Oba.1.19 Oba.1.20 Oba.1.21 | obadiah-h5662r jerusalem | How can several groups inherit land under one kingship?
The oracle lists inhabitants of the south, other communities and returning captives before the conclusion about kingship. Local possession can vary by territory even where the same ruler is acknowledged throughout. -/
theorem inheritance {Land Holder King : Type} (holder : Land → Holder) (king : Land → King)
    (a b : Land) (distinct : holder a ≠ holder b) (one : ∀ x, king x = king a) :
    a ≠ b ∧ king a = king b :=
  ⟨fun h => distinct (congrArg holder h), (one b).symm⟩
end Bible.Obadiah

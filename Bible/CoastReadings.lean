import Bible.GalileeMeals
import Bible.JordanGospels
import Bible.Galilee

namespace Bible.CoastReadings

/-! Mat.4.13 Mat.4.14 Mat.4.15 Mat.4.16 | capernaum nazareth zebulun naphtali jesus isaiah | Which detail about Capharnaum supplies the geographical premise?
Matthew places the town in the territory he then quotes. Reuse the Jordan reading to show how denying the application while keeping the location would also require denying the light premise. -/
theorem coast (settled region light fulfilled : Prop) (move : settled)
    (location : settled → region) (reading : region ∧ light → fulfilled) :
    ¬ fulfilled → ¬ light :=
  JordanGospels.prophecy region light fulfilled reading (location move)

/-! Mat.8.18 Mat.8.23 Mat.8.24 Mat.8.27 Mat.8.28 | jesus chinnereth | Does the storm break the sequence from the order to the far shore?
Read the command, boarding, storm and arrival as ordered events. Strict order puts the storm inside the crossing even though it interrupts the journey. -/
theorem crossing (command aboard storm shore : Nat) (a : command < aboard)
    (b : aboard < storm) (c : storm < shore) :
    command < shore ∧ command < storm ∧ aboard < shore := by omega

/-! Mrk.2.13 Mrk.2.14 | jesus matthew alphaeus | Is the whole crowd called to leave a toll station?
The report concerns teaching the crowd and then calling Levi. A two-hearer interpretation shows that the first universal statement need not extend to the second event. -/
theorem shore : ∃ taught called : Bool → Prop,
    (∀ x, taught x) ∧ called true ∧ ¬ ∀ x, taught x → called x :=
  ⟨fun _ => True, fun x => x = true, fun _ => trivial, rfl,
    fun h => Bool.noConfusion (h false trivial)⟩

/-! Mat.15.21 Mrk.7.24 Mrk.7.31 Luk.6.17 Luk.6.18 | tyre sidon jesus | Which direction does each coastal journey take?
Luke mentions visitors from the coast. Matthew and Mark describe travel toward it. Represent the coast as the end of one route and the start of another, with the first origin inland. -/
theorem directions {Place : Type} (inland coast destination : Place) (apart : inland ≠ coast) :
    (inland, coast) ≠ (coast, destination) ∧
    (inland, coast).2 = (coast, destination).1 :=
  ⟨fun same => apart (congrArg Prod.fst same), rfl⟩

/-! Mrk.7.24 Mrk.7.25 Mrk.7.26 | syrophoenician-mother tyre jesus | Why is the woman’s arrival evidence against remaining hidden?
Assume hearing where he is makes her aware of his presence. One informed visitor suffices to disprove complete concealment. -/
theorem hidden (heard knows : Talmud.Person → Prop)
    (report : heard Catalog.«syrophoenician-mother») (inform : ∀ p, heard p → knows p) :
    ¬ ∀ p, ¬ knows p :=
  fun all => all _ (inform _ report)

/-! Mat.15.21 Mat.15.22 Mat.15.23 Mat.15.24 Mat.15.25 Mat.15.26 Mat.15.27 Mrk.7.26 Mrk.7.27 Mrk.7.28 | syrophoenician-mother tyre-daughter jesus | How do the crumbs answer the objection about the children’s bread?
Model the children’s portion as already reserved. A positive share can come from what falls away exactly when there is a surplus. The mother’s reply introduces that surplus. -/
theorem crumbs (bread reserved : Nat) :
    (∃ share, 0 < share ∧ reserved + share ≤ bread) ↔ reserved < bread := by
  constructor
  · rintro ⟨share, pos, enough⟩
    omega
  · intro extra
    exact ⟨1, by decide, by omega⟩

/-! Mat.15.27 Mat.15.28 Mrk.7.28 Mrk.7.29 Mrk.7.30 | syrophoenician-mother tyre-daughter jesus | How does the report at home relate to the answer at the table?
The saying predicts a result at home. An observation of that result is compatible with more than one possible explanation. On its own it cannot reverse the conditional. -/
theorem returnHome : ∃ answer restored : Bool → Prop,
    (∀ x, answer x → restored x) ∧ answer true ∧ restored true ∧
    ¬ ∀ x, restored x → answer x :=
  ⟨fun x => x = true, fun _ => True, fun _ _ => trivial, rfl, trivial,
    fun h => Bool.noConfusion (h false trivial)⟩

/-! Mat.16.5 Mat.16.6 Mat.16.7 Mat.16.8 Mat.16.9 Mat.16.10 Mat.16.11 Mat.16.12 Mrk.8.14 Mrk.8.19 Mrk.8.20 | jesus pharisee sadducee | Why recall the baskets when the disciples have forgotten bread?
Matthew asks the numbers. Mark supplies the replies. Reuse the two meal counts to refute a general shortage inference. The separate explanation about teaching identifies the intended sense of leaven. -/
theorem baskets (left : Nat → Nat → Nat) (five : left 5 5000 = 12)
    (seven : left 7 4000 = 7) :
    (¬ ∀ n m, n < 8 → 4000 ≤ m → left n m = 0) ∧ left 5 5000 + left 7 4000 = 19 :=
  ⟨(GalileeMeals.memory left five seven).1, by omega⟩

/-! Mat.9.20 Mat.9.21 Mat.9.22 Mrk.5.25 Mrk.5.26 Mrk.5.27 Mrk.5.28 Mrk.5.29 Mrk.5.30 Luk.8.43 Luk.8.44 | woman-twelve-years jesus | What does the woman expect from touching the garment?
Distinguish the woman’s conditional expectation, the reported touch and the observation. The inference checks the match with her expectation in this case. It says nothing about other cases. -/
theorem garment (touch well : Prop) (expectation : touch → well)
    (contact : touch) : well ∧ ¬ (touch ∧ ¬ well) :=
  ⟨expectation contact, fun h => h.2 (expectation h.1)⟩

/-! Mat.17.14 Mat.17.15 Mat.17.16 Mat.17.17 Mrk.9.20 Mrk.9.21 Mrk.9.22 Mrk.9.23 | jesus | How can the father affirm belief and still ask for help?
The father describes repeated danger from fire and water. Model his words about belief with a positive degree short of completeness. Such an intermediate degree exists exactly when the scale has room for one. -/
theorem father (full : Nat) : (∃ trust, 0 < trust ∧ trust < full) ↔ 2 ≤ full := by
  constructor
  · rintro ⟨trust, a, b⟩
    omega
  · intro room
    exact ⟨1, by decide, by omega⟩

/-! Luk.8.31 Luk.8.32 Luk.8.33 | jesus chinnereth | How does the request about the abyss differ from the fate of the herd?
Preserve the distinction between a request and its outcome. Reuse the Galilee argument about permission and loss. The same premises leave the separate question of the abyss open. -/
theorem abyss (expelled permitted entered lost : Prop)
    (grant : expelled → permitted) (departure : expelled) (event : entered) (sequence : entered → lost) :
    permitted ∧ lost ∧ (∃ sentToAbyss : Prop, ¬ sentToAbyss ∧ lost) := by
  obtain ⟨p,l⟩ := Galilee.permission expelled permitted entered lost grant departure event sequence
  exact ⟨p, l, False, id, l⟩

/-! Mat.23.15 | pharisee jesus | What is the force of “twofold” after the journey by sea and land?
Take the comparison as a doubling on an illustrative scale. The result exceeds its starting point exactly when the starting point is positive. The distance traveled has no place in that calculation. -/
theorem twofold (baseline : Nat) : baseline < 2 * baseline ↔ 0 < baseline := by omega

end Bible.CoastReadings

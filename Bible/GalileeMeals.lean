import Bible.Catalog

namespace Bible.GalileeMeals

/-! Mat.17.23 Mat.17.24 Mat.17.25 | chinnereth jesus peter | Why does Peter’s answer imply that children are free?
Read “of strangers” as excluding everyone outside that class. The conclusion also needs the disjointness of children and strangers. The analogy alone does not settle who belongs to the household. -/
theorem tribute {Person : Type} (child stranger charged : Person → Prop)
    (answer : ∀ p, charged p → stranger p) (family : ∀ p, child p → ¬ stranger p) :
    ∀ p, child p → ¬ charged p :=
  fun p son bill => family p son (answer p bill)

/-! Mat.17.23 Mat.17.24 Mat.17.25 Mat.17.26 | chinnereth jesus peter | Can the payment for two coexist with the exemption?
The stated reason to pay is to avoid giving offense. Model the direction to pay for both as followed. Under the reading that Jesus is exempt, the payment cannot establish a general rule that everyone who pays owes tribute. -/
theorem stater (pays owes : Talmud.Person → Prop) (free : ¬ owes Catalog.jesus)
    (coin : pays Catalog.jesus ∧ pays Catalog.peter) :
    pays Catalog.peter ∧ ¬ ∀ p, pays p → owes p :=
  ⟨coin.2, fun rule => free (rule _ coin.1)⟩

/-! Mat.14.15 Mat.14.16 Mrk.6.34 Mrk.6.35 Mrk.6.36 Mrk.6.37 | chinnereth jesus | Why does the proposal to dismiss the crowd lose its force?
The disciples propose buying food elsewhere because it is late and the place is deserted. The alternative of serving everyone here rules out the claim that every adequate meal requires departure. -/
theorem instruction {Plan : Type} (feeds leaves : Plan → Prop) (here : Plan)
    (adequate : feeds here) (stay : ¬ leaves here) : ¬ ∀ p, feeds p → leaves p :=
  fun necessary => stay (necessary here adequate)

/-! Mat.14.17 Mat.14.18 Mat.14.19 Mat.14.20 Mat.14.21 Mrk.6.38 Mrk.6.41 Mrk.6.42 Mrk.6.43 Mrk.6.44 Jhn.6.8 Jhn.6.9 | chinnereth jesus andrew | What makes the starting inventory look inadequate?
Suppose a whole loaf or a whole fish could serve at most one guest with no sharing or further provision. Even counting only the five thousand men, at least 4,993 would remain unserved under that assumption. The reported meal rules out this allocation model. -/
theorem inventory (guests bread fish served : Nat) (men : 5000 ≤ guests) (loaves : bread = 5)
    (fishes : fish = 2) (limit : served ≤ bread + fish) :
    4993 ≤ guests - served ∧ served ≠ guests := by
  omega

/-! Mrk.6.39 Mrk.6.40 Mrk.6.44 | chinnereth jesus | How many groups could the seated men form?
Assume the reported five thousand men are partitioned into full groups of fifty and a hundred. Each large group replaces two small ones. The number of groups is bounded without choosing a unique arrangement. -/
theorem companies (large small : Nat) (seating : 100 * large + 50 * small = 5000) :
    50 ≤ large + small ∧ large + small ≤ 100 ∧ 2 * large + small = 100 := by
  omega

/-! Mat.15.32 Mat.15.33 Mrk.8.1 Mrk.8.2 Mrk.8.3 Mrk.8.4 | chinnereth jesus | What makes dismissal after three days a concern?
Mark states the risk of fainting if people leave fasting. Given the aim of avoiding that outcome and an eventual departure, the condition that they leave fasting must be avoided. -/
theorem fasting (depart fasting faint : Prop) (warning : depart ∧ fasting → faint)
    (avoid : ¬ faint) (journey : depart) : ¬ fasting :=
  fun hunger => avoid (warning ⟨journey, hunger⟩)

/-! Mat.15.34 Mat.15.35 Mat.15.36 Mat.15.37 Mat.15.38 Mrk.8.5 Mrk.8.6 Mrk.8.7 Mrk.8.8 Mrk.8.9 | chinnereth jesus | Could seven loaves serve that crowd at 571 portions per loaf?
Use Matthew’s four thousand men as a lower bound, with one bread portion each. Seven times 571 falls short. If every diner got bread, at least one loaf must account for more under this allocation. No number of fish is assumed. -/
theorem portions (a b c d e f g : Nat) (served : 4000 ≤ a + b + c + d + e + f + g) :
    571 < a ∨ 571 < b ∨ 571 < c ∨ 571 < d ∨ 571 < e ∨ 571 < f ∨ 571 < g := by
  omega

/-! Mrk.8.14 Mrk.8.15 Mrk.8.16 Mrk.8.17 Mrk.8.18 Mrk.8.19 Mrk.8.20 Mrk.8.21 | chinnereth jesus | How do the remembered meals challenge the disciples’ reading of the warning about leaven?
They recall leftovers from five and seven loaves. Either occasion contradicts a rule that a meal starting with fewer than eight loaves must leave nothing. The counterexamples do not predict what will happen with one loaf on board. -/
theorem memory (left : Nat → Nat → Nat) (first : left 5 5000 = 12)
    (second : left 7 4000 = 7) :
    (¬ ∀ n m, n < 8 → 4000 ≤ m → left n m = 0) ∧ left 5 5000 > left 7 4000 := by
  constructor
  · intro rule
    have h := rule 7 4000 (by decide) (by decide)
    omega
  · omega

/-! Mrk.8.11 Mrk.8.12 Jhn.6.1 Jhn.6.2 | chinnereth jesus | Does the refusal of the requested sign imply that nobody had witnessed a sign?
Mark concerns a particular demand for a sign from heaven. John describes an earlier observation by a crowd. With those two claims as inputs, the refusal cannot be extended to deny every observation. -/
theorem request {Event : Type} (observed : Event → Prop) (request : Event)
    (refusal : ¬ observed request) (crowd : ∃ e, observed e) :
    ∃ e, e ≠ request ∧ observed e := by
  obtain ⟨e, h⟩ := crowd
  exact ⟨e, fun eq => refusal (eq ▸ h), h⟩

/-! Jhn.6.3 Jhn.6.4 Jhn.6.5 Jhn.6.6 Jhn.6.7 | chinnereth jesus philip-g5376g | Must someone who asks a question lack a plan?
John places the conversation on the mountain near Passover and explains why Jesus questioned Philip. The example rebuts an inference from asking where to buy bread to ignorance of what to do. -/
theorem test (asks knows : Talmud.Person → Prop) (question : asks Catalog.jesus)
    (plan : knows Catalog.jesus) : ¬ ∀ p, asks p → ¬ knows p :=
  fun rule => rule _ question plan

/-! Jhn.6.5 Jhn.6.6 Jhn.6.7 Jhn.6.8 Jhn.6.9 Jhn.6.10 | chinnereth jesus philip-g5376g andrew | How much can be inferred from Philip’s estimate?
Suppose buying enough even for a little each has a minimum price, and any budget at least that high suffices. The rejection of two hundred pennyworth gives a strict lower bound. It does not determine the actual cost. -/
theorem price (minimum : Nat) (enough : Nat → Prop) (purchase : ∀ n, minimum ≤ n → enough n)
    (estimate : ¬ enough 200) : 200 < minimum :=
  Nat.lt_of_not_ge (fun h => estimate (purchase 200 h))

/-! Jhn.6.10 Jhn.6.11 Jhn.6.12 Jhn.6.13 | chinnereth jesus | Does a full meal imply that nothing remains?
The diners were satisfied before the gathering of twelve baskets. Treating the basket count as a measure of remaining fragments refutes a rule equating satisfaction with exhaustion of the supply. -/
theorem gather (full : Prop) (baskets : Nat) (meal : full) (after : baskets = 12) :
    ¬ (full → baskets = 0) :=
  fun rule => (by have := rule meal; omega)

/-! Jhn.6.14 Jhn.6.15 | chinnereth jesus | Why withdraw after the people call him a prophet?
John gives the anticipated attempt to make Jesus king as the reason for withdrawing. Assume he avoids situations that would allow that attempt. Then staying available is inconsistent with the intention to avoid it. -/
theorem withdrawal (stay attempt : Prop) (expected : stay → attempt) (avoid : ¬ attempt) : ¬ stay :=
  fun here => avoid (expected here)

/-! Jhn.6.1 Jhn.21.1 | chinnereth jesus | Can both narratives be located at the same lake under different names?
John explicitly equates the Sea of Galilee and the Sea of Tiberias. Substitution transfers the location of the later manifestation to the Galilee name. It does not equate the events. -/
theorem twoNames {Place : Type} (galilee tiberias : Place) (manifestation : Place → Prop)
    (names : galilee = tiberias) (later : manifestation tiberias) : manifestation galilee :=
  names.symm ▸ later

/-! Jhn.21.1 Jhn.21.2 Jhn.21.3 | chinnereth jesus peter thomas nathanael zebedee | How many disciples go out with Peter?
Count Peter, Thomas and Nathanael separately. Assume the sons of Zebedee are two and the two other disciples are additional people. Seven are present, leaving six besides Peter. -/
theorem company (sons others total : Nat) (brothers : sons = 2) (additional : others = 2)
    (list : total = 3 + sons + others) : total = 7 ∧ total - 1 = 6 := by
  omega

/-! Jhn.21.9 Jhn.21.10 Jhn.21.11 Jhn.21.12 Jhn.21.13 | chinnereth jesus peter | Is the fish on the coals part of the reported catch?
If the fish already on the fire is distinct from every fish still in the net, adding it to the 153 yields at least 154 fish across the two locations. The text gives no exact number served. -/
theorem breakfast (net fire combined : Nat) (catchCount : net = 153) (ready : 1 ≤ fire)
    (separate : combined = net + fire) : 154 ≤ combined := by
  omega

/-! Jhn.21.12 Jhn.21.13 Jhn.21.14 | chinnereth jesus | What does the third manifestation count?
John counts manifestations to the disciples after the resurrection. If the breakfast is third within that group, exactly two such appearances precede it. Other audiences would change the scope of the count. -/
theorem recognition (prior other : Nat) (third : prior + 1 = 3) :
    prior = 2 ∧ (prior + other = 2 ↔ other = 0) := by
  omega

end Bible.GalileeMeals

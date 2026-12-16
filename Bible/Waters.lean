namespace Bible.Waters

/-! Gen.9.11 Gen.9.12 Gen.9.13 | noah | Does the covenant exclude every local flood?
Its scope is the destruction of all flesh. As a logical counterexample, let a local inundation affect only the first of two places. -/
theorem local_flood : ∃ hits : Bool → Prop, (∃ x, hits x) ∧ ¬∀ x, hits x :=
  ⟨fun x => x = true, ⟨true,rfl⟩, fun all => Bool.false_ne_true (all false)⟩

/-! Gen.21.15 Gen.21.19 | hagar ishmael | Does an empty bottle rule out water nearby?
Separate what the bottle held from access to the well. Model a refill followed by giving a positive amount to the child, without assuming the well first came into being when seen. -/
theorem refill (before drawn given left : Nat) (empty : before = 0)
    (balance : before + drawn = given + left) (drink : given > 0) :
    0 < drawn ∧ left < drawn := by omega

/-! Gen.24.14 Gen.24.17 Gen.24.18 Gen.24.19 Gen.24.20 | rebekah isaac | Why does the offer to water the camels matter?
The servant proposes a two-part sign. The offer to the traveller is already established. No conclusion about the marriage is built into the test. -/
theorem at_the_well (traveller camels : Prop) (h : traveller) :
    (traveller ∧ camels ↔ camels) ∧ (¬camels → ¬(traveller ∧ camels)) :=
  ⟨⟨And.right, fun c => ⟨h,c⟩⟩, fun no pair => no pair.2⟩

/-! Gen.26.20 Gen.26.21 Gen.26.22 | isaac | Which of the three wells is free from dispute?
Index only the successive wells in this episode, from one to three. -/
theorem third_well (disputed : Nat → Prop) (a : disputed 1) (b : disputed 2)
    (c : ¬disputed 3) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 3) :
    ¬disputed i ↔ i = 3 := by
  have cases' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases' with rfl | rfl | rfl <;> simp_all

/-! Gen.32.22 Gen.32.23 Gen.32.24 | israel | How many family members are explicitly counted at the ford?
The verse enumerates two wives, two handmaids and eleven sons. Exclude Jacob and leave any unenumerated travellers open. -/
theorem ford (other total : Nat) (h : total = 2 + 2 + 11 + other) :
    15 ≤ total ∧ (total = 15 ↔ other = 0) := by omega

/-! Exo.14.19 Exo.14.20 Exo.14.21 | moses | What follows from the separation of the camps through the night?
Treat the night as a half-open interval. If the camps meet at or after its beginning, the encounter cannot precede its end. -/
theorem separation (meet : Nat → Prop) (start finish time : Nat)
    (barrier : ∀ t, start ≤ t → t < finish → ¬meet t)
    (later : start ≤ time) (event : meet time) : finish ≤ time :=
  Nat.le_of_not_gt (fun h => barrier time later h event)

/-! Exo.15.19 Exo.15.20 Exo.15.21 | miriam aaron | Can the sea be described by one condition for both groups?
The song contrasts dry passage for one company with returning waters over the other. Model the two experiences by the presence of water covering the path. -/
theorem two_paths {Group : Type} (covered : Group → Prop) (a b : Group)
    (dry : ¬covered a) (returned : covered b) : a ≠ b :=
  fun eq => dry (eq.symm ▸ returned)

/-! Exo.15.27 | moses | Could the palms at Elim be distributed equally among the fountains?
Use twelve fountains and seventy palms as reported. Apply integer division only as a comparison, leaving their actual arrangement open. -/
theorem elim (each extra : Nat) (h : 12 * each + extra = 70) (small : extra < 12) :
    each = 5 ∧ extra = 10 := by omega

/-! Num.20.8 Num.20.11 Num.20.12 | moses aaron | Does the water reaching everyone establish obedience?
Keep the reported supply for people and livestock distinct from the subsequent judgement on the leaders. The successful outcome refutes a proposed implication. -/
theorem supply (people cattle faithful : Prop) (p : people) (c : cattle)
    (rebuke : ¬faithful) : ¬(people ∧ cattle → faithful) :=
  fun sufficient => rebuke (sufficient ⟨p,c⟩)

/-! 1Ki.9.26 1Ki.9.27 1Ki.9.28 | solomon hiram | What can be inferred about one ship from the fleet’s return?
Assume a common upper bound on cargo per ship measured in talents. Only a lower bound on total capacity follows from 420 talents brought back. -/
theorem cargo (ships limit : Nat) (space : 420 ≤ ships * limit) :
    0 < ships ∧ 0 < limit ∧ (ships ≤ 10 → 42 ≤ limit) := by
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 420) space)
  have right := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 420) space)
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro small
    have bound := Nat.le_trans space (Nat.mul_le_mul_right limit small)
    omega

/-! 1Ki.17.4 1Ki.17.6 1Ki.17.7 | elijah jordan | Does continued food delivery ensure that the brook still flows?
Separate the morning and evening food deliveries from a water supply dependent on rain. Model the dry stage explicitly without dating the last delivery. -/
theorem dry_brook (morning evening flows : Prop) (no : ¬flows) :
    ¬(morning ∧ evening ∧ flows) ∧ (morning ∧ evening → ¬flows) :=
  ⟨fun h => no h.2.2, fun _ => no⟩

/-! 1Ki.22.49 1Ki.22.50 | jehoshaphat ahaziah-h0274g | Could extra crew alone have made the broken fleet sail?
Hold the damage fixed. Require a seaworthy ship for any departure, regardless of crew size. -/
theorem damaged_fleet (departs : Nat → Prop) (sound : Prop)
    (necessary : ∀ n, departs n → sound) (broken : ¬sound) :
    ¬∃ n, departs n := fun ⟨n,h⟩ => broken (necessary n h)

/-! 2Ki.2.8 2Ki.2.9 2Ki.2.10 2Ki.2.12 2Ki.2.14 | elijah elisha jordan | Which condition settles the request made after crossing the Jordan?
Elijah states both alternatives about witnessing his departure. The account also reports that Elisha saw it. The two-way test does not depend on the number of blows with the mantle. -/
theorem mantle (saw receives : Prop) (yes : saw → receives)
    (no : ¬saw → ¬receives) (observed : saw) :
    (receives ↔ saw) ∧ receives := by
  exact ⟨⟨fun h => Classical.byContradiction (fun n => no n h), yes⟩,yes observed⟩

/-! 2Ki.6.5 2Ki.6.6 2Ki.6.7 | elisha jordan | What changes when the borrowed iron is recovered?
Model a borrower responsible for one missing item. Recovery removes the shortfall. It leaves the later return to its owner outside the model. -/
theorem recovered (lost found : Nat) (one : lost = 1) (bounded : found ≤ lost) :
    lost - found = 0 ↔ found = 1 := by omega

/-! Jdt.12.5 Jdt.12.6 Jdt.12.7 Jdt.12.8 | judith-douay bethulia | How far does the permission to go to the spring extend?
Number the permitted days from one. A fourth visit on a new day would require an extension of this specific authorization. -/
theorem leave_window (start t : Nat) (after : start ≤ t) :
    t < start + 3 ↔ t = start ∨ t = start + 1 ∨ t = start + 2 := by omega

/-! 2Ma.12.3 2Ma.12.4 | joppa | Does the account give an exact count of those lost on the boats?
The wording gives a lower bound. Two different possible counts demonstrate that the exact number cannot be recovered from that bound. -/
theorem joppa_count : ¬∃ k : Nat, ∀ n : Nat, 200 ≤ n → n = k := by
  rintro ⟨k,h⟩
  have a := h 200 (by decide)
  have b := h 201 (by decide)
  omega

/-! Psa.106.27 Psa.106.28 Psa.106.29 Psa.106.30 |  | Why does relief in the psalm precede arrival?
Distinguish the stilling of the sea from reaching the desired haven. Use the order of the narrated events, allowing two events at the same instant. -/
theorem haven (cry calm joy port : Nat) (a : cry ≤ calm) (b : calm ≤ joy)
    (c : joy ≤ port) : cry ≤ port ∧ port - cry = (calm - cry) + (joy - calm) + (port - joy) := by omega

/-! Wis.14.1 Wis.14.2 Wis.14.3 |  | Why is the prayer to the carved wood ironic?
Measure strength on a single scale. The image is described as frailer than the vessel. Any threshold it could meet is met by the vessel too. -/
theorem plank (image ship load : Nat) (frailer : image < ship) :
    (load ≤ image → load ≤ ship) ∧ ¬(ship < load ∧ load ≤ image) := by omega

/-! Isa.43.1 Isa.43.2 | isaiah israel | Is passing through water incompatible with the promise?
Distinguish entering the water from being overwhelmed. The announced protection is conditional on passing through. -/
theorem passage (cross submerged : Prop) (promise : cross → ¬submerged) :
    ¬(cross ∧ submerged) ∧ (submerged → ¬cross) :=
  ⟨fun h => promise h.1 h.2, fun h c => promise c h⟩

/-! Isa.55.1 Isa.55.2 | isaiah | Can lack of money exclude someone from the invitation?
Model a payment requirement as the price being within the buyer’s budget. Universal affordability includes a person with nothing. -/
theorem free_water (price : Nat) : (∀ budget : Nat, price ≤ budget) ↔ price = 0 :=
  ⟨fun h => Nat.eq_zero_of_le_zero (h 0), fun h budget => h.symm ▸ Nat.zero_le budget⟩

/-! Ezk.27.5 Ezk.27.6 Ezk.27.7 Ezk.27.8 | ezekiel tyre sidon | Could the ship in the lament be supplied entirely by one place?
Compare the origins assigned to the mast and sail in the poem. Treat Lebanon and Egypt as distinct sources. -/
theorem suppliers {Port : Type} (origin : Bool → Port) (lebanon egypt : Port)
    (different : lebanon ≠ egypt) (mast : origin false = lebanon) (sail : origin true = egypt) :
    ¬∃ p, ∀ part, origin part = p := by
  rintro ⟨p,h⟩
  exact different (mast.symm.trans ((h false).trans ((h true).symm.trans sail)))

/-! Ezk.47.3 Ezk.47.4 Ezk.47.5 | ezekiel | Where do the measured shallows give way to a river that cannot be crossed on foot?
Place the four observations a thousand cubits apart. Assume one threshold for the first impassable point, with passable water at the third measurement. -/
theorem depth (threshold : Nat) (ford : 3 * 1000 < threshold)
    (swim : threshold ≤ 4 * 1000) : 1 ≤ threshold - 3000 ∧ threshold - 3000 ≤ 1000 := by omega

end Bible.Waters

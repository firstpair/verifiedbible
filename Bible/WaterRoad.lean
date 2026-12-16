
namespace Bible.WaterRoad

/-! Gen.32.7 Gen.32.8 Gen.32.9 Gen.32.10 Gen.32.11 Gen.32.12 | israel | What does dividing the company protect?
In Jacob’s plan a loss confined to the first camp leaves the entire second camp, whatever the size of the first. -/
theorem camps (first second loss : Nat) (h : loss ≤ first) : second ≤ first + second - loss := by
  omega

/-! Gen.32.22 Gen.32.23 Gen.32.24 Gen.32.25 Gen.32.26 | israel jabbok | How many people does the list at the ford count?
Count only the two wives, two handmaids and eleven sons in this list. Jacob is counted separately. -/
theorem ford (wives maids sons : Nat) (a : wives = 2) (b : maids = 2) (c : sons = 11) :
    wives + maids + sons = 15 ∧ wives + maids + sons + 1 = 16 := by
  omega

/-! Gen.37.21 Gen.37.22 Gen.37.23 Gen.37.24 | reuben joseph | Does avoiding bloodshed complete Reuben’s plan?
The plan includes returning Joseph to his father. Sparing his life and putting him in the dry pit leave that last step undetermined. -/
theorem pit (spared pit returned : Prop) (s : spared) (p : pit) :
    (spared ∧ pit ∧ returned) ↔ returned := by
  exact ⟨fun h => h.2.2, fun h => ⟨s,p,h⟩⟩

/-! Gen.43.23 Gen.43.24 Gen.43.25 | joseph | When can the gifts be ready by noon?
After the household receives the brothers, preparation must fit in the interval before the meal. -/
theorem gifts (arrival prep noon : Nat) (h : arrival ≤ noon) : arrival + prep ≤ noon ↔ prep ≤ noon - arrival := by
  omega

/-! Gen.46.1 Gen.46.2 Gen.46.3 Gen.46.4 | israel beersheba | Which part of the promise concerns the return?
Read going down with Jacob and bringing him back as distinct commitments. The first alone leaves the second as the outstanding condition. -/
theorem journey (accompany bringBack : Prop) (down : accompany) : accompany ∧ bringBack ↔ bringBack := by
  exact ⟨And.right,fun h => ⟨down,h⟩⟩

/-! Exo.2.3 Exo.2.4 Exo.2.5 Exo.2.6 | moses miriam | When does the sister’s watch include the discovery?
Measure from the placement of the basket. An observation within the watch has elapsed time no greater than its duration. -/
theorem watch (start found finish : Nat) (h : start ≤ found) : found ≤ finish ∧ start ≤ finish ↔
    found - start ≤ finish - start ∧ start ≤ finish := by
  omega

/-! Exo.2.15 Exo.2.16 Exo.2.17 Exo.2.18 Exo.2.19 Exo.2.20 | moses | What can explain the daughters’ early return?
Hold travel time constant. If help at the well shortened the work then the round trip is shorter by precisely the time saved. -/
theorem early (travel usual helped : Nat) (h : helped < usual) :
    travel + helped < travel + usual ∧ (travel + usual) - (travel + helped) = usual - helped := by
  omega

def riverSign (first second heard : Bool) := !(first || second || heard)

/-! Exo.4.8 Exo.4.9 | moses | When is Moses told to take water from the river?
The instructions reach the water sign if neither earlier sign has persuaded the people and they still refuse to listen. -/
theorem third (a b listen : Bool) : riverSign a b listen = true ↔ a = false ∧ b = false ∧ listen = false := by
  cases a <;> cases b <;> cases listen <;> decide

/-! Exo.15.22 Exo.15.23 Exo.15.24 Exo.15.25 | moses | Can the first water found still leave the people without a drink?
A stop gives drinking water only when water is both present and drinkable. At Marah the first condition holds throughout. -/
theorem marah (present before after : Bool) (p : present = true) (b : before = false) (a : after = true) :
    (present && before) = false ∧ (present && after) = true := by
  simp [p,b,a]

/-! Exo.15.26 Exo.15.27 |  | Could every spring have an equal share of the palms?
The totals at Elim exclude an equal whole-number distribution. Five per spring would leave ten over. The narrative gives no actual layout. -/
theorem elim (each : Nat) : 12 * each ≠ 70 ∧ (12 * each + 10 = 70 ↔ each = 5) := by
  omega

/-! Exo.17.1 Exo.17.2 Exo.17.3 Exo.17.4 Exo.17.5 Exo.17.6 | moses | Who can witness the act at the rock?
If the elders who go with Moses see him strike the rock, each member of that travelling group belongs to the witnesses. The converse need not follow. -/
theorem elders (elders witnesses : List String) (went saw : String → Prop)
    (go : ∀ e ∈ elders, went e) (see : ∀ e, went e → saw e)
    (recorded : ∀ e, saw e → e ∈ witnesses) : elders ⊆ witnesses := by
  intro e h
  exact recorded e (see e (go e h))

/-! Exo.40.28 Exo.40.29 Exo.40.30 Exo.40.31 | moses aaron | Can the same basin lie on both routes?
Model the direct path from tent to altar with the basin between them. The two legs add to the full distance in either direction. -/
theorem basin (tent basin altar : Nat) (a : tent < basin) (b : basin < altar) :
    basin - tent + (altar - basin) = altar - tent ∧ altar - basin + (basin - tent) = altar - tent := by
  omega

end Bible.WaterRoad

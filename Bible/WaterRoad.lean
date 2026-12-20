import Bible.Catalog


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

/-! Exo.2.3 Exo.2.4 Exo.2.5 Exo.2.6 | daughter-of-pharaoh-h6547o pharaoh-h6547i moses hebrews miriam nile | When does the sister’s watch include the discovery?
Measure from the placement of the basket. An observation within the watch has elapsed time no greater than its duration. -/
theorem watch (start finish : Talmud.Person → Nat)
    (found : Talmud.Person → Catalog.Entry → Nat)
    (father : Talmud.Person → Talmud.Person)
    (kin : father Catalog.«daughter-of-pharaoh-h6547o» = Catalog.«pharaoh-h6547i»)
    (recognized : Talmud.Person → Catalog.Entry)
    (people : recognized Catalog.moses = Catalog.hebrews)
    (h : start Catalog.miriam ≤ found Catalog.«daughter-of-pharaoh-h6547o» Catalog.nile) :
    let t := found Catalog.«daughter-of-pharaoh-h6547o» Catalog.nile
    father Catalog.«daughter-of-pharaoh-h6547o» = Catalog.«pharaoh-h6547i» ∧ recognized Catalog.moses = Catalog.hebrews ∧
    (t ≤ finish Catalog.miriam ↔ t - start Catalog.miriam ≤ finish Catalog.miriam - start Catalog.miriam ∧ start Catalog.miriam ≤ finish Catalog.miriam) := by
  refine ⟨kin,people,?_⟩
  omega

/-! Exo.2.15 Exo.2.16 Exo.2.17 Exo.2.18 Exo.2.19 Exo.2.20 | moses pharaoh-h6547i egypt midian jethro | What can explain the daughters’ early return?
Hold travel time constant. If help at the well shortened the work then the round trip is shorter by precisely the time saved. -/
theorem early (travel : Catalog.Entry → Talmud.Person → Nat)
    (usual : Nat)
    (helped : Talmud.Person → Nat)
    (flight : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (escape : flight Catalog.moses Catalog.«pharaoh-h6547i» Catalog.egypt Catalog.midian)
    (h : helped Catalog.moses < usual) :
    let road := travel Catalog.midian Catalog.jethro
    flight Catalog.moses Catalog.«pharaoh-h6547i» Catalog.egypt Catalog.midian ∧ road + helped Catalog.moses < road + usual ∧
    (road + usual) - (road + helped Catalog.moses) = usual - helped Catalog.moses := by
  exact ⟨escape,by omega,by omega⟩

def riverSign (first second heard : Bool) := !(first || second || heard)

/-! Exo.4.8 Exo.4.9 | moses | When is Moses told to take water from the river?
The instructions reach the water sign if neither earlier sign has persuaded the people and they still refuse to listen. -/
theorem third (a b listen : Bool) : riverSign a b listen = true ↔ a = false ∧ b = false ∧ listen = false := by
  cases a <;> cases b <;> cases listen <;> decide

/-! Exo.15.22 Exo.15.23 Exo.15.24 Exo.15.25 | moses israel red-sea shur marah | Can the first water found still leave the people without a drink?
A stop gives drinking water only when water is both present and drinkable. At Marah the first condition holds throughout. -/
theorem marah (route : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (way : route Catalog.moses Catalog.israel = [Catalog.«red-sea»,Catalog.shur,Catalog.marah])
    (present before after : Catalog.Entry → Bool)
    (p : present Catalog.marah = true)
    (b : before Catalog.marah = false)
    (a : after Catalog.marah = true) :
    (route Catalog.moses Catalog.israel).getLast? = some Catalog.marah ∧
    (present Catalog.marah && before Catalog.marah) = false ∧ (present Catalog.marah && after Catalog.marah) = true := by
  simp [way,p,b,a]

/-! Exo.15.26 Exo.15.27 | israel elim egypt | Could every spring have an equal share of the palms?
The totals at Elim exclude an equal whole-number distribution. Five per spring would leave ten over. The narrative gives no actual layout. -/
theorem elim (camp : Talmud.Person → Catalog.Entry)
    (stop : camp Catalog.israel = Catalog.elim)
    (springs palms : Catalog.Entry → Nat)
    (w : springs Catalog.elim = 12)
    (p : palms Catalog.elim = 70)
    (each : Nat) :
    let site := camp Catalog.israel
    site ≠ Catalog.egypt ∧ springs site * each ≠ palms site ∧ (springs site * each + 10 = palms site ↔ each = 5) := by
  simp only [stop,w,p]
  exact ⟨by decide,by omega,by omega⟩

/-! Exo.17.1 Exo.17.2 Exo.17.3 Exo.17.4 Exo.17.5 Exo.17.6 | israel sin rephidim moses sinai nile egypt | Who can witness the act at the rock?
If the elders who go with Moses see him strike the rock, each member of that travelling group belongs to the witnesses. The converse need not follow. -/
theorem elders (journey : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (stop : journey Catalog.israel Catalog.sin = Catalog.rephidim)
    (elders witnesses : List Talmud.Person)
    (went : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (sawStrikeWithRodFrom : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (go : ∀ e ∈ elders, went e Catalog.moses Catalog.sinai)
    (see : ∀ e, went e Catalog.moses Catalog.sinai → sawStrikeWithRodFrom e Catalog.nile Catalog.egypt)
    (recorded : ∀ e, sawStrikeWithRodFrom e Catalog.nile Catalog.egypt → e ∈ witnesses) :
    journey Catalog.israel Catalog.sin ≠ Catalog.sin ∧ elders ⊆ witnesses := by
  rw [stop]
  exact ⟨by decide,fun e h => recorded e (see e (go e h))⟩

/-! Exo.40.28 Exo.40.29 Exo.40.30 Exo.40.31 | moses aaron | Can the same basin lie on both routes?
Model the direct path from tent to altar with the basin between them. The two legs add to the full distance in either direction. -/
theorem basin (tent altar : Nat)
    (basin : Talmud.Person → Nat)
    (same : basin Catalog.moses = basin Catalog.aaron)
    (a : tent < basin Catalog.moses)
    (b : basin Catalog.aaron < altar) :
    basin Catalog.moses - tent + (altar - basin Catalog.aaron) = altar - tent ∧
    altar - basin Catalog.moses + (basin Catalog.aaron - tent) = altar - tent := by
  omega

end Bible.WaterRoad

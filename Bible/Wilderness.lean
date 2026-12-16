import Bible.Waters

namespace Bible.Wilderness

/-! Num.5.23 Num.5.24 Num.5.25 Num.5.26 |  | Why can the two mentions of drinking raise a question of order?
Read verse 24 as placing drinking before the offering and verse 26 as placing it afterwards. A single event cannot meet both strict inequalities. The contradiction concerns this proposed chronology. It leaves open whether one mention summarizes the other. -/
theorem order (earlier offering later : Nat) (first : earlier < offering)
    (second : offering < later) : earlier ≠ later := by omega

/-! Num.8.6 Num.8.7 | levites | Does the reference to water exhaust the description?
The description of the Levites also mentions shaving and washing garments. After the water clause has been accounted for, both other clauses remain. -/
theorem levites (water hair garments : Prop) (given : water) :
    (water ∧ hair ∧ garments) ↔ hair ∧ garments :=
  ⟨fun all => all.2, fun rest => ⟨given, rest⟩⟩

/-! Num.13.24 Num.13.25 Num.32.9 | eshcol-valley moses | Does carrying the fruit establish that the scouts encouraged entry?
The cluster explains the name of the torrent. In the later recollection the scouts discourage the people. Taken together, the accounts give a counterexample to inferring encouragement from bringing back fruit. -/
theorem cluster (fruit encouraged : Prop) (carried : fruit) (discouraged : ¬ encouraged) :
    ¬ (fruit → encouraged) := fun implication => discouraged (implication carried)

/-! Num.16.12 Num.16.13 Num.16.14 | dathan abiram moses | Why does the phrase about milk and honey fail to identify a unique land?
The speakers apply the image to the land they left and invoke it again when challenging the promised inheritance. If the two referents are distinct, the phrase by itself cannot specify one place. -/
theorem protest {Place : Type} (left promised : Place) (image : Place → Prop)
    (past : image left) (future : image promised) (different : left ≠ promised) :
    ¬ (∀ x y, image x → image y → x = y) :=
  fun unique => different (unique left promised past future)

/-! Num.19.9 Num.19.13 Num.19.20 |  | Does a reserve for the community establish that each individual has been purified?
The reserve is described collectively. The later clauses consider someone still outside the rite. Under that hypothetical case, availability is insufficient to infer universal participation. -/
theorem reserve {Person : Type} (available : Prop) (received : Person → Prop)
    (stock : available) (exception : ∃ x, ¬ received x) :
    ¬ (available → ∀ x, received x) := by
  obtain ⟨x, missing⟩ := exception
  exact fun all => missing (all stock x)

/-! Num.20.1 Num.20.2 Num.20.3 Num.20.4 Num.20.5 Num.20.6 Num.20.7 Num.20.8 Num.20.11 | miriam kadesh moses aaron | Does the later gift of water contradict the complaint at Cades?
After Miriam’s burial, the people report a lack of drinking water. Moses and Aaron leave the assembly and the narrative later describes water for people and cattle. The two reports require different moments if both are true. -/
theorem shortage (drink : Nat → Prop) (complaint supply : Nat)
    (none : ¬ drink complaint) (later : drink supply) : complaint ≠ supply :=
  fun same => none (same.symm ▸ later)

/-! Num.20.11 Num.20.12 Num.20.13 Num.20.24 Num.27.12 Num.27.13 Num.27.14 | meribah aaron moses kadesh zin | Do the two later recollections reverse the judgment at the waters?
Numbers returns to the episode separately for Aaron and Moses. Read the two exclusions alongside the gift of water. The earlier supply argument still holds, and the gift cannot establish entry for either leader. -/
theorem judgment (people cattle faithful aaron moses : Prop) (p : people) (c : cattle)
    (rebuke : ¬ faithful) (a : ¬ aaron) (m : ¬ moses) :
    ¬ (people ∧ cattle → faithful) ∧ ¬ (people ∧ cattle → aaron ∨ moses) :=
  ⟨Bible.Waters.supply people cattle faithful p c rebuke,
   fun enter => (enter ⟨p,c⟩).elim a m⟩

/-! Num.20.17 Num.20.19 Num.21.21 Num.21.22 | edom sihon | What changes between avoiding the wells and offering to pay?
The initial requests to Edom and Sihon promise to avoid the wells. The follow-up to Edom promises payment if water is taken. In a comparison of these terms, the second permits an additional case precisely when water is taken and paid for. -/
theorem terms (drink paid : Prop) :
    ((drink → paid) ∧ drink) ↔ drink ∧ paid :=
  ⟨fun h => ⟨h.2, h.1 h.2⟩, fun h => ⟨fun _ => h.2, h.1⟩⟩

/-! Num.20.17 Num.20.18 Num.20.19 Num.20.21 Num.21.21 Num.21.22 Num.21.23 | edom sihon | Does an offer to keep to the highway guarantee permission?
Both requests include a highway commitment. Each account records refusal. Restricting the comparison to those two recipients rules out any successful instance of the proposed guarantee. -/
theorem passage (pledge grant : Bool → Prop)
    (both : ∀ recipient, pledge recipient) (edom : ¬ grant false) (sihon : ¬ grant true) :
    ∀ recipient, ¬ (pledge recipient → grant recipient) := by
  intro r h
  cases r
  · exact edom (h (both false))
  · exact sihon (h (both true))

/-! Num.21.16 Num.21.17 Num.21.18 | beer moses | Must the well song contradict the promise of water?
The promise concerns giving water. The song credits the leaders with digging the well. Taking both claims together rules out a reading that makes a gift incompatible with human work. -/
theorem song (gift labor : Prop) (promise : gift) (song : labor) :
    ¬ (gift → ¬ labor) := fun exclusive => exclusive promise song

structure Scene where
  flourishing : Bool
  riverside : Bool

def resembles (camp garden : Scene) := camp.flourishing = garden.flourishing

/-! Num.24.5 Num.24.6 Num.24.7 | balaam | Does the figure of the watered garden require a river at every tent?
Read the comparison as sharing the garden’s flourishing. Under that reading a flourishing garden by the river also describes a thriving camp away from the river. The choice of the shared feature is an interpretive premise. -/
theorem gardens (garden : Scene) (water : garden.riverside = true)
    (lush : garden.flourishing = true) :
    ∃ camp, resembles camp garden ∧ camp.flourishing = true ∧ camp.riverside ≠ garden.riverside := by
  refine ⟨⟨true, false⟩, lush.symm, rfl, ?_⟩
  rw [water]
  decide

inductive Edge where | south | west | north deriving DecidableEq
inductive Sea where | salt | great deriving DecidableEq

def marker : Edge → Sea
  | .south => .salt
  | .west | .north => .great

/-! Num.34.3 Num.34.6 Num.34.7 | salt-sea great-sea zin edom | Does a reference to the Great Sea identify a single boundary?
Use the eastern extremity of the southern line, the western boundary and the beginning of the northern line. Two of these three descriptions use the same sea. -/
theorem borders (e : Edge) : marker e = .great ↔ e = .west ∨ e = .north := by
  cases e <;> decide

end Bible.Wilderness

namespace Bible.Inspections

/-! Lev.12.1 Lev.12.2 Lev.12.4 Lev.12.5 Lev.12.6 |  | How do the two waiting periods compare?
The instructions give two consecutive intervals for each birth. The second schedule doubles each interval separately, so it also doubles the whole wait before the offering. -/
theorem intervals (son daughter : Nat) (s : son = 7 + 33) (d : daughter = 14 + 66) :
    son = 40 ∧ daughter = 80 ∧ daughter = 2 * son := by
  omega

/-! Lev.12.6 Lev.12.7 Lev.12.8 |  | Can the cost of a lamb prevent completion of the rite?
Consider a mother who can bring the pair of birds. Either she can afford the ordinary offering or the concession applies. The priest’s prayer and the stated outcome are common to both routes. -/
theorem birds (canAfford pair prayer clean : Prop)
    (available : pair) (ordinary : canAfford → prayer ∧ clean)
    (concession : ¬ canAfford → pair → prayer ∧ clean) : prayer ∧ clean := by
  by_cases h : canAfford
  · exact ordinary h
  · exact concession h available

/-! Lev.13.1 Lev.13.2 Lev.13.3 Lev.13.4 |  | Can the initial mark settle the ruling on its own?
Compare the two descriptions presented to the priest. The first includes a depression and white hair. In the second the surface is level and the hair unchanged. The signs for the first decision and the seven-day watch cannot both hold. -/
theorem firstLook (lower white : Prop) :
    ¬ ((lower ∧ white) ∧ (¬ lower ∧ ¬ white)) :=
  fun h => h.2.1 h.1.1

/-! Lev.13.4 Lev.13.5 Lev.13.6 Lev.13.7 Lev.13.8 |  | Does the second favorable inspection settle all future cases?
Two successive seven-day watches end with a favorable finding when the mark has faded without spreading. Later growth reopens the case. The two judgments can apply to the same person at different times. -/
theorem laterGrowth (first second later : Nat) (a : first = 7)
    (b : second = first + 7) (c : second < later) (clean : Nat → Prop)
    (released : clean second) (spread : ¬ clean later) :
    second = 14 ∧ clean second ∧ ¬ (∀ d, second ≤ d → clean d) := by
  exact ⟨by omega, released, fun permanent => spread (permanent later (Nat.le_of_lt c))⟩

/-! Lev.13.9 Lev.13.10 Lev.13.11 |  | Why is a period of observation omitted here?
For the combination of white skin, changed hair and exposed living flesh, the text treats the finding as already evident. A case still requiring observation cannot have that whole combination under this rule. -/
theorem evident (white changed living observe : Prop)
    (rule : white ∧ changed ∧ living → ¬ observe) (waiting : observe)
    (skin : white) (hair : changed) : ¬ living :=
  fun sign => rule ⟨skin, hair, sign⟩ waiting

/-! Lev.13.12 Lev.13.13 Lev.13.14 Lev.13.15 Lev.13.16 Lev.13.17 |  | Is the sequence of judgments irreversible?
Complete whiteness, visible living flesh, then complete whiteness again produce three successive findings. The first transition defeats permanent cleanness and the second defeats permanent uncleanness. These are the priest’s ritual classifications. -/
theorem reversal (clean : Nat → Prop) (initial : clean 0) (change : ¬ clean 1)
    (restored : clean 2) :
    (¬ ∀ n, clean n → clean (n+1)) ∧ (¬ ∀ n, ¬ clean n → ¬ clean (n+1)) :=
  ⟨fun rule => change (rule 0 initial), fun rule => rule 1 change restored⟩

/-! Lev.13.18 Lev.13.19 Lev.13.20 Lev.13.21 Lev.13.22 Lev.13.23 Lev.13.24 Lev.13.25 Lev.13.26 Lev.13.27 Lev.13.28 |  | How do the two scar examinations compare after a week?
For the faint, level marks placed under observation after an ulcer or burn, compare spreading with remaining faint and stationary. Given the same follow-up finding in those two cases, both rules give the same judgment. -/
theorem scars (spread ulcerUnclean burnUnclean : Prop)
    (growth : spread → ulcerUnclean ∧ burnUnclean)
    (stable : ¬ spread → ¬ ulcerUnclean ∧ ¬ burnUnclean) :
    ulcerUnclean ↔ burnUnclean := by
  by_cases h : spread
  · exact ⟨fun _ => (growth h).2, fun _ => (growth h).1⟩
  · exact ⟨fun u => ((stable h).1 u).elim, fun b => ((stable h).2 b).elim⟩

/-! Lev.13.29 Lev.13.30 Lev.13.31 Lev.13.32 Lev.13.33 Lev.13.34 |  | What happens to the spot when the surrounding hair is shaved?
The second watch follows a first inspection without growth or change of level. Shaving spares the spot itself, so general instructions to shave cannot be applied to every part of the area. -/
theorem spared {Area : Type} (shaved : Area → Prop) (spot surrounding : Area)
    (keep : ¬ shaved spot) (cut : shaved surrounding) :
    spot ≠ surrounding ∧ ¬ (∀ a, shaved a) :=
  ⟨fun same => keep (same.symm ▸ cut), fun all => keep (all spot)⟩

/-! Lev.13.30 Lev.13.35 Lev.13.36 Lev.13.37 |  | Why can the priest stop looking for yellow hair?
After clearance, renewed spread is sufficient for an adverse finding. Even if the earlier hair test is part of an alternative ground, including that ground adds nothing once renewed spread is established. -/
theorem renewed (spread yellow lower : Prop) (growth : spread) :
    (spread ∨ (lower ∧ yellow)) ↔ spread :=
  ⟨fun _ => growth, Or.inl⟩

/-! Lev.13.38 Lev.13.39 Lev.13.40 Lev.13.41 Lev.13.42 Lev.13.43 |  | Does hair loss alone decide the case?
Both the bald head and the bald forehead can be pronounced clean. The text also describes a distinct mark in a bald area that changes the judgment. A rule using baldness as the sole test fails in both directions. -/
theorem baldness {Case : Type} (bald clean : Case → Prop) (plain marked : Case)
    (a : bald plain ∧ clean plain) (b : bald marked ∧ ¬ clean marked) :
    (¬ ∀ x, bald x → clean x) ∧ (¬ ∀ x, bald x → ¬ clean x) :=
  ⟨fun rule => b.2 (rule marked b.1), fun rule => rule plain a.1 a.2⟩

/-! Lev.13.44 Lev.13.45 Lev.13.46 Lev.14.2 Lev.14.3 |  | Where can the priest meet someone living outside the camp?
While exclusion holds, a meeting wherever the person lives requires the examiner to leave the camp. The next chapter describes the priest going out to inspect. -/
theorem outside {Place : Type} (inside : Place → Prop) (home inspection : Place)
    (apart : ¬ inside home) (visit : inspection = home) : ¬ inside inspection := by
  rw [visit]
  exact apart

/-! Lev.13.47 Lev.13.48 Lev.13.49 Lev.13.50 Lev.13.51 Lev.13.52 Lev.13.53 Lev.13.54 Lev.13.55 |  | Does a stationary spot guarantee that the garment survives?
Spread at the first review leads to burning. Otherwise there is washing and another watch. If the original color still fails to return and the spot remains stationary, the second review can lead to the same outcome. -/
theorem fabric (spread wash persists burn : Prop) (first : spread → burn)
    (wait : ¬ spread → wash) (second : wash → persists → burn)
    (outcomes : spread ∨ (¬ spread ∧ persists)) : burn := by
  rcases outcomes with grew | stayed
  · exact first grew
  · exact second (wait stayed.1) stayed.2

/-! Lev.13.56 Lev.13.57 Lev.13.58 Lev.13.59 |  | Is cutting away the faded patch the last step?
After removal, recurrence elsewhere calls for fire. If the mark disappears the sound material is washed again. In these two cases a final decision to do neither is inconsistent with the instructions. -/
theorem patch (returns burn washAgain : Prop) (recurrence : returns → burn)
    (gone : ¬ returns → washAgain) : ¬ (¬ burn ∧ ¬ washAgain) :=
  fun h => h.2 (gone (fun r => h.1 (recurrence r)))

/-! Lev.14.1 Lev.14.2 Lev.14.3 Lev.14.4 Lev.14.5 Lev.14.6 Lev.14.7 Lev.14.49 Lev.14.50 Lev.14.51 Lev.14.52 Lev.14.53 |  | What do the person and the house have in common?
Both rites begin with two birds and involve living water. One bird is killed, the other released, and each rite calls for seven sprinklings. Performing both rites separately therefore involves fourteen sprinklings and two releases. -/
theorem parallelRites (person house released : Nat) (p : person = 7)
    (h : house = 7) (birds : released + 2 = 2 + 2) :
    person = house ∧ person + house = 14 ∧ released = 2 := by
  omega

/-! Lev.14.7 Lev.14.8 Lev.14.9 Lev.14.10 |  | Does admission to the camp mean immediate return to the tent?
After washing the person may enter the camp, yet the seven-day restriction on the tent still holds. A single day of permission and restriction together defeats a general inference from one permission to the other. -/
theorem returnHome (camp tent : Nat → Prop) (campEntry : camp 1)
    (wait : ∀ n, 1 ≤ n → n ≤ 7 → ¬ tent n) : ¬ (∀ n, camp n → tent n) :=
  fun rule => wait 1 (by decide) (by decide) (rule 1 campEntry)

/-! Lev.14.10 Lev.14.11 Lev.14.12 Lev.14.19 Lev.14.20 Lev.14.21 Lev.14.22 Lev.14.23 Lev.14.24 Lev.14.30 Lev.14.31 Lev.14.32 |  | Does every quantity fall when means are limited?
Count flour in tenths and the separate oil in the measure named in the text. The concession reduces the flour from three units to one. Scaling the oil in the same proportion would contradict the two equal measures specified. -/
theorem quantities (flour reduced oil otherOil : Nat)
    (full : flour = 3 ∧ oil = 1) (poor : reduced = 1 ∧ otherOil = 1) :
    flour = 3 * reduced ∧ oil = otherOil ∧ oil ≠ 3 * otherOil := by
  omega

/-! Lev.14.33 Lev.14.34 Lev.14.35 Lev.14.36 Lev.14.37 Lev.14.38 |  | Why empty the house before the inspection?
The owner reports an apparent mark. The order to remove everything precedes the priest’s entry. Once every object has been removed, no object can meet the condition of remaining inside at inspection. -/
theorem contents {Object : Type} (removed inside : Object → Prop)
    (empty : ∀ x, removed x) (out : ∀ x, removed x → ¬ inside x) :
    ¬ ∃ x, inside x := by
  rintro ⟨x,h⟩
  exact out x (empty x) h

/-! Lev.14.37 Lev.14.38 Lev.14.39 Lev.14.40 Lev.14.41 Lev.14.42 Lev.14.43 Lev.14.44 Lev.14.45 Lev.14.48 |  | What separates replacing stones from demolishing the house?
Spread on the seventh day calls for removal, scraping and fresh plaster. Compare two repaired houses. A renewed outbreak covering the walls calls for demolition, while the house without further spread can be purified. The first spread alone cannot distinguish the outcomes. -/
theorem houses {House : Type} (spread repaired demolish : House → Prop)
    (fix : ∀ h, spread h → repaired h) (a b : House)
    (first : spread a ∧ spread b)
    (recurs : repaired a → demolish a) (stable : repaired b → ¬ demolish b) :
    (∃ h, spread h ∧ demolish h) ∧ ¬ (∀ h, spread h → demolish h) :=
  ⟨⟨a, first.1, recurs (fix a first.1)⟩,
    fun rule => stable (fix b first.2) (rule b first.2)⟩

/-! Lev.14.46 Lev.14.47 |  | How do the obligations for an occupant accumulate?
Entry during closure carries ritual impurity until evening. Someone who stays to sleep and eat has also entered. The duty to wash clothing therefore accompanies the consequence of entry. -/
theorem occupant (enters stays untilEvening laundry : Prop)
    (inside : stays → enters) (entry : enters → untilEvening) (wash : stays → laundry)
    (resident : stays) : untilEvening ∧ laundry :=
  ⟨entry (inside resident), wash resident⟩

/-! Lev.15.1 Lev.15.2 Lev.15.3 Lev.15.4 Lev.15.19 Lev.15.20 Lev.15.21 Lev.15.25 Lev.15.26 Lev.15.27 |  | Can the status of a bed identify which rule applied?
The same status can result from different occupants. A prolonged discharge also brings the ordinary rule about bedding into play. Given a bed affected by the latter case alone, a universal inference back to the first case fails. -/
theorem bedding {Bed : Type} (first prolonged affected : Bed → Prop)
    (transfer : ∀ b, prolonged b → affected b)
    (other : ∃ b, prolonged b ∧ ¬ first b) : ¬ ∀ b, affected b → first b := by
  obtain ⟨b, used, different⟩ := other
  exact fun rule => different (rule b (transfer b used))

/-! Lev.15.13 Lev.15.14 Lev.15.15 Lev.15.28 Lev.15.29 Lev.15.30 |  | Do the two counts lead to the same offering day?
Each passage begins counting after the discharge ceases. Both specify seven days followed by an offering on the eighth. Equal waiting times preserve any difference between the starting dates. -/
theorem eighth (a b offerA offerB : Nat) (first : offerA = a + 7)
    (second : offerB = b + 7) :
    (offerA < offerB ↔ a < b) ∧ (offerA = offerB ↔ a = b) := by
  omega

/-! Lev.14.14 Lev.14.15 Lev.14.16 Lev.14.17 Lev.14.18 Lev.14.25 Lev.14.26 Lev.14.27 Lev.14.28 Lev.14.29 |  | Does the less costly offering change the places touched with oil?
In each sequence the priest holds oil in the left hand and sprinkles seven times. Oil then follows blood at the right ear, thumb and great toe before the remainder goes on the head. Compare just the three places shared by blood and oil. -/
theorem oilSites {Site : Type} (ear thumb toe : Site)
    (blood oil otherBlood otherOil : List Site)
    (full : blood = [ear, thumb, toe]) (follow : oil = blood)
    (reduced : otherBlood = [ear, thumb, toe]) (again : otherOil = otherBlood) :
    oil = otherOil ∧ otherOil.length = 3 := by
  rw [follow, again, full, reduced]
  exact ⟨rfl, rfl⟩

/-! Lev.13.46 Lev.13.52 Lev.14.45 Lev.14.54 Lev.14.55 Lev.14.56 Lev.14.57 |  | Does a shared classification imply the same response?
The closing list groups marks on people, clothes and houses under one distinction. The separate instructions call for residence outside the camp, burning a garment or dismantling a house. Two different actions for the same classification rule out a single response determined by that classification alone. -/
theorem responses {Object Action : Type} (unclean : Object → Bool)
    (response : Object → Action) (garment house : Object)
    (g : unclean garment = true) (h : unclean house = true)
    (distinct : response garment ≠ response house) :
    ¬ ∃ rule : Bool → Action, ∀ x, response x = rule (unclean x) := by
  rintro ⟨rule, applies⟩
  apply distinct
  rw [applies garment, applies house, g, h]

/-! Lev.15.9 Lev.15.10 |  | What follows for a person who carries the saddle?
The text names the saddle among things the rider has sat on. The next instruction extends to carriers of those objects. The carrier washes clothing and remains ritually unclean until evening even after washing. -/
theorem saddle {Item : Type} (underRider carries : Item → Prop) (seat : Item)
    (used : underRider seat) (lifted : carries seat)
    (laundry untilEvening : Prop)
    (rule : ∀ x, underRider x → carries x → laundry ∧ untilEvening) :
    laundry ∧ untilEvening :=
  rule seat used lifted

end Bible.Inspections

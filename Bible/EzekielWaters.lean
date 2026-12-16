
namespace Bible.EzekielWaters

/-! Ezk.1.16 Ezk.1.24 Ezk.43.2 | ezekiel | Do the two sounds like many waters identify a single source?
The wheel comparison concerns appearance. The sound of wings and the voice in the later vision are both likened to water. If the sources are distinct, the shared sound image cannot uniquely identify its source. -/
theorem vision {Source : Type} (sounds : Source → Prop) (wings voice : Source)
    (a : sounds wings) (b : sounds voice) (apart : wings ≠ voice) :
    ¬ (∀ x y, sounds x → sounds y → x = y) :=
  fun unique => apart (unique wings voice a b)

/-! Ezk.4.10 Ezk.4.11 Ezk.4.16 Ezk.4.17 | ezekiel jerusalem | How many sixth measures make the specified whole?
Bread is weighed in staters and water measured in sixths of a hin. Counting one water measure for each ration, the whole number of hin and remaining sixths are uniquely determined by the count. The two units stay separate. -/
theorem ration (rations whole extra : Nat) (count : rations = 6 * whole + extra)
    (remainder : extra < 6) : rations / 6 = whole ∧ rations % 6 = extra := by
  omega

/-! Ezk.12.18 Ezk.12.19 Ezk.4.16 | ezekiel jerusalem | Why does the anxious meal have two audiences?
The prophet receives an instruction to enact a sign. The announced interpretation concerns Jerusalem’s inhabitants. If the enacted sign is followed by an explanation addressed to the people, the performance alone cannot exhaust the instruction. -/
theorem sign (acts explains : Prop) (alone : acts ∧ ¬ explains) :
    ¬ (acts → acts ∧ explains) :=
  fun enough => alone.2 (enough alone.1).2

/-! Ezk.7.17 Ezk.21.7 | ezekiel | Does the recurring water image apply only to a single person?
The repeated language extends to all knees. Applied to two distinct members of the described group it rules out an interpretation confined to just one of them. -/
theorem knees {Person : Type} (group shaken : Person → Prop) (a b : Person)
    (one : group a) (two : group b) (apart : a ≠ b) (all : ∀ x, group x → shaken x) :
    shaken a ∧ ¬ (∀ x, shaken x → x = a) :=
  ⟨all a one,fun only => apart (only b (all b two)).symm⟩

/-! Ezk.16.4 Ezk.16.9 | jerusalem | Is the later washing inconsistent with the initial lack of care?
The allegory addresses Jerusalem at two stages. The absence of washing at birth and its presence later cannot describe the same moment in the same sense. -/
theorem washing (washed : Nat → Prop) (birth later : Nat) (none : ¬ washed birth)
    (care : washed later) (order : birth ≤ later) : birth < later := by
  have apart : birth ≠ later := fun eq => none (eq.symm ▸ care)
  omega

/-! Ezk.17.5 Ezk.17.6 Ezk.17.7 Ezk.17.8 Ezk.19.10 Ezk.19.11 Ezk.19.12 Ezk.19.13 | israel ezekiel | Why distinguish two accounts of a vine losing its first setting?
In the eagle parable the vine turns elsewhere despite good soil and ample water. The other vine is uprooted and taken to dry ground. The first supplies a counterexample to the claim that seeking another source always means the first site was dry. -/
theorem vine {Vine : Type} (watered turns : Vine → Prop) (vine : Vine)
    (first : watered vine) (other : turns vine) : ¬ ∀ v, turns v → ¬ watered v :=
  fun necessity => necessity vine other first

/-! Ezk.24.3 Ezk.24.4 Ezk.24.5 | ezekiel | Which parts of the pot image precede the simmering?
Read the parable in its stated order. If adding water precedes gathering the pieces and both precede simmering, there is an intervening stage between the water and the simmering. -/
theorem pot (water pieces simmer : Nat) (a : water < pieces) (b : pieces < simmer) :
    2 ≤ simmer - water ∧ ∃ t, water < t ∧ t < simmer :=
  ⟨by omega,pieces,a,b⟩

/-! Ezk.25.16 Ezk.39.6 | philistia magog | Are a seacoast and inhabited islands the same kind of reference?
One oracle identifies a people along the sea. The later one names Magog and residents of islands. A common association with water supplies no unique location for all the people addressed. -/
theorem shore {Place : Type} (coast island : Place) (apart : coast ≠ island) :
    ∃ seaside : Place → Prop, seaside coast ∧ seaside island ∧
      ¬ (∀ x, seaside x → x = island) :=
  ⟨fun x => x = coast ∨ x = island,.inl rfl,.inr rfl,fun h => apart (h _ (.inl rfl))⟩

/-! Ezk.26.3 Ezk.26.4 Ezk.26.5 Ezk.26.12 Ezk.26.14 Ezk.26.19 | tyre | What survives the change from a trading city to a place for nets?
The oracle applies successive descriptions to the same site. The image of nets drying implies a use of the shore even after the city is described as desolate. Hence loss of the city need not mean absence of every use. -/
theorem tyre {Site : Type} (city nets used : Site → Prop) (tyre : Site)
    (desolate : ¬ city tyre) (drying : nets tyre) (use : ∀ s, nets s → used s) :
    ¬ ∀ s, ¬ city s → ¬ used s :=
  fun empty => empty tyre desolate (use tyre drying)

/-! Ezk.28.2 Ezk.28.3 Ezk.28.4 Ezk.28.5 Ezk.28.8 | tyre ezekiel | Does wisdom in trade support the ruler’s claim to divinity?
The speech concedes the ruler’s wealth and the role of trade, then affirms his mortality. These premises together refute the proposed inference from commercial success to divinity. -/
theorem wealth {Ruler : Type} (wise rich divine : Ruler → Prop) (prince : Ruler)
    (a : wise prince) (b : rich prince) (c : ¬ divine prince) :
    ¬ ∀ p, wise p ∧ rich p → divine p :=
  fun claim => c (claim prince ⟨a,b⟩)

/-! Ezk.29.9 Ezk.29.10 | egypt syene cush | Whose claim about the rivers does the next line challenge?
The speaker reports Pharaoh’s claim to have made the river and then announces desolation. If a maker could always prevent loss, the announced loss would challenge that claim. The extra premise about control is needed for the inference. -/
theorem rivers (made prevents loss : Prop) (power : made → prevents)
    (effective : prevents → ¬ loss) (announced : loss) : ¬ made :=
  fun creator => effective (power creator) announced

/-! Ezk.31.3 Ezk.31.4 Ezk.31.5 Ezk.31.6 Ezk.31.7 Ezk.31.8 Ezk.31.9 Ezk.31.14 Ezk.31.15 Ezk.31.16 | assyria lebanon | Does abundant water guarantee that a great tree will remain standing?
Water nourishes the cedar and its height surpasses other trees. The account goes on to describe its fall and the withholding of water. A tree once nourished and later fallen rules out permanent security on the basis of early growth. -/
theorem cedar (watered standing : Nat → Prop) (young later : Nat) (after : young < later)
    (a : watered young) (b : standing young) (c : ¬ standing later) :
    ¬ ∀ t, watered t → standing t → ∀ u, t < u → standing u :=
  fun permanent => c (permanent young a b later after)

/-! Ezk.32.13 Ezk.32.14 Ezk.34.18 Ezk.34.19 | egypt israel | Why does it matter who drinks first?
One passage pictures water settling after disturbance stops. The other distinguishes those who drink clear water from those left with muddied water. Reading clarity at the time of each drink distinguishes the two occasions. -/
theorem clear (clear : Nat → Prop) (first second : Nat) (a : clear first)
    (b : ¬ clear second) (order : first ≤ second) :
    first < second ∧ ¬ (∀ t, first ≤ t → clear t) := by
  have apart : first ≠ second := fun eq => b (eq ▸ a)
  exact ⟨by omega,fun all => b (all second order)⟩

/-! Ezk.32.6 Ezk.35.8 Ezk.36.4 | egypt israel seir-mount | Must the words about valleys and streams describe the same scene?
The three addresses have different subjects. Sharing a term for terrain leaves the reference open. Even two distinct settings can share a description without sharing all their features. -/
theorem terrain {Land : Type} (egypt seir : Land) (apart : egypt ≠ seir) :
    ∃ valley other : Land → Prop, valley egypt ∧ valley seir ∧ other egypt ∧ ¬ other seir :=
  ⟨fun _ => True,fun x => x = egypt,trivial,trivial,rfl,Ne.symm apart⟩

/-! Ezk.34.13 Ezk.36.24 Ezk.36.25 Ezk.36.26 Ezk.36.27 | israel | Is the promise exhausted by returning to the land?
The flock is gathered home to streams. The later promise includes cleansing and renewal as well as gathering. Once return is granted, the rest of that promise still requires both cleansing and renewal. -/
theorem home (returnHome clean renewed : Prop) (gathered : returnHome) :
    (returnHome ∧ clean ∧ renewed) ↔ clean ∧ renewed :=
  ⟨And.right,fun rest => ⟨gathered,rest⟩⟩

/-! Ezk.39.11 Ezk.39.15 | gog hamon-gog-valley travelers-valley | What connects the valley east of the sea with its later name?
The account gives the valley of the travellers a new designation involving Gog. Under the identification stated there, the later reference is to the same valley and preserves its position relative to the sea. -/
theorem valley {Place : Type} (east : Place → Prop) (travellers hamonGog : Place)
    (named : travellers = hamonGog) : east travellers ↔ east hamonGog := by
  rw [named]

/-! Ezk.41.12 | ezekiel | How does the surrounding wall affect the dimensions?
The separate building faces the sea. If the seventy by ninety measurements exclude the wall, adding five on both ends increases each side by ten. The conclusion is conditional on that measurement convention. -/
theorem building (breadth length wall : Nat) (b : breadth = 70) (l : length = 90) (w : wall = 5) :
    breadth + 2 * wall = 80 ∧ length + 2 * wall = 100 := by
  omega

/-! Ezk.45.7 Ezk.48.21 Ezk.48.22 | ezekiel | Is the prince’s portion entirely on the west?
Both descriptions assign the prince land on opposite sides of the central district. Under a west to east ordering, a parcel beyond the east edge refutes confinement to the west. -/
theorem flanks (west edge east : Nat) (a : west < edge) (b : edge < east) :
    west ≠ east ∧ ¬ (west < edge ∧ east < edge) := by
  omega

end Bible.EzekielWaters

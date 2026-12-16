namespace Bible.ExodusWaters

/-! Exo.7.15 Exo.8.20 | moses pharaoh nile | Do the repeated instructions at the water describe one meeting?
Both passages send Moses to meet Pharaoh in the morning. The plague sequence places the encounters on opposite sides of intervening events. Even identical locations and times of day cannot identify events separated in that order. -/
theorem river {Event : Type} (day : Event → Nat) (first frogs later : Event)
    (before : day first < day frogs) (after : day frogs < day later) :
    first ≠ later := fun same => (Nat.ne_of_lt (Nat.lt_trans before after)) (congrArg day same)

/-! Exo.10.4 Exo.10.13 Exo.10.14 | moses | Do the locusts stop at the shoreline?
The warning uses the Douay word “coasts” and the fulfillment specifies the whole land. Given an inland district of Egypt, coverage of every district precludes limiting the locusts to the seashore. -/
theorem territory {District : Type} (egypt shore reached : District → Prop)
    (allLand : ∀ x, egypt x → reached x) (inland : ∃ x, egypt x ∧ ¬ shore x) :
    ¬ (∀ x, reached x → shore x) := by
  obtain ⟨x,inside,away⟩ := inland
  exact fun only => away (only x (allLand x inside))

/-! Exo.17.2 Exo.17.6 Exo.17.7 | moses massah | What does the place name remember after the people receive water?
The naming explanation reaches back to the quarrel and the test. If the name preserves that test, the later supply of water cannot by itself imply that no testing occurred. -/
theorem memory (supply test named : Prop) (water : supply)
    (recorded : named) (reason : named → test) :
    ¬ (supply → ¬ test) := fun erase => erase water (reason recorded)

/-! Exo.20.4 Exo.20.5 |  | Does a creature’s place under the water exempt its likeness?
The command lists three domains. Moving the water clause to a separate condition retains exactly the same scope of the prohibition. -/
theorem likeness (sky land waters forbid : Prop) :
    (sky ∨ land ∨ waters → forbid) ↔ ((sky ∨ land → forbid) ∧ (waters → forbid)) := by
  constructor
  · intro h
    exact ⟨fun x => x.elim (fun s => h (.inl s)) (fun l => h (.inr (.inl l))),
      fun w => h (.inr (.inr w))⟩
  · rintro ⟨above,below⟩ (s | l | w)
    · exact above (.inl s)
    · exact above (.inr l)
    · exact below w

/-! Gen.2.2 Gen.2.3 Exo.20.8 Exo.20.9 Exo.20.10 Exo.20.11 |  | How does the week follow the creation account?
The command grounds the weekly observance in the creation of heaven, earth and sea followed by rest. Model the correspondence by matching the six days of work and then taking the next day in each account. -/
theorem seventh (work creation rest holy : Nat) (six : creation = 6)
    (pattern : work = creation) (following : rest = creation + 1)
    (observe : holy = work + 1) : holy = rest ∧ holy = 7 := by omega

/-! Exo.29.4 Exo.29.5 Exo.40.12 Exo.40.13 | aaron | Which step must precede putting on the vestments?
Both instructions place washing at the entrance before clothing. If washing begins only after arrival, the order also excludes clothing Aaron before his arrival. -/
theorem vestments (arrival wash clothe : Nat) (atDoor : arrival ≤ wash)
    (order : wash < clothe) : ¬ clothe ≤ arrival := by omega

/-! Exo.30.18 Exo.40.7 Exo.40.28 |  | Does the reversed wording move the laver?
The altar and tent exchange positions in the instruction. Represent between by strict order in either direction. Reversing the endpoints preserves the condition, so the placement reported at the end meets either description. -/
theorem laver (tent basin altar : Nat) :
    (tent < basin ∧ basin < altar ∨ altar < basin ∧ basin < tent) ↔
    (altar < basin ∧ basin < tent ∨ tent < basin ∧ basin < altar) := or_comm

/-! Exo.30.19 Exo.30.20 Exo.40.29 Exo.40.30 | aaron moses | Does the report of washing cover both occasions in the instruction?
The instruction names approaching the altar and entering the tent. The account includes Moses as well as Aaron and his sons. A report about the larger group for either occasion supplies each obligation for the smaller group. -/
theorem wash {Person : Type} (priests : Person → Prop) (moses : Person)
    (enter approach clean : Person → Prop)
    (report : ∀ x, (priests x ∨ x = moses) → (enter x ∨ approach x) → clean x) :
    ∀ x, priests x → (enter x → clean x) ∧ (approach x → clean x) :=
  fun x p => ⟨fun e => report x (.inl p) (.inl e), fun a => report x (.inl p) (.inr a)⟩

/-! Exo.32.20 Deu.9.21 | moses | Can both accounts describe the disposal of the calf?
Deuteronomy specifies the mountain torrent. Exodus adds drinking. Reading the torrent as the water in Exodus, a single order of burning, grinding, scattering and drinking satisfies the shorter sequence as well. -/
theorem dust (burn grind scatter drink : Nat) :
    (burn < grind ∧ grind < scatter ∧ scatter < drink) ↔
    ((burn < grind ∧ grind < scatter) ∧ scatter < drink ∧ burn < drink) := by omega

/-! Exo.34.27 Exo.34.28 Deu.9.9 | moses | Should forty days and forty nights be added as eighty days without water?
The two descriptions concern a single stay. If each counted night is paired with a day, the number of complete pairs equals the day count, even though the individual parts total eighty. -/
theorem fast (days nights pairs : Nat) (d : days = 40) (n : nights = 40)
    (paired : 2 * pairs = days + nights) : pairs = 40 ∧ pairs ≠ days + nights := by omega

/-! Exo.36.27 Exo.36.28 Exo.36.30 Exo.36.31 Exo.36.32 |  | How do the west side counts fit together?
The side facing the sea has six boards plus two at the corners. The five bars belong to a different list. With two other sides also assigned five bars each, the board count and the total bar count can be recovered separately. -/
theorem west (boards bars : Nat) (corners : boards = 6 + 2)
    (sides : bars = 5 + 5 + 5) : boards = 8 ∧ bars = 15 ∧ boards ≠ bars := by omega

end Bible.ExodusWaters

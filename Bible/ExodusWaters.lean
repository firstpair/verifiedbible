import Bible.Catalog

namespace Bible.ExodusWaters

/-! Exo.7.15 Exo.8.20 | moses pharaoh nile | Do the repeated instructions at the water describe one meeting?
Two instructions send Moses to meet Pharao in the morning near the water. The intervention of the plague of frogs separates the two encounters even if the location and time of day agree. -/
theorem river (meeting : Talmud.Person → Talmud.Person → Nat → Nat)
    (site : Nat → Catalog.Entry)
    (frogs : Nat)
    (one : meeting Catalog.moses Catalog.pharaoh 1 < frogs)
    (two : frogs < meeting Catalog.moses Catalog.pharaoh 2)
    (bank : site (meeting Catalog.moses Catalog.pharaoh 1) = Catalog.nile)
    (again : site (meeting Catalog.moses Catalog.pharaoh 2) = Catalog.nile) :
    let a := meeting Catalog.moses Catalog.pharaoh 1
    let b := meeting Catalog.moses Catalog.pharaoh 2
    a ≠ b ∧ site a = site b := by
  exact ⟨Nat.ne_of_lt (Nat.lt_trans one two),bank.trans again.symm⟩

/-! Exo.10.4 Exo.10.5 Exo.10.6 Exo.10.7 Exo.10.8 Exo.10.9 Exo.10.10 Exo.10.11 Exo.10.12 Exo.10.13 Exo.10.14 | moses pharaoh aaron egypt | Do the locusts stop at the shoreline?
Moses and Aaron warn Pharao about locusts. The fulfillment extends to the whole land. Given an inland district of Egypt, the word “coasts” cannot constrain the plague to the shore alone. -/
theorem territory (warn : Talmud.Person → Talmud.Person → Prop)
    (pair : warn Catalog.moses Catalog.pharaoh ∧ warn Catalog.aaron Catalog.pharaoh)
    (within : Nat → Catalog.Entry → Prop)
    (shore reached : Nat → Prop)
    (allLand : ∀ x, within x Catalog.egypt → reached x)
    (inland : ∃ x, within x Catalog.egypt ∧ ¬ shore x) :
    warn Catalog.moses Catalog.pharaoh ∧ warn Catalog.aaron Catalog.pharaoh ∧ ¬ ∀ x, reached x → shore x := by
  obtain ⟨x,p,n⟩ := inland
  exact ⟨pair.1,pair.2,fun h => n (h x (allLand x p))⟩

/-! Exo.17.2 Exo.17.3 Exo.17.4 Exo.17.5 Exo.17.6 Exo.17.7 | moses nile egypt sinai massah meribah-h4809g israel | What does the place name remember after the people receive water?
The account remembers the contention and testing at the rock even after water is supplied. The rod carried by Moses is identified through the river of Egypt. The names Massah and Meribah preserve two aspects of the episode at Horeb. -/
theorem memory (rod : Talmud.Person → Catalog.Entry)
    (source : rod Catalog.moses = Catalog.nile)
    (region : Catalog.Entry → Catalog.Entry)
    (land : region Catalog.nile = Catalog.egypt)
    (names : Catalog.Entry → List Catalog.Entry)
    (pair : names Catalog.sinai = [Catalog.massah,Catalog.«meribah-h4809g»])
    (drank tested : Talmud.Person → Prop)
    (water : drank Catalog.israel)
    (trial : tested Catalog.israel) :
    region (rod Catalog.moses) = Catalog.egypt ∧ (names Catalog.sinai).Nodup ∧ (names Catalog.sinai).length = 2 ∧ ¬ (drank Catalog.israel → ¬ tested Catalog.israel) := by
  rw [source,pair]
  exact ⟨land,by decide,rfl,fun h => h water trial⟩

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
theorem vestments (arrival wash clothe : Talmud.Person → Nat)
    (atDoor : arrival Catalog.aaron ≤ wash Catalog.aaron)
    (order : wash Catalog.aaron < clothe Catalog.aaron) :
    ¬ clothe Catalog.aaron ≤ arrival Catalog.aaron ∧ wash Catalog.aaron ≠ clothe Catalog.aaron := by
  omega

/-! Exo.30.18 Exo.40.7 Exo.40.28 |  | Does the reversed wording move the laver?
The altar and tent exchange positions in the instruction. Represent between by strict order in either direction. Reversing the endpoints preserves the condition, so the placement reported at the end meets either description. -/
theorem laver (tent basin altar : Nat) :
    (tent < basin ∧ basin < altar ∨ altar < basin ∧ basin < tent) ↔
    (altar < basin ∧ basin < tent ∨ tent < basin ∧ basin < altar) := or_comm

/-! Exo.30.19 Exo.30.20 Exo.40.29 Exo.40.30 | aaron moses | Does the report of washing cover both occasions in the instruction?
The instruction names approaching the altar and entering the tent. The account includes Moses as well as Aaron and his sons. A report about the larger group for either occasion supplies each obligation for the smaller group. -/
theorem wash (priests enter approach clean : Talmud.Person → Prop)
    (high : priests Catalog.aaron)
    (report : ∀ x, (priests x ∨ x = Catalog.moses) → (enter x ∨ approach x) → clean x) :
    (∀ x, priests x → (enter x → clean x) ∧ (approach x → clean x)) ∧
    (enter Catalog.aaron → clean Catalog.aaron) ∧ (approach Catalog.moses → clean Catalog.moses) := by
  exact ⟨fun x p => ⟨fun e => report x (.inl p) (.inl e),fun a => report x (.inl p) (.inr a)⟩,fun h => report _ (.inl high) (.inl h),fun h => report _ (.inr rfl) (.inr h)⟩

/-! Exo.32.20 Deu.9.21 | moses israel | Can both accounts describe the disposal of the calf?
Deuteronomy specifies the mountain torrent. Exodus adds drinking. Reading the torrent as the water in Exodus, a single order of burning, grinding, scattering and drinking satisfies the shorter sequence as well. -/
theorem dust (burn grind scatter drink : Talmud.Person → Nat) :
    burn Catalog.moses < grind Catalog.moses ∧ grind Catalog.moses < scatter Catalog.moses ∧ scatter Catalog.moses < drink Catalog.israel ↔
    (burn Catalog.moses < grind Catalog.moses ∧ grind Catalog.moses < scatter Catalog.moses) ∧ scatter Catalog.moses < drink Catalog.israel ∧ burn Catalog.moses < drink Catalog.israel := by
  omega

/-! Exo.34.27 Exo.34.28 Deu.9.9 | moses israel | Should forty days and forty nights be added as eighty days without water?
The two descriptions concern a single stay by Moses while he receives the covenant concerning Israel. If each counted night is paired with a day, the number of complete pairs equals the day count, even though the individual parts total eighty. -/
theorem fast (days nights : Talmud.Person → Nat)
    (pairs : Nat)
    (d : days Catalog.moses = 40)
    (n : nights Catalog.moses = 40)
    (paired : 2 * pairs = days Catalog.moses + nights Catalog.moses)
    (covenant : Talmud.Person → Talmud.Person)
    (written : covenant Catalog.moses = Catalog.israel) :
    covenant Catalog.moses ≠ Catalog.moses ∧ pairs = 40 ∧ pairs ≠ days Catalog.moses + nights Catalog.moses := by
  rw [written]
  exact ⟨by decide,by omega,by omega⟩

/-! Exo.36.27 Exo.36.28 Exo.36.30 Exo.36.31 Exo.36.32 |  | How do the west side counts fit together?
The side facing the sea has six boards plus two at the corners. The five bars belong to a different list. With two other sides also assigned five bars each, the board count and the total bar count can be recovered separately. -/
theorem west (boards bars : Nat) (corners : boards = 6 + 2)
    (sides : bars = 5 + 5 + 5) : boards = 8 ∧ bars = 15 ∧ boards ≠ bars := by omega

end Bible.ExodusWaters

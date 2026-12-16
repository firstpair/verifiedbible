import Bible.Catalog
import Bible.Euphrates

namespace Bible.JeremiahWaters

/-! Jer.2.10 Jer.2.11 Jer.2.12 Jer.2.13 | cyprus kedar jeremiah | How far does the invitation to search the islands and Cedar reach?
A negative report at both destinations rules out a parallel within that search. Extending the conclusion to every people would need the premise that the search was exhaustive. -/
theorem search {Land : Type} (isles cedar : Land) (parallel : Land → Prop)
    (west : ¬ parallel isles) (east : ¬ parallel cedar) :
    (¬ ∃ x, (x = isles ∨ x = cedar) ∧ parallel x) ∧
    (∀ x, parallel x → x ≠ isles ∧ x ≠ cedar) := by
  have apart : ∀ x, parallel x → x ≠ isles ∧ x ≠ cedar :=
    fun _ p => ⟨fun h => west (h ▸ p), fun h => east (h ▸ p)⟩
  refine ⟨?_, apart⟩
  rintro ⟨x, whereAt, p⟩
  exact whereAt.elim (apart x p).1 (apart x p).2

/-! Jer.2.13 Jer.17.13 | jeremiah israel | Why is digging a replacement cistern insufficient?
Take the two possible supplies in the image to be a spring still used or a cistern that retains water. The loss of both sources is exactly the conjunction of the two failures. -/
theorem supply (spring retains : Prop) :
    ¬ (spring ∨ retains) ↔ ¬ spring ∧ ¬ retains := by
  exact ⟨fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩,
    fun h p => p.elim h.1 h.2⟩

/-! Jer.2.13 Jer.6.7 Jer.38.6 | jeremiah jeremiah-cistern | Do Jeremiah’s cistern images require every pit to contain water?
The Douay wording in chapter 6 compares the city to a cistern cooling water. Chapter 2 describes a broken one and the prison pit contains mire. A single empty instance rules out a universal claim even when another cistern holds water. -/
theorem pits {Pit : Type} (wet : Pit → Prop) (cool prison : Pit)
    (exampleWet : wet cool) (empty : ¬ wet prison) :
    cool ≠ prison ∧ ¬ (∀ p, wet p) ∧ ¬ (∀ p, ¬ wet p) :=
  ⟨fun h => empty (h ▸ exampleWet), fun h => empty (h prison), fun h => h cool exampleWet⟩

/-! Jer.5.22 Jer.5.23 | jeremiah | Why does the image include waves that rise?
The waves move and yet remain within a boundary. The next verse turns to a people who depart. A bound on the crest is compatible with a strict rise. -/
theorem sand (low crest limit : Nat) (toss : low < crest) (bound : crest ≤ limit) :
    low < limit ∧ ¬ (crest ≤ low ∨ limit < crest) := by omega

/-! Jer.8.14 Jer.9.15 | jeremiah | Is the water of gall the whole of the second image?
Both passages name the bitter drink. The second also names wormwood as food. Compare the two lists without claiming that the first excludes an unmentioned item. -/
theorem gall : let first := ["water of gall"]
    let second := ["wormwood", "water of gall"]
    (∀ drink ∈ first, drink ∈ second) ∧ first ≠ second := by simp

/-! Jer.9.1 Jer.9.18 | jeremiah | What changes when the wish for tears becomes a shared lament?
The first voice wishes to weep day and night. The later appeal speaks of our eyes. Model a group including the speaker and a second mourner. A report about the speaker alone does not exhaust that group. -/
theorem mourn {P : Type} (called : P → Prop) (speaker other : P)
    (second : called other) (distinct : other ≠ speaker) :
    ¬ ∀ x, called x → x = speaker := fun alone => distinct (alone other second)

/-! Jer.10.13 Jer.51.16 | jeremiah babylon | Which elements recur in both accounts of the storm?
Abstract from the different verbs in the two Douay passages. Both move through waters, clouds, lightning with rain and wind in that order. Use the same four positions to compare the images. -/
theorem storm {Image : Type} (waters clouds lightningRain wind : Image)
    (a b : List Image) (one : a = [waters, clouds, lightningRain, wind])
    (two : b = [waters, clouds, lightningRain, wind]) :
    a = b ∧ a[3]? = some wind := by
  rw [one, two]
  exact ⟨rfl,rfl⟩

/-! Jer.13.1 Jer.13.2 Jer.13.3 Jer.13.4 Jer.13.5 Jer.13.6 Jer.13.7 | jeremiah euphrates | Does the second instruction undo the first?
The first instruction concerns putting the girdle into water. The second places it in a rock by the Euphrates. A riverside location need not imply immersion. Reuse the change in usability to distinguish the two observations. -/
theorem linen {Object : Type} (usable : Object → Nat → Prop) (belt : Object) (a b : Nat)
    (first : usable belt a) (later : ¬ usable belt b) :
    a ≠ b ∧ ∃ nearRiver immersed : Prop, nearRiver ∧ ¬ immersed :=
  ⟨(Euphrates.girdle usable belt a b first later).1, True, False, trivial, id⟩

/-! Jer.14.3 Jer.14.4 | jeremiah | Why do the vessels return empty?
The messengers find no supply. Starting with empty vessels and drawing only what is available, no amount of carrying capacity can change their return load. The next verse describes the lack of rain. -/
theorem drought (capacity available drawn : Nat) (dry : available = 0)
    (limit : drawn ≤ min capacity available) : drawn = 0 := by omega

/-! Jer.15.8 Jer.33.22 | jeremiah david tribe-levi | Does the shared image of sand imply equal numbers?
The comparison accompanies lament in one passage and a promise of descendants in another. Even two populations exceeding the same illustrative counting threshold can differ. -/
theorem multitudes (threshold : Nat) :
    ∃ a b, threshold < a ∧ threshold < b ∧ a ≠ b :=
  ⟨threshold + 1, threshold + 2, by omega, by omega, by omega⟩

/-! Jer.15.18 Jer.17.7 Jer.17.8 Jer.17.13 Jer.18.14 Jer.18.15 | jeremiah lebanon | Which condition explains the green leaf in a drought?
Read the rooted tree alongside the complaint about unreliable water and the questions about Lebanon’s streams. Under a steady supply the image allows heat, green leaves and fruit together. Heat alone cannot imply barrenness. -/
theorem roots (rooted steady heat green fruit : Prop) (tree : rooted)
    (source : rooted → steady) (image : steady → green ∧ fruit) (summer : heat) :
    green ∧ fruit ∧ ¬ (heat → ¬ fruit) := by
  obtain ⟨g,f⟩ := image (source tree)
  exact ⟨g, f, fun h => h summer f⟩

/-! Jer.25.22 Jer.31.9 Jer.31.10 | tyre sidon ephraim jeremiah | Does the return along the streams limit who hears the news?
One passage extends its list beyond Tyre and Sidon. The other sends news of gathering to distant islands. Distinguish those returning from those addressed, allowing an island hearer outside the returning group. -/
theorem islands {P : Type} (returns hears : P → Prop) (islander : P)
    (address : hears islander) (away : ¬ returns islander) :
    ¬ ∀ p, hears p → returns p := fun h => away (h islander address)

/-! Jer.38.6 Jer.38.7 Jer.38.8 Jer.38.9 Jer.38.10 | jeremiah ebed-melech zedekiah jeremiah-cistern | What makes the appeal to the king urgent?
Abdemelech points to the lack of bread. Model his claim that remaining in the pit without food puts the prophet in danger. Under that claim, avoiding danger while the shortage persists requires leaving the pit. -/
theorem appeal (remain bread danger : Prop) (warning : remain ∧ ¬ bread → danger)
    (shortage : ¬ bread) : ¬ danger → ¬ remain :=
  fun safe stays => safe (warning ⟨stays,shortage⟩)

/-! Jer.38.6 Jer.38.10 Jer.38.11 Jer.38.12 Jer.38.13 | jeremiah ebed-melech jeremiah-cistern | Does leaving the cistern mean leaving custody?
Verse 13 reports both removal from the pit and continued presence in the prison court. Those two facts refute the inference from a rescue to release from custody. -/
theorem court (inPit inCourt : Talmud.Person → Prop)
    (out : ¬ inPit Catalog.jeremiah) (still : inCourt Catalog.jeremiah) :
    ¬ ∀ p, ¬ inPit p → ¬ inCourt p := fun h => h _ out still

/-! Jer.38.10 Jer.38.11 Jer.38.13 | ebed-melech jeremiah zedekiah | Does the instruction count Abdemelech among the thirty?
Read “take thirty men with thee” as thirty companions apart from the addressee. This counts the requested party. The subsequent report gives no independent head count. -/
theorem companions (party : Nat) (present : 0 < party) :
    party - 1 = 30 ↔ party = 31 := by omega

/-! Jer.38.13 Jer.39.16 Jer.39.17 Jer.39.18 | ebed-melech jeremiah | Who is rescued and who receives the later promise?
The prophet is brought up from the pit. The oracle addresses Abdemelech and names his trust. Use the two distinct directory keys to separate the recipients of the two reports. -/
theorem recipients (rescued promised : Talmud.Person → Prop)
    (first : rescued Catalog.jeremiah) (later : promised Catalog.«ebed-melech») :
    ∃ a b, rescued a ∧ promised b ∧ a ≠ b :=
  ⟨Catalog.jeremiah, Catalog.«ebed-melech», first, later, by decide⟩

/-! Jer.39.10 | nebuzaradan judah | Can a person described as having nothing later receive vineyards and cisterns?
The Douay wording gives two kinds of property. Distinguish the time before the grant from the time afterward. A positive grant precludes an unchanged count. -/
theorem grant (before vines cisterns : Nat) (poor : before = 0)
    (v : 0 < vines) (c : 0 < cisterns) :
    before < vines + cisterns ∧ 2 ≤ vines + cisterns := by omega

/-! Jer.41.12 Jer.41.13 Jer.41.14 | johanan ishmael-h3458h gibeon | What change of company occurs at the waters of Gabaon?
Read the return as a change in the leader followed by at least one member of the party. The distinct names make that change incompatible with an unchanged assignment. -/
theorem gibeon {P : Type} (before after : P → Talmud.Person) (p : P)
    (one : before p = Catalog.«ishmael-h3458h») (two : after p = Catalog.johanan) :
    before ≠ after := by
  have distinct : Catalog.«ishmael-h3458h» ≠ Catalog.johanan := by decide
  exact fun h => distinct (one.symm.trans ((congrFun h p).trans two))

end Bible.JeremiahWaters

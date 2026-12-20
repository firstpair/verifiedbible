import Bible.Catalog

namespace Bible.ZephaniahPlaces

/-! Zep.1.1 | josiah judah zephaniah-h6846h cushi-h3569h gedaliah-h1436h amariah-h0568o hezekiah-h2396k amon hezekiah | How many successive parent links lead back from Sophonias to the Ezechias in the title?
The prophetic line contains five names. The separate royal notice pairs Josias with Amon. Keep the prophet’s ancestor distinct in this register from the entry for the king of the same name. The count does not require identifying the two. -/
theorem line (reigns : Talmud.Person → Talmud.Person → Prop)
    (period : reigns Catalog.josiah Catalog.judah) :
    let family := [Catalog.«zephaniah-h6846h»,Catalog.«cushi-h3569h»,Catalog.«gedaliah-h1436h»,Catalog.«amariah-h0568o»,Catalog.«hezekiah-h2396k»]
    let royal := [Catalog.josiah,Catalog.amon]
    (family.zip family.tail).length = 4 ∧ (family ++ royal).Nodup ∧ reigns royal[0] Catalog.judah ∧
    family.getLast? ≠ some Catalog.hezekiah := by
  exact ⟨by decide,by decide,period,by decide⟩

/-! Zep.1.4 Zep.1.11 Zep.1.12 | judah jerusalem canaan mortar | Does the summons to the people of the Morter exhaust the warning to Jerusalem?
The warning reaches all the city’s inhabitants. The Morter is one district and the people of Chanaan are singled out in the lament. If even one inhabitant lives elsewhere, the district alone cannot give the extent of the warning. -/
theorem search (lives : Nat → Catalog.Entry → Prop)
    (against silent : Catalog.Entry → Prop)
    (warned : Nat → Prop)
    (land : Talmud.Person → Prop)
    (oracle : land Catalog.judah ∧ against Catalog.jerusalem)
    (silver : silent Catalog.canaan)
    (visit : ∀ n, lives n Catalog.jerusalem → warned n)
    (elsewhere : ∃ n, lives n Catalog.jerusalem ∧ ¬ lives n Catalog.mortar) :
    land Catalog.judah ∧ against Catalog.jerusalem ∧ silent Catalog.canaan ∧ ¬ (∀ n, warned n → lives n Catalog.mortar) := by
  obtain ⟨n,city,outside⟩ := elsewhere
  exact ⟨oracle.1,oracle.2,silver,fun h => outside (h n (visit n city))⟩

/-! Zep.2.4 Zep.2.5 Zep.2.6 Zep.2.7 | canaan philistia ashkelon judah gaza ashdod ekron | Which city in the warning about the coast reappears as a resting place?
Gaza, Ascalon, Azotus and Accaron are named before the warning to Chanaan, land of the Philistines. The remnant of Judah is to rest in the houses of Ascalon. A forecast of desertion need not describe every later evening. -/
theorem shore (coast : Catalog.Entry → Catalog.Entry → Prop)
    (rests : Talmud.Person → Catalog.Entry → Nat → Prop)
    (t u : Nat)
    (sea : coast Catalog.canaan Catalog.philistia)
    (empty : ¬ ∃ p, rests p Catalog.ashkelon t)
    (evening : rests Catalog.judah Catalog.ashkelon u) :
    let towns := [Catalog.gaza,Catalog.ashkelon,Catalog.ashdod,Catalog.ekron]
    coast Catalog.canaan Catalog.philistia ∧ towns[1]? = some Catalog.ashkelon ∧ t ≠ u ∧ ∃ town ∈ towns, rests Catalog.judah town u := by
  exact ⟨sea,rfl,fun h => empty ⟨_,h.symm ▸ evening⟩,Catalog.ashkelon,by decide,evening⟩

/-! Zep.2.8 Zep.2.9 | israel moab ammon sodom gomorrah | Do the two comparisons license exchanging their targets?
Moab is likened to Sodom and Ammon to Gomorrha. The remnant of Israel can take both as spoil while the two similes retain their order. -/
theorem salt (receives : Talmud.Person → Catalog.Entry → Prop)
    (first : receives Catalog.israel Catalog.moab)
    (second : receives Catalog.israel Catalog.ammon) :
    let examples := [(Catalog.moab,Catalog.sodom),(Catalog.ammon,Catalog.gomorrah)]
    (Catalog.moab,Catalog.gomorrah) ∉ examples ∧ ∀ pair ∈ examples, receives Catalog.israel pair.1 := by
  refine ⟨by decide,?_⟩
  intro x h
  simp at h
  rcases h with rfl | rfl
  · exact first
  · exact second

/-! Zep.2.11 Zep.2.12 Zep.2.13 Zep.3.8 Zep.3.9 Zep.3.10 | gentile cush assyria nineveh | Does the future gift come from one of the two northern places in the warning?
The warning addresses the islands of the nations and Ethiopia, then turns north to Assyria and the city called beautiful in Douay and Nineveh in Hebrew. The offering comes from beyond the rivers of Ethiopia. The place of origin alone says nothing about who survived a particular judgment. -/
theorem beyond (summoned : Catalog.Entry → Prop)
    (offering : Nat → Prop)
    (beyond : Nat → Catalog.Entry → Prop)
    (call : summoned Catalog.gentile)
    (gift : ∃ p, offering p ∧ beyond p Catalog.cush) :
    summoned Catalog.gentile ∧ ∃ p region, offering p ∧ beyond p region ∧ region ∉ [Catalog.assyria,Catalog.nineveh] := by
  obtain ⟨p,h,r⟩ := gift
  exact ⟨call,p,Catalog.cush,h,r,by decide⟩

/-! Zep.3.13 Zep.3.14 Zep.3.15 Zep.3.16 | israel jerusalem | What links the invitation to Israel and the charge to Jerusalem to fear no more?
The remnant feeds and lies down in safety. The address moves from Israel to Sion and Jerusalem. Read the king’s presence as the reason the city may put aside fear. -/
theorem fear (safe : Talmud.Person → Prop)
    (present : Talmud.Person → Catalog.Entry → Prop)
    (fear : Catalog.Entry → Prop)
    (rest : safe Catalog.israel)
    (king : present Catalog.israel Catalog.jerusalem)
    (words : ∀ city, present Catalog.israel city → ¬ fear city) :
    ∃ nation, safe nation ∧ present nation Catalog.jerusalem ∧ ¬ fear Catalog.jerusalem := by
  exact ⟨_,rest,king,words _ king⟩

end Bible.ZephaniahPlaces

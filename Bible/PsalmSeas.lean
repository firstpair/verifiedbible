
namespace Bible.PsalmSeas

/-! Psa.23.1 Psa.23.2 Psa.135.6 |  | How does founding the earth on water support the claim of ownership?
The connection uses a premise about the founder’s claim. Assuming that premise, the same founding act named in both psalms supplies the reason given in the first. -/
theorem foundation {Thing : Type} (founded owns : Thing → Prop) (earth : Thing)
    (created : founded earth) (reason : ∀ x, founded x → owns x) :
    owns earth ∧ ∃ x, founded x ∧ owns x :=
  ⟨reason _ created,earth,created,reason _ created⟩

/-! Psa.28.3 Psa.28.4 Psa.64.8 Psa.88.10 |  | Is ruling the sea compatible with both tumult and stillness?
The voice sounds over water, one song describes troubled waves and another their calming. Assigning tumult and calm to different moments makes the descriptions compatible with one ruler. -/
theorem voice (early late : Nat) (apart : early < late) :
    ∃ troubled : Nat → Prop, troubled early ∧ ¬ troubled late :=
  ⟨fun t => t < late,apart,Nat.lt_irrefl _⟩

/-! Psa.32.7 Psa.103.6 |  | Is every image of deep water a description of a vessel?
A vessel illustrates gathering while a garment illustrates covering. Even with the same water in view the two comparisons perform different tasks. -/
theorem gathering {Image : Type} (vessel garment : Image) (apart : vessel ≠ garment) :
    ∃ groups covers : Image → Prop, groups vessel ∧ covers garment ∧ ¬ groups garment :=
  ⟨fun x => x = vessel,fun x => x = garment,rfl,rfl,Ne.symm apart⟩

/-! Psa.64.6 Psa.67.23 Psa.88.26 | bashan david | How do the three songs extend their claims beyond land?
Hope reaches the distant sea, another line reaches from Basan into the deep, and the royal promise pairs sea and rivers. If the reach of each claim includes the sea, their ranges intersect there even if their other endpoints differ. -/
theorem afar {Place : Type} (hope returnTo rule : Place → Prop) (sea : Place)
    (a : hope sea) (b : returnTo sea) (c : rule sea) : ∃ p, hope p ∧ returnTo p ∧ rule p :=
  ⟨sea,a,b,c⟩

/-! Psa.71.8 Psa.71.10 Psa.71.11 | tarshish arabians sheba | Does the list of gifts limit the following claim to the islands?
The offering of gifts names particular rulers. The next line addresses all kings. A king outside that list still falls under the second statement. -/
theorem kings {Person : Type} (listed king adores : Person → Prop) (other : Person)
    (royal : king other) (unlisted : ¬ listed other) (all : ∀ k, king k → adores k) :
    ¬ ∀ k, adores k → listed k :=
  fun only => unlisted (only other (all other royal))

/-! Psa.68.35 Psa.95.11 Psa.97.7 Psa.97.8 Psa.148.4 Psa.148.7 |  | How does the summons widen from the sea to its inhabitants?
Distinguish the call addressed to the sea from the call to all its creatures. Rivers, mountains, waters above and the deeps widen the chorus. A call to each inhabitant follows from the inclusive clause. -/
theorem chorus {Thing : Type} (summoned inSea : Thing → Prop) (sea : Thing) :
    (summoned sea ∧ ∀ x, inSea x → summoned x) ↔
    ∀ x, x = sea ∨ inSea x → summoned x := by
  constructor
  · rintro ⟨a,b⟩ x (rfl|h)
    · exact a
    · exact b x h
  · exact fun h => ⟨h _ (.inl rfl),fun x hx => h x (.inr hx)⟩

/-! Psa.96.1 | david | Does the invitation to many islands specify every island?
For any proposed count of rejoicing islands, a larger population is possible. The line leaves the total number unspecified. -/
theorem islands (invited : Nat) : ∃ total : Nat, invited < total ∧ total - invited = 1 :=
  ⟨invited+1,by omega,by omega⟩

/-! Psa.73.13 Psa.73.15 Psa.106.33 Psa.106.34 Psa.106.35 Psa.106.36 |  | Why does a river becoming desert not contradict a desert becoming pools?
The songs describe both drying and flowing. Psalm 106 attaches different circumstances to the changes. At distinct sites opposite transitions can occur over the same interval. -/
theorem land {Land : Type} (a b : Land) (apart : a ≠ b) :
    ∃ before after : Land → Prop, before a ∧ ¬ after a ∧ ¬ before b ∧ after b :=
  ⟨fun x => x = a,fun x => x = b,rfl,apart,Ne.symm apart,rfl⟩

/-! Psa.65.6 Psa.76.17 Psa.76.18 Psa.76.20 Psa.76.21 Psa.77.13 | moses aaron israel | Can there be a passage through the sea without visible tracks?
The sea becomes a path and the people are led through, yet the footsteps remain unknown. That combination supplies a counterexample to inferring that every passage leaves recognizable tracks. -/
theorem path {Route : Type} (passed traceable : Route → Prop) (sea : Route)
    (crossed : passed sea) (hidden : ¬ traceable sea) :
    ¬ (∀ r, ¬ traceable r → ¬ passed r) :=
  fun all => all sea hidden crossed

/-! Psa.77.15 Psa.77.16 Psa.77.19 Psa.77.20 Psa.77.23 Psa.77.24 Psa.77.25 Psa.77.27 | israel | What answers the question about bread after water from the rock?
Water is already conceded. The objection doubts bread. The later account supplies manna and birds. Given water, rejecting the claim that water came without food is equivalent to accepting provision of food. -/
theorem table (water food : Prop) (stream : water) : ¬ (water ∧ ¬ food) ↔ food :=
  ⟨fun no => Classical.byContradiction (fun hunger => no ⟨stream,hunger⟩),fun bread h => h.2 bread⟩

/-! Psa.77.17 Psa.77.40 Psa.105.14 Psa.105.32 Psa.105.33 | moses meribah israel | What does renewed provocation add to the account?
The desert is described as a recurrent setting. Meribah is named in the parallel account. Given a later recurrence, no one time can be the only occasion. The comparison does not require every report to describe a different event. -/
theorem repetition (provoked : Nat → Prop) (early late : Nat) (a : provoked early)
    (b : provoked late) (later : early < late) :
    ¬ ∃ only, ∀ t, provoked t → t = only := by
  rintro ⟨only,h⟩
  exact (Nat.ne_of_lt later) ((h early a).trans (h late b).symm)

/-! Psa.77.44 Psa.104.29 Psa.104.41 | egypt israel | What changes between the rivers of Egypt and the open rock?
The Egyptian rivers cease to supply drink. The rock supplies flowing water in a dry place. Actual supply requires more than the presence of a river in the story. -/
theorem drink {Place : Type} (river supplies : Place → Prop) (egypt rock : Place)
    (a : river egypt) (b : ¬ supplies egypt) (c : supplies rock) :
    egypt ≠ rock ∧ ¬ (∀ x, river x → supplies x) :=
  ⟨fun eq => b (eq.symm ▸ c),fun all => b (all _ a)⟩

/-! Psa.77.53 Psa.105.11 | israel | Whose fate does the phrase no one left describe?
The universal negative is restricted to the pursuing group. If a person in the departing company survives, that person falls outside the scope of the negative. -/
theorem company {Person : Type} (pursues survives : Person → Prop) (traveller : Person)
    (none : ∀ p, pursues p → ¬ survives p) (alive : survives traveller) :
    ¬ pursues traveller ∧ ¬ (∀ p, ¬ survives p) :=
  ⟨fun h => none _ h alive,fun all => all traveller alive⟩

/-! Psa.103.10 Psa.103.11 Psa.103.12 |  | How does a spring connect the animals in the valley with the birds?
The stream supplies drink to the animals and a place to dwell for the birds. Having one site serve both functions establishes a shared place without equating the two activities. -/
theorem spring {Site : Type} (drink nest : Site → Prop) (valley : Site)
    (a : drink valley) (b : nest valley) : ¬ (∀ x, drink x → ¬ nest x) :=
  fun apart => apart valley a b

/-! Psa.106.3 Psa.106.4 Psa.106.5 Psa.106.6 Psa.106.7 Psa.106.23 Psa.106.28 Psa.106.30 |  | What do the waterless road and the storm voyage have in common?
Both accounts put distress before the cry and the cry before arrival. The travellers reach a city and the sailors a haven. The shared order requires no common destination. -/
theorem road (thirst storm prayer cry city port : Nat)
    (a : thirst < prayer) (b : prayer < city) (c : storm < cry) (d : cry < port) :
    2 ≤ city - thirst ∧ 2 ≤ port - storm := by
  omega

/-! Psa.134.6 Psa.145.6 |  | Does the enumeration stop at the sea itself?
The earlier song includes the depths among the domains of action. The later one includes everything in the named domains. Classifying a creature as dwelling in the depths brings it within that scope. -/
theorem domains {Thing : Type} (deep inSea made : Thing → Prop)
    (within : ∀ x, deep x → inSea x) (all : ∀ x, inSea x → made x) :
    ∀ x, deep x → made x :=
  fun x h => all x (within x h)

/-! Psa.147.5 Psa.147.6 Psa.147.7 |  | Where does flowing water enter the sequence after snow and ice?
The word is sent, the ice melts, and water runs. If the thaw intervenes strictly between the other two stages, their order cannot be reversed. -/
theorem thaw (word melt flow : Nat) (a : word < melt) (b : melt < flow) :
    word < flow ∧ ¬ flow ≤ word := by
  omega

end Bible.PsalmSeas

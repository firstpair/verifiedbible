
namespace Bible.PsalmPrayer

/-! Psa.6.7 Psa.118.136 |  | What can the two accounts of weeping tell us about cause?
One speaker describes a bed soaked each night. The other gives a reason for the tears, neglect of the law. Even if both weep, that reason need not be asserted in both descriptions. -/
theorem tears  : ∃ tears reason : Bool → Prop, tears true ∧ tears false ∧ reason true ∧ ¬ reason false :=
  ⟨fun _ => True,fun x => x = true,trivial,trivial,rfl,by decide⟩

/-! Psa.17.5 Psa.17.16 Psa.17.17 Psa.143.7 | david | How does the plea for rescue echo the earlier account?
The first singer recalls torrents and rescue from many waters. The second asks for a hand from above. A completed rescue in one account supplies no logical guarantee that the later request has already been answered. -/
theorem rescue {Scene : Type} (earlier later : Scene) (different : earlier ≠ later) :
    ∃ rescued : Scene → Prop, rescued earlier ∧ ¬ rescued later :=
  ⟨fun s => s = earlier,rfl,Ne.symm different⟩

/-! Psa.21.15 Psa.57.8 Psa.78.3 | jerusalem | What is compared to water in these laments?
The comparisons concern the speaker poured out, evildoers vanishing like runoff and blood poured out around Jerusalem. If the subjects are distinct, sharing an image cannot identify a unique subject. -/
theorem images {Subject : Type} (likeWater : Subject → Prop) (self fading blood : Subject)
    (a : likeWater self) (b : likeWater fading) (c : likeWater blood)
    (apart : self ≠ fading) : (∃ s, likeWater s ∧ s ≠ self) ∧ likeWater blood ∧ likeWater self :=
  ⟨⟨fading,b,Ne.symm apart⟩,c,a⟩

/-! Psa.22.1 Psa.22.2 Psa.22.3 | david | What supports the opening claim about the shepherd?
Treat pasture, refreshing water and restoration as the three needs named here. If these exhaust the selected needs, each is met. The universal claim is limited to this list. -/
theorem shepherd {Need : Type} (met : Need → Prop) (food drink rest : Need)
    (all : ∀ x, x = food ∨ x = drink ∨ x = rest) :
    (∀ x, met x) ↔ met food ∧ met drink ∧ met rest := by
  constructor
  · exact fun h => ⟨h food,h drink,h rest⟩
  · rintro ⟨a,b,c⟩ x
    rcases all x with rfl | rfl | rfl <;> assumption

/-! Psa.35.9 Psa.35.10 |  | Why is the fountain mentioned after the promise of drink?
The poem locates the fountain of life with the giver of the drink. If the river draws from that fountain and a guest drinks from the river, the guest has access through an intermediary. -/
theorem fountain {Place : Type} (draws : Place → Place → Prop) (guest river source : Place)
    (a : draws guest river) (b : draws river source) :
    ∃ via, draws guest via ∧ draws via source :=
  ⟨river,a,b⟩

/-! Psa.41.2 Psa.41.3 Psa.62.3 Psa.142.6 |  | Does every comparison with thirst locate the speaker in a desert?
The hart seeks water and the soul seeks God. Another prayer likens the soul to dry earth. A literal desert is named in Psalm 62. Sharing the comparison does not require sharing a location. -/
theorem thirst  : ∃ dryImage inDesert : Bool → Prop, dryImage true ∧ inDesert true ∧
    dryImage false ∧ ¬ (∀ x, dryImage x → inDesert x) :=
  ⟨fun _ => True,fun x => x = true,trivial,rfl,trivial,fun h => by have := h false trivial; contradiction⟩

/-! Psa.45.2 Psa.45.3 Psa.45.4 Psa.45.5 |  | Does confidence depend on the waters falling silent?
The reasoning starts with refuge and explicitly allows roaring water. The city also has a joyful stream. A case with both confidence and tumult refutes the supposed necessity of calm. -/
theorem refuge (refuge roar joy fear : Prop) (help : refuge) (storm : roar) (stream : joy)
    (trust : refuge → ¬ fear) : joy ∧ ¬ fear ∧ ¬ (¬ fear → ¬ roar) :=
  ⟨stream,trust help,fun calm => calm (trust help) storm⟩

/-! Psa.68.2 Psa.68.3 Psa.68.15 Psa.68.16 |  | Would release from the mire alone answer the whole plea?
The singer asks to be freed from the mire, hostility and deep water. Given release from the mire, answering the whole plea still requires the remaining two requests. -/
theorem mire (mire hostility deep : Prop) (first : mire) :
    (mire ∧ hostility ∧ deep) ↔ hostility ∧ deep :=
  ⟨And.right,fun rest => ⟨first,rest⟩⟩

/-! Psa.87.8 Psa.87.18 |  | What does the phrase all day add to the image of waves?
The first line speaks of all the waves, the later one of being surrounded throughout the day. If each moment has a wave, a single named wave need not span every moment. -/
theorem enclosed  : ∃ covers : Bool → Bool → Prop, (∀ t, ∃ wave, covers wave t) ∧
    ¬ (∃ wave, ∀ t, covers wave t) := by
  refine ⟨Eq,fun t => ⟨t,rfl⟩,?_⟩
  rintro ⟨wave,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/-! Psa.123.1 Psa.123.2 Psa.123.3 Psa.123.4 Psa.123.5 Psa.123.6 | israel | Does surviving the torrent imply help?
The poem uses the tentative word perhaps. Under the stronger hypothesis that without help the water certainly would have overwhelmed them, survival implies help. The stronger premise is explicit here. -/
theorem escape (help lost : Prop) (without : ¬ help → lost) (survived : ¬ lost) : help :=
  Classical.byContradiction (fun no => survived (without no))

/-! Psa.125.4 Psa.136.1 | babylon sion | Is asking for return the same as remembering home?
The rivers of Babylon frame a memory of Sion. The southern stream illustrates a petition for restoration. A memory and a request can both be present before the requested return. -/
theorem restoration (memory request arrival : Nat) (a : memory ≤ request) (b : request < arrival) :
    ∃ day, memory ≤ day ∧ request ≤ day ∧ day < arrival :=
  ⟨request,a,Nat.le_refl _,b⟩

/-! Psa.138.9 Psa.138.10 |  | Would the far edge of the sea be a counterexample to guidance?
The hypothetical destination is explicitly included. Anyone proposing an endpoint beyond guidance would need a different example. -/
theorem farthest {Place : Type} (guided : Place → Prop) (sea place : Place)
    (there : guided sea) (away : ¬ guided place) : place ≠ sea :=
  fun eq => away (eq.symm ▸ there)

end Bible.PsalmPrayer

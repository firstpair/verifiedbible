import Bible.FourRivers

namespace Bible.SirachWaters

/-! Sir.1.2 Sir.1.3 |  | Do questions about counting sand and rain by themselves establish the limit of wisdom?
The passage moves from measuring creation to searching out wisdom. To infer a limit on the latter from an inability to count the former requires a comparison premise. This model makes that premise explicit. -/
theorem measure (sand drops wisdom : Prop) (comparison : wisdom → sand ∧ drops)
    (limit : ¬ (sand ∧ drops)) : ¬ wisdom := fun claim => limit (comparison claim)

/-! Sir.1.5 Sir.15.3 Sir.21.16 |  | Can the word fountain distinguish the source of wisdom from the counsel of the wise?
Wisdom is compared with water offered to drink. Both the word of God and wise counsel receive fountain imagery. A rule that identifies every subject of this image with the same subject would collapse the distinction. -/
theorem fountain {Subject : Type} (word counsel : Subject) (different : word ≠ counsel)
    (image : Subject → Prop) (a : image word) (b : image counsel) :
    ¬ ∀ x y, image x → image y → x = y := fun unique => different (unique word counsel a b)

/-! Sir.3.17 Sir.3.33 |  | What feature connects melting ice and a quenched flame?
The analogies compare an earlier state with one in which the ice or flame has ceased to persist. Treat persistence as the common feature. In either comparison the two moments must then differ. -/
theorem change (lasts : Nat → Prop) (before after : Nat)
    (present : lasts before) (gone : ¬ lasts after) : before ≠ after :=
  fun same => gone (same ▸ present)

/-! Sir.4.32 |  | Does one warning imply the other without a comparison premise?
Read the two warnings independently, one about resisting the powerful and the other about struggling against a current. The conjunction excludes either action. Obeying one warning alone leaves the other open. -/
theorem current (power stream : Prop) :
    (¬ power ∧ ¬ stream) ↔ ¬ (power ∨ stream) :=
  ⟨fun h choice => choice.elim h.1 h.2, fun h => ⟨fun p => h (.inl p),fun s => h (.inr s)⟩⟩

/-! Sir.15.17 Sir.15.18 |  | Does reversing the order of fire and water remove a choice?
The Douay list gives water first and the Russian list gives fire first. Compare membership before assigning an interpretation to the items. The available pair stays the same. -/
theorem choice (x : String) :
    x ∈ ["water","fire"] ↔ x ∈ ["fire","water"] := by
  simp [or_comm]

/-! Sir.18.16 Sir.18.17 Sir.35.26 |  | Does preferring a kind word exclude giving a gift?
The dew comparison precedes a preference for the word, followed by a person who offers both. A later comparison pictures mercy as rain in drought. The combined example defeats a reading that makes word and gift mutually exclusive. -/
theorem kindness (word gift : Prop) (both : word ∧ gift) :
    ¬ (word → ¬ gift) := fun only => only both.1 both.2

/-! Sir.24.6 Sir.24.7 Sir.24.8 Sir.24.19 |  | Can the image of a tree by water confine the speaker to that place?
The speaker describes the clouds, the deep and waves, then compares herself to a tree. If every image determined a unique literal location, two distinct locations could not both appear in the comparison. -/
theorem locations {Place : Type} (sky deep : Place) (apart : sky ≠ deep)
    (described : Place → Prop) (a : described sky) (b : described deep) :
    ¬ ∃ only, ∀ p, described p → p = only := by
  rintro ⟨only, law⟩
  exact apart ((law sky a).trans (law deep b).symm)

/-! Sir.24.29 Sir.15.3 |  | Does being given a drink imply the end of desire?
The invitation promises a drink and explicitly allows the drinker to thirst again. Under this reading receiving wisdom is compatible with continuing to seek it. -/
theorem desire (drink thirst : Prop) (gift : drink) (again : drink → thirst) :
    drink ∧ ¬ (drink → ¬ thirst) := ⟨gift,fun rule => rule gift (again gift)⟩

def seasons := [[Catalog.pishon,Catalog.tigris],
                [Catalog.euphrates,Catalog.jordan],[Catalog.gihon]]

/-! Sir.24.35 Sir.24.36 Sir.24.37 Gen.2.11 Gen.2.13 Gen.2.14 | pishon tigris euphrates jordan gihon | How do five rivers fit three seasonal comparisons?
Group the river names by verse, ending with new fruits, harvest and vintage. Flattening those groups recovers the independently registered order. The earlier Genesis comparison identifies the Jordan as the sole additional river. -/
theorem seasonsInOrder :
    seasons.map List.length = [2,2,1] ∧ seasons.flatten = FourRivers.sirach ∧
    (seasons.flatten.filter fun r => !FourRivers.genesis.contains r) = [Catalog.jordan] :=
  ⟨by decide,by decide,FourRivers.wisdom.2.1⟩

def en : List (String × Nat × String) := [
  ("pishon", 35, "Phison"),
  ("tigris", 35, "Tigris"),
  ("euphrates", 36, "Euphrates"),
  ("jordan", 36, "Jordan"),
  ("gihon", 37, "Gehon")
]

def it : List (String × Nat × String) := [
  ("pishon", 35, "Phison"),
  ("tigris", 35, "Tigri"),
  ("euphrates", 36, "Eufrate"),
  ("jordan", 36, "Giordano"),
  ("gihon", 37, "Gehon")
]

def la : List (String × Nat × String) := [
  ("pishon", 35, "Phison"),
  ("tigris", 35, "Tigris"),
  ("euphrates", 36, "Euphrates"),
  ("jordan", 36, "Jordanis"),
  ("gihon", 37, "Gehon")
]

def ru : List (String × Nat × String) := [
  ("pishon", 27, "Фисон"),
  ("tigris", 27, "Тигр"),
  ("euphrates", 28, "Евфрат"),
  ("jordan", 28, "Иордан"),
  ("gihon", 29, "Гион")
]

/-! Sir.24.35 Sir.24.36 Sir.24.37 | pishon tigris euphrates jordan gihon | Does the Russian verse shift change the river order?
The four registers retain each printed name. Strip the inflected forms and add eight to the Russian verse numbers. The resulting ordered pairs of place keys and verse numbers agree across all four registers. -/
theorem rivers :
    let positions := fun (offset : Nat) (rows : List (String × Nat × String)) =>
      rows.map fun row => (row.1, row.2.1 + offset)
    positions 0 en = positions 0 it ∧ positions 0 en = positions 0 la ∧
    positions 0 en = positions 8 ru ∧ en.map Prod.fst = seasons.flatten.map Catalog.Entry.slug := by decide

/-! Sir.24.38 Sir.24.39 Sir.24.40 Sir.24.41 Sir.24.42 Sir.24.43 |  | Is the intended garden the limit of the brook’s reach?
The speaker proposes watering a garden, then describes a brook growing into a river. If the later reach exceeds the planned one, the original plan cannot be an upper bound. The model uses only this ordering and assigns no physical size to the images. -/
theorem garden (planned later : Nat) (growth : planned < later) :
    ¬ (∀ reach, reach = later → reach ≤ planned) :=
  fun bound => Nat.not_le_of_gt growth (bound later rfl)

/-! Sir.24.43 Sir.24.44 Sir.24.45 Sir.24.46 Sir.24.47 |  | Who benefits as the water image gives way to teaching?
The first-person account ends by extending the work to seekers. Given a seeker other than the teacher, the final sentence rules out an exclusively private purpose. -/
theorem audience {Reader : Type} (teacher seeker : Reader) (apart : seeker ≠ teacher)
    (seeks benefits : Reader → Prop) (one : seeks seeker)
    (all : ∀ r, seeks r → benefits r) : ¬ (∀ r, benefits r → r = teacher) :=
  fun only => apart (only seeker (all seeker one))

/-! Sir.25.34 Sir.26.15 |  | Do the two water comparisons use the same quantifier?
One proverb imagines forbidding even a small outlet. The second pictures a traveler drinking at every nearby source. Model the reach of those expressions alone, with a nonempty set of sources. The gendered judgments of the surrounding text are outside this inference. -/
theorem extent {Source : Type} (s : Source) (used : Source → Prop) :
    ¬ ((∀ x, ¬ used x) ∧ (∀ x, used x)) := fun h => h.1 s (h.2 s)

/-! Sir.29.23 |  | What does the image of being tossed by a wave challenge?
The proverb describes people of good estate undone by standing surety. Even one such example defeats the inference that starting with means guarantees retaining them. -/
theorem wave {Person : Type} (started retained : Person → Prop)
    (exampleCase : ∃ p, started p ∧ ¬ retained p) : ¬ (∀ p, started p → retained p) := by
  obtain ⟨p,before,after⟩ := exampleCase
  exact fun rule => after (rule p before)

def shortList := ["water","bread","clothing","house"]
def longList := ["water","fire","iron","salt","milk","bread","honey","grapes","oil","clothing"]

/-! Sir.29.27 Sir.39.31 Sir.39.32 |  | Which necessities occur in both lists?
Normalize the English bread of flour to bread and the cluster to grapes. Keep the order in the shorter list. Water, bread and clothing recur. The house belongs to the shorter list alone. -/
theorem needs :
    shortList.filter longList.contains = ["water","bread","clothing"] ∧
    shortList.filter (fun item => !longList.contains item) = ["house"] ∧
    longList.length = 10 := by decide

/-! Sir.38.5 Sir.38.6 Exo.15.23 Exo.15.25 | marah moses | What does the question about bitter water establish?
Read the question as recalling Marah. The single recalled change supports the existence of a case. It does not supply a rule for all water or all wood. -/
theorem marah {Event : Type} (event : Event) (bitter sweet : Event → Prop)
    (first : bitter event) (later : sweet event) :
    ∃ e, bitter e ∧ sweet e := ⟨event,first,later⟩

/-! Sir.39.17 Sir.39.22 Sir.39.27 Sir.39.28 Sir.39.29 |  | Is abundance the only use of water in this chapter?
The rose by a brook and overflowing blessing contrast with gathered water and a dry passage. If even one instance describes a dry passage, a claim that all instances describe overflow requires an additional premise. -/
theorem uses {Image : Type} (rose passage : Image) (abundant : Image → Prop)
    (brook : abundant rose) (dry : ¬ abundant passage) :
    rose ≠ passage ∧ ¬ ∀ i, abundant i :=
  ⟨fun same => dry (same ▸ brook),fun every => dry (every passage)⟩

/-! Sir.40.11 Sir.40.13 Sir.40.16 |  | Why can a riverbank image express impermanence?
The text pairs the return of waters to the sea with images of a drying river and a weed removed first. In the last comparison access to water coexists with early loss. -/
theorem bank (watered lasting : Prop) (bank : watered) (removed : ¬ lasting) :
    ¬ (watered → lasting) := fun guarantee => removed (guarantee bank)

/-! Sir.43.22 |  | Does the image of a covering imply that all the water has turned to ice?
The verse compares ice resting on a gathering of water to a covering. A two-part model with a frozen surface and an unfrozen depth is enough to show the limit of that comparison. -/
theorem ice : ¬ (∀ frozen : Bool → Prop, frozen true → ∀ part, frozen part) := by
  intro rule
  exact Bool.false_ne_true (rule (fun part => part = true) rfl false)

/-! Sir.44.20 Sir.44.23 Sir.44.24 | abraham isaac | Does the promise of an inheritance name just one generation?
The account describes Abraham’s descendants across a span from sea to sea and then renews the comparison with Isaac. With two distinct recipients, an exclusive reading fails. -/
theorem inheritance (promise : Talmud.Person → Prop) (a : promise Catalog.abraham)
    (i : promise Catalog.isaac) :
    ¬ ∃ only, ∀ p, promise p → p = only := by
  rintro ⟨only, h⟩
  exact (by decide : Catalog.isaac ≠ Catalog.abraham)
    ((h Catalog.isaac i).trans (h Catalog.abraham a).symm)

/-! Sir.47.15 Sir.47.16 Sir.47.17 Sir.47.18 | solomon | Must Solomon himself travel to the islands for his name to reach them?
The passage compares wisdom to a river and reports distant fame. It allows a model where someone knows the name from the sayings without a visit. -/
theorem islands {Place : Type} (island : Place) (heard visited : Place → Prop)
    (report : heard island) (noVisit : ¬ visited island) :
    ¬ (∀ place, heard place → visited place) := fun rule => noVisit (rule island report)

/-! Sir.48.19 2Ki.20.20 | hezekiah | What can the two accounts of Hezekiah’s waterworks establish together?
Kings names a pool and a conduit. Sirach describes a well and the rock. Compare those reports by preserving the common claim of water brought into the city without identifying every structure. -/
theorem city (supply pool conduit well : Prop) :
    ((supply ∧ pool ∧ conduit) ∧ (supply ∧ well)) ↔ supply ∧ pool ∧ conduit ∧ well :=
  ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.2⟩,
   fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.1,h.2.2.2⟩⟩

/-! Sir.50.1 Sir.50.3 Sir.50.8 | simon-son-of-onias | Do the wells and the lilies have the same role in the account of Simon?
The Douay text places the wells in the description of works during the high priest’s lifetime. The lilies occur in a comparison of his appearance. Distinguishing the two roles prevents identifying every use of water with a building project. -/
theorem simon (project : Nat → Prop) (works : project 3) (comparison : ¬ project 8) :
    project 3 ∧ ¬ (∀ verse, project verse) := ⟨works,fun all => comparison (all 8)⟩

end Bible.SirachWaters

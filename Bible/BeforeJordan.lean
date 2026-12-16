namespace Bible.BeforeJordan

/-! Deu.1.27 Deu.1.28 Deu.1.30 Deu.9.28 Deu.9.29 |  | Can the exodus by itself establish a hostile motive?
The people attribute hatred to the one who brought them out. Moses later imagines Egypt making the same charge. A model in which the deliverance occurs with protection and without hatred shows the missing inference. -/
theorem motive : ∃ delivered guarded hated : Prop,
    delivered ∧ guarded ∧ ¬ hated ∧ ¬ (delivered → hated) :=
  ⟨True, True, False, trivial, trivial, id, fun h => h trivial⟩

/-! Deu.1.35 Deu.1.36 |  | How does Caleb limit the scope of the refusal?
The exception gives Caleb sight of the land and a grant to his descendants. Keeping him within the generation makes an unrestricted denial of sight inconsistent with the exception. -/
theorem exception {P : Type} (generation sees : P → Prop) (caleb : P)
    (member : generation caleb) (promise : sees caleb) :
    ¬ (∀ p, generation p → ¬ sees p) :=
  fun all => all caleb member promise

/-! Deu.1.42 Deu.1.43 Deu.3.2 Deu.7.17 Deu.7.18 Deu.7.21 |  | Why can the accounts of fear give different counsel?
The warning before the ascent explicitly denies accompanying help. The later assurance invokes divine presence even when the other nations are more numerous. The opposed premises rule out treating these as the same occasion. -/
theorem occasions {T : Type} (present : T → Prop) (ascent later : T)
    (absent : ¬ present ascent) (assured : present later) : ascent ≠ later := by
  intro h
  exact absent (h.symm ▸ assured)

/-! Deu.2.5 Deu.2.9 Deu.2.19 |  | How far does the repeated refusal of territory extend?
The three passages name separate lands already given to others. Anyone claiming a grant within their union runs into one of the three exclusions. This reasoning leaves other lands open. -/
theorem borders {L : Type} (seir moab ammon granted : L → Prop)
    (s : ∀ x, seir x → ¬ granted x) (m : ∀ x, moab x → ¬ granted x)
    (a : ∀ x, ammon x → ¬ granted x) (x : L) (g : granted x) :
    ¬ (seir x ∨ moab x ∨ ammon x) := by
  rintro (h | h | h)
  · exact s x h g
  · exact m x h g
  · exact a x h g

/-! Deu.2.34 Deu.2.35 |  | Does the preceding total include cattle and goods?
The report changes the class of things counted. A universal statement about the residents can hold while the account explicitly retains cattle and goods. -/
theorem scope : ∃ resident retained : Nat → Prop,
    (∀ x, resident x → ¬ retained x) ∧ resident 0 ∧ retained 1 ∧ retained 2 :=
  ⟨fun n => n = 0, fun n => 0 < n, by intro n h; omega, rfl, by decide, by decide⟩

/-! Deu.4.12 Deu.4.15 Deu.4.16 Deu.4.19 |  | Does hearing at Horeb identify any visible form?
The account affirms a voice but denies a visible likeness. Even a body one can see in the sky cannot be identified with a form seen at Horeb on the strength of this account. -/
theorem form {A : Type} (seenAtHoreb : A → Prop) (heard : Prop) (voice : heard)
    (noneSeen : ¬ ∃ x, seenAtHoreb x) : ¬ (heard → ∃ x, seenAtHoreb x) :=
  fun claim => noneSeen (claim voice)

/-! Deu.4.23 Deu.4.24 Deu.6.14 Deu.6.15 Deu.8.19 Deu.8.20 |  | How do the warnings about forgetting and disobedience overlap?
The earlier passages warn against turning to other gods. The later warning gives two sufficient grounds for loss. Avoiding that outcome excludes both the combined case and disobedience. -/
theorem warning (forget follow disobey perish : Prop)
    (first : forget ∧ follow → perish) (second : disobey → perish)
    (survive : ¬ perish) : (forget → ¬ follow) ∧ ¬ disobey :=
  ⟨fun f g => survive (first ⟨f,g⟩),fun d => survive (second d)⟩

/-! Deu.4.29 Deu.4.30 Deu.4.31 |  | What follows from seeking wholeheartedly after dispersion?
The promise of finding is conditional on the manner of seeking. The assurance that the covenant is remembered additionally excludes abandonment. Together they support two distinct conclusions. -/
theorem seeking (heart soul found abandoned forgotten : Prop)
    (seek : heart ∧ soul → found) (mercy : ¬ abandoned ∧ ¬ forgotten)
    (h : heart) (s : soul) : found ∧ ¬ forgotten :=
  ⟨seek ⟨h,s⟩,mercy.2⟩

/-! Deu.4.32 Deu.4.33 Deu.4.34 Deu.4.37 Deu.4.39 |  | What premise takes a comparison of events to a claim of uniqueness?
The questions range over earlier events and the account recalls deliverance from Egypt. To infer a unique agent from a unique deed, one needs a premise connecting any rival claimant with such a deed. The proof makes that premise explicit. -/
theorem uniqueness {A : Type} (claim deed : A → Prop) (agent : A)
    (bridge : ∀ x, claim x → deed x) (only : ∀ x, deed x → x = agent)
    (identified : claim agent) : ∃ x, claim x ∧ ∀ y, claim y → y = x :=
  ⟨agent,identified,fun y h => only y (bridge y h)⟩

/-! Deu.5.14 Deu.5.15 |  | Whose rest belongs in the Sabbath command?
The memory of service in Egypt grounds a command that includes servants. Under that inclusive rule a household in which a servant is denied rest cannot meet the requirement. -/
theorem rest {P : Type} (servant rests : P → Prop) (observed : Prop)
    (rule : observed → ∀ p, servant p → rests p)
    (excluded : ∃ p, servant p ∧ ¬ rests p) : ¬ observed := by
  obtain ⟨p,s,n⟩ := excluded
  exact fun h => n (rule h p s)

/-! Deu.5.24 Deu.5.25 Deu.5.27 |  | Does surviving the first hearing guarantee surviving another?
The people report hearing and living, yet fear another hearing. Their forecast concerns a different event. A first hearing followed by no further hearing is consistent with both statements. -/
theorem hearing : ∃ first alive again : Prop,
    first ∧ alive ∧ (again → ¬ alive) ∧ ¬ again :=
  ⟨True,True,False,trivial,trivial,False.elim,id⟩

/-! Deu.5.32 Deu.6.25 Deu.7.12 |  | What common premise supports the two assurances about obedience?
One assurance concerns mercy after keeping all the precepts. The other speaks of a covenant after hearing and doing the judgments. If each judgment belongs among the precepts, keeping them all supplies the shared condition. -/
theorem obedience {C : Type} (precept judgment kept : C → Prop)
    (heard mercy covenant : Prop) (included : ∀ x, judgment x → precept x)
    (first : (∀ x, precept x → kept x) → mercy)
    (second : heard → (∀ x, judgment x → kept x) → covenant)
    (listen : heard) (all : ∀ x, precept x → kept x) : mercy ∧ covenant :=
  ⟨first all,second listen (fun x j => all x (included x j))⟩

/-! Deu.7.6 Deu.7.7 Deu.7.8 |  | Can numerical superiority be necessary for election?
The account affirms election while calling the people fewest. That example refutes a requirement of numerical superiority and leaves love and the oath as the stated explanation. -/
theorem election (chosen outnumbers : Prop) (yes : chosen) (few : ¬ outnumbers) :
    ¬ (chosen → outnumbers) := fun needs => few (needs yes)

/-! Deu.7.22 |  | What does gradual change rule out?
The verse contrasts change by stages with completion all at once and mentions the danger of wild animals multiplying. An intermediate stage with some change and some still pending excludes an instantaneous transition. -/
theorem gradual (changed remaining : Nat) (someChange : 0 < changed)
    (pending : 0 < remaining) : 0 < changed ∧ changed < changed + remaining := by
  omega

/-! Deu.8.2 Deu.8.10 Deu.8.12 Deu.8.13 Deu.8.14 |  | What can satisfaction tell us about remembrance?
The wilderness is recalled as a test. In the land, satisfaction is the occasion for a command to bless and also for a warning about forgetting. An obligation to bless alone cannot guarantee remembrance. -/
theorem abundance : ∃ satisfied obliged remembers : Prop,
    satisfied ∧ (satisfied → obliged) ∧ ¬ remembers ∧ ¬ (obliged → remembers) :=
  ⟨True,True,False,trivial,id,id,fun h => h trivial⟩

/-! Deu.9.1 Deu.9.3 Deu.9.4 Deu.9.5 Deu.9.6 Deu.9.12 |  | Does crossing the Jordan establish a claim of merit?
The promised entry is paired with a denial that uprightness earned the grant. The account of the image illustrates the charge of disobedience. A grant on the stated terms refutes the proposed inference from receiving to deserving. -/
theorem grant (entry earned : Prop) (promised : entry) (denied : ¬ earned) :
    ¬ (entry → earned) := fun claim => denied (claim promised)

end Bible.BeforeJordan

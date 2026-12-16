namespace Bible.LastAssembly

/-! Deu.29.10 Deu.29.14 Deu.29.15 Deu.29.18 |  | Is the covenant limited to the people standing there?
The address expressly reaches beyond the assembly. Given someone absent who is included, no rule restricting the covenant to those physically present can cover the address. The warning reaches individuals as well as groups. -/
theorem absent {P : Type} (present bound : P → Prop)
    (included : ∃ p, ¬ present p ∧ bound p) : ¬ (∀ p, bound p → present p) := by
  obtain ⟨p,away,obligation⟩ := included
  exact fun rule => away (rule p obligation)

/-! Deu.29.23 Deu.29.24 Deu.29.25 Deu.29.26 Deu.29.27 |  | What answer do the later visitors receive about the ruined land?
The visitors first see the barren soil. The answer they receive supplies the premise of a broken covenant and connects that breach to the curses and the loss of crops. The argument runs from the stated breach to its consequences. -/
theorem visitors (breach curses grow : Prop)
    (answer : breach) (warning : breach → curses) (salt : curses → ¬ grow) :
    curses ∧ ¬ grow :=
  ⟨warning answer,salt (warning answer)⟩

/-! Deu.30.2 Deu.30.3 Deu.30.4 Deu.30.10 |  | Can distance by itself defeat the promise of return?
The promise includes people at the farthest limit. Assume the stated return to obedience. For any proposed distance excluding a person, the promise to gather from every distance supplies a counterexample. -/
theorem distance (returning : Prop) (gathered : Nat → Prop)
    (response : returning) (promise : returning → ∀ d, gathered d) :
    ¬ ∃ limit : Nat, ∀ d, limit < d → ¬ gathered d := by
  rintro ⟨limit,exclude⟩
  exact exclude (limit+1) (Nat.lt_succ_self limit) (promise response _)

/-! Deu.30.15 Deu.30.16 Deu.30.19 Deu.30.20 |  | Whose life is at stake in the choice?
The appeal names the hearers and their descendants. On the promise as stated, choosing life is incompatible with a benefit confined to the present generation. -/
theorem generations (choose live descendants : Prop)
    (promise : choose → live ∧ descendants) :
    choose → ¬ (live ∧ ¬ descendants) :=
  fun h alone => alone.2 (promise h).2

/-! Deu.31.2 Deu.31.3 Deu.31.5 Deu.31.6 |  | Does the departure of Moses mean the people are abandoned?
The address distinguishes the end of Moses’ leadership from the continued presence on which the call to courage rests. The duties already given remain in view across that change. -/
theorem leadership (moses present courage fulfilled duty : Prop)
    (departure : ¬ moses) (assurance : present) (ground : present → courage)
    (charge : fulfilled → duty) (condition : fulfilled) :
    duty ∧ courage ∧ ¬ (¬ moses → ¬ present) :=
  ⟨charge condition,ground assurance,fun claim => claim departure assurance⟩

/-! Deu.31.19 Deu.31.21 Deu.31.22 Deu.31.30 |  | How can a written song become a witness for later generations?
Moses writes the song and teaches it aloud. Under the stated purpose of that teaching, keeping it in memory enables it to testify after the assembly disperses. -/
theorem song (written taught remembered witness : Prop)
    (record : written) (assembly : taught) (learn : taught → remembered)
    (purpose : written → remembered → witness) : remembered ∧ witness :=
  ⟨learn assembly,purpose record (learn assembly)⟩

/-! Deu.31.24 Deu.31.25 Deu.31.26 |  | Why does the finished book pass to the Levites?
Completing the book prompts the instruction to keep it beside the ark. That location is assigned so that it may serve as a witness. The conclusion concerns the charge given to the Levites. -/
theorem book (complete custody witnessDuty : Prop) (finished : complete)
    (order : complete → custody) (purpose : custody → witnessDuty) :
    custody ∧ witnessDuty :=
  ⟨order finished,purpose (order finished)⟩

/-! Deu.32.1 Deu.32.2 Deu.32.3 |  | Who answers the opening of the song?
Moses likens his words to rain and dew on grass. He calls on the listeners to give glory when he invokes the divine name. The appeal therefore reaches every member of the audience. -/
theorem response {P : Type} (invokes : Prop) (hears called : P → Prop)
    (opening : invokes) (appeal : invokes → ∀ p, hears p → called p) :
    ¬ ∃ p, hears p ∧ ¬ called p := by
  rintro ⟨p,h,no⟩
  exact no (appeal opening p h)

/-! Deu.32.19 Deu.32.20 Deu.32.26 Deu.32.27 |  | Why can anger and restraint occur together in the song?
Provocation explains the anger. The prospect of enemies claiming the credit explains the delay. These separate premises yield a case in which anger does not entail immediate action. -/
theorem restraint (provoked boast angry immediate : Prop)
    (offense : provoked) (risk : boast) (reaction : provoked → angry)
    (delay : boast → ¬ immediate) : ¬ (angry → immediate) :=
  fun claim => delay risk (claim (reaction offense))

/-! Deu.32.35 Deu.32.41 |  | What does reserving judgment say about timing?
The song assigns repayment to a time and describes a condition for its announcement. A promise of a response when that condition is met does not place it before the appointed time. -/
theorem appointed (due : Nat) (judgment payment : Nat → Prop)
    (appointedTime : ∀ t, judgment t → due ≤ t)
    (responseAt : ∀ t, judgment t → payment t) :
    ∀ t, judgment t → payment t ∧ ¬ t < due :=
  fun t h => ⟨responseAt t h,Nat.not_lt_of_ge (appointedTime t h)⟩

/-! Deu.33.13 Deu.33.14 Deu.33.15 Deu.33.16 |  | Does the blessing of Joseph name a single source of water?
The blessing names dew from above and the deep below. If the two are distinct, neither alone can exhaust the water sources named in the blessing. -/
theorem sources {S : Type} (named : S → Prop) (dew deep : S)
    (above : named dew) (below : named deep) (different : dew ≠ deep) :
    ¬ ∃ only, ∀ s, named s → s = only := by
  rintro ⟨only,unique⟩
  exact different ((unique dew above).trans (unique deep below).symm)

/-! Deu.32.2 Deu.33.13 Deu.33.28 |  | Is the image of dew confined to Joseph’s portion?
The blessing first names the dew among Joseph’s gifts. Its closing lines place dew over the grain and wine of Israel. Those two addresses prevent restricting every mention of dew to the earlier tribal blessing. -/
theorem dew {A : Type} (mentions : A → Prop) (joseph israel : A)
    (closing : mentions israel) (distinct : israel ≠ joseph) :
    ¬ (∀ a, mentions a → a = joseph) :=
  fun claim => distinct (claim israel closing)

/-! Deu.34.9 Deu.34.10 |  | Does succession require equality with Moses?
The account connects Joshua’s wisdom with the laying on of hands and reports that the people listened to him. The next verse preserves the distinction between Moses and the prophets who followed. -/
theorem successor (commission wisdom heard equal : Prop)
    (hands : commission) (gift : commission → wisdom) (people : heard)
    (unique : ¬ equal) : wisdom ∧ heard ∧ ¬ (heard → equal) :=
  ⟨gift hands,people,fun claim => unique (claim people)⟩

end Bible.LastAssembly

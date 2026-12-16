import Bible.Catalog

namespace Bible.Galilee

/-! Num.34.11 Deu.3.17 Jos.11.2 Jos.12.3 Jos.13.27 | chinnereth | Which names denote the same end of the boundary?
The catalog treats Cenereth and Ceneroth as forms of one lake name. With the Salt Sea as a distinct landmark, the two spellings give one northern reference point and cannot collapse both ends of the description. -/
theorem boundary (a b salt : Catalog.Entry) (first : a = Catalog.chinnereth) (second : b = Catalog.chinnereth) (distinct : salt ≠ a) : a = b ∧ b ≠ salt := by
  have same := first.trans second.symm
  exact ⟨same, fun eq => distinct (same.trans eq).symm⟩

/-! 1Ki.15.20 1Ma.11.67 Mat.14.34 Mrk.6.53 Luk.5.1 | chinnereth jonathan-apphus | Does a shared place name always denote the same kind of feature?
Kings uses a regional designation. Machabees speaks of the water of Genesar and Luke names a lake. Matthew and Mark describe the land reached after crossing. If land and lake have different geographic roles, a single catalog entry can index both without making those roles identical. -/
theorem shoreNames {Reference Role : Type} (role : Reference → Role) (region water : Role) (different : region ≠ water) (shore lake : Reference) (land : role shore = region) (sea : role lake = water) : shore ≠ lake ∧ ¬ ∀ a b, role a = role b := by
  have apart : role shore ≠ role lake := fun h => different (land.symm.trans (h.trans sea))
  exact ⟨fun eq => apart (congrArg role eq), fun rule => apart (rule shore lake)⟩

/-! Mat.4.18 Mat.4.19 Mat.4.20 Mrk.1.16 Mrk.1.17 Mrk.1.18 | chinnereth jesus peter andrew | Does the promise extend to both brothers?
Read the plural invitation as a promise applying individually to those who follow. Both respond, so both fall under the promise. This concerns the promised vocation, without claiming its immediate completion. -/
theorem call (follow promised : Talmud.Person → Prop) (call : ∀ p, p = Catalog.peter ∨ p = Catalog.andrew → follow p → promised p) (peter : follow Catalog.peter) (andrew : follow Catalog.andrew) : promised Catalog.peter ∧ promised Catalog.andrew :=
  ⟨call _ (.inl rfl) peter, call _ (.inr rfl) andrew⟩

/-! Mat.8.28 Mat.8.29 Mrk.5.1 Mrk.5.2 | chinnereth jesus | Does describing one encounter exclude a second person?
Matthew specifies two. Mark introduces a man. On the reading that Mark asserts existence without uniqueness, two distinct people satisfy the existential claim and rule out uniqueness. This does not establish that the two reports concern the same occasion. -/
theorem witnesses {Person : Type} (met : Person → Prop) (a b : Person) (apart : a ≠ b) (one : met a) (two : met b) : (∃ p, met p) ∧ ¬ ∃ p, ∀ q, met q ↔ q = p := by
  refine ⟨⟨a, one⟩, ?_⟩
  rintro ⟨p, only⟩
  exact apart (((only a).mp one).trans ((only b).mp two).symm)

/-! Mat.8.30 Mat.8.31 Mat.8.32 Mrk.5.11 Mrk.5.12 Mrk.5.13 Luk.8.32 Luk.8.33 | chinnereth jesus | What does the conditional request establish about the herd?
Model the granted request as permission if expelled. The narratives also report actual entry and the fate of the herd. Permission follows from expulsion under the grant, while the loss uses the reported entry and the stated sequence. -/
theorem permission (expelled permitted entered lost : Prop) (grant : expelled → permitted) (departure : expelled) (event : entered) (sequence : entered → lost) : permitted ∧ lost :=
  ⟨grant departure, sequence event⟩

/-! Mat.8.33 Mat.8.34 Mrk.5.14 Mrk.5.15 Mrk.5.16 Mrk.5.17 Luk.8.34 Luk.8.35 Luk.8.36 Luk.8.37 | chinnereth jesus | Why can seeing the restored man lead to a request to leave?
Luke supplies fear as the reason for the request. Reading the reports and the sight of the man as jointly provoking fear gives a chain from the two observations to the request. -/
theorem reports (report sight fear leave : Prop) (reaction : report ∧ sight → fear) (motive : fear → leave) : ¬ leave → report → ¬ sight :=
  fun denial heard saw => denial (motive (reaction ⟨heard, saw⟩))

/-! Luk.8.37 Luk.8.38 Luk.8.39 Luk.8.40 | chinnereth jesus | Can we speak of a single response on both shores?
One crowd asks Jesus to depart, the man asks to remain with him, and the waiting crowd receives him. Model these as three different responses. The man gives his account at home despite being sent away. -/
theorem oppositeBanks {Audience Response : Type} (reply : Audience → Response) (residents man waiting : Audience) (leave stay receive : Response) (a : reply residents = leave) (b : reply man = stay) (c : reply waiting = receive) (x : leave ≠ stay) (y : stay ≠ receive) (z : leave ≠ receive) : residents ≠ man ∧ man ≠ waiting ∧ residents ≠ waiting := by
  by_cases h : residents = man
  · exact False.elim (x (a.symm.trans ((congrArg reply h).trans b)))
  · exact ⟨h, fun e => y (b.symm.trans ((congrArg reply e).trans c)), fun e => z (a.symm.trans ((congrArg reply e).trans c))⟩

/-! Mat.13.1 Mat.13.2 Mat.13.3 Mrk.4.1 Mrk.4.2 | chinnereth jesus | Where are the listeners when the teaching begins?
Take the shore and the boat as separate positions during the teaching. Since the sower story is addressed to the crowd on shore, at least one hearer receives a parable without being in the boat. -/
theorem parables {Person : Type} (crowd shore boat hears : Person → Prop) (present : ∃ p, crowd p) (setting : ∀ p, crowd p → shore p ∧ hears p) (apart : ∀ p, shore p → ¬ boat p) : ¬ ∀ p, hears p → boat p := by
  obtain ⟨p, h⟩ := present
  exact fun rule => apart p (setting p h).1 (rule p (setting p h).2)

/-! Mat.14.34 Mat.14.35 Mat.14.36 Mrk.6.55 Mrk.6.56 | chinnereth jesus | Does the report about touching the garment cover everyone brought there?
Both accounts quantify over those who touched. To apply this to every person brought, one can supply a bridge from being brought to making contact. The result also gives the contrapositive for those who did not recover in the model. -/
theorem hem {Person : Type} (brought touched whole : Person → Prop) (report : ∀ p, touched p → whole p) : (∀ p, brought p → touched p) → ∀ p, ¬ whole p → ¬ brought p :=
  fun bridge p sick arrived => sick (report p (bridge p arrived))

/-! Mrk.3.7 Mrk.3.8 Mrk.3.9 Mrk.3.10 | chinnereth jesus | Why have a boat ready before the crowd closes in?
The wish to touch Jesus explains the pressure of the crowd. Under the precautionary rule that this risk warrants a boat on standby, the precaution follows even without a report that Jesus used it. -/
theorem precaution (seeking pressure ready : Prop) (crowd : seeking) (risk : seeking → pressure) (precaution : pressure → ready) : ¬ ready → False :=
  fun absent => absent (precaution (risk crowd))

/-! Mat.15.29 Mat.15.30 Mat.15.31 Mrk.7.31 Mrk.7.32 Mrk.7.33 Mrk.7.34 Mrk.7.35 Mrk.7.36 Mrk.7.37 | chinnereth jesus | Which parts of the crowd’s praise does the individual case support?
Matthew describes a crowd at the lake. Mark describes one person regaining hearing and speech. His case supports both existential claims in the praise without claiming that every person present was healed. -/
theorem speech {Person : Type} (hears speaks : Person → Prop) (man : Person) (ears : hears man) (tongue : speaks man) : (∃ p, hears p ∧ speaks p) ∧ ¬ ∀ p, hears p → ¬ speaks p :=
  ⟨⟨man, ears, tongue⟩, fun rule => rule man ears tongue⟩

/-! Mrk.7.36 Mrk.7.37 | chinnereth jesus | Did the instruction to keep silence ensure silence?
The increasing publicity supplies a counterexample to the inference from an instruction to compliance. -/
theorem silence (ordered publicized : Prop) (command : ordered) (spread : publicized) : ¬ (ordered → ¬ publicized) :=
  fun rule => rule command spread

end Bible.Galilee

import Bible.Catalog

namespace Bible.ActsJoppa

/-! Act.9.32 Act.9.33 Act.9.34 Act.9.35 | peter aeneas jesus lod sharon | Which of the three people is told to rise at Lydda?
Peter finds Eneas bedridden for eight years and tells him that Jesus Christ heals him. Eneas rises immediately. The inhabitants of Lydda and Saron see him. The healed man is the addressee of Peter’s speech and the object of the two communities’ sight. -/
theorem bed (tells heals : Talmud.Person → Talmud.Person → Prop)
    (years : Talmud.Person → Nat)
    (saw : Catalog.Entry → Talmud.Person → Prop)
    (command : tells Catalog.peter Catalog.aeneas ∧ heals Catalog.jesus Catalog.aeneas)
    (bed : years Catalog.aeneas = 8)
    (witnesses : saw Catalog.lod Catalog.aeneas ∧ saw Catalog.sharon Catalog.aeneas) :
    ∃ p, years p = 8 ∧ tells Catalog.peter p ∧ heals Catalog.jesus p ∧ saw Catalog.lod p ∧ saw Catalog.sharon p := by
  exact ⟨Catalog.aeneas,bed,command.1,command.2,witnesses⟩

/-! Act.9.36 Act.9.37 Act.9.38 Act.9.39 | tabitha joppa lod peter widows-joppa | Whose work do the widows show to Peter?
Tabitha is interpreted as Dorcas. After her death at Joppe the disciples send to nearby Lydda for Peter. The widows’ garments made by Dorcas therefore exemplify the good works already ascribed to Tabitha. Both names point to the same maker. -/
theorem coats (dorcas : Talmud.Person)
    (madeFor : Talmud.Person → Catalog.Entry → Prop)
    (sentFor : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (interpretation : dorcas = Catalog.tabitha)
    (appeal : sentFor Catalog.joppa Catalog.lod Catalog.peter)
    (clothes : madeFor dorcas Catalog.«widows-joppa») :
    sentFor Catalog.joppa Catalog.lod Catalog.peter ∧ madeFor Catalog.tabitha Catalog.«widows-joppa» := by
  rw [interpretation] at clothes
  exact ⟨appeal,clothes⟩

/-! Act.9.39 Act.9.40 Act.9.41 Act.9.42 | peter widows-joppa tabitha joppa | Does seeing Tabitha alive require being present at Peter’s prayer?
Peter puts everyone out, kneels, prays and addresses Tabitha. She sits up. Peter gives her his hand, then calls in the saints and widows and presents her alive. The report spreads in Joppe. Later witnesses need not have been present at the earlier prayer. -/
theorem room (excluded presents : Talmud.Person → Catalog.Entry → Prop)
    (alive : Talmud.Person → Prop)
    (heard : Catalog.Entry → Prop)
    (first : excluded Catalog.peter Catalog.«widows-joppa»)
    (later : alive Catalog.tabitha ∧ presents Catalog.peter Catalog.«widows-joppa»)
    (report : heard Catalog.joppa) :
    alive Catalog.tabitha ∧ heard Catalog.joppa ∧ ¬ ∀ g, presents Catalog.peter g → ¬ excluded Catalog.peter g := by
  grind

/-! Act.9.43 Act.10.5 Act.10.6 | peter simon-g4613n joppa | Why do messengers sent to Simon need a second Simon to locate him?
Peter stays at Joppe with Simon the tanner. The directions to Cornelius identify the guest by his surname Peter and the host by occupation and the seaside house. A single printed first name thus identifies two roles at one address. -/
theorem twoSimons (host : Talmud.Person → Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (bySea : Talmud.Person → Prop)
    (guest : host Catalog.peter = Catalog.«simon-g4613n»)
    (whereAt : town Catalog.«simon-g4613n» = Catalog.joppa ∧ bySea Catalog.«simon-g4613n») :
    host Catalog.peter ≠ Catalog.peter ∧ town (host Catalog.peter) = Catalog.joppa ∧ bySea (host Catalog.peter) := by
  rw [guest]
  exact ⟨by decide,whereAt⟩

end Bible.ActsJoppa

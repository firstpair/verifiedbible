import Bible.Catalog

namespace Bible.NamesInTheHeadings

/-! Tob.1.1 Tob.1.4 | tobias-elder nephtali-city tribe-naphtali galilee naasson-tob sephet | What does the opening of Tobias locate in upper Galilee?
The heading names the tribe and city of Nephtali. The city has a position above Naasson, with Sephet to the right. The tribe and the city have different kinds in the directory, even when the printed word is the same. -/
theorem nephtali (city tribe : Talmud.Person → Catalog.Entry)
    (region above right : Catalog.Entry → Catalog.Entry)
    (town : city Catalog.«tobias-elder» = Catalog.«nephtali-city»)
    (line : tribe Catalog.«tobias-elder» = Catalog.«tribe-naphtali»)
    (area : region Catalog.«nephtali-city» = Catalog.galilee)
    (lower : above Catalog.«nephtali-city» = Catalog.«naasson-tob»)
    (beside : right Catalog.«nephtali-city» = Catalog.sephet) :
    let c := city Catalog.«tobias-elder»
    (region c, above c, right c) = (Catalog.galilee,Catalog.«naasson-tob»,Catalog.sephet) ∧
    c.kind ≠ (tribe Catalog.«tobias-elder»).kind := by
  dsimp only
  rw [town,line,area,lower,beside]
  decide

/-! Jdt.4.3 Jdt.4.4 | samaria jericho | Can the messages towards Jericho alone account for the preparations for war?
The messengers go through Samaria as far as Jericho. The inhabitants occupy the heights, enclose their towns and gather grain. Keeping the route fixed leaves both local measures to be checked. -/
theorem highGround (sent : Catalog.Entry → Catalog.Entry → Prop)
    (heights walls corn : Prop)
    (route : sent Catalog.samaria Catalog.jericho)
    (watch : heights) :
    (sent Catalog.samaria Catalog.jericho ∧ heights ∧ walls ∧ corn) ↔ walls ∧ corn := by
  grind

/-! Jdt.8.1 Jdt.9.1 Jdt.9.2 Jdt.9.3 Gen.34.25 | judith-douay simeon salathiel-judith simeon-judith levi | Does Judith’s appeal to Simeon name every brother who took the sword in Genesis?
Judith recalls a sword and a violation. On the reading that connects her appeal to the attack in Genesis, Simeon is named and Levi also acts. The genealogy has its own Simeon, the father of Salathiel. -/
theorem simeon (invokes : Talmud.Person → Talmud.Person)
    (prayer : invokes Catalog.«judith-douay» = Catalog.simeon)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.«salathiel-judith» = Catalog.«simeon-judith») :
    let brothers := [Catalog.simeon,Catalog.levi]
    invokes Catalog.«judith-douay» ∈ brothers ∧ Catalog.levi ∈ brothers ∧
    Catalog.levi ≠ invokes Catalog.«judith-douay» ∧ father Catalog.«salathiel-judith» ∉ brothers := by
  dsimp only
  rw [prayer,line]
  decide

/-! Wis.10.6 Wis.10.7 Wis.10.8 Gen.19.23 Gen.19.24 Gen.19.25 Gen.19.26 | lot pentapolis-plain a-wife-of-lot | What does the pillar in Wisdom recall about the escape of Lot?
Wisdom names Pentapolis, the deliverance of a just man and the pillar of salt. Reading it with Genesis identifies Lot and his wife. The two outcomes rule out assigning the same fate to each person leaving the region. -/
theorem fire (fled saved pillar : Talmud.Person → Catalog.Entry → Prop)
    (go : fled Catalog.lot Catalog.«pentapolis-plain»)
    (also : fled Catalog.«a-wife-of-lot» Catalog.«pentapolis-plain»)
    (escaped : saved Catalog.lot Catalog.«pentapolis-plain»)
    (turned : pillar Catalog.«a-wife-of-lot» Catalog.«pentapolis-plain»)
    (exclusive : ∀ p r, pillar p r → ¬ saved p r) :
    ∃ r, (∃ p, fled p r ∧ saved p r) ∧ ¬ ∀ p, fled p r → saved p r := by
  exact ⟨_,⟨_,go,escaped⟩,fun all => exclusive _ _ turned (all _ also)⟩

/-! 1Ma.14.27 1Ma.14.28 1Ma.14.47 1Ma.14.48 1Ma.14.49 | asaramel-assembly simon-thasi elul | Do the date and place of the assembly also specify where both copies of the decree should be kept?
The writing is dated at Asaramel on the eighteenth of Elul, in Simon’s third year. The public inscription belongs within the sanctuary. The copy for Simon and his sons belongs in the treasury. Each order can be fulfilled separately. -/
theorem decree (date : Catalog.Entry → Talmud.Person → Catalog.Entry × Nat × Nat)
    (heading : date Catalog.«asaramel-assembly» Catalog.«simon-thasi» = (Catalog.elul,18,3))
    (displayed deposited : Prop)
    (publicOrder : Prop)
    (inscription : publicOrder ↔ displayed) :
    let (month,day,year) := date Catalog.«asaramel-assembly» Catalog.«simon-thasi»
    (month = Catalog.elul ∧ day = 18 ∧ year = 3 ∧ publicOrder ∧ deposited) ↔ displayed ∧ deposited := by
  rw [heading]
  simp [inscription]

end Bible.NamesInTheHeadings

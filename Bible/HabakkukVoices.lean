import Bible.Catalog

namespace Bible.HabakkukVoices

/-! Hab.1.1 Hab.1.6 Hab.2.15 Hab.2.16 Hab.2.17 Hab.3.1 Hab.3.2 | habakkuk chaldea lebanon | Which speaker prays after the vision naming the Chaldeans?
Read both the burden and the prayer under Habacuc’s name. The first names the Chaldeans as the force going out to possess other dwellings. If the charge concerning Lebanon falls on the invader, its presence in the vision alone cannot make the prophet the invader. -/
theorem voices (sees : Talmud.Person → Catalog.Entry → Prop)
    (prays : Talmud.Person → Prop)
    (answersFor : Catalog.Entry → Catalog.Entry → Prop)
    (burden : sees Catalog.habakkuk Catalog.chaldea)
    (plea : prays Catalog.habakkuk)
    (violence : answersFor Catalog.chaldea Catalog.lebanon) :
    ∃ p, prays p ∧ ¬ (∀ nation, sees p nation → ¬ answersFor nation Catalog.lebanon) := by
  exact ⟨_,plea,fun h => h _ burden violence⟩

/-! Hab.3.1 Hab.3.2 Hab.3.3 Hab.3.7 Hab.3.8 | teman-h8487h paran-mount cushan midian | Do the places from which God comes coincide with the places whose tents and curtains are mentioned?
The reading pairs the south and mount Pharan. It then names the tents of Ethiopia and the curtains of Madian. The Hebrew names distinguish the two pairs. The question that follows turns to the rivers and sea. -/
theorem south :
    let approach := [Catalog.«teman-h8487h»,Catalog.«paran-mount»]
    let tents := [Catalog.cushan,Catalog.midian]
    (approach ++ tents).Nodup ∧ approach.filter (fun p => tents.contains p) = [] := by
  decide

end Bible.HabakkukVoices

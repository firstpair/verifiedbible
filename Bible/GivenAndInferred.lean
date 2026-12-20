import Bible.Catalog

namespace Bible.GivenAndInferred

abbrev Slot := Sum Talmud.Person Catalog.Entry

def named (p : Slot) : Option Talmud.Person := p.elim some (fun _ => none)

/-! Mat.1.15 Mat.1.16 | eliud eleazar-g1648 matthan jacob unnamed-1-g0000 unnamed-2-g0000 unnamed-3-g0000 unnamed-4-g0000 unnamed-5 unnamed-6 unnamed-7 unnamed-8 unnamed-9 | Do the inferred generations change the sequence of names in Matthew?
Douay has three successive clauses with the verb begot. STEP inserts nine placeholders between Mathan and Jacob. Keeping each placeholder in the annotation column recovers all four named people in their printed order. The expansion adds nine positions to the chain and no printed name. -/
theorem between :
    let written := [Catalog.eliud,Catalog.«eleazar-g1648»,Catalog.matthan,Catalog.jacob]
    let expanded : List Slot := [.inl Catalog.eliud,.inl Catalog.«eleazar-g1648»,.inl Catalog.matthan,
       .inr Catalog.«unnamed-1-g0000»,.inr Catalog.«unnamed-2-g0000»,.inr Catalog.«unnamed-3-g0000»,
       .inr Catalog.«unnamed-4-g0000»,.inr Catalog.«unnamed-5»,.inr Catalog.«unnamed-6»,
       .inr Catalog.«unnamed-7»,.inr Catalog.«unnamed-8»,.inr Catalog.«unnamed-9»,.inl Catalog.jacob]
    expanded.filterMap named = written ∧ expanded.length = written.length + 9 ∧
      written[3]? = some Catalog.jacob ∧ expanded[3]? ≠ some (.inl Catalog.jacob) ∧
      expanded.getLast? = some (.inl Catalog.jacob) := by
  decide

/-! Mat.1.15 | unnamed-1-g0000 unnamed-2-g0000 unnamed-3-g0000 unnamed-4-g0000 unnamed-5 unnamed-6 unnamed-7 unnamed-8 unnamed-9 | How many links can the source reconstruction add to the last printed clause?
The clause “Mathan begot Jacob” has one step. The reconstructed path between its endpoints has ten. Inserting one step per unnamed position increases the distance by nine for any earlier starting point. -/
theorem steps (startAt : Nat) :
    let inserts := [Catalog.«unnamed-1-g0000»,Catalog.«unnamed-2-g0000»,Catalog.«unnamed-3-g0000»,
       Catalog.«unnamed-4-g0000»,Catalog.«unnamed-5»,Catalog.«unnamed-6»,Catalog.«unnamed-7»,
       Catalog.«unnamed-8»,Catalog.«unnamed-9»]
    startAt + inserts.length + 1 = (startAt + 1) + 9 ∧ startAt + 1 < startAt + inserts.length + 1 := by
  simp <;> omega

/-! Luk.1.5 | zechariah elizabeth father-of-elizabeth wife-of-heli heli | Which family members are named in the introduction of Elizabeth?
The description gives a priest, his course, a line of descent from Aaron and the wife’s own name. The two placeholders for other relatives come from the source genealogy. Neither supplies an additional named member of this household. -/
theorem house :
    let couple := [Catalog.zechariah,Catalog.elizabeth]
    let family : List Slot := [.inl Catalog.zechariah,.inl Catalog.elizabeth,.inr Catalog.«father-of-elizabeth»,
       .inr Catalog.«wife-of-heli»]
    let lineage := ["εκ","των","θυγατερων","ααρων","και","το","ονομα","αυτης","ελισαβετ"]
    family.filterMap named = couple ∧ Catalog.heli ∉ couple ∧
      lineage[3]? = some "ααρων" ∧ lineage.getLast? = some "ελισαβετ" := by
  decide

/-! Luk.10.38 Luk.10.39 | martha mary-g3137j father-of-lazarus | What relationship follows from the introduction of Mary in Luke?
The woman who welcomes the visitor is Martha. The next line calls Mary her sister. The two premises remain true in a model with no named father for either woman. This distinguishes the source heading for Lazarus’s father from an assertion by Luke. -/
theorem sister (welcomes : Talmud.Person → Prop)
    (sister : Talmud.Person → Talmud.Person → Prop)
    (host : welcomes Catalog.martha)
    (kin : sister Catalog.«mary-g3137j» Catalog.martha) :
    ∃ identified : Catalog.Entry → Talmud.Person → Prop, welcomes Catalog.martha ∧ sister Catalog.«mary-g3137j» Catalog.martha ∧
      ¬ identified Catalog.«father-of-lazarus» Catalog.martha ∧ ¬ identified Catalog.«father-of-lazarus» Catalog.«mary-g3137j» := by
  exact ⟨fun _ _ => False,host,kin,id,id⟩

end Bible.GivenAndInferred

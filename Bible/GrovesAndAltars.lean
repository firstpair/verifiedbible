import Bible.Catalog

namespace Bible.GrovesAndAltars

/-! Exo.34.13 Deu.7.5 Deu.12.3 Deu.16.21 | asherah | Can an order to take down existing groves alone establish that none may be planted again?
Cutting or burning concerns an existing grove. The prohibition on planting by the altar adds a condition about future action. A removal record is compatible with either answer to that later question. -/
theorem removal (removed : Catalog.Entry → Prop)
    (past : removed Catalog.asherah)
    (planted : Catalog.Entry → Prop) :
    (removed Catalog.asherah ∧ ¬ planted Catalog.asherah) ↔ ¬ planted Catalog.asherah := by
  grind

/-! Jdg.3.7 Jdg.6.30 Jdg.8.33 Jdg.10.10 1Sa.12.10 | gideon baal asherah ashtaroth-h6252g | What distinguishes Gideon’s removal of the altar from the people’s later confession?
Judges describes service to Baalim, the destruction of the altar and cutting of the grove, then renewed service after Gideon’s death. The confession in Samuel adds Astaroth. A later report of service cannot negate the earlier removal. -/
theorem confession (removed : Talmud.Person → Catalog.Entry → Prop)
    (served : Catalog.Entry → Prop)
    (altar : removed Catalog.gideon Catalog.baal)
    (grove : removed Catalog.gideon Catalog.asherah)
    (renewal : served Catalog.baal)
    (confession : served Catalog.«ashtaroth-h6252g») :
    served Catalog.«ashtaroth-h6252g» ∧ removed Catalog.gideon Catalog.asherah ∧
    ¬ ∀ k, removed Catalog.gideon k → ¬ served k := by
  exact ⟨confession,grove,fun h => h _ altar renewal⟩

/-! Isa.17.8 Isa.27.9 Jer.17.2 Mic.5.13 | asherah | Does remembering a grove require it still to stand?
Jeremias describes children remembering the altars and groves. Isaias speaks of turning away from handmade objects and the groves ceasing to stand. Micheas describes uprooting. Treating memory and continued presence separately makes the two descriptions compatible. -/
theorem remembered (remembered standing : Catalog.Entry → Prop)
    (children : remembered Catalog.asherah)
    (uprooted : ¬ standing Catalog.asherah) : ¬ ∀ k, remembered k → standing k := by
  exact fun h => uprooted (h _ children)

/-! Pro.26.8 Act.14.10 Act.14.11 | paul hermes-g2060g | Does the reference to Mercury in the proverb name the speaker in Acts?
The comparison in Proverbs concerns placing a stone in a heap and giving honour to a fool. The crowd in Acts uses the name of Mercury for Paul because he leads the speaking. The use of a name as a label need not turn the speaker into its referent. -/
theorem mercury (label : Talmud.Person → Catalog.Entry)
    (speaker : label Catalog.paul = Catalog.«hermes-g2060g»)
    (heap : Catalog.Entry)
    (image : heap = Catalog.«hermes-g2060g») :
    label Catalog.paul = heap ∧ (Sum.inl Catalog.paul : Sum Talmud.Person Catalog.Entry) ≠ .inr heap := by
  exact ⟨speaker.trans image.symm,by simp⟩

end Bible.GrovesAndAltars

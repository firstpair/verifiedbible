import Bible.Catalog

namespace Bible.FourRivers

def genesis : List Catalog.Entry :=
  [Catalog.pishon, Catalog.gihon, Catalog.tigris, Catalog.euphrates]

def sirach : List Catalog.Entry :=
  [Catalog.pishon, Catalog.tigris, Catalog.euphrates, Catalog.jordan, Catalog.gihon]

/-! Gen.2.10 Gen.2.11 Gen.2.12 Gen.2.13 Gen.2.14 | eden pishon gihon tigris euphrates | How many distinct rivers are named after the division in Eden?
Use one catalog key per named head, in narrative order. The description of the gold and stones continues the account of the first region. The list has four distinct keys without counting the source as a fifth branch. -/
theorem heads : genesis.length = 4 ∧ genesis.Nodup ∧
    genesis[2]? = some Catalog.tigris ∧ genesis[3]? = some Catalog.euphrates := by
  decide

/-! Gen.2.10 Gen.2.11 Gen.2.13 Gen.2.14 Sir.24.35 Sir.24.36 Sir.24.37 | eden pishon gihon tigris euphrates jordan | Does Sirach retain all four river names from Genesis?
Compare the Douay names after linking Phison to Pishon and Gehon to Gihon. Sirach’s images of wisdom, understanding and knowledge include all four keys and one additional river. This is a comparison of names, without asserting a common geographical source. -/
theorem wisdom : (genesis.filter fun r => !sirach.contains r) = [] ∧
    (sirach.filter fun r => !genesis.contains r) = [Catalog.jordan] ∧ sirach.Nodup := by
  decide

/-! Gen.2.11 Gen.2.13 Gen.2.14 Sir.24.35 Sir.24.36 Sir.24.37 | pishon gihon tigris euphrates jordan | Is the order preserved after removing the additional river?
Keeping only Genesis names in Sirach gives Phison, Tigris, Euphrates and Gehon. The second name in Genesis moves to the end. The three others preserve their relative order. -/
theorem order : let retained := sirach.filter fun r => genesis.contains r
    retained ≠ genesis ∧ retained = [Catalog.pishon, Catalog.tigris, Catalog.euphrates, Catalog.gihon] ∧
    retained.erase Catalog.gihon = genesis.erase Catalog.gihon := by
  decide

/-! 1Ki.1.33 1Ki.1.38 1Ki.1.45 | gihon-spring david solomon zadok nathan | What connects the instruction and the report at Gihon?
David names the destination, the party takes Solomon there and the report places the anointing there. Equality of those locations establishes agreement on the place of the ceremony, without identifying this spring with the river in Eden. -/
theorem spring (ordered arrived anointed : Catalog.Entry)
    (command : ordered = Catalog.«gihon-spring») (travel : arrived = Catalog.«gihon-spring»)
    (report : anointed = Catalog.«gihon-spring») : ordered = arrived ∧ arrived = anointed :=
  ⟨command.trans travel.symm, travel.trans report.symm⟩

/-! 2Ch.32.30 2Ch.33.14 | gihon-spring hezekiah jerusalem | Does a change in the course of the water require a different name for the source?
The first report describes a diversion and the second locates a wall relative to Gihon. Under the identification of the source in both accounts, the same landmark can have different outflow descriptions at different times. -/
theorem landmark {Time Route : Type} (flow : Catalog.Entry → Time → Route) (a b : Time)
    (changed : flow Catalog.«gihon-spring» a ≠ flow Catalog.«gihon-spring» b) :
    a ≠ b ∧ ¬ ∀ r t u, flow r t = flow r u :=
  ⟨fun e => changed (e ▸ rfl), fun rule => changed (rule _ _ _)⟩

/-! Jdt.1.6 Gen.2.14 Tob.6.1 Dan.10.4 | tigris euphrates tobias-younger daniel | Do the references to the Tigris all require the Euphrates to be named?
Genesis and Judith name both rivers. The first night in Tobias and the vision in Daniel name the Tigris alone among this pair. Count only those two names within the four selected verses. -/
theorem tigris (both camp vision : List Catalog.Entry)
    (pair : both = [Catalog.tigris, Catalog.euphrates])
    (night : camp = [Catalog.tigris]) (day : vision = [Catalog.tigris]) :
    camp = vision ∧ Catalog.euphrates ∈ both ∧ Catalog.euphrates ∉ camp := by
  rw [pair, night, day]; decide

/-! Dan.10.2 Dan.10.3 Dan.10.4 | daniel tigris | What can be dated from the three weeks by the Tigris?
The report supplies three weeks of mourning and the twenty-fourth day of the first month. If the fast ended immediately before that day, then counting both the first and last full day puts its start on day three. The adjacency assumption is explicit. -/
theorem weeks (first last vision : Nat) (date : vision = 24) (prior : last + 1 = vision)
    (weeks : first + 3 * 7 = last + 1) : first = 3 ∧ last = 23 := by
  omega

/-! Ezk.1.1 Ezk.1.2 Ezk.1.3 Ezk.3.15 Ezk.3.16 Ezk.3.23 Ezk.43.3 | ezekiel chebar | Does resemblance to the vision at the Chebar fix the location of a later vision?
Ezekiel distinguishes the plain from the river setting. A later vision is compared with an earlier one. Given distinct sites, resemblance cannot be a sufficient condition for two visions to occur at the same place. -/
theorem chebar {Vision : Type} (site : Vision → Catalog.Entry) (like : Vision → Vision → Prop)
    (first later : Vision) (river : site first = Catalog.chebar)
    (plain : site later ≠ Catalog.chebar) (comparison : like later first) :
    ¬ ∀ a b, like a b → site a = site b :=
  fun rule => plain ((rule later first comparison).trans river)

/-! Ezk.10.15 Ezk.10.20 Ezk.10.22 | ezekiel chebar | How does the identification of the living creatures carry over to the earlier vision?
Ezekiel explicitly identifies the creatures with those seen by the Chebar and now describes them as cherubim. Transferring the description requires that identity. Similar faces alone are not the premise. -/
theorem recognition {Group : Type} (cherubim : Group → Prop) (river present : Group)
    (same : present = river) (recognized : cherubim present) : cherubim river :=
  same ▸ recognized

/-! 2Ki.17.6 2Ki.18.11 1Ch.5.26 | habor | Must all three lists of destinations be identical to have a place in common?
Kings and Chronicles include Habor. That one witness defeats the claim that the three lists have empty intersection. The conclusion leaves their remaining entries and the populations distinct. -/
theorem habor (first second chronicle : Catalog.Entry → Prop)
    (a : first Catalog.habor) (b : second Catalog.habor) (c : chronicle Catalog.habor) :
    ¬ ∀ x, first x → second x → ¬ chronicle x :=
  fun none => none Catalog.habor a b c

end Bible.FourRivers

import Bible.Catalog

namespace Bible.BethlehemWitnesses

/-! Rut.4.11 Rut.4.12 Rut.4.13 Rut.4.17 Rut.4.18 Rut.4.19 Rut.4.20 Rut.4.21 Rut.4.22 | israel rachel leah bethlehem tamar-h8559g judah perez ruth boaz obed hezron ram amminadab nahshon salmon jesse david | Where does the house invoked in the blessing reappear in the family list?
The witnesses at Bethlehem name Rachel and Lia as builders of Israel and invoke the house of Phares, born to Juda and Thamar. The genealogy follows that house for six steps to Booz. It then names the child of Booz and Ruth. -/
theorem blessing (builders : Talmud.Person → List Talmud.Person)
    (child : Talmud.Person → Talmud.Person → Talmud.Person)
    (blessing : Catalog.Entry → Talmud.Person)
    (first : builders Catalog.israel = [Catalog.rachel,Catalog.leah])
    (wish : blessing Catalog.bethlehem = child Catalog.«tamar-h8559g» Catalog.judah)
    (birth : child Catalog.«tamar-h8559g» Catalog.judah = Catalog.perez)
    (son : child Catalog.ruth Catalog.boaz = Catalog.obed)
    (line : List Talmud.Person)
    (roll : line = [Catalog.perez,Catalog.hezron,Catalog.ram,Catalog.amminadab,Catalog.nahshon,Catalog.salmon,Catalog.boaz,Catalog.obed,Catalog.jesse,Catalog.david]) :
    blessing Catalog.bethlehem ∉ builders Catalog.israel ∧ line.head? = some (blessing Catalog.bethlehem) ∧
    (line.drop 6).take 2 = [Catalog.boaz, child Catalog.ruth Catalog.boaz] := by
  rw [first,wish,birth,son,roll]
  decide

/-! Rut.1.20 Rut.1.21 Rut.1.22 Rut.3.15 Rut.3.16 Rut.3.17 | naomi bethlehem ruth boaz | Does Ruth bring Naomi a second report of returning empty?
Naomi’s words on reaching Bethlehem refer to her losses. Later Ruth reports Boaz’s wish that she not return empty to her mother in law. The six measures rule out literal emptiness in the second report. -/
theorem emptyHands (laments : Talmud.Person → Catalog.Entry → Prop)
    (carried : Talmud.Person → Talmud.Person → Nat)
    (measured : Talmud.Person → Talmud.Person → Nat)
    (empty : laments Catalog.naomi Catalog.bethlehem)
    (account : carried Catalog.ruth Catalog.naomi = measured Catalog.boaz Catalog.ruth)
    (quantity : measured Catalog.boaz Catalog.ruth = 6) :
    ¬ (laments Catalog.naomi Catalog.bethlehem → carried Catalog.ruth Catalog.naomi = 0) := by
  rw [account,quantity]
  exact fun rule => (by decide : (6 : Nat) ≠ 0) (rule empty)

end Bible.BethlehemWitnesses

import Bible.Catalog
import Bible.BrookCrossings

namespace Bible.BesorShares

/-! 1Sa.25.13 1Sa.30.9 1Sa.30.10 1Sa.30.21 | david besor | Is the division at Besor unique to the pursuit from Siceleg?
The earlier split near Nabal already has about four hundred going and two hundred at the baggage. The later six hundred leave the same number at Besor. Matching counts do not identify the individual men. -/
theorem companies (before : Talmud.Person → Nat × Nat)
    (start pursue wait : Talmud.Person → Catalog.Entry → Nat)
    (earlier : before Catalog.david = (400,200))
    (party : start Catalog.david Catalog.besor = 600)
    (go : pursue Catalog.david Catalog.besor = 400)
    (split : pursue Catalog.david Catalog.besor + wait Catalog.david Catalog.besor = start Catalog.david Catalog.besor) :
    before Catalog.david = (pursue Catalog.david Catalog.besor,wait Catalog.david Catalog.besor) ∧ pursue Catalog.david Catalog.besor = 2 * wait Catalog.david Catalog.besor := by
  rw [go,party] at split
  rw [earlier,go,(BrookCrossings.company _).mp split]
  decide

/-! 1Sa.30.9 1Sa.30.10 1Sa.30.21 1Sa.30.22 1Sa.30.23 1Sa.30.24 1Sa.30.25 | david israel besor | Does an equal share for each man imply equal totals for the two parties?
David rejects excluding the men at Besor. The rule retained in Israel makes the shares equal per person. With positive portions the four hundred in pursuit receive twice the aggregate of the two hundred who remained. -/
theorem samePortion (orders : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (fought stayed : Nat)
    (decree : orders Catalog.david Catalog.israel Catalog.besor)
    (equal : orders Catalog.david Catalog.israel Catalog.besor → fought = stayed)
    (positive : 0 < stayed) :
    400 * fought = 2 * (200 * stayed) ∧ 200 * stayed < 400 * fought ∧ 400 * fought + 200 * stayed = 600 * stayed := by
  rw [equal decree]
  obtain ⟨twice,pos,whole⟩ := BrookCrossings.shares stayed positive
  exact ⟨twice,by omega,whole⟩

/-! 1Sa.30.11 1Sa.30.12 1Sa.30.13 1Sa.30.14 1Sa.30.15 1Sa.30.21 1Sa.30.22 1Sa.30.23 1Sa.30.24 1Sa.30.25 | david egypt besor | Can the relief given to the guide be counted as a fighter’s share of the spoil?
Bread and water are given to the Egyptian before he guides David, while the division is discussed after the return to Besor. Under that ordering the two distributions occur at different times. -/
theorem ration (food : Talmud.Person → Catalog.Entry → Nat)
    (guided : Talmud.Person → Nat)
    (returnTo divide : Talmud.Person → Catalog.Entry → Nat)
    (meal : food Catalog.david Catalog.egypt < guided Catalog.david)
    (journey : guided Catalog.david < returnTo Catalog.david Catalog.besor)
    (rule : returnTo Catalog.david Catalog.besor ≤ divide Catalog.david Catalog.besor) :
    food Catalog.david Catalog.egypt ≠ divide Catalog.david Catalog.besor := by
  omega

end Bible.BesorShares

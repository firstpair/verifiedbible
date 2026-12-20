import Bible.Catalog

namespace Bible.EstherSeals

/-! Est.8.1 Est.8.2 Est.8.3 Est.8.4 Est.8.5 Est.8.6 Est.8.7 Est.8.8 Est.3.10 Est.3.12 | haman hammedatha agag judah ahasuerus mordecai esther | Who receives the house and who receives the ring?
The king gives Esther the house of Aman. She sets Mardochai over it. The ring first given to Aman comes to Mardochai. Two grants of the same seal therefore concern different men. Esther’s petition for the Jews still calls for a new letter. -/
theorem ring (ring : Talmud.Person → Nat → Talmud.Person)
    (house steward : Talmud.Person → Talmud.Person)
    (father race enemy : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.haman Catalog.hammedatha ∧ race Catalog.haman Catalog.agag)
    (people : enemy Catalog.haman Catalog.judah)
    (first : ring Catalog.ahasuerus 1 = Catalog.haman)
    (second : ring Catalog.ahasuerus 2 = Catalog.mordecai)
    (grant : house Catalog.haman = Catalog.esther)
    (appointment : steward Catalog.esther = Catalog.mordecai) :
    let holder := ring Catalog.ahasuerus
    father (holder 1) Catalog.hammedatha ∧ race (holder 1) Catalog.agag ∧ enemy (holder 1) Catalog.judah ∧
    holder 2 = steward (house (holder 1)) ∧ holder 1 ≠ holder 2 ∧ house (holder 1) ≠ holder 2 := by
  dsimp
  rw [first,second,grant,appointment]
  exact ⟨line.1,line.2,people,rfl,by decide,by decide⟩

/-! Est.8.9 Est.8.10 Est.8.11 Est.8.12 Est.8.13 Est.8.14 Est.8.15 Est.8.16 Est.8.17 Est.3.15 | mordecai judah india cush sivan ahasuerus susa | How does the reception of a letter in Susan distinguish the two dispatches?
The king’s second letter carries Mardochai’s decision to the Jews and officials across the same empire. The first posting troubles the city and the second brings joy. The city and issuer alone cannot distinguish those responses. -/
theorem city (dispatch : Talmud.Person → Catalog.Entry → Nat → Bool)
    (dest : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (date : Nat → Catalog.Entry × Nat)
    (rangeOf : dest Catalog.mordecai Catalog.judah Catalog.india Catalog.cush = 127)
    (issued : date 2 = (Catalog.sivan,23))
    (first : dispatch Catalog.ahasuerus Catalog.susa 1 = false)
    (second : dispatch Catalog.ahasuerus Catalog.susa 2 = true) :
    dest Catalog.mordecai Catalog.judah Catalog.india Catalog.cush = 127 ∧ (date 2).1 = Catalog.sivan ∧
    (date 2).2 = 23 ∧ ¬ ∃ response, ∀ n, dispatch Catalog.ahasuerus Catalog.susa n = response := by
  rw [issued]
  refine ⟨rangeOf,rfl,rfl,?_⟩
  rintro ⟨r,h⟩
  have diff := (h 1).trans (h 2).symm
  rw [first,second] at diff
  contradiction

/-! Est.1.10 Est.2.21 Est.2.22 Est.2.23 Est.6.2 Est.12.1 Est.12.2 | bigtha bigthan mehuman biztha harbona abagtha zethar carkas teresh | Does the spelling Bagatha tell the reader which eunuch is meant?
The seven sent to Vasthi include Bigtha. The porter alongside Thares is Bigthan, also called Bagatha in the addition. Search by spelling can find both roles even though the two ordered lists are disjoint. -/
theorem bagatha (spelling : Talmud.Person → String)
    (a : spelling Catalog.bigtha = "Bagatha")
    (b : spelling Catalog.bigthan = "Bagatha") :
    let court := [Catalog.mehuman,Catalog.biztha,Catalog.harbona,Catalog.bigtha,Catalog.abagtha,Catalog.zethar,Catalog.carkas]
    let gate := [Catalog.bigthan,Catalog.teresh]
    court.filter gate.contains = [] ∧ spelling court[3] = spelling gate[0] ∧
    ¬ (∀ x y, spelling x = spelling y → x = y) := by
  exact ⟨by decide,a.trans b.symm,fun h => (by decide : Catalog.bigtha ≠ Catalog.bigthan) (h _ _ (a.trans b.symm))⟩

/-! Est.2.7 Est.2.15 Est.2.16 Est.2.17 Est.11.2 Est.16.1 Est.1.1 | esther abihail ahasuerus india cush artaxerxes-esther | Which two forms are explicitly assigned to the same person?
Douay supplies Edissa and Esther for the daughter of Abihail. The royal names Assuerus and Artaxerxes are retained under different keys. Their shared range from India to Ethiopia alone could never force two names to denote the same record. -/
theorem secondName (label : Talmud.Person → List String)
    (region : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (daughter : Talmud.Person → Talmud.Person → Prop)
    (given : label Catalog.esther = ["Edissa","Esther"])
    (home : daughter Catalog.esther Catalog.abihail)
    (first : region Catalog.ahasuerus = (Catalog.india,Catalog.cush))
    (second : region Catalog.«artaxerxes-esther» = (Catalog.india,Catalog.cush)) :
    daughter Catalog.esther Catalog.abihail ∧ "Edissa" ∈ label Catalog.esther ∧ "Esther" ∈ label Catalog.esther ∧
    ¬ (∀ x y, region x = region y → x = y) := by
  rw [given]
  exact ⟨home,by decide,by decide,fun h => (by decide : Catalog.ahasuerus ≠ Catalog.«artaxerxes-esther») (h _ _ (first.trans second.symm))⟩

end Bible.EstherSeals

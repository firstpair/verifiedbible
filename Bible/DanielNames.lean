import Bible.Catalog

namespace Bible.DanielNames

/-! Dan.9.1 Dan.5.31 Dan.11.1 Est.1.1 Est.1.2 | darius-h1867i ahasuerus-daniel chaldea media ahasuerus susa | What identifies the father of Darius the Mede in the directory?
Daniel calls the ruler of the Chaldeans a Mede and names his father Assuerus. Esther places a king of that name in Susan. Their common spelling cannot be a unique key for both profiles. The conclusion is about the index and leaves the historical question open. -/
theorem father (father : Talmud.Person → Talmud.Person)
    (rules seed seat : Talmud.Person → Catalog.Entry)
    (word : Talmud.Person → String)
    (line : father Catalog.«darius-h1867i» = Catalog.«ahasuerus-daniel»)
    (realm : rules Catalog.«darius-h1867i» = Catalog.chaldea)
    (origin : seed Catalog.«darius-h1867i» = Catalog.media)
    (court : seat Catalog.ahasuerus = Catalog.susa)
    (one : word Catalog.«ahasuerus-daniel» = "Assuerus")
    (two : word Catalog.ahasuerus = "Assuerus") :
    rules Catalog.«darius-h1867i» = Catalog.chaldea ∧ seed Catalog.«darius-h1867i» = Catalog.media ∧ seat Catalog.ahasuerus = Catalog.susa ∧
    word (father Catalog.«darius-h1867i») = word Catalog.ahasuerus ∧ father Catalog.«darius-h1867i» ≠ Catalog.ahasuerus ∧
    ¬ Function.Injective word := by
  rw [line]
  have ne : Catalog.«ahasuerus-daniel» ≠ Catalog.ahasuerus := by decide
  exact ⟨realm,origin,court,one.trans two.symm,ne,fun h => ne (h (one.trans two.symm))⟩

/-! Dan.13.51 Dan.13.52 Dan.13.53 Dan.13.54 Dan.13.55 Dan.13.56 Dan.13.57 Dan.13.58 Dan.13.59 Dan.13.60 Dan.13.61 | daniel canaan-h3667g judah israel | Do the names in Daniel’s rebuke decide the question about the tree?
He contrasts the seed of Chanaan with Juda and mentions the daughters of Israel. Keep this language of rebuke apart from the test of testimony. The two answers still disagree when every term used in that rebuke is held fixed. -/
theorem rebuke (address : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (mentions : Talmud.Person → Talmud.Person → Prop)
    (contrast : address Catalog.daniel Catalog.«canaan-h3667g» Catalog.judah)
    (past : mentions Catalog.daniel Catalog.israel)
    (answer : Nat → String)
    (one : answer 1 = "mastic")
    (two : answer 2 = "holm") :
    address Catalog.daniel Catalog.«canaan-h3667g» Catalog.judah ∧ mentions Catalog.daniel Catalog.israel ∧
    ¬ ∃ tree, answer 1 = tree ∧ answer 2 = tree := by
  rw [one,two]
  exact ⟨contrast,past,fun ⟨_,a,b⟩ => (by decide : "mastic" ≠ "holm") (a.trans b.symm)⟩

/-! Dan.3.91 Dan.3.92 Dan.3.93 Dan.3.12 Dan.3.88 | nebuchadnezzar hananiah mishael azariah | Does counting four figures in the furnace add another name to the summons?
The king sees four walking and calls the three by the names used at court. If all three belong to the company seen, an additional member must remain outside the summons. No name is assigned to that fourth figure. -/
theorem fourth (calls : Talmud.Person → List Talmud.Person)
    (spoken : calls Catalog.nebuchadnezzar = [Catalog.hananiah,Catalog.mishael,Catalog.azariah])
    (seen : List Talmud.Person)
    (four : seen.length = 4)
    (distinct : seen.Nodup) : ∃ p ∈ seen, p ∉ calls Catalog.nebuchadnezzar := by
  apply Classical.byContradiction
  intro no
  have sub : seen ⊆ calls Catalog.nebuchadnezzar := by
    intro p hp
    exact Classical.byContradiction fun h => no ⟨p,hp,h⟩
  have bound := List.Nodup.length_le_of_subset distinct sub
  rw [four,spoken] at bound
  contradiction

end Bible.DanielNames

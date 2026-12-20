import Bible.Catalog

namespace Bible.ChronicleParallels

/-! 2Ch.11.20 2Ch.13.1 2Ch.13.2 1Ki.15.1 1Ki.15.2 | abijah maacah-h4601k absalom uriel-h0222i gibeah-h1390g | Can both descriptions of Abia’s mother use a single father field?
The index links Maacha in the family of Roboam and Michaia in the royal notice. Kings agrees with the first account on Absalom. The second names Uriel of Gabaa. With one maternal key, one immediate father cannot represent both lines. The proof leaves the meaning of descent open. -/
theorem mother (mother household reign kings : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (a : mother Catalog.abijah = Catalog.«maacah-h4601k»)
    (b : household Catalog.«maacah-h4601k» = Catalog.absalom ∧ kings Catalog.«maacah-h4601k» = Catalog.absalom)
    (c : reign Catalog.«maacah-h4601k» = Catalog.«uriel-h0222i» ∧ home Catalog.«uriel-h0222i» = Catalog.«gibeah-h1390g») :
    let m := mother Catalog.abijah
    household m = kings m ∧ home (reign m) = Catalog.«gibeah-h1390g» ∧
    ¬ ∃ father : Talmud.Person → Talmud.Person, father m = household m ∧ father m = reign m := by
  dsimp only
  rw [a,b.1,b.2,c.1,c.2]
  exact ⟨rfl,rfl,fun ⟨_,x,y⟩ => (by decide : Catalog.absalom ≠ Catalog.«uriel-h0222i») (x.symm.trans y)⟩

/-! 2Ch.16.1 1Ki.15.33 1Ki.16.6 1Ki.16.7 1Ki.16.8 | baasha asa elah ramah | Can the building at Rama fit within Baasa’s reign on one continuous count of Asa’s years?
On an inclusive count, 24 years starting in year three end in year 26. Kings places Ela’s accession in year 26. The year 36 given in Chronicles for Baasa’s campaign lies ten years beyond this end. The computation assumes one origin for all three dates. -/
theorem ramah (start length : Talmud.Person → Nat)
    (year : Talmud.Person → Talmud.Person → Nat)
    (works : Talmud.Person → Catalog.Entry → Nat)
    (lengths : start Catalog.baasha = 3 ∧ length Catalog.baasha = 24)
    (ela : year Catalog.asa Catalog.elah = 26)
    (wall : works Catalog.baasha Catalog.ramah = 36) :
    let lastYear := start Catalog.baasha + length Catalog.baasha - 1
    lastYear = year Catalog.asa Catalog.elah ∧ works Catalog.baasha Catalog.ramah = lastYear + 10 ∧
    ¬ (start Catalog.baasha ≤ works Catalog.baasha Catalog.ramah ∧ works Catalog.baasha Catalog.ramah ≤ lastYear) := by
  rw [lengths.1,lengths.2,ela,wall]
  decide

/-! 2Ch.14.2 2Ch.14.3 2Ch.14.4 2Ch.14.5 2Ch.15.17 2Ch.17.1 2Ch.17.6 2Ch.20.31 2Ch.20.32 2Ch.20.33 | asa judah jehoshaphat | Does removal in a reform imply that no high place remains later?
Asa and Josaphat each receive a notice of removal and a later qualification. In a reading where some were removed and some remained, a witness to what remained rules out complete removal. The argument need not identify a surviving site with a removed one. -/
theorem highPlaces (reform : Talmud.Person → Talmud.Person → Prop)
    (remains : Talmud.Person → Nat → Prop)
    (early : reform Catalog.asa Catalog.judah ∧ reform Catalog.jehoshaphat Catalog.judah)
    (later : (∃ site, remains Catalog.asa site) ∧ (∃ site, remains Catalog.jehoshaphat site)) :
    ∀ king ∈ [Catalog.asa,Catalog.jehoshaphat],
      reform king Catalog.judah ∧ ¬ (∀ site, ¬ remains king site) := by
  intro king h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · obtain ⟨s,hs⟩ := later.1
    exact ⟨early.1,fun n => n s hs⟩
  · obtain ⟨s,hs⟩ := later.2
    exact ⟨early.2,fun n => n s hs⟩

/-! 2Ch.21.5 2Ch.21.20 2Ch.22.1 2Ch.22.2 2Ki.8.25 2Ki.8.26 | ahaziah jehoram athaliah | What happens if both accession ages are read as the son’s age in the same year?
Joram begins at 32 and reigns eight years. Adding the figures gives 40. At immediate succession the 42 of Douay and Hebrew Chronicles would put Ochozias two years above that figure. Kings and Russian Chronicles give 22, eighteen years below it. Both accounts name Athalia as mother. -/
theorem ages (father mother : Talmud.Person → Talmud.Person)
    (start duration douay hebrew russian kings : Talmud.Person → Nat)
    (a : father Catalog.ahaziah = Catalog.jehoram ∧ mother Catalog.ahaziah = Catalog.athaliah)
    (b : start Catalog.jehoram = 32 ∧ duration Catalog.jehoram = 8)
    (c : douay Catalog.ahaziah = 42 ∧ hebrew Catalog.ahaziah = 42)
    (d : russian Catalog.ahaziah = 22 ∧ kings Catalog.ahaziah = 22) :
    let f := father Catalog.ahaziah
    let endAge := start f + duration f
    mother Catalog.ahaziah ≠ f ∧ endAge = 40 ∧ douay Catalog.ahaziah = hebrew Catalog.ahaziah ∧
    russian Catalog.ahaziah = kings Catalog.ahaziah ∧ endAge + 2 = douay Catalog.ahaziah ∧
    kings Catalog.ahaziah + 18 = endAge ∧ ¬ douay Catalog.ahaziah < endAge := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  decide

/-! 2Ch.29.1 2Ch.31.12 2Ch.31.13 2Ch.33.1 2Ch.33.21 2Ch.35.9 2Ch.35.19 | conaniah hezekiah conaniah-josiah josiah manasseh-h4519h amon | How far apart can the two notices of Chonenias stand on a simple regnal count?
The first steward serves under Ezechias. The other gives for the Passover in year eighteen of Josias. Allowing the first notice anywhere in the 29 years of Ezechias and concatenating the reigns gives a gap from 75 through 103 year numbers. The index distinguishes the men. This bound leaves the first year unspecified. -/
theorem stewards (served : Talmud.Person → Talmud.Person)
    (year length : Talmud.Person → Nat)
    (a : served Catalog.conaniah = Catalog.hezekiah ∧ served Catalog.«conaniah-josiah» = Catalog.josiah)
    (b : length Catalog.hezekiah = 29 ∧ length Catalog.«manasseh-h4519h» = 55 ∧ length Catalog.amon = 2)
    (c : 1 ≤ year Catalog.conaniah ∧ year Catalog.conaniah ≤ length Catalog.hezekiah)
    (d : year Catalog.«conaniah-josiah» = 18) :
    let gap := length Catalog.hezekiah - year Catalog.conaniah + length Catalog.«manasseh-h4519h» + length Catalog.amon + year Catalog.«conaniah-josiah»
    served Catalog.conaniah ≠ served Catalog.«conaniah-josiah» ∧ 75 ≤ gap ∧ gap ≤ 103 := by
  rw [a.1,a.2,b.1,b.2.1,b.2.2,d]
  refine ⟨by decide,?_⟩
  omega

/-! 2Ch.36.22 2Ch.36.23 Ezr.1.1 Ezr.1.2 Ezr.1.3 Ezr.1.4 | persia cyrus jeremiah jerusalem judah | What connects the closing decree to the opening of Esdras?
Both notices set the charge in the first year of Cyrus of Persia, cite Jeremias and locate the building in Jerusalem of Juda. Esdras adds provisions for the survivors’ journey. Equality here compares those shared details and leaves the longer wording intact. -/
theorem proclamation (king : Catalog.Entry → Talmud.Person)
    (closing opening : Talmud.Person → Nat × Talmud.Person × Catalog.Entry × Talmud.Person)
    (support : Catalog.Entry → List String)
    (persia : king Catalog.persia = Catalog.cyrus)
    (last : closing Catalog.cyrus = (1,Catalog.jeremiah,Catalog.jerusalem,Catalog.judah))
    (first : opening Catalog.cyrus = (1,Catalog.jeremiah,Catalog.jerusalem,Catalog.judah))
    (gifts : support Catalog.jerusalem = ["silver","gold","goods","cattle"]) :
    let k := king Catalog.persia
    closing k = opening k ∧ (support (closing k).2.2.1).length = 4 ∧
    (support (opening k).2.2.1).Nodup := by
  dsimp only
  rw [persia,last,first]
  dsimp only
  rw [gifts]
  decide

end Bible.ChronicleParallels

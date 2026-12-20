import Bible.Catalog

namespace Bible.HouseOfEli

/-! 1Sa.1.1 1Sa.1.2 1Sa.1.3 | elkanah jeroham elihu-h0453g tohu zuph ramatha-samuel ephraim ephraim-mount shiloh hophni phinehas-h6372h eli | How far back does the opening genealogy go?
The four father links from Elcana end at Suph. Mount Ephraim, Ramathaimsophim and Silo locate the home and the journey. The priests at the destination belong to Heli’s house. -/
theorem lineOfElkanah (father : Talmud.Person → Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (hill : Talmud.Person → Catalog.Entry)
    (journey : Catalog.Entry → Catalog.Entry)
    (officiate : Catalog.Entry → List Talmud.Person)
    (line : father Catalog.elkanah = Catalog.jeroham ∧ father Catalog.jeroham = Catalog.«elihu-h0453g» ∧ father Catalog.«elihu-h0453g» = Catalog.tohu ∧ father Catalog.tohu = Catalog.zuph)
    (home : town Catalog.elkanah = Catalog.«ramatha-samuel»)
    (region : hill Catalog.ephraim = Catalog.«ephraim-mount»)
    (trip : journey Catalog.«ramatha-samuel» = Catalog.shiloh)
    (priests : officiate Catalog.shiloh = [Catalog.hophni,Catalog.«phinehas-h6372h»])
    (family : father Catalog.hophni = Catalog.eli ∧ father Catalog.«phinehas-h6372h» = Catalog.eli) :
    father (father (father (father Catalog.elkanah))) = Catalog.zuph ∧ town Catalog.elkanah ≠ hill Catalog.ephraim ∧ (officiate (journey (town Catalog.elkanah))).map father = [Catalog.eli,Catalog.eli] := by
  rw [line.1,line.2.1,line.2.2.1,line.2.2.2,home,region,trip,priests]
  exact ⟨rfl,by decide,by simp [family.1,family.2]⟩

/-! 1Sa.1.7 1Sa.1.8 1Sa.1.9 1Sa.1.10 1Sa.1.18 1Sa.2.1 1Sa.2.2 | hannah | What has changed between Anna’s tears and her prayer of thanksgiving?
At the earlier meal Anna weeps and will not eat. The first words of the song speak of joy. The two descriptions cannot describe an unchanging disposition on this reading. -/
theorem voice (joy : Talmud.Person → Nat → Prop)
    (meal song : Nat)
    (tears : ¬joy Catalog.hannah meal)
    (prayer : joy Catalog.hannah song) :
    meal ≠ song ∧ ¬∀ a b, joy Catalog.hannah a ↔ joy Catalog.hannah b := by
  exact ⟨fun h => tears (h.symm ▸ prayer),fun h => tears ((h song meal).mp prayer)⟩

/-! 1Sa.1.3 1Sa.2.22 1Sa.2.23 1Sa.2.24 1Sa.2.25 1Sa.2.26 | eli israel hophni phinehas-h6372h samuel | Do the sons’ refusal and Samuel’s growth describe one response?
Heli hears the report from Israel. His sons refuse correction while the account reports Samuel growing in favour. The two sons’ refusal does not amount to a report about Samuel. -/
theorem hearing (report : Talmud.Person → Talmud.Person → Prop)
    (sons : Talmud.Person → List Talmud.Person)
    (heeds grows : Talmud.Person → Prop)
    (heard : report Catalog.eli Catalog.israel)
    (children : sons Catalog.eli = [Catalog.hophni,Catalog.«phinehas-h6372h»])
    (refusal : ∀ p ∈ sons Catalog.eli, ¬heeds p)
    (favour : grows Catalog.samuel) :
    report Catalog.eli Catalog.israel ∧ ¬heeds Catalog.hophni ∧ ¬heeds Catalog.«phinehas-h6372h» ∧ ∃ p, grows p ∧ p ∉ sons Catalog.eli := by
  rw [children] at refusal ⊢
  exact ⟨heard,refusal _ (by decide),refusal _ (by decide),_,favour,by decide⟩

/-! 1Sa.2.27 1Sa.2.28 1Sa.2.29 1Sa.2.30 | eli egypt pharaoh israel | Does the original choice of a house guarantee its continuing honour?
The speech recalls the house in Egypt under Pharao and its choice from Israel. The rebuke supplies a case where that choice and the present loss of honour stand together. -/
theorem honour (under : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (chosen : Talmud.Person → Talmud.Person → Prop)
    (despises honoured : Talmud.Person → Prop)
    (past : under Catalog.eli Catalog.egypt Catalog.pharaoh)
    (office : chosen Catalog.eli Catalog.israel)
    (rebuke : despises Catalog.eli)
    (judgment : ∀ p, despises p → ¬honoured p) :
    ∃ house, under house Catalog.egypt Catalog.pharaoh ∧ chosen house Catalog.israel ∧ ¬honoured house := by
  exact ⟨_,past,office,judgment _ rebuke⟩

/-! 1Sa.2.34 1Sa.4.10 1Sa.4.11 1Sa.4.15 1Sa.4.16 1Sa.4.17 1Sa.4.18 | hophni israel philistia phinehas-h6372h eli | How does the messenger’s report bear on the earlier sign?
Israel has fled before the Philistines. The messenger reports both Ophni and Phinees dead in the same battle, meeting the two parts of the sign. Heli falls at the mention of the ark. His recorded age exceeds the length of his judgeship by fifty-eight years. -/
theorem news (defeat : Talmud.Person → Catalog.Entry → Nat)
    (day : Talmud.Person → Nat)
    (first : day Catalog.hophni = defeat Catalog.israel Catalog.philistia)
    (second : day Catalog.«phinehas-h6372h» = defeat Catalog.israel Catalog.philistia)
    (age judges : Talmud.Person → Nat)
    (old : age Catalog.eli = 98)
    (term : judges Catalog.eli = 40) :
    day Catalog.hophni = day Catalog.«phinehas-h6372h» ∧ age Catalog.eli - judges Catalog.eli = 58 := by
  exact ⟨first.trans second.symm,by omega⟩

end Bible.HouseOfEli

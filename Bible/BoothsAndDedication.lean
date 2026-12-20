import Bible.Catalog
import VerifiedTalmud.SeventhMonthIngathering
import VerifiedTalmud.WasteOfFloorAndWinepress

namespace Bible.BoothsAndDedication

/-! Lev.23.34 Lev.23.39 Lev.23.42 Lev.23.43 Deu.16.13 1Ma.10.21 | booths-festival abib | How does the seventh month of the feast of booths locate the first month?
The feast begins on the fifteenth in the seventh month, after ingathering. The dwelling in booths recalls the departure from Egypt. The same month is given when Jonathan puts on the vestment. The Talmud’s count back through six preceding months fixes the first month of the sequence. -/
theorem season (month : Catalog.Entry → Nat)
    (autumn : month Catalog.«booths-festival» = 7) :
    month Catalog.abib + 6 = month Catalog.«booths-festival» ↔ month Catalog.abib = 1 := by
  constructor
  · exact (Talmud.SeventhMonthIngathering.consequence _ _).2 autumn
  · intro h
    omega

/-! Deu.16.13 Neh.8.14 Neh.8.15 Neh.8.16 Neh.8.17 | booths-festival | Does the reference to the floor and winepress by itself authorize roofing with their food products?
Nehemiah names branches to be gathered. In the discussion of Deuteronomy, waste of the threshing floor or winepress that cannot contract impurity qualifies. A product classified as food rather than waste is excluded even if its susceptibility is left open. -/
theorem materials (waste susceptible : Catalog.Entry → Bool) :
    Talmud.WasteOfFloorAndWinepress.fitRoofing (waste Catalog.«booths-festival») (susceptible Catalog.«booths-festival») = true ↔
      waste Catalog.«booths-festival» = true ∧ susceptible Catalog.«booths-festival» = false := by
  obtain ⟨fit,unfit⟩ := (Talmud.WasteOfFloorAndWinepress.textualCase (susceptible Catalog.«booths-festival»)).2
  cases waste Catalog.«booths-festival»
  · rw [unfit]
    simp
  · cases susceptible Catalog.«booths-festival»
    · rw [fit]
      decide
    · decide

/-! Deu.31.10 Ezr.3.4 Neh.8.14 Neh.8.16 Neh.8.17 Neh.8.18 Hos.12.9 | booths-festival | What distinguishes the seven days in booths from the assembly that follows?
Moses associates the reading at the release with the feast. Ezra mentions the daily offering. Nehemiah locates booths even at the water gate and reports daily reading for the seven days followed by an eighth-day assembly. Osee uses the dwelling in booths in a promise. The count below concerns Nehemiah’s sequence. -/
theorem reading (first last : Catalog.Entry → Nat)
    (duration : last Catalog.«booths-festival» = first Catalog.«booths-festival» + 6) :
    let assembly := last Catalog.«booths-festival» + 1
    assembly = first Catalog.«booths-festival» + 7 ∧
      ∀ d, first Catalog.«booths-festival» ≤ d ∧ d < assembly ↔
        ∃ i : Nat, i < 7 ∧ d = first Catalog.«booths-festival» + i := by
  dsimp only
  refine ⟨by omega,fun d => ?_⟩
  constructor
  · intro h
    exact ⟨d - first Catalog.«booths-festival»,by omega,by omega⟩
  · rintro ⟨i,hi,hd⟩
    omega

/-! Zec.14.16 Zec.14.17 Zec.14.18 Zec.14.19 | booths-festival | What does the threatened loss of rain imply for a family that does receive rain?
The survivors are to go up annually for the feast. The warning denies rain to the family that does not go up. Egypt is mentioned again in the warning of a plague. For a family subject to the rain rule the contrapositive gives attendance. It gives no assurance of rain simply from attendance. -/
theorem rain (go : Catalog.Entry → Catalog.Entry → Prop)
    (rain : Catalog.Entry → Prop)
    (warning : ∀ family, ¬ go family Catalog.«booths-festival» → ¬ rain family) :
    ∀ family, rain family → go family Catalog.«booths-festival» := by
  intro f h
  exact Classical.byContradiction fun no => warning f no h

/-! 1Ma.4.52 1Ma.4.56 1Ma.4.59 2Ma.1.9 2Ma.1.18 2Ma.2.20 2Ma.10.5 2Ma.10.6 2Ma.10.8 | booths-festival dedication-festival scenopegia | Does celebrating after the manner of Tabernacles require the same date or duration?
The letter calls for Scenopegia in Casleu. The accounts of purification give the twenty-fifth day of the ninth month and eight days kept annually. The ordinary seven days of booths begin on the fifteenth of the seventh month. The comparison of manner leaves three distinct numerical differences. -/
theorem casleu (month day length : Catalog.Entry → Nat)
    (booths : (month Catalog.«booths-festival»,day Catalog.«booths-festival»,length Catalog.«booths-festival») = (7,15,7))
    (altar : (month Catalog.«dedication-festival»,day Catalog.«dedication-festival»,length Catalog.«dedication-festival») = (9,25,8))
    (letter : month Catalog.scenopegia = month Catalog.«dedication-festival») :
    month Catalog.scenopegia = month Catalog.«booths-festival» + 2 ∧
      day Catalog.«dedication-festival» = day Catalog.«booths-festival» + 10 ∧
      length Catalog.«dedication-festival» = length Catalog.«booths-festival» + 1 := by
  simp only [Prod.mk.injEq] at booths altar
  omega

/-! Jhn.7.2 Jhn.7.37 Jhn.10.22 | booths-festival dedication-festival | Can the invitation to drink on the last day be transferred to the winter feast from John’s time notices alone?
John introduces Tabernacles and places the invitation on the last great day of that feast. The winter notice names the dedication at Jerusalem. A record assigning the invitation only to the former and winter only to the latter satisfies the two statements. -/
theorem drink :
    ∃ invitation winter : Catalog.Entry → Prop, invitation Catalog.«booths-festival» ∧
      winter Catalog.«dedication-festival» ∧ ¬ invitation Catalog.«dedication-festival» := by
  exact ⟨fun k => k = Catalog.«booths-festival»,fun k => k = Catalog.«dedication-festival»,rfl,rfl,by decide⟩

/-! 2Ma.6.6 2Ma.6.7 | bacchus | Does wearing the ivy wreath in the procession establish willingness to honour Bacchus?
The narrative places the suppression of sabbaths beside the compulsory rites. Compulsion can account for the outward act even when consent is absent. The model supplies a participant for whom the outward sign cannot imply consent. -/
theorem constraint (compelled wears consents : Catalog.Entry → Prop)
    (orders : compelled Catalog.bacchus)
    (practice : compelled Catalog.bacchus → wears Catalog.bacchus)
    (refusal : ¬ consents Catalog.bacchus) :
    wears Catalog.bacchus ∧ ¬ (wears Catalog.bacchus → consents Catalog.bacchus) := by
  exact ⟨practice orders,fun h => refusal (h (practice orders))⟩

/-! 2Ma.11.21 2Ma.11.30 2Ma.11.33 2Ma.11.38 | xanthicus dioscorus | What time remains on the safe conduct at the end of the two letters dated in Xanthicus?
Both letters close on day fifteen of the same month and year. Safe conduct extends to the thirtieth. That is a difference of fifteen dates, or sixteen dates counting both endpoints. The other letter uses Dioscorus and cannot be compared by day number alone. -/
theorem letters :
    let royal := (148,Catalog.xanthicus,15)
    let roman := (148,Catalog.xanthicus,15)
    let first := (148,Catalog.dioscorus,24)
    let deadline := (148,Catalog.xanthicus,30)
    royal = roman ∧ first.2.1 ≠ deadline.2.1 ∧ royal.2.1 = deadline.2.1 ∧
      deadline.2.2 - royal.2.2 = 15 ∧ deadline.2.2 + 1 - roman.2.2 = 16 := by
  decide

end Bible.BoothsAndDedication

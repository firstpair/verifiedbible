import Bible.Catalog

namespace Bible.TobiasRoutes

/-! Tob.1.1 Tob.1.2 Mat.1.4 Luk.3.32 | naasson-tob nahshon galilee sephet assyria shalmaneser | Does one English spelling identify the person in both genealogies and the landmark in Galilee?
Tobias locates Nephtali above Naasson with Sephet to the right. The same spelling occurs in the genealogies for the ancestor between Aminadab and Salmon. The text needs a reference to select the appropriate key. -/
theorem naasson (word : Sum Talmud.Person Catalog.Entry → String)
    (geography : word (.inr Catalog.«naasson-tob») = "Naasson")
    (line : word (.inl Catalog.nahshon) = "Naasson")
    (landmarks : Catalog.Entry → List Catalog.Entry)
    (route : landmarks Catalog.galilee = [Catalog.«naasson-tob»,Catalog.sephet])
    (king : Catalog.Entry → Talmud.Person)
    (exile : king Catalog.assyria = Catalog.shalmaneser) :
    Catalog.sephet ∈ landmarks Catalog.galilee ∧ Catalog.«naasson-tob» ≠ Catalog.sephet ∧ king Catalog.assyria = Catalog.shalmaneser ∧
    ¬ Function.Injective word := by
  rw [route]
  refine ⟨by decide,by decide,exile,?_⟩
  intro unique
  have impossible := unique (geography.trans line.symm)
  contradiction

/-! Tob.1.16 Tob.1.17 Tob.3.7 Tob.4.21 Tob.5.7 Tob.5.8 Tob.5.14 Tob.6.6 Tob.9.3 Tob.9.6 | rages-media media ecbatana tobias-elder gabelus-tob sara-raguel raphael | Which references to Media concern the same city before and after the Tigris episode?
The loan, the report about Sara, the guide’s description and the collection all name Rages in Media. The mountain in the guide’s description is Ecbatana. Sharing a region does not make the lender, recipient and traveller the same person. -/
theorem rages (region mountain : Catalog.Entry → Catalog.Entry)
    (loan home collection : Talmud.Person → Catalog.Entry)
    (country : region Catalog.«rages-media» = Catalog.media)
    (height : mountain Catalog.«rages-media» = Catalog.ecbatana)
    (given : loan Catalog.«tobias-elder» = Catalog.«rages-media»)
    (recipient : home Catalog.«gabelus-tob» = Catalog.«rages-media»)
    (daughter : home Catalog.«sara-raguel» = Catalog.«rages-media»)
    (paid : collection Catalog.raphael = Catalog.«rages-media») :
    loan Catalog.«tobias-elder» = collection Catalog.raphael ∧ home Catalog.«sara-raguel» = home Catalog.«gabelus-tob» ∧
    region (collection Catalog.raphael) = Catalog.media ∧ mountain (home Catalog.«gabelus-tob») = Catalog.ecbatana ∧
    [Catalog.«tobias-elder»,Catalog.«gabelus-tob»,Catalog.raphael].Nodup := by
  rw [given,paid,recipient,daughter,height,country]
  decide

/-! Tob.5.17 Tob.5.18 Tob.6.7 Tob.9.1 Tob.12.14 Tob.12.15 | raphael ananias-tob | What does knowing the guide’s chosen name tell us about the answer to the father?
The guide calls himself Azarias son of Ananias. Later he identifies himself as Raphael. One speaker supplies both descriptions. The earlier answer records a claimed family connection. -/
theorem guise (heard : Nat → Talmud.Person)
    (callsFather : Talmud.Person → Talmud.Person)
    (called : Talmud.Person → String)
    (earlier : heard 5 = Catalog.raphael)
    (later : heard 12 = Catalog.raphael)
    (answer : called (heard 5) = "Azarias")
    (claim : callsFather (heard 5) = Catalog.«ananias-tob») :
    heard 5 = heard 12 ∧ called Catalog.raphael = "Azarias" ∧ callsFather (heard 12) = Catalog.«ananias-tob» := by
  rw [earlier] at claim answer
  rw [earlier,later]
  exact ⟨rfl,answer,claim⟩

/-! Tob.5.7 Tob.5.8 Tob.6.1 Tob.11.1 Tob.11.2 Tob.11.3 Tob.11.4 Tob.11.5 Tob.11.6 Tob.11.18 Jdt.5.9 | haran egypt charan-tob nineveh raphael tobias-younger sara-raguel | Does the name Charan tell which journey is being described?
One account names Charan before the descent into Egypt. On the family’s way back to Ninive the stop called Charan on day eleven is where Raphael and Tobias decide to go ahead. The two descriptions have separate entries without a claim about the sites’ geographic identity. -/
theorem twoStops (fromStop : Catalog.Entry → Catalog.Entry)
    (early : fromStop Catalog.haran = Catalog.egypt)
    (returning : fromStop Catalog.«charan-tob» = Catalog.nineveh)
    (advance : Catalog.Entry → List Talmud.Person)
    (companions : advance Catalog.«charan-tob» = [Catalog.raphael,Catalog.«tobias-younger»]) :
    fromStop Catalog.haran ≠ fromStop Catalog.«charan-tob» ∧ Catalog.«tobias-younger» ∈ advance Catalog.«charan-tob» ∧
    Catalog.«sara-raguel» ∉ advance Catalog.«charan-tob» := by
  rw [early,returning,companions]
  decide

end Bible.TobiasRoutes

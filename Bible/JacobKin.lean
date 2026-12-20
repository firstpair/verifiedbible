import Bible.Catalog
import VerifiedTalmud.ObstructionsOfTheHouseOfAbimelech
import VerifiedTalmud.EsauAndIshmaelInAbrahamsLifetime
import VerifiedTalmud.RachelWarnsJacobOfTheDeceiver

namespace Bible.JacobKin

open Talmud

/-! Gen.20.7 Gen.20.14 Gen.20.17 Gen.20.18 | abraham abimelech-h0040g sarah | Does the difference in the counts for Abimelech’s house survive the change of opinion?
Abraham prays for Abimelech and the account connects the condition of his household with Sara. In the first and last enumerations in Bava Kamma the count for a woman exceeds the count for a man by the same amount. Compare the differences without applying these counts to Sara. -/
theorem restored (prays : Talmud.Person → Talmud.Person → Prop)
    (cause : Talmud.Person → Talmud.Person)
    (prayer : prays Catalog.abraham Catalog.«abimelech-h0040g»)
    (occasion : cause Catalog.«abimelech-h0040g» = Catalog.sarah)
    (n : Nat) :
    prays Catalog.abraham Catalog.«abimelech-h0040g» ∧ cause Catalog.«abimelech-h0040g» = Catalog.sarah ∧
    n = ObstructionsOfTheHouseOfAbimelech.closures 0 true - ObstructionsOfTheHouseOfAbimelech.closures 0 false ↔
    n = ObstructionsOfTheHouseOfAbimelech.closures 2 true - ObstructionsOfTheHouseOfAbimelech.closures 2 false := by
  obtain ⟨a,b⟩ := ObstructionsOfTheHouseOfAbimelech.textualCase.2
  obtain ⟨c,d,_⟩ := ObstructionsOfTheHouseOfAbimelech.consequence.2
  rw [a,b,c,d]
  exact ⟨fun h => h.2.2,fun h => ⟨prayer,occasion,h⟩⟩

/-! Gen.25.7 Gen.25.8 Gen.25.9 Gen.25.27 Gen.25.28 Gen.25.29 Gen.25.30 | abraham israel esau ishmael | Which two lives does the discussion of Abraham’s last day compare?
Bava Batra connects Esau’s return to Jacob’s pottage with the death of Abraham. It speaks of Esau’s conduct and Ismael’s repentance during Abraham’s life. With the same four people as the Bible register, the two tests agree exactly when the two supplied conditions agree. -/
theorem inHisDays (e i : Bool) :
    EsauAndIshmaelInAbrahamsLifetime.inPassage Catalog.abraham = true ∧
    EsauAndIshmaelInAbrahamsLifetime.inPassage Catalog.israel = true ∧
    EsauAndIshmaelInAbrahamsLifetime.blessedInLife Catalog.esau e = EsauAndIshmaelInAbrahamsLifetime.blessedInLife Catalog.ishmael i ↔ e = i := by
  obtain ⟨⟨_,_,a,j,_⟩,et,ef⟩ := EsauAndIshmaelInAbrahamsLifetime.textualCase
  obtain ⟨it,off⟩ := EsauAndIshmaelInAbrahamsLifetime.consequence.2
  change EsauAndIshmaelInAbrahamsLifetime.inPassage Talmud.Catalog.abraham = true ∧ EsauAndIshmaelInAbrahamsLifetime.inPassage Talmud.Catalog.jacob = true ∧ EsauAndIshmaelInAbrahamsLifetime.blessedInLife Talmud.Catalog.esau e = EsauAndIshmaelInAbrahamsLifetime.blessedInLife Talmud.Catalog.ishmael i ↔ e = i
  cases e <;> cases i <;> simp [a,j,et,ef,it,off]

/-! Gen.28.5 Gen.29.10 Gen.29.11 Gen.29.12 Gen.29.16 Gen.29.17 Gen.29.18 Gen.29.19 Gen.29.25 Gen.29.26 | rachel leah israel rebekah | Which way does the relationship through Rebecca run in Rachel’s warning?
The discussion of Jacob’s words to Rachel identifies him through Rebecca, the sister of Rachel’s father. The imported test is directional. The local rule against marrying the younger first singles out Rachel when Lia remains unmarried. -/
theorem aunt (younger : Talmud.Person → Talmud.Person → Bool)
    (order : younger Catalog.rachel Catalog.leah = true)
    (olderUnmarried : Bool) :
    RachelWarnsJacobOfTheDeceiver.inPassage Catalog.rachel = true ∧
    RachelWarnsJacobOfTheDeceiver.nephewVia Catalog.israel Catalog.rebekah = true ∧
    RachelWarnsJacobOfTheDeceiver.nephewVia Catalog.rebekah Catalog.israel = false ∧
    RachelWarnsJacobOfTheDeceiver.mayMarry (younger Catalog.rachel Catalog.leah) olderUnmarried = false ↔ olderUnmarried = true := by
  obtain ⟨⟨_,r,_,_⟩,j,f⟩ := RachelWarnsJacobOfTheDeceiver.textualCase
  have rule := (RachelWarnsJacobOfTheDeceiver.consequence true olderUnmarried).2
  rw [order]
  exact ⟨fun h => (rule.mp h.2.2.2).2,fun h => ⟨r,j,f,rule.mpr ⟨rfl,h⟩⟩⟩

end Bible.JacobKin

import Bible.Catalog
import VerifiedTalmud.MolekhRequiresHandingOverAndPassing
import VerifiedTalmud.MolekhDilemmasOfRavAshi
import VerifiedTalmud.LinenStallsAndPeor
import VerifiedTalmud.WineLikeOfferingOfferingLikeTheDead
import VerifiedTalmud.ThreeThingsNotCommanded

namespace Bible.NamedOfferings

/-! Lev.18.21 Lev.20.2 Lev.20.3 | molech | What must be missing for the two-act test associated with Moloch to fail?
The discussion distinguishes handing over to the priests from passing through. If handing over has occurred, failure of this particular test is equivalent to absence of the second act. -/
theorem twoActs (handed passed : Catalog.Entry → Bool)
    (first : handed Catalog.molech = true) :
    Talmud.MolekhRequiresHandingOverAndPassing.molekhLiable (handed Catalog.molech) (passed Catalog.molech) = false ↔
    passed Catalog.molech = false := by
  rw [(Talmud.MolekhRequiresHandingOverAndPassing.consequence _ _).2,first]
  simp

/-! Lev.20.3 Lev.20.4 Lev.20.5 | molech | Which two distinctions can be kept when reading the warning about relatives?
The passage also speaks of those who consent. Rav Ashi’s model of descendants distinguishes a child from a grandchild. Combining its negative case with the consent question keeps the two grounds separate. -/
theorem generations (child grandchild : Catalog.Entry → Bool)
    (assents : Bool) :
    (Talmud.MolekhDilemmasOfRavAshi.liableMolekh (child Catalog.molech) (grandchild Catalog.molech) = false ∧
      assents = false) ↔ child Catalog.molech = false ∧ grandchild Catalog.molech = false ∧ assents = false := by
  rw [(Talmud.MolekhDilemmasOfRavAshi.consequence _ _).2,and_assoc]

/-! Num.25.3 Num.25.5 Deu.4.3 Jos.22.17 Hos.9.10 | baal | What condition does the linen-stall story add to the worship remembered at Peor?
Numbers describes the initiation. Moses and the delegation in Joshua recall it, and Hosea compares the ancestors to early fruit before their turn to Beelphegor. In the stall narrative, given worship, the second condition for release is denial of the Torah. -/
theorem peor (worship : Catalog.Entry → Bool)
    (initiated : worship Catalog.baal = true)
    (denial : Bool) :
    Talmud.LinenStallsAndPeor.released (worship Catalog.baal) denial = true ↔ denial = true := by
  rw [(Talmud.LinenStallsAndPeor.consequence _ _).2,initiated]
  simp

/-! Psa.105.28 Hos.9.10 | baal | Why do the two comparisons with offerings at Peor suffice independently in the discussion?
The psalm calls the offerings sacrifices of the dead. Applying the two comparisons in the discussion to the indexed rite yields the same restriction whether one or both comparisons hold. -/
theorem sacrifice (offering dead : Catalog.Entry → Bool) :
    Talmud.WineLikeOfferingOfferingLikeTheDead.forbiddenBenefit (offering Catalog.baal) (dead Catalog.baal) = true ↔
    offering Catalog.baal = true ∨ dead Catalog.baal = true := by
  constructor
  · simp [Talmud.WineLikeOfferingOfferingLikeTheDead.forbiddenBenefit]
  · rintro (h | h)
    · rw [h]
      exact (Talmud.WineLikeOfferingOfferingLikeTheDead.textualCase _).2
    · rw [h]
      exact (Talmud.WineLikeOfferingOfferingLikeTheDead.consequence _).2

/-! Jer.19.5 Jer.32.35 | baal molech jephthah isaac | What distinguishes the three denials in the passage about the high places from the names of the sites and rites?
The high places are called those of Baal. The later account speaks of dedication to Moloch. The discussion distinguishes three negative clauses in the earlier passage and relates the last two to Jephthah and Isaac. The number counts clauses. -/
theorem threeClauses (site rite : Catalog.Entry)
    (high : site = Catalog.baal)
    (dedication : rite = Catalog.molech)
    (n : Nat) :
    n = 3 ↔ site ≠ rite ∧ Talmud.ThreeThingsNotCommanded.clauses.length = n ∧
    Talmud.ThreeThingsNotCommanded.clauseAbout 2 = some Catalog.jephthah ∧
    Talmud.ThreeThingsNotCommanded.clauseAbout 3 = some Catalog.isaac := by
  have size := Talmud.ThreeThingsNotCommanded.consequence.2
  rw [high,dedication]
  exact ⟨fun h => ⟨by decide,size.trans h.symm,Talmud.ThreeThingsNotCommanded.textualCase.2⟩,
    fun h => h.2.1.symm.trans size⟩

end Bible.NamedOfferings

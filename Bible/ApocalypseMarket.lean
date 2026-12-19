import Bible.Catalog
import Bible.Apocalypse
import Bible.Markets

namespace Bible.ApocalypseMarket

/-! Rev.18.1 Rev.18.2 Rev.18.3 Rev.18.9 Rev.18.10 Rev.18.11 | kings-babylon merchants-babylon babylon mariners-babylon | Which two groups named in the explanation of Babylon's fall reappear as mourners?
The first explanation mentions the kings of the earth and the merchants made rich. The kings return first in the lament and the merchants follow. The seafaring group then adds a third voice without replacing either group. -/
theorem traders (dealsWith laments : Catalog.Entry → Catalog.Entry → Prop)
    (initial : ∀ g ∈ [Catalog.«kings-babylon»,Catalog.«merchants-babylon»], dealsWith g Catalog.babylon)
    (later : ∀ g ∈ [Catalog.«kings-babylon»,Catalog.«merchants-babylon»,Catalog.«mariners-babylon»], laments g Catalog.babylon) :
    ∀ g ∈ [Catalog.«kings-babylon»,Catalog.«merchants-babylon»], dealsWith g Catalog.babylon ∧ laments g Catalog.babylon := by
  intro g h
  refine ⟨initial _ h,later _ ?_⟩
  simp only [List.mem_cons,List.not_mem_nil] at h ⊢
  grind

/-! Rev.18.4 Rev.18.5 |  | How are the two purposes of leaving distinguished?
The voice calls people out to avoid sharing sins and receiving plagues. If either consequence occurs, the conjunction of the stated aims has failed. Stating the purpose of the call does not itself assert that everyone addressed left the city. -/
theorem departure (shares receives : Prop) : ¬ (¬ shares ∧ ¬ receives) ↔ shares ∨ receives := by
  grind

/-! Rev.18.6 Rev.18.7 Rev.18.8 |  | In the comparison with the cup, what amount is added by doubling?
Take the amount mixed for others as the measure. A double measure returned exceeds the original by exactly that original amount. The claim about never seeing sorrow then meets the separate announcement of mourning in a single day. -/
theorem double (given returned : Nat)
    (measure : returned = 2 * given) :
    returned - given = given ∧ (returned > given ↔ given > 0) := by
  omega

/-! Rev.18.7 Rev.18.8 Rev.18.9 Rev.18.10 | kings-babylon babylon | Does the lament about judgment in one hour conflict with the announcement of plagues in one day?
The kings see smoke and stand at a distance from Babylon. Their one-hour expression can fit inside the day of the plagues. For a day divided into twenty-four whole hours, the last possible starting position for such an interval is twenty-three hours from the start. -/
theorem hour (laments : Catalog.Entry → Catalog.Entry → Prop)
    (heard : laments Catalog.«kings-babylon» Catalog.babylon)
    (start : Nat) :
    laments Catalog.«kings-babylon» Catalog.babylon ∧ (start + 1 ≤ 24 ↔ start ≤ 23) := by
  exact ⟨heard,by omega⟩

/-! Rev.18.11 Rev.18.12 Rev.18.13 Rev.18.14 Rev.18.15 | merchants-babylon | Does the absence of buyers apply to both consecutively printed parts of the inventory?
The merchants weep because no one buys. The checked inventory includes the goods listed in both verses. The market rule excludes any buyer and item pair, in particular for the pearls in the first verse and wheat in the second. -/
theorem buyers (buys : Catalog.Entry → Nat → String → Prop)
    (ceased : ∀ item ∈ Markets.terms "Rev.", ∀ buyer, ¬ buys Catalog.«merchants-babylon» buyer item) :
    ¬ ∃ x, buys Catalog.«merchants-babylon» x "pearls" ∨ buys Catalog.«merchants-babylon» x "wheat" := by
  have h := (Apocalypse.market (Markets.terms "Rev.") (buys Catalog.«merchants-babylon»)).mp ceased
  rintro ⟨x,p|w⟩
  · exact h ⟨x,"pearls",by decide +kernel,p⟩
  · exact h ⟨x,"wheat",by decide +kernel,w⟩

/-! Rev.18.12 Rev.18.13 Ezk.27.12 Ezk.27.13 Ezk.27.14 Ezk.27.15 Ezk.27.16 Ezk.27.17 Ezk.27.18 Ezk.27.19 Ezk.27.20 Ezk.27.21 Ezk.27.22 Ezk.27.23 Ezk.27.24 | tyre babylon merchants-babylon | How many different trade expressions appear across the two inventories after allowing for overlap?
The market comparison counts 36 distinct selected expressions for Tyre and 28 in the two lines for Babylon. Its intersection has thirteen. Counting terms shared by both only once gives 51 across the two lists. The count is lexical and says nothing about the quantity shipped. -/
theorem overlap :
    (Markets.terms "Ezk.").length + (Markets.terms "Rev.").length - Markets.shared.length = 51 ∧ (Markets.terms "Rev.").length - Markets.shared.length = 15 := by
  obtain ⟨a,b,c⟩ := Markets.overlap
  rw [a,b,c]
  decide

/-! Rev.18.12 Rev.18.13 Rev.18.14 Rev.18.15 Rev.18.16 | merchants-babylon | Which expressions from the inventory reappear in the merchants' description of the city?
All six materials in that part of the lament can be found in the first inventory line. None comes from the list in the next verse. Both lists remain attached to the same merchants. The references to people sold at the end of the second list are absent from this description of the city's adornment. -/
theorem mourning (quoted : Catalog.Entry → List String)
    (lament : quoted Catalog.«merchants-babylon» = ["fine linen","purple","scarlet","gold","precious stones","pearls"]) :
    (quoted Catalog.«merchants-babylon»).all (fun x => (Markets.mentions x).contains "Rev.18.12") = true ∧ (quoted Catalog.«merchants-babylon»).any (fun x => (Markets.mentions x).contains "Rev.18.13") = false := by
  rw [lament]
  decide +kernel

end Bible.ApocalypseMarket

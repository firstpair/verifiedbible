import Bible.Catalog
import VerifiedTalmud.SolomonAndTheFourGroupsBelowTheSea

namespace Bible.SupportsInTheCourt

def supports (vessel : Catalog.Entry) :=
    if vessel = Catalog.«molten-sea» then 12 else if vessel = Catalog.«temple-lavers» then 10 else 0

def count (vessel : Catalog.Entry) :=
    if vessel = Catalog.«molten-sea» then 1 else if vessel = Catalog.«temple-lavers» then 10 else 0

/-! 1Ki.7.38 1Ki.7.43 1Ki.7.44 2Ch.4.4 2Ch.4.6 2Ch.4.15 | temple-lavers molten-sea | Why are there more supports than washing vessels in the two adjacent inventory lines?
The first inventory pairs each base with one laver. The second counts twelve oxen under one Sea. Keeping bases and oxen separate gives ten pairs with no surplus in the first line. The whole difference comes from the second line. -/
theorem differentUnits :
    let pair := [Catalog.«temple-lavers»,Catalog.«molten-sea»]
    (pair.map supports).sum = 22 ∧ (pair.map count).sum = 11 ∧
      supports Catalog.«temple-lavers» = count Catalog.«temple-lavers» ∧
      supports Catalog.«molten-sea» - count Catalog.«molten-sea» = 11 := by
  decide

/-! 1Ki.7.25 1Ki.7.38 1Ki.7.39 1Ki.7.43 1Ki.7.44 2Ch.4.4 2Ch.4.6 | molten-sea temple-lavers | Can the same equal group size account for the oxen and for the two sides of lavers?
The discussion gives four groups for the Sea. Kings places the bases on two sides of the court. Solving the two totals separately determines the difference in group size. -/
theorem directions (oxen bases : Nat) :
    Talmud.SolomonAndTheFourGroupsBelowTheSea.count oxen oxen oxen oxen = supports Catalog.«molten-sea» ∧
      bases + bases = supports Catalog.«temple-lavers» ↔ oxen = 3 ∧ bases = oxen + 2 := by
  change Talmud.SolomonAndTheFourGroupsBelowTheSea.count oxen oxen oxen oxen = 12 ∧
    bases + bases = 10 ↔ _
  rw [(Talmud.SolomonAndTheFourGroupsBelowTheSea.consequence oxen).2]
  omega

/-! 1Ki.7.39 1Ki.7.43 1Ki.7.44 2Ch.4.6 | temple-lavers molten-sea | How does including the Sea affect the right and left totals?
The two equal groups of bases carry the ten lavers. The Sea goes to the right. Once the Sea is counted as a washing vessel, the two sides differ by exactly one. -/
theorem rightSide (left right : Nat)
    (paired : left = right)
    (total : left + right = count Catalog.«temple-lavers») :
    right + count Catalog.«molten-sea» = 6 ∧ left = 5 ∧ right + count Catalog.«molten-sea» = left + 1 := by
  change left + right = 10 at total
  change right + 1 = 6 ∧ left = 5 ∧ right + 1 = left + 1
  omega

def removed (king : Talmud.Person) (vessel : Catalog.Entry) : List String :=
    if king = Catalog.ahaz then
      if vessel = Catalog.«molten-sea» then ["הבקר","הנחשת"]
      else if vessel = Catalog.«temple-lavers» then ["המכנות"] else []
    else []

/-! 1Ki.7.43 1Ki.7.44 2Ki.16.17 | molten-sea ahaz temple-lavers | Does the account of Achaz assign the stone pavement to the laver?
The Hebrew line mentions removal from the bases and then the taking down of the Sea from the brazen oxen. Only the latter is placed on a stone pavement. The comparison keeps the support removed from each vessel and the stated destination distinct. -/
theorem changes :
    let stone := ["מרצפת","אבנים"]
    let destination := fun k => if k = Catalog.«molten-sea» then some stone else none
    removed Catalog.ahaz Catalog.«temple-lavers» = ["המכנות"] ∧
      removed Catalog.ahaz Catalog.«molten-sea» = ["הבקר","הנחשת"] ∧
      destination Catalog.«molten-sea» = some stone ∧ destination Catalog.«temple-lavers» = none := by
  decide

/-! 2Ki.16.17 2Ki.25.13 Jer.52.17 | ahaz molten-sea | Must moving the Sea and breaking it up describe the same change?
Achaz takes down the Sea and sets it on stone. The later accounts describe the metal being carried to Babylon. Even if the same vessel appears in both accounts, moving it and breaking it cannot leave it in the same state. -/
theorem twoRemovals (intact : Nat → Catalog.Entry → Prop)
    (moved : Talmud.Person → Nat → Catalog.Entry → Prop)
    (a b : Nat)
    (prior : a ≤ b)
    (repositioned : ∀ t k, moved Catalog.ahaz t k → intact t k)
    (early : moved Catalog.ahaz a Catalog.«molten-sea»)
    (broken : ¬ intact b Catalog.«molten-sea») :
    a < b ∧ ¬ moved Catalog.ahaz b Catalog.«molten-sea» := by
  have intactAt := repositioned _ _ early
  have h : a ≠ b := fun e => broken (e ▸ intactAt)
  exact ⟨Nat.lt_of_le_of_ne prior h, fun m => broken (repositioned _ _ m)⟩

end Bible.SupportsInTheCourt

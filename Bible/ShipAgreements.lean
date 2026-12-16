import VerifiedTalmud.BalaamsWoeAndTheLegionFromKittim
import VerifiedTalmud.BeastsOfTheThousandHillsAndLeviathan
import VerifiedTalmud.NoTradeLowerThanLand
import VerifiedTalmud.PresenceExiledWithIsrael
import VerifiedTalmud.SixtySailorsAndSixtyPurses

namespace Bible.ShipAgreements
open Talmud

/-! Num.24.24 | balaam | Where does the commentary draw a boundary in Balaam’s oracle?
The verse describes the galleys and the fate of several peoples. The commentary distinguishes the fate of conquered peoples before and beyond Assyria. Holding conquest fixed, its two cases recover the geographical distinction. -/
theorem boundary (before : Bool) :
    BalaamsWoeAndTheLegionFromKittim.killed before true = true ↔ before = true := by
  have h := BalaamsWoeAndTheLegionFromKittim.consequence.2
  cases before
  · rw [h.2]
  · rw [h.1]

/-! Psa.103.25 Psa.103.26 |  | Which Leviathan is left to play in the sea?
The psalm puts a sea creature at play beside the ships. The commentary distinguishes two creatures. For kind 2 in its model, outcome 0 means left alive to play and outcome 3 means preserved in salt. The sex distinction comes from the commentary. -/
theorem leviathan (male : Bool) :
    BeastsOfTheThousandHillsAndLeviathan.preserved 2 male = 0 ↔ male = true := by
  have h := BeastsOfTheThousandHillsAndLeviathan.consequence.2
  cases male
  · rw [h.1]
    decide
  · rw [h.2]
    decide

/-! Pro.31.14 |  | What total is available for the comparison with the merchants’ ship?
The proverb describes provisions brought from afar. The commentary supplies sixty servants with sixty purses each. Its comparison admits an amount exactly when the first condition holds and the amount is within that total. -/
theorem purses (greater : Bool) (amount : Nat) :
    SixtySailorsAndSixtyPurses.better greater amount = true ↔ greater = true ∧ amount ≤ 3600 := by
  unfold SixtySailorsAndSixtyPurses.better
  rw [SixtySailorsAndSixtyPurses.textualCase.2]
  simp

/-! Isa.43.14 | isaiah babylon | How does Babylon contribute to the count of exiles accompanied by the Presence?
The commentary reads the sending to Babylon as accompaniment in exile and also counts Egypt. With Egypt counted once, the combined count is two precisely when Babylon is counted once. -/
theorem exiles (babylon : Nat) :
    PresenceExiledWithIsrael.exilesWithPresence 1 babylon = 2 ↔ babylon = 1 := by
  constructor
  · unfold PresenceExiledWithIsrael.exilesWithPresence
    omega
  · exact (PresenceExiledWithIsrael.textualCase 1 babylon).2 rfl

/-! Ezk.27.29 | tyre | How does the commentary read the mariners standing on land?
Ezekiel describes the crews coming ashore. Rabbi Elazar extends the image to craftsmen working the land at a future time. In the imported model the future classification and membership in that group agree in both directions. -/
theorem ashore (craft : Bool) : craft = true ↔ NoTradeLowerThanLand.worksLand craft true = true :=
  (NoTradeLowerThanLand.textualCase craft).2.symm

end Bible.ShipAgreements

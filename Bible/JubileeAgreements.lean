import VerifiedTalmud.AkivaOnPlowingAndHarvest
import VerifiedTalmud.PlowingOnTheEveOfTheSeventhYear
import VerifiedTalmud.ThreeLandsForRemoval
import VerifiedTalmud.AcquiringLandBySettlingAndMovablesByPulling
import VerifiedTalmud.GentileBuysWithMoneyAbaye
import VerifiedTalmud.ScrollAnimalAndPearl
import VerifiedTalmud.SeventhYearDustStages
import VerifiedTalmud.HaninaAxeAndTheThirdOfGrowth
import VerifiedTalmud.GentileOwnershipInTheLand
import VerifiedTalmud.ReckoningWithTheLowerSale
import VerifiedTalmud.LeviteCitiesAndTheWall
import VerifiedTalmud.CourtyardHouseRedemptionTime
import VerifiedTalmud.LeviteHousesInheritedByAnIsraelite
import VerifiedTalmud.LeviteFieldNotChanged
import VerifiedTalmud.DescentToSelfSale
import VerifiedTalmud.InterestNotReclaimed
import VerifiedTalmud.DwellingInTheLand
import VerifiedTalmud.SoldToARighteousConvertOrASettler
import VerifiedTalmud.MasterFeedsTheSlavesWifeAndChildren
import VerifiedTalmud.MeirRestorationToOffice
import VerifiedTalmud.NahmanAndTheTwoAcquisitionRules
import VerifiedTalmud.PriestSlaveIsNotPierced
import VerifiedTalmud.GentileSellsHimselfToAJew
import VerifiedTalmud.LineageAmongNationsAndConverts
import VerifiedTalmud.RedeemedSlaveAndTheCaptorsAcquisition
import VerifiedTalmud.WhoseChildMayBeBoughtAsSlave
import VerifiedTalmud.SoldToIdolatryStillRedeemed
import VerifiedTalmud.RentMayRiseSaleMayNot
import VerifiedTalmud.GalileanAkivaRedemption
import VerifiedTalmud.SlavesToSlavesNotToMe

namespace Bible.JubileeAgreements
open Talmud

/-! Lev.25.3 Lev.25.4 Exo.34.21 |  | When do the two readings of sixth-year plowing coincide?
Rabbi Akiva asks what the additional restriction contributes when Leviticus already covers the seventh year. Apply the extension precisely to plowing that benefits the next crop. The two accounts then agree for either kind of sixth-year work. -/
theorem eve (benefits : Bool) :
    AkivaOnPlowingAndHarvest.plowingForbidden 6 benefits = true ↔
    PlowingOnTheEveOfTheSeventhYear.plowingForbidden 6 benefits = true := by
  rw [(PlowingOnTheEveOfTheSeventhYear.consequence benefits).2]
  obtain ⟨_,yes,no⟩ := (AkivaOnPlowingAndHarvest.textualCase benefits).2
  cases benefits
  · rw [no]
  · rw [yes]

/-! Lev.25.4 Lev.25.5 Lev.25.22 |  | Does waiting until year eight change the crop’s origin?
In Rabbi Akiva’s example the year of growth still matters at the next harvest. Keep the date of harvest fixed in year eight and compare crops from different years. -/
theorem harvest (seventh : Bool) :
    AkivaOnPlowingAndHarvest.harvestForbidden seventh 8 = true ↔ seventh = true := by
  obtain ⟨yes,no,_⟩ := AkivaOnPlowingAndHarvest.consequence.2
  cases seventh
  · rw [no]
  · rw [yes]

/-! Lev.25.6 Lev.25.7 |  | Can fruit in Galilee extend the season in Judea?
The discussion ties the household supply to what remains available to animals in their own land. In the two locations compared here the Judean animal feeds locally. Code zero denotes Judea and two denotes Galilee. -/
theorem supply (land : Nat) (options : land = 0 ∨ land = 2) :
    ThreeLandsForRemoval.feedsOn 0 land = true ↔ land = 0 := by
  obtain ⟨far,near⟩ := ThreeLandsForRemoval.consequence.2
  rcases options with h|h <;> subst land
  · rw [near]
    decide
  · rw [far]
    decide

/-! Lev.25.14 Jer.40.10 |  | What does the kind of property change in the two acquisition examples?
Jeremiah speaks of dwelling in cities. Leviticus supplies the phrase about a transfer from hand to hand. Assume one item is either land or movable property. These two modes cannot both apply to that item. -/
theorem transfer (land settled handed : Bool) :
    (AcquiringLandBySettlingAndMovablesByPulling.acquiredBySettling settled land = true ∨
      AcquiringLandBySettlingAndMovablesByPulling.acquiredByPulling (!land) handed = true) ↔
    (if land then settled else handed) = true := by
  rw [(AcquiringLandBySettlingAndMovablesByPulling.textualCase settled land).2, (AcquiringLandBySettlingAndMovablesByPulling.consequence (!land) handed).2]
  cases land <;> simp

/-! Lev.25.14 |  | Where does Abaye’s payment example distinguish the buyers?
Payment has already been made in the animal sale. The two buyer categories give the same result once delivery by pulling occurs. Before that point the model distinguishes them. -/
theorem paid (pulled : Bool) :
    GentileBuysWithMoneyAbaye.acquiresWithMoney true pulled = GentileBuysWithMoneyAbaye.acquiresWithMoney false pulled ↔
    pulled = true := by
  rw [(GentileBuysWithMoneyAbaye.textualCase pulled).2, (GentileBuysWithMoneyAbaye.consequence pulled).2, eq_comm]

/-! Lev.25.14 Lev.25.17 |  | Does the disputed group receive the same treatment as land?
Item four groups a scroll, an animal and a pearl. Land is excluded from the specific overcharge rule under both opinions. Rabbi Yehuda alone extends that exclusion to the disputed group. The broader warning against wronging a neighbour remains a separate question. -/
theorem valuation (view : Nat) (options : view = 0 ∨ view = 1) :
    ScrollAnimalAndPearl.ona view 4 = ScrollAnimalAndPearl.ona view 1 ↔ view = 1 := by
  rw [(ScrollAnimalAndPearl.consequence view).2]
  obtain ⟨excluded,included⟩ := ScrollAnimalAndPearl.textualCase.2
  rcases options with h|h <;> subst view
  · rw [included]
    decide
  · rw [excluded]
    decide

/-! Lev.25.14 Lev.25.25 Lev.25.29 Lev.25.35 Lev.25.39 Lev.25.47 |  | How do the two sequences of impoverishment fit together?
The first sequence orders sales of goods, fields and a house. The second follows declining means through self-sale. If the latter sequence starts after the house, every earlier sale precedes its final stage. This is a reading of the order of the passages, not a prediction about poverty. -/
theorem decline (goods field house need service last : Nat)
    (first : goods = 1) (second : field = 2) (third : house = 3)
    (middle : need < service) (finalStep : service < last) :
    (goods < need ∧ field < need ∧ house < need ∧ house < last) ↔ house < need := by
  obtain ⟨a,b⟩ := (SeventhYearDustStages.textualCase goods field house).2 first second third
  have h := (DescentToSelfSale.textualCase need service last).2 middle finalStep
  exact ⟨fun x => x.2.2.1, fun later => ⟨Nat.lt_trans a (Nat.lt_trans b later),
    Nat.lt_trans b later, later, Nat.lt_trans later h⟩⟩

/-! Lev.25.21 |  | What arithmetic underlies Rabbi Hanina’s reading of “three”?
The text promises produce for three years. The discussion also reads the phrase in terms of a third of growth. In a scale of three units, equality after tripling characterizes the one-unit share. -/
theorem third (part : Nat) :
    3 * part = 3 ↔ part = 1 := by
  constructor
  · omega
  · exact (HaninaAxeAndTheThirdOfGrowth.consequence 3 part).2 rfl

/-! Lev.25.23 |  | Why does the purpose of ownership matter in the dispute?
The discussion distinguishes exemption from tithes from rights to use the ground. Rabbah and the opposing reading reverse their answers as the purpose changes. -/
theorem ownership (tithes : Bool) :
    GentileOwnershipInTheLand.gentileAcquires tithes true = true ↔
    GentileOwnershipInTheLand.gentileAcquires tithes false = false := by
  rw [(GentileOwnershipInTheLand.textualCase tithes).2, (GentileOwnershipInTheLand.consequence tithes).2]
  simp

/-! Lev.25.27 |  | Which price survives when the two sales are reversed?
The discussion compares a sale at one hundred followed by two hundred with the reverse sequence. In either order the lesser price supplies the same base for the calculation. -/
theorem lower (a b p : Nat) (orders : (a = 100 ∧ b = 200) ∨ (a = 200 ∧ b = 100)) :
    p = min a b ↔ p = 100 := by
  rcases orders with ⟨x,y⟩|⟨x,y⟩
  · rw [Nat.min_eq_left ((ReckoningWithTheLowerSale.textualCase a b).2 x y).1, x]
  · rw [Nat.min_eq_right ((ReckoningWithTheLowerSale.consequence a b).2 x y).1, y]

/-! Lev.25.29 Lev.25.30 |  | When does a wall count for the urban house rule?
The discussion tests two points in the wall’s history. The wall must precede settlement and meet the condition about its origin before the conquest. -/
theorem wall (prior origin : Bool) :
    LeviteCitiesAndTheWall.walledCity prior origin = true ↔ (prior = true ∧ origin = true) := by
  cases prior
  · rw [(LeviteCitiesAndTheWall.textualCase origin).2]
    simp
  · obtain ⟨no,yes,_⟩ := (LeviteCitiesAndTheWall.consequence true).2
    cases origin
    · rw [no]
      decide
    · rw [yes]
      decide

/-! Lev.25.28 Lev.25.31 |  | Does the comparison with fields imply the same waiting period?
The village house and field share the return at Jubilee. In the discussion a courtyard house can be redeemed immediately. A field has a two-year minimum. -/
theorem minimum (house : Bool) :
    CourtyardHouseRedemptionTime.minYears house = 0 ↔ house = true := by
  obtain ⟨now,later⟩ := CourtyardHouseRedemptionTime.textualCase.2
  cases house
  · rw [later]
    decide
  · rw [now]
    decide

/-! Lev.25.32 Lev.25.33 |  | Which inherited house separates the two views?
The sages use location in a Levite city. Rabbi requires a Levite owner as well. A house in such a city inherited by someone outside the tribe is the exact difference. -/
theorem inheritance (owner city : Bool) :
    (LeviteHousesInheritedByAnIsraelite.appliesTo false owner city = true ∧
      ¬ LeviteHousesInheritedByAnIsraelite.appliesTo true owner city = true) ↔
    (city = true ∧ owner = false) := by
  rw [(LeviteHousesInheritedByAnIsraelite.textualCase owner city).2]
  cases owner <;> cases city <;> decide

/-! Lev.25.34 |  | Which distinction changes the rule about converting open ground?
Rabbi Elazar reads the restriction as one on changing the land’s use. In this binary comparison the two conversion decisions differ exactly when one holding belongs to the Levite cities and the other does not. -/
theorem openLand (a b : Bool) :
    LeviteFieldNotChanged.mayConvert a ≠ LeviteFieldNotChanged.mayConvert b ↔ a ≠ b := by
  exact not_congr (LeviteFieldNotChanged.consequence a b).2

/-! Lev.25.35 Lev.25.36 Lev.25.37 Ezk.18.13 |  | Does a prohibition settle the question of court recovery?
Leviticus appeals to fear of God and Ezekiel pronounces judgment. The dispute concerns judicial recovery of fixed interest already paid. Rabbi Yohanan’s position excludes that remedy while preserving the prohibition. -/
theorem remedy (yohanan : Bool) :
    InterestNotReclaimed.courtReclaims true yohanan = true ↔ yohanan = false := by
  exact (InterestNotReclaimed.textualCase yohanan).2

/-! Lev.25.38 1Sa.26.19 | david | Does the town’s majority reverse the preference for residence?
David’s complaint about being driven away is read alongside the promise of land. In this comparison the location determines the preference even when the two towns have opposite majorities. -/
theorem residence (inside majority : Bool) :
    DwellingInTheLand.preferred inside majority = true ↔
    DwellingInTheLand.preferred inside (!majority) = true := by
  rw [(DwellingInTheLand.consequence inside majority (!majority)).2]

/-! Lev.25.39 Lev.25.47 |  | Whom does the broader reading include in the sale passage?
The discussion distinguishes a convert from a resident foreigner. Its broader historical reading counts either description as sufficient for the named buyer. -/
theorem buyers (converted resident : Bool) :
    SoldToARighteousConvertOrASettler.soldTo converted resident = true ↔
    (converted = true ∨ resident = true) := by
  cases converted
  · rw [(SoldToARighteousConvertOrASettler.consequence resident).2]
    simp
  · rw [(SoldToARighteousConvertOrASettler.textualCase resident).2]
    simp

/-! Lev.25.40 Lev.25.41 Exo.21.3 |  | What does Rabbi Shimon infer from the family leaving together?
The children accompany their father in Leviticus and the wife accompanies her husband in Exodus. Rabbi Shimon draws an obligation of maintenance from the two mentions. -/
theorem maintenance (child wife : Bool) :
    MasterFeedsTheSlavesWifeAndChildren.masterFeeds child wife = true ↔ (child = true ∨ wife = true) := by
  obtain ⟨a,b,c⟩ := (MasterFeedsTheSlavesWifeAndChildren.textualCase child wife).2
  cases child
  · cases wife
    · rw [c]
      decide
    · rw [b]
      decide
  · rw [a]
    simp

/-! Lev.25.41 |  | Does returning to the family include restoration to office?
Rabbi Meir and Rabbi Yehuda both include ancestral land. Of the two, Rabbi Yehuda alone stops short of restoring ancestral office. -/
theorem office (p : Person)
    (pair : p = Catalog.«rabbi-meir» ∨ p = Catalog.«rabbi-yehudah-b-ilai») :
    (MeirRestorationToOffice.restored p false ∧ ¬ MeirRestorationToOffice.restored p true) ↔
    p = Catalog.«rabbi-yehudah-b-ilai» := by
  obtain ⟨a,b,_,_⟩ := MeirRestorationToOffice.textualCase.2
  rw [(MeirRestorationToOffice.consequence p).2]
  rcases pair with h|h <;> subst p
  · simp
    decide
  · exact iff_of_true ⟨b,by decide⟩ rfl

/-! Lev.25.41 |  | Can a single set of terms reconcile the two reports?
Rav Nahman bar Yitzhak distinguishes ordinary terms from an alternative form of service. The negative report excludes the ordinary form while the positive report requires some form. They cannot give the same answer for both. -/
theorem reports (terms : Bool) :
    NahmanAndTheTwoAcquisitionRules.admissible terms terms = true ↔ False := by
  rw [(NahmanAndTheTwoAcquisitionRules.textualCase terms terms).2]
  cases terms <;> decide

/-! Lev.25.41 Lev.25.55 Exo.21.5 Exo.21.6 |  | What limits the application of the Sinai argument?
The homily about hearing at Sinai explains the mark associated with choosing continued service. The separate discussion of priests protects a return to family status. With the choice fixed, only priestly status separates the general explanation from eligibility for the rite. -/
theorem status (priest : Bool) :
    (SlavesToSlavesNotToMe.pierced true true = true ∧ PriestSlaveIsNotPierced.mayPierce priest true = false) ↔ priest = true := by
  rw [(SlavesToSlavesNotToMe.textualCase true).2]
  obtain ⟨no,yes⟩ := (PriestSlaveIsNotPierced.consequence true).2
  cases priest
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.25.44 Lev.25.45 Lev.25.46 |  | How does the discussion distinguish claims over a person from claims to labour?
This historical model records the coercive categories of ancient slavery. In the example of a self-sale, an intervening sale from another owner changes which claim the text recognizes. -/
theorem labor (intervening : Bool) :
    GentileSellsHimselfToAJew.acquiresBody intervening true = true ↔ intervening = false := by
  obtain ⟨yes,no⟩ := (GentileSellsHimselfToAJew.textualCase true).2
  cases intervening
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.25.45 |  | When does the lineage rule give different results before and after conversion?
The historical discussion assigns ancestry by the father in the first case. After conversion it uses the parent bearing the more restrictive status. The assignments diverge when the latter rule points to the mother. -/
theorem descent (father : Bool) :
    (LineageAmongNationsAndConverts.followsFather false father = true ∧
      ¬ LineageAmongNationsAndConverts.followsFather true father = true) ↔ father = false := by
  obtain ⟨base,changed⟩ := (LineageAmongNationsAndConverts.textualCase father).2
  rw [base,changed]
  cases father <;> decide

/-! Lev.25.45 |  | What assumptions underlie Rava’s case of a redeemed captive?
Rava’s historical argument about a second claim to labour presupposes both the previous owner’s abandonment of hope and the captor’s acquisition of a labour claim. Neither premise alone suffices. -/
theorem captive (despair claim : Bool) :
    RedeemedSlaveAndTheCaptorsAcquisition.secondMasterOwns despair claim = true ↔ (despair = true ∧ claim = true) := by
  cases despair
  · rw [(RedeemedSlaveAndTheCaptorsAcquisition.textualCase claim).2]
    simp
  · rw [(RedeemedSlaveAndTheCaptorsAcquisition.consequence claim).2]
    simp

/-! Lev.25.45 Lev.25.46 |  | Is the wording about purchase read as an obligation?
The ancient discussion contrasts the permissive wording about purchase with a different clause about service. In its two-clause index zero is the purchase clause and one is the service clause. This records a historical interpretation of slavery. -/
theorem clause (v : Nat) (eitherClause : v = 0 ∨ v = 1) :
    WhoseChildMayBeBoughtAsSlave.obligatory v = true ↔ v = 1 := by
  obtain ⟨one,zero,_⟩ := WhoseChildMayBeBoughtAsSlave.consequence.2
  rcases eitherClause with h|h <;> subst v
  · rw [zero]
    decide
  · rw [one]
    decide

/-! Lev.25.47 Lev.25.48 Lev.25.51 Lev.25.52 |  | Is the right to redemption lost in the most adverse case?
The school of Rabbi Yishmael invokes the promise of redemption even for someone sold into service connected with idolatry. In that limiting case the express restoration of the right makes the difference. -/
theorem restoration (restores : Bool) :
    SoldToIdolatryStillRedeemed.redeemed true restores = true ↔ restores = true := by
  exact (SoldToIdolatryStillRedeemed.textualCase restores).2

/-! Lev.25.50 Lev.25.53 |  | Why does the discussion distinguish rent from a sale price?
The comparison with a hired worker raises the date at which payment becomes due. With later payment fixed, the test for a charge for waiting turns on whether the debt was already due. -/
theorem due (now : Bool) :
    RentMayRiseSaleMayNot.waitingFee now true = true ↔ now = true := by
  rw [(RentMayRiseSaleMayNot.consequence now true).2]
  simp

/-! Lev.25.48 Lev.25.49 Lev.25.54 |  | When do the two opinions reach the same result about release?
Rabbi Yose the Galilean and Rabbi Akiva assign opposite consequences to redemption by a relative. Their answers agree across two examples exactly when one redeemer is a relative and the other is unrelated. -/
theorem relative (a b : Bool) :
    GalileanAkivaRedemption.releaseUnder Catalog.«rabbi-yose-hagelili» a =
      GalileanAkivaRedemption.releaseUnder Catalog.«rabbi-akiva» b ↔ a ≠ b := by
  exact (GalileanAkivaRedemption.consequence a b).2

end Bible.JubileeAgreements

import VerifiedTalmud.WavingWithTheOwner
import VerifiedTalmud.KingsCountedFromNisanAndSihon
import VerifiedTalmud.NewEarthenVesselForSota
import VerifiedTalmud.MuteHusbandAndTheSota
import VerifiedTalmud.SotaAndLeperStandBeforeTheLord
import VerifiedTalmud.ConditionalThirdAlternative
import VerifiedTalmud.RabbiDoubleNegativeClause
import VerifiedTalmud.AmenAfterAnOath
import VerifiedTalmud.AbrahamRepaidMeasureForMeasure
import VerifiedTalmud.PurificationBothDates
import VerifiedTalmud.DustBeforeWaterForTheSota
import VerifiedTalmud.MinorFitToSanctifyPurificationWater
import VerifiedTalmud.RavaOnWaterAliveInTheVessel
import VerifiedTalmud.SemenAndTheWaterOfSprinkling
import VerifiedTalmud.BiersOfWomenInTheStreet
import VerifiedTalmud.MiriamsDeathAndTheHeifer
import VerifiedTalmud.KernelsForTheShewbread
import VerifiedTalmud.TorahFromTheSonsOfThePoor
import VerifiedTalmud.ClapperMakesTheBellAVessel
import VerifiedTalmud.MetalSoundInclusion
import VerifiedTalmud.PurgedVesselsAlsoImmersed
import VerifiedTalmud.SowSixAndReleaseTheSeventh
import VerifiedTalmud.RiversAndTheGreatSea
import VerifiedTalmud.RoundOrSquareLimit

namespace Bible.NumAgreements
open Talmud

/-! Num.33.38 Deu.1.3 Deu.1.4 | aaron hor-mount moses | How can the fifth and eleventh months both fall in year forty?
The comparison dates Aaron’s death and Moses’ speech from the Exodus. In the shared calendar model the later event stays in that year exactly when it follows Aaron’s death and precedes the next Nisan. -/
theorem calendar (afterDeath beforeNisan : Bool) :
    KingsCountedFromNisanAndSihon.stillFortiethYear afterDeath beforeNisan = true ↔
      afterDeath = true ∧ beforeNisan = true :=
  (KingsCountedFromNisanAndSihon.consequence afterDeath beforeNisan).2

/-! Num.5.17 |  | Why does the commentary ask whether the vessel is new?
Numbers specifies earthenware. The additional condition of newness belongs to the interpretation. Both tests must pass in its model. -/
theorem vessel (clay fresh : Bool) :
    NewEarthenVesselForSota.vesselFit clay fresh = true ↔ clay = true ∧ fresh = true :=
  (NewEarthenVesselForSota.consequence clay fresh).2

/-! Num.5.18 Num.5.22 |  | Whose ability to speak matters in this reading?
The woman answers the oath. The discussion extends the condition to her husband. In this model either inability to speak excludes the case. -/
theorem speech (w h : Bool) :
    MuteHusbandAndTheSota.drinks w h = true ↔ w = false ∧ h = false := by
  cases w
  · obtain ⟨no, yes⟩ := (MuteHusbandAndTheSota.consequence h).2
    cases h <;> simp only [no, yes] <;> decide
  · rw [(MuteHusbandAndTheSota.textualCase h).2]
    simp

/-! Num.5.18 |  | Which two appearances are associated with the gate?
The phrase about standing before the Lord connects two passages. The common location is inferred for either case independently. -/
theorem gate (s l : Bool) :
    SotaAndLeperStandBeforeTheLord.atGate s l = true ↔ s = true ∨ l = true :=
  (SotaAndLeperStandBeforeTheLord.consequence s l).2

/-! Num.5.19 |  | Does a conditional leave a third outcome?
A result that neither clears nor penalizes someone is exactly the counterexample to the proposed implication. -/
theorem third (c p : Bool) :
    (c = false → p = true) ↔ ConditionalThirdAlternative.intermediate c p = false :=
  (ConditionalThirdAlternative.consequence c p).2

/-! Num.5.19 |  | Can one of the two negatives be dropped?
Rabbi’s reading preserves both clauses of the opening. The shorter test differs precisely when the first condition is absent and the second present. -/
theorem negatives (x y : Bool) :
    RabbiDoubleNegativeClause.opening Catalog.«rabi» x y ≠ (!x) ↔ x = false ∧ y = true :=
  (RabbiDoubleNegativeClause.consequence x y).2

/-! Num.5.22 |  | What force does the answer Amen have?
The comparison concerns the effect of answering an oath spoken by someone else. With no words of one’s own, the answer alone determines the model’s result. -/
theorem amen (answer : Bool) :
    AmenAfterAnOath.liable false answer = true ↔ answer = true := by
  obtain ⟨yes, no⟩ := (AmenAfterAnOath.textualCase false).2
  cases answer
  · rw [no]
  · rw [yes]

/-! Num.11.31 | abraham moses | How does the wind bringing quails enter the comparison with Abraham?
The discussion contrasts the meat Abraham served personally with water fetched by someone else. Its direct repayment category requires a personal act with no intermediary. -/
theorem quails (self agent : Bool) :
    AbrahamRepaidMeasureForMeasure.repaidDirectly self agent = true ↔ self = true ∧ agent = false := by
  cases self
  · rw [(AbrahamRepaidMeasureForMeasure.consequence agent).2]
    simp
  · obtain ⟨yes, no⟩ := (AbrahamRepaidMeasureForMeasure.textualCase true).2
    cases agent
    · rw [yes]
      decide
    · rw [no]
      decide

/-! Num.19.12 |  | When would accepting either date change the rule?
The difference between requiring both the third and seventh days and allowing either appears precisely when only one is counted. -/
theorem dates (third seventh : Bool) :
    (third || seventh) ≠ PurificationBothDates.sufficient third seventh ↔ third ≠ seventh :=
  (PurificationBothDates.textualCase third seventh).2

/-! Num.19.17 Num.5.17 |  | Where do the two readings disagree about order?
The comparison of the two passages turns on whether the order is binding. The exception in the shared model follows Rabbi Shimon. -/
theorem order (first shimon : Bool) :
    DustBeforeWaterForTheSota.fitMixture first shimon = false ↔ first = true ∧ shimon = false :=
  (DustBeforeWaterForTheSota.consequence first shimon).2

/-! Num.19.17 |  | What changes when the opinion of Rabbi Yehuda is followed?
For the disputed case of a minor, the eligibility test reduces exactly to the choice of opinion. -/
theorem eligibility (view : Bool) :
    MinorFitToSanctifyPurificationWater.minorFit view true = true ↔ view = true := by
  obtain ⟨yes, no, _⟩ := (MinorFitToSanctifyPurificationWater.textualCase view true).2
  cases view
  · rw [no]
  · rw [yes]

/-! Num.19.17 |  | Does the vessel alone account for the word living?
In Rava’s model, once the vessel is given, the predicate for living water still depends on flow. -/
theorem living (flow : Bool) :
    RavaOnWaterAliveInTheVessel.alive true flow = true ↔ flow = true := by
  rw [(RavaOnWaterAliveInTheVessel.textualCase flow).2]

/-! Num.19.21 |  | Why distinguish touching from receiving?
The discussion limits the effect of contact on the person receiving the sprinkling. The model treats the two roles separately. -/
theorem roles (recipient : Bool) :
    SemenAndTheWaterOfSprinkling.impureByWater true recipient = true ↔ recipient = false := by
  obtain ⟨yes, no, _⟩ := (SemenAndTheWaterOfSprinkling.consequence true recipient).2
  cases recipient
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Num.20.1 | miriam kadesh | What inference does Rabbi Elazar draw from the close of Miriam’s story?
The verse places her death and burial together. Rabbi Elazar generalizes this proximity to a rule about stopping in the street with a bier. -/
theorem burial (woman : Bool) :
    BiersOfWomenInTheStreet.forbidsAll Catalog.«rabbi-elazar-b-pedat» woman = true ↔ woman = true :=
  (BiersOfWomenInTheStreet.consequence woman).2

/-! Num.20.1 | miriam | Can the repeated word there carry the inference by itself?
The verbal analogy connects Miriam’s death to the heifer passage. Even granting that analogy, the prohibition on benefit must hold in the source case. -/
theorem there (source : Bool) :
    MiriamsDeathAndTheHeifer.corpseForbidden true source = true ↔ source = true := by
  obtain ⟨yes, no⟩ := (MiriamsDeathAndTheHeifer.textualCase true).2
  cases source
  · rw [no]
  · rw [yes]

/-! Num.20.8 | moses | Why is water for livestock cited in a discussion of grain?
The comparison appeals to concern for the community’s property. The conclusion about purchasing kernels belongs to the discussion of the bread of the Presence. -/
theorem kernels (bread : Bool) :
    KernelsForTheShewbread.mayBuy bread true = true ↔ bread = true := by
  obtain ⟨yes, no⟩ := KernelsForTheShewbread.textualCase.2
  cases bread
  · rw [no]
  · rw [yes]

/-! Num.24.7 | balaam | How many explanations accompany the reading of the bucket?
The bucket image introduces a teaching about students from poor households. The following discussion gives four explanations for why learning need not run in families. Keeping the first alone removes three. -/
theorem answers (gap : Nat) :
    TorahFromTheSonsOfThePoor.reasons true false false false + gap =
      TorahFromTheSonsOfThePoor.reasons true true true true ↔ gap = 3 := by
  obtain ⟨allFour, first⟩ := TorahFromTheSonsOfThePoor.consequence.2
  rw [first, allFour]
  omega

/-! Num.31.23 | eleazar | What makes the bell count as a vessel in this case?
When there is no independent basis for classification as a vessel, the shared test turns on the presence of the clapper. -/
theorem bell (clapper : Bool) :
    ClapperMakesTheBellAVessel.susceptible false clapper = true ↔ clapper = true := by
  rw [(ClapperMakesTheBellAVessel.textualCase clapper).2]

/-! Num.31.23 | eleazar | When does the sound of an object affect its inclusion?
The discussion extends the category of metal objects. The sound criterion changes the outcome exactly for a sounding metal object outside the ordinary use category. -/
theorem sound (m u s : Bool) :
    MetalSoundInclusion.included m u s ≠ MetalSoundInclusion.included m u false ↔ m = true ∧ u = false ∧ s = true :=
  (MetalSoundInclusion.consequence m u s).2

/-! Num.31.23 | eleazar | Does the discussion treat immersion as an independent requirement?
The model of a vessel used with fire retains both conditions. The necessity of immersion and the remaining test after immersion come from separate imported results. -/
theorem immersion (treated immersed : Bool) :
    PurgedVesselsAlsoImmersed.ready true treated immersed = true ↔ treated = true ∧ immersed = true := by
  have rule := (PurgedVesselsAlsoImmersed.textualCase treated).2.2
  constructor
  · intro ok
    have h := (PurgedVesselsAlsoImmersed.consequence true treated immersed).2 ok
    subst immersed
    exact ⟨rule.mp ok, rfl⟩
  · rintro ⟨h, rfl⟩
    exact rule.mpr h

/-! Num.31.23 | eleazar | What remains of the disjunction when the fire case is absent?
The discussion compares alternatives in the text. In the imported disjunction, excluding the first possibility leaves exactly the water case. -/
theorem alternative (water : Bool) :
    SowSixAndReleaseTheSeventh.purifies false water = true ↔ water = true := by
  rw [(SowSixAndReleaseTheSeventh.consequence water).2.2]

/-! Num.34.6 |  | When does the sea opposite the land count like an inland river?
An inland river qualifies under both positions. For the sea opposite the land, the same judgment follows exactly under Rabbi Yehuda’s interpretation. -/
theorem coast (view : Bool) :
    RiversAndTheGreatSea.countsAsLand false true view =
      RiversAndTheGreatSea.countsAsLand true true view ↔ view = true := by
  rw [(RiversAndTheGreatSea.consequence view).2, (RiversAndTheGreatSea.textualCase true view).2]

/-! Num.35.5 | levites | Does the measurement in four directions include corners?
The boundary of a Levite city supplies the analogy. Applying it to a different limit depends both on accepting the analogy and on how the word “this” restricts its scope. -/
theorem corners (a e : Bool) :
    RoundOrSquareLimit.cornersGiven a e = true ↔ a = true ∧ e = false :=
  (RoundOrSquareLimit.consequence a e).2

/-! Num.5.25 |  | Does the priest’s participation settle the question of joint waving?
The passage mentions taking the offering from her hand. The commentary compares another reference to a hand. Given the priest’s participation, joint participation depends exactly on the owner’s. -/
theorem waving (owner : Bool) :
    WavingWithTheOwner.wavedByBoth true owner = true ↔ owner = true := by
  rw [(WavingWithTheOwner.consequence owner).2]

end Bible.NumAgreements

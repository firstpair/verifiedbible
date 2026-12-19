import Bible.Catalog
import VerifiedTalmud.RabbiEliezerOnTheEighthDay
import VerifiedTalmud.FirstbornInTheWilderness
import VerifiedTalmud.ThreeStagesOfPurity
import VerifiedTalmud.LeperLawsAsWritten
import VerifiedTalmud.ShewbreadForDavid
import VerifiedTalmud.WholeSectionNeedsIntent
import VerifiedTalmud.SeventeenDinarsAndCharity
import VerifiedTalmud.TwoBirdsForTheChatterer
import VerifiedTalmud.HonorFearAndCurseLikeHeavens
import VerifiedTalmud.TogetherAndBrothersInLevirateMarriage
import VerifiedTalmud.HeShallSucceedInHisBrothersName
import VerifiedTalmud.KnotOfTefillinShown
import VerifiedTalmud.FacilitatingActsOnFestival
import VerifiedTalmud.OneVerseOfMercyAtBedtime

namespace Bible.LukeAgreements

open Talmud

/-! Luk.1.59 Luk.1.60 Luk.1.61 Luk.1.62 Luk.1.63 Luk.2.21 Lev.12.3 | john jesus | Does the imported reading require knowing the weekday of the two eighth-day namings?
John and Jesus are named in connection with circumcision on the eighth day. The discussion in Shabbat reads the command as applying even on the Sabbath. In its model the on-time and off-time tests give different answers precisely on the Sabbath. This identifies where the eighth day matters without dating either birth to a weekday. -/
theorem eighth (sabbath : Bool) :
    RabbiEliezerOnTheEighthDay.overrides true sabbath ≠ RabbiEliezerOnTheEighthDay.overrides false sabbath ↔ sabbath = true := by
  rw [(RabbiEliezerOnTheEighthDay.textualCase sabbath).2]
  cases sabbath <;> decide

/-! Luk.2.4 Luk.2.6 Luk.2.7 Luk.2.22 Luk.2.23 Exo.13.2 | bethlehem jesus | Does the dispute over firstborn children in the wilderness affect the Bethlehem instance?
Luke places the birth in Bethlehem and cites the consecration of the firstborn at the presentation. The two views in the imported discussion disagree only on births in the wilderness. Testing the same rule with both flags for the view shows exactly which location is unaffected. -/
theorem firstborn (wilderness : Bool) :
    FirstbornInTheWilderness.sanctified wilderness false = FirstbornInTheWilderness.sanctified wilderness true ↔ wilderness = false := by
  rw [(FirstbornInTheWilderness.consequence wilderness).2]
  cases wilderness
  · rw [(FirstbornInTheWilderness.textualCase true).2.2]; decide
  · rw [(FirstbornInTheWilderness.textualCase true).2.1]; decide

/-! Luk.2.22 Luk.2.23 Luk.2.24 Lev.12.6 Lev.12.8 |  | What separates the intermediate stage of purification from the final one in the imported account?
Luke names a pair of birds at the offering after the days of purification. Leviticus supplies the alternative when a lamb is beyond one’s means. The imported comparison of food permissions distinguishes washing, sunset and atonement. Holding the first two fixed, only the last step moves beyond the second stage. No extra event in Luke’s narrative is inferred. -/
theorem stages (atoned : Bool) : ThreeStagesOfPurity.stage true true atoned > 2 ↔ atoned = true := by
  cases atoned
  · rw [ThreeStagesOfPurity.textualCase.2.2.1]; decide
  · rw [ThreeStagesOfPurity.textualCase.2.2.2]; decide

/-! Luk.5.12 Luk.5.13 Luk.5.14 Lev.14.2 | moses leper-cleansed | When can the prescribed form be changed without changing the verdict in the imported rite?
Jesus sends the cleansed man to the priest with the offering commanded by Moses. The imported reading of the leper’s law treats compliance with the prescribed form as decisive. Unequal compliance flags therefore give unequal verdicts. The comparison addresses the rite after the healing and does not transfer this test to all offerings. -/
theorem asWritten (a b : Bool) : LeperLawsAsWritten.valid a ≠ LeperLawsAsWritten.valid b ↔ a ≠ b := by
  exact not_congr (LeperLawsAsWritten.consequence a b).2

/-! Luk.6.3 Luk.6.4 Luk.6.5 1Sa.21.6 | david | When does the date of placement of the loaves affect the permission examined in Menachot?
Jesus refers to the bread given to David. The imported discussion turns to the status of the loaves on the table. In the model, once the loaves are already removed, the date flag ceases to distinguish the outcomes. When removal is false the result depends on the alternative of placement that day. -/
theorem loaves (removed : Bool) :
    ShewbreadForDavid.mayGive removed true = ShewbreadForDavid.mayGive removed false ↔ removed = true := by
  cases removed
  · rw [ShewbreadForDavid.consequence.2]; decide
  · rw [(ShewbreadForDavid.textualCase true).2,(ShewbreadForDavid.textualCase false).2]

/-! Luk.10.25 Luk.10.26 Luk.10.27 Luk.10.28 Deu.6.4 Deu.6.5 Deu.6.6 | lawyer-neighbour israel | Which reading extends attention from the opening address to the next verse about love?
The lawyer’s answer draws on love of God with the whole heart. In Deuteronomy this follows the opening address to Israel. The cited discussion of the words being on the heart asks where intent is needed in recitation. Of the two readings in the model, only the broader one applies the requirement to both positions. -/
theorem attention (openingOnly : Bool) :
    WholeSectionNeedsIntent.needsIntent openingOnly true = true ∧ WholeSectionNeedsIntent.needsIntent openingOnly false = true ↔ openingOnly = false := by
  cases openingOnly
  · exact ⟨fun _ => rfl,fun _ => ⟨(WholeSectionNeedsIntent.textualCase true).2,(WholeSectionNeedsIntent.textualCase false).2⟩⟩
  · decide

/-! Luk.12.33 Luk.14.12 Luk.14.13 Luk.14.14 Deu.15.9 Deu.15.10 Deu.15.11 |  | Which shared expression does the comparison concerning refusal of charity require?
Luke speaks of giving alms and inviting those who cannot repay. Deuteronomy warns about looking askance at a poor brother near the year of release. The imported analogy needs the Hebrew expression for wickedness in both the passage about charity and the one about idolatry. Finding it on one side only cannot satisfy that test. This is a claim about the analogy, independent of the sum given. -/
theorem giving (here there : Bool) :
    SeventeenDinarsAndCharity.analogy here there ≠ true ↔ here ≠ true ∨ there ≠ true := by
  rw [ne_eq,(SeventeenDinarsAndCharity.consequence here there).2]
  grind

/-! Luk.17.3 Luk.17.4 Lev.19.17 |  | How does repetition after a refused rebuke differ from repeated forgiveness after repentance?
Luke’s case involves a brother returning in repentance even seven times. The imported discussion asks when the observer should rebuke again after an unaccepted warning. Given an observed offence, the rule stops requiring repetition precisely when the first rebuke is accepted. The two accounts address different responses. -/
theorem rebuke (accepted : Bool) :
    TwoBirdsForTheChatterer.rebukeAgain true accepted ≠ true ↔ accepted = true := by
  rw [ne_eq,(TwoBirdsForTheChatterer.consequence true accepted).2]
  cases accepted <;> decide

/-! Luk.18.20 Exo.20.12 |  | Does the parental command give an unrestricted comparison for every act involving a parent?
Honour of father and mother is the final command named in Luke’s answer to the ruler. In the imported model honour, fear and cursing use a shared term. Striking fails this test. A successful honour comparison together with a failed striking comparison identifies the shared-word condition exactly. -/
theorem honour (shared : Bool) :
    HonorFearAndCurseLikeHeavens.equatedWithGod 0 shared = true ∧ HonorFearAndCurseLikeHeavens.equatedWithGod 3 shared = false ↔ shared = true := by
  rw [(HonorFearAndCurseLikeHeavens.textualCase shared).2,(HonorFearAndCurseLikeHeavens.consequence shared).2]
  simp

/-! Luk.20.27 Luk.20.28 Luk.20.29 Luk.20.30 Luk.20.31 Luk.20.32 Luk.20.33 Deu.25.5 | moses sadducee | What additional information would establish eligibility in the example of the seven brothers?
The Sadducees describe a series of childless deaths and remarriages under the rule of Moses. The imported discussion distinguishes brothers who lived at the same time and brothers who share a father. For any proposed transition, the model rules it out exactly when at least one of those two tests fails. The number seven alone supplies neither test. -/
theorem together (contemporary paternal : Bool) :
    TogetherAndBrothersInLevirateMarriage.leviratePossible contemporary paternal = false ↔ contemporary = false ∨ paternal = false := by
  cases contemporary
  · rw [(TogetherAndBrothersInLevirateMarriage.textualCase paternal).2]; simp
  · cases paternal
    · rw [(TogetherAndBrothersInLevirateMarriage.consequence true).2]; simp
    · decide

/-! Luk.20.28 Luk.20.29 Luk.20.30 Luk.20.31 Luk.20.32 Luk.20.33 Deu.25.5 Deu.25.6 | moses | What does a record of marriage alone leave out of the imported succession test?
The question frames seven marriages with successive deaths. The discussion of succeeding in a brother’s name concerns inheritance and also requires the death of the brother. In a series indexed by the six transitions, all six pass that model precisely if both facts hold at each transition. The inheritance ruling and the resurrection question have different objects. -/
theorem succession (married died : Fin 6 → Bool) :
    (∀ i, HeShallSucceedInHisBrothersName.succeeds (married i) (died i) = true) ↔
  (∀ i, married i = true) ∧ (∀ i, died i = true) := by
  have one : ∀ a b, HeShallSucceedInHisBrothersName.succeeds a b = true ↔ a = true ∧ b = true := by
    intro a b
    cases a
    · rw [(HeShallSucceedInHisBrothersName.textualCase b).2.2]; simp
    · cases b
      · rw [(HeShallSucceedInHisBrothersName.consequence true).2]; simp
      · rw [(HeShallSucceedInHisBrothersName.textualCase true).2.1]; simp
  simp only [one,forall_and]

/-! Luk.20.37 Luk.20.38 Exo.3.6 | moses abraham isaac israel | What is attributed to Moses in the other part of the verse about the bush?
Luke cites the naming of the God of Abraham, Isaac and Jacob. The same verse speaks of Moses hiding his face. The imported interpretation counts three actions and their rewards, and speaks separately of one knot being shown. Taking that single thing as the unit, the number of rewards exceeds it by two. This count is independent of Luke’s argument about the living. -/
theorem moses (rewards shown : Nat)
    (one : shown = 1) :
    KnotOfTefillinShown.inPassage Catalog.moses = true ∧ 0 < shown ∧ rewards = shown + 2 ↔ rewards = 3 := by
  have acts := KnotOfTefillinShown.textualCase 3 rewards
  have knot := (KnotOfTefillinShown.consequence shown).2 one
  exact ⟨fun h => acts.2 rfl (by omega),fun h => ⟨acts.1.2.2.1,knot,by omega⟩⟩

/-! Luk.22.7 Luk.22.8 Luk.22.9 Luk.22.10 Luk.22.11 Luk.22.12 Luk.22.13 Exo.12.16 | peter john-g2491h pitcher-bearer | Can the instruction to prepare the pasch by itself settle a question about preparatory work on a festival?
Peter and John follow a man carrying water to a furnished room. The imported reading of Exodus on preparatory acts distinguishes both the scope of the permission and whether the work could have been done earlier. The two readings disagree exactly when advance preparation was impossible. Luke gives a route to a room and does not decide the legal classification of an act. -/
theorem prepare (earlier : Bool) :
    FacilitatingActsOnFestival.permittedAct false earlier ≠ FacilitatingActsOnFestival.permittedAct true earlier ↔ earlier = false := by
  rw [(FacilitatingActsOnFestival.textualCase earlier).2,← (FacilitatingActsOnFestival.consequence earlier).2]
  cases FacilitatingActsOnFestival.permittedAct true earlier <;> decide

/-! Luk.23.46 Psa.30.6 | jesus | When do the two imported bedtime rulings differ about the verse used at Jesus’ death?
Luke records words of entrusting the spirit to the Father. The same Psalm is cited as an example of a verse of mercy at bedtime. Both views require a verse from someone who is not a scholar. The disagreement concerns the scholar. The comparison follows the reuse of the verse without equating the occasions. -/
theorem hands (scholar : Bool) :
    OneVerseOfMercyAtBedtime.mustSayVerse scholar false ≠ OneVerseOfMercyAtBedtime.mustSayVerse scholar true ↔ scholar = true := by
  rw [(OneVerseOfMercyAtBedtime.consequence scholar).2]
  cases scholar
  · rw [(OneVerseOfMercyAtBedtime.textualCase false).2.2]; decide
  · rw [(OneVerseOfMercyAtBedtime.textualCase false).2.1]; decide

end Bible.LukeAgreements

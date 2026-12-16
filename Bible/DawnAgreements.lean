import VerifiedTalmud.NearInMouthAndHeart
import VerifiedTalmud.HindAndDawn
import VerifiedTalmud.EstherInTheHouseOfIdols
import VerifiedTalmud.MegillahReadByNightAndRepeatedByDay
import VerifiedTalmud.SolomonsAppealForDavidsSake
import VerifiedTalmud.WashingAsBuildingAnAltar
import VerifiedTalmud.OneVerseOfMercyAtBedtime
import VerifiedTalmud.LendingWithoutWitnesses
import VerifiedTalmud.ImpudentWhoSpellsOutHisSin
import VerifiedTalmud.LodgingByRank
import VerifiedTalmud.FourDeedsAndPursuit
import VerifiedTalmud.VowAsAltar
import VerifiedTalmud.VaultedChamberAfterWarnings
import VerifiedTalmud.AllMyBonesShallSay
import VerifiedTalmud.DavidPublicHumiliation
import VerifiedTalmud.DavidsBloodDidNotFlow
import VerifiedTalmud.ProvokingTheWickedInThisWorld
import VerifiedTalmud.ProvokingTheWickedWhoseHourSmiles
import VerifiedTalmud.ArroganceAgainstAllTheOthers
import VerifiedTalmud.SabbaticalYearDeduction
import VerifiedTalmud.AkivaRecognized
import VerifiedTalmud.ThreeWeakenAndFiveNearDeath
import VerifiedTalmud.SilenceBeforeTheWicked
import VerifiedTalmud.SevenNamesOfGehenna
import VerifiedTalmud.WrittenOfMeInTheScroll

namespace Bible.DawnAgreements
open Talmud

/-! Psa.20.3 |  | How do the request of the lips and the heart’s desire fit together?
The discussion pairs speech with desire. Given speech, the modeled grant tracks desire. Without speech the same test fails even if the desire is present. -/
theorem lips (desire : Bool) : NearInMouthAndHeart.granted true desire = true ↔ desire = true := by
  rw [(NearInMouthAndHeart.consequence desire).2.2]

/-! Psa.21.1 | david | Where does the comparison between a hind and dawn begin?
Yoma quotes the Hebrew heading before comparing the branching image with the spreading light. Count words from zero in the discussion. The heading starts at eight and the comparison about dawn at nineteen. The Douay heading uses morning protection. -/
theorem dawn (a b : List Nat) :
    (a = HindAndDawn.atWords ["למנצח","על","אילת","השחר"] ∧
     b = HindAndDawn.atWords ["אף","שחר","זה","מפציע"]) ↔ a = [8] ∧ b = [19] := by
  rw [HindAndDawn.premise.2.2.2, HindAndDawn.analysis.2.2.2.1]

/-! Psa.21.2 Psa.21.21 Psa.21.22 | esther | Which image concludes Esther’s three questions in the commentary?
Megillah places the opening cry on Esther’s lips. The interpretation considers error and compulsion before the reference to a dog, then turns to the lion. The psalm itself does not name Esther. -/
theorem questions (n : Nat) (last : Option String) :
    (n = EstherInTheHouseOfIdols.esthersReasons.length ∧ last = EstherInTheHouseOfIdols.esthersReasons.getLast?) ↔
    n = 3 ∧ last = some "כלב" := by
  rw [EstherInTheHouseOfIdols.consequence.2.1,EstherInTheHouseOfIdols.consequence.2.2]

/-! Psa.21.3 | esther | Does a reading by night complete the pair?
The commentary connects the cry by day and night to reading the scroll of Esther. Given a night reading, the count reaches two exactly when the day reading also takes place. -/
theorem readings (day : Bool) : MegillahReadByNightAndRepeatedByDay.readings true day = 2 ↔ day = true := by
  refine ⟨(MegillahReadByNightAndRepeatedByDay.consequence day).2,?_⟩
  intro d
  rw [d]
  exact (MegillahReadByNightAndRepeatedByDay.textualCase true).2.1

/-! Psa.23.7 Psa.23.9 | solomon david | Where in the sequence does the appeal for David’s sake come?
The account counts twenty-four songs and two calls to the gates before Solomon appeals for David’s sake. Keep the roles of the speaker and the person invoked distinct. -/
theorem gates (n : Nat) :
    SolomonsAppealForDavidsSake.answered Catalog.«king-solomon» Catalog.«king-david» n ↔ n = 27 := by
  constructor
  · intro h
    have previous := ((SolomonsAppealForDavidsSake.textualCase _ _ n).2 h).2.2
    omega
  · intro h
    exact ⟨rfl,rfl,h⟩

/-! Psa.25.6 |  | What does prayer add to the image of washing before the altar?
The discussion compares washing followed by prayer to building an altar. With washing fixed, the comparison holds exactly when prayer follows. -/
theorem altar (prayed : Bool) : WashingAsBuildingAnAltar.asAltar true prayed = true ↔ prayed = true := by
  rw [(WashingAsBuildingAnAltar.consequence prayed).2]

/-! Psa.30.6 |  | Does regular study remove the bedtime verse from both opinions?
The discussion cites the verse about entrusting one’s spirit. For a scholar the first view grants an exemption, while Abaye retains a verse of mercy. -/
theorem bedtime (abaye : Bool) : OneVerseOfMercyAtBedtime.mustSayVerse true abaye = true ↔ abaye = true := by
  cases abaye
  · rw [(OneVerseOfMercyAtBedtime.textualCase false).2.1]
  · rw [(OneVerseOfMercyAtBedtime.consequence true).2]

/-! Psa.30.19 |  | What two safeguards are paired in the lending example?
The discussion of deceitful lips considers how an unsupported claim might arise. In the modeled example a document alone leaves the witness condition unresolved. -/
theorem lending (w : Bool) : LendingWithoutWitnesses.lendsProperly w true = true ↔ w = true := by
  rw [(LendingWithoutWitnesses.consequence w true).2]
  simp

/-! Psa.31.1 |  | How does the reading qualify the praise of a covered fault?
The interpretation distinguishes keeping a fault covered from spelling it out. With the first condition granted, specification changes the verdict. -/
theorem covered (specified : Bool) : ImpudentWhoSpellsOutHisSin.praised true specified = true ↔ specified = false := by
  cases specified
  · rw [ImpudentWhoSpellsOutHisSin.consequence.2]; decide
  · rw [(ImpudentWhoSpellsOutHisSin.textualCase true).2]; decide

/-! Psa.32.9 |  | How many examples accompany the two clauses about divine speech?
The commentary reads one clause in connection with a wife and the other with children. The count is of categories of interpretation, not the size of a household. -/
theorem categories (wives children n : Nat) (a : wives = 1) (b : children = 1) :
    n = wives + children ↔ n = 2 := by
  rw [(LodgingByRank.textualCase wives children).2 a b]

/-! Psa.33.15 Deu.30.20 |  | What makes the comparison about pursuing peace work?
The discussion connects the verb of pursuit to a second passage. Granting the first occurrence leaves the second occurrence necessary to this particular verbal analogy. -/
theorem pursue (other : Bool) : FourDeedsAndPursuit.analogy true other = true ↔ other = true := by
  rw [(FourDeedsAndPursuit.consequence true other).2]
  simp

/-! Psa.33.15 |  | Why distinguish making a vow from carrying it out?
The discussion alongside the call to turn away from evil counts these as separate stages in its critical comparison. When the vow has been made, the count reaches two exactly when it is also fulfilled. -/
theorem vow (kept : Bool) : VowAsAltar.fault true kept = 2 ↔ kept = true := by
  rw [(VowAsAltar.consequence true kept).2]
  simp

/-! Psa.33.22 |  | By how much do the two counts in the discussion differ?
The psalm is cited in a discussion of repeated warnings. The Rabbis and Abba Shaul differ by one in the recorded counts. -/
theorem counts (n : Nat) : n = VaultedChamberAfterWarnings.abbaShaulCount ↔ n = VaultedChamberAfterWarnings.rabbisCount + 1 := by
  rw [((VaultedChamberAfterWarnings.textualCase VaultedChamberAfterWarnings.abbaShaulCount).2 (Nat.le_refl _)).2]

/-! Psa.34.10 |  | What does the image of all the bones speaking contribute to the dispute?
Rav Hisda’s use of the verse ties permission to recite to the condition of bodily covering. The equivalence is restricted to his position. -/
theorem bones (covered : Bool) :
    AllMyBonesShallSay.mayRecite Catalog.«rav-chisda» covered = true ↔ covered = true := by
  rw [(AllMyBonesShallSay.textualCase covered).2]

/-! Psa.34.15 | david | When does public humiliation change the outcome in the comparison?
The discussion puts the psalm’s complaint about people gathering against the speaker into David’s story. In the two-case comparison, changing the public-shaming flag affects the result only in the first case. -/
theorem humiliation (first : Bool) :
    DavidPublicHumiliation.retainsShare first false ≠ DavidPublicHumiliation.retainsShare first true ↔ first = true :=
  (DavidPublicHumiliation.consequence first).2

/-! Psa.34.15 | david | How does the second account describe David’s humiliation?
The account uses a bodily image to describe shame. Under its figurative description the absence of flow corresponds to the prior draining of colour. -/
theorem shame (drained : Bool) : DavidsBloodDidNotFlow.bloodFlows true drained = false ↔ drained = true := by
  rw [(DavidsBloodDidNotFlow.consequence drained).2]
  cases drained <;> decide

/-! Psa.36.1 |  | Does the verse forbid imitation or every confrontation?
One resolution reads the prohibition as directed at emulation. Changing the confrontation flag therefore cannot change the verdict when emulation is fixed. -/
theorem imitate (a b e : Bool) :
    ProvokingTheWickedInThisWorld.verseForbids a e = true ↔ ProvokingTheWickedInThisWorld.verseForbids b e = true := by
  rw [(ProvokingTheWickedInThisWorld.consequence a e).2,(ProvokingTheWickedInThisWorld.consequence b e).2]

/-! Psa.36.1 Pro.23.17 |  | Which circumstance matters in the second resolution?
The discussion distinguishes a personal dispute from a different cause. In its case of someone enjoying success, the model turns on whether the dispute concerns one’s own affairs. -/
theorem personal (own : Bool) : ProvokingTheWickedWhoseHourSmiles.mayProvoke true own = true ↔ own = false := by
  rw [(ProvokingTheWickedWhoseHourSmiles.textualCase own).2]
  cases own <;> decide

/-! Psa.36.11 |  | How does the comparison weigh arrogance against the other faults?
The promise to the meek accompanies a contrast with arrogance. The teaching assigns arrogance the combined weight of three ordinary cases. -/
theorem weight (n : Nat) : n = ArroganceAgainstAllTheOthers.weight true ↔ n = 3 * ArroganceAgainstAllTheOthers.weight false := by
  rw [ArroganceAgainstAllTheOthers.consequence.2]
  omega

/-! Psa.36.19 |  | Does a regional loss alone settle the question of relief?
The discussion cites the promise about days of famine. In the regional case its model still distinguishes a sown field from an unsown one. -/
theorem relief (sown : Bool) : SabbaticalYearDeduction.relief true sown = false ↔ sown = false :=
  (SabbaticalYearDeduction.consequence sown).2

/-! Psa.36.25 |  | Who is recognized in the account that quotes the verse about youth and age?
The imported account identifies Rabbi Akiva. The forward direction recovers the name from the identification and the reverse checks the named person. -/
theorem recognize (p : Person) : AkivaRecognized.identifiedAs p = true ↔ p = Catalog.«rabbi-akiva» := by
  refine ⟨AkivaRecognized.consequence.2 p,?_⟩
  intro h
  rw [h]
  exact AkivaRecognized.textualCase.2

/-! Psa.37.11 |  | How many entries occur in the list connected with failing strength?
The cited discussion puts fear, travel and wrongdoing in one list. This is a count of the text’s categories. -/
theorem strength (n : Nat) : n = ThreeWeakenAndFiveNearDeath.count ["פחד","דרך","עון"] ↔ n = 3 := by
  rw [ThreeWeakenAndFiveNearDeath.textualCase.2]

/-! Psa.38.2 |  | What does keeping silent change in the story about guarding one’s mouth?
The account contrasts the ability to report with the decision to refrain. Once ability is granted, the outcome depends on that decision. -/
theorem silence (quiet : Bool) : SilenceBeforeTheWicked.informs true quiet = true ↔ quiet = false := by
  cases quiet
  · rw [(SilenceBeforeTheWicked.textualCase true).2.2]; decide
  · rw [(SilenceBeforeTheWicked.textualCase true).2.1]; decide

/-! Psa.39.3 |  | Why can a list of seven names appear to have nine entries?
The discussion cites the pit in this psalm. Two additional expressions are considered separately from the seven names. The count depends on whether those expressions are included. -/
theorem names (expanded : Bool) : SevenNamesOfGehenna.countNames expanded = 9 ↔ expanded = true := by
  cases expanded
  · rw [SevenNamesOfGehenna.consequence.2.1]; decide
  · rw [SevenNamesOfGehenna.consequence.2.2]; decide

/-! Psa.39.8 Psa.88.21 | david | Why does the writing in the scroll surprise David?
The reading combines David’s sense that he has newly arrived with the discovery of an earlier record. Given that earlier writing, the first condition determines surprise. -/
theorem scroll (newly : Bool) : WrittenOfMeInTheScroll.surprised newly true = true ↔ newly = true := by
  rw [(WrittenOfMeInTheScroll.textualCase newly true).2]
  simp

end Bible.DawnAgreements

import Bible.Catalog
import VerifiedTalmud.TwoGoodShoots
import VerifiedTalmud.PsalmOfFlightNotLament
import VerifiedTalmud.RabbiEliezerOnTheEighthDay
import VerifiedTalmud.AhaExodusRedistribution
import VerifiedTalmud.KnotOfTefillinShown
import VerifiedTalmud.PlacesOfMiraclesFromTheSeaToJericho
import VerifiedTalmud.NoSongWhileDrowning
import VerifiedTalmud.ThreeInPharaohsCounsel
import VerifiedTalmud.MolekhRequiresHandingOverAndPassing
import VerifiedTalmud.LeavingTheBodyOvernight
import VerifiedTalmud.SonOfTheFallen
import VerifiedTalmud.AdamWithoutMeatNoahWithMeat
import VerifiedTalmud.NoahideVersesReadOtherwise
import VerifiedTalmud.BloodGivenForAtonementNotMisuse
import VerifiedTalmud.ClosenessAndRelations
import VerifiedTalmud.CursingOneWhoActsAsYourPeople
import VerifiedTalmud.RepentanceTearsTheDecree

namespace Bible.ActsAgreements

open Talmud

/-! Act.3.25 Gen.12.3 Gen.22.18 Rut.1.4 1Ki.14.21 1Ki.14.31 2Ch.12.13 | ruth naamah abraham | Which two women illustrate the blessing of the kindreds in the discussion of Abraham?
Peter speaks of all the kindreds and Abraham’s seed. Yevamot’s reading of the blessing names Ruth the Moabite and Naama the Ammonitess. The latter is Roboam’s mother in Kings and Chronicles. Using the two shared persons, membership among the two examples is exactly equality to one of these two women. This bounds the examples chosen in the discussion, not the promise in Acts. -/
theorem kindreds (p : Talmud.Person) :
    (TwoGoodShoots.shoot 0 = some p ∨ TwoGoodShoots.shoot 1 = some p) ↔ (p = Catalog.ruth ∨ p = Catalog.naamah) := by
  have names : TwoGoodShoots.shoot 0 = some Catalog.ruth ∧ TwoGoodShoots.shoot 1 = some Catalog.naamah := TwoGoodShoots.textualCase.2
  rw [names.1,names.2]
  simp [eq_comm]

/-! Act.4.25 Act.4.26 Act.4.27 Psa.2.1 Psa.2.2 Psa.3.1 2Sa.15.14 | david absalom jesus gentile | Whose flight supplies the other side of the comparison with the raging nations?
Acts attributes the words about the nations to David and applies them to the gathering against Jesus. Berakhot compares the nations’ conflict with trouble within David’s own house. Its model of the next psalm identifies the son from whom David fled. This fixes Absalom without making him a participant in the gathering in Acts. -/
theorem flight (p : Talmud.Person) :
    PsalmOfFlightNotLament.fledFrom Catalog.david = some p ↔ p = Catalog.absalom := by
  have flight : PsalmOfFlightNotLament.fledFrom Catalog.david = some Catalog.absalom := PsalmOfFlightNotLament.textualCase.2
  rw [flight]
  simp [eq_comm]

/-! Act.7.8 Gen.21.4 Lev.12.3 | abraham isaac | What can be carried from the eighth-day rule to the case of Isaac?
Stephen says Abraham circumcised Isaac on the eighth day, as in Genesis. Shabbat reads the corresponding day in Leviticus as allowing the act even on the Sabbath. Once the eighth day is fixed, varying the weekday flag cannot change the model’s answer. This does not assign a weekday to Isaac’s circumcision. -/
theorem eighth (weekdayA weekdayB : Bool) :
    RabbiEliezerOnTheEighthDay.overrides true weekdayA = true ↔ RabbiEliezerOnTheEighthDay.overrides true weekdayB = true := by
  exact ⟨fun _ => (RabbiEliezerOnTheEighthDay.textualCase _).2,fun _ => (RabbiEliezerOnTheEighthDay.textualCase _).2⟩

/-! Act.7.30 Act.7.31 Act.7.32 Act.7.33 Exo.3.2 Exo.3.3 Exo.3.4 Exo.3.5 | moses sinai | Which verse opening is added while the distribution still takes three days?
Stephen moves from the bush to the instruction to remove shoes. In the discussion of Exodus 3 the revised sequence joins the first two openings and makes room for verse five, the verse of holy ground. The flattened lists show exactly which additional verse is available to a reader using the revised sequence. -/
theorem holyGround (v : Nat) :
    v ∈ AhaExodusRedistribution.revised.flatten ↔ v ∈ AhaExodusRedistribution.initial.flatten ∨ v = 5 := by
  rw [AhaExodusRedistribution.textualCase.2.2]
  simp

/-! Act.7.31 Act.7.32 Exo.3.6 | abraham isaac israel moses | How does the count in Berakhot relate to the fear of looking in Stephen’s speech?
After naming Abraham, Isaac and Jacob, Stephen says Moses was terrified and dared not look. The discussion of Exodus counts hiding the face, fear and refraining from looking. Under its assumption of one reward per act, the two counts must both equal three. The reward count belongs to that discussion. -/
theorem beholding (acts rewards : Nat) : (acts = 3 ∧ rewards = acts) ↔ (acts = 3 ∧ rewards = 3) := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,(KnotOfTefillinShown.textualCase acts rewards).2 a b⟩
  · rintro ⟨a,b⟩
    exact ⟨a,b.trans a.symm⟩

/-! Act.7.35 Act.7.36 Exo.14.16 Exo.14.21 Exo.14.22 | moses red-sea israel | What makes the Red Sea an explicitly attested crossing in the list of miracles?
Stephen names the sea among the sites of Moses’ signs. Exodus directs the passage on dry ground and then describes it. Berakhot lists crossings among places of miracles. With the crossing fixed, its test for explicit attestation depends on whether a verse states it. This separates the site from the evidence offered for it. -/
theorem crossing (stated : Bool) :
    PlacesOfMiraclesFromTheSeaToJericho.explicitMiracle true stated = true ↔ stated = true := by
  rw [(PlacesOfMiraclesFromTheSeaToJericho.consequence true stated).2]
  simp

/-! Act.7.36 Exo.14.20 Exo.14.27 Exo.14.28 | moses red-sea egypt | What additional distinction does the discussion of the night at sea make?
Stephen’s summary speaks of wonders at the Red Sea. Exodus describes the night of separation and the return of the water. Megillah asks about permission for the angels to sing while people are drowning. In that model permission to sing holds exactly when the drowning flag is false. The subject of this restriction matters when comparing the song of Israel. -/
theorem song (drowning : Bool) : NoSongWhileDrowning.songAllowed drowning = true ↔ drowning = false := by
  have h := not_congr (NoSongWhileDrowning.textualCase drowning).2
  simpa only [Bool.not_eq_false,Bool.not_eq_true] using h

/-! Act.7.19 Act.7.36 Exo.14.23 Exo.14.27 Gen.9.11 | egypt red-sea moses | If bringing another flood is excluded, does the water argument have a second branch?
Acts recalls the mistreatment of the infants and the signs at sea. Sotah distinguishes God bringing a flood from people entering the water. Exodus describes entry in pursuit and the return of the water. When the first branch is excluded, a negative result of the two-branch test is equivalent to excluding their own entry too. -/
theorem water (enter : Bool) : ThreeInPharaohsCounsel.byWater false enter = false ↔ enter = false := by
  rw [(ThreeInPharaohsCounsel.textualCase false enter).2.2]
  simp

/-! Act.7.40 Act.7.41 Act.7.42 Act.7.43 Lev.18.21 | molech rephan | What further facts would a liability ruling about Moloch require?
Stephen mentions carrying the tabernacle of Moloch. Leviticus mentions giving offspring. Sanhedrin’s test requires both handing over and passing through. The name in the speech alone establishes neither act. Failure of the test is equivalent to the absence of at least one of the two acts. -/
theorem moloch (handed passed : Bool) :
    MolekhRequiresHandingOverAndPassing.molekhLiable handed passed = false ↔ ¬ (handed = true ∧ passed = true) := by
  rw [(MolekhRequiresHandingOverAndPassing.consequence handed passed).2]
  cases handed <;> cases passed <;> decide

/-! Act.13.27 Act.13.28 Act.13.29 Act.13.30 Deu.21.22 Deu.21.23 | jesus | Which distinction in the overnight rule is left open in the speech at Antioch?
Paul describes taking the body down from the tree and laying it in a sepulchre. Deuteronomy addresses leaving a body overnight. Sanhedrin distinguishes delay for honour from another delay. On the overnight assumption, removing the honour exception is exactly what makes the imported test positive. The order in Acts alone gives no hour. -/
theorem burial (honour : Bool) : LeavingTheBodyOvernight.transgresses true honour = true ↔ honour = false := by
  cases honour
  · exact ⟨fun _ => rfl,fun _ => (LeavingTheBodyOvernight.textualCase false).2.1⟩
  · rw [(LeavingTheBodyOvernight.consequence true).2]
    decide

/-! Act.15.13 Act.15.14 Act.15.15 Act.15.16 Act.15.17 Act.15.18 Amo.9.11 Amo.9.12 | james-g2385i david gentile | Which extra condition gives the title in the discussion of David’s fallen tabernacle?
James cites the rebuilding of David’s tabernacle in speaking of the nations. Sanhedrin uses the image of the fallen booth in a question about a title for the Messiah. With the verse present, the additional condition for the imported title is the messianic identification. That condition is part of the discussion and is kept distinct from the act of rebuilding. -/
theorem fallenBooth (messianic : Bool) : SonOfTheFallen.called messianic true = true ↔ messianic = true := by
  cases messianic
  · rw [(SonOfTheFallen.consequence true).2.2]
  · exact ⟨fun _ => rfl,fun _ => (SonOfTheFallen.consequence true).2.1⟩

/-! Act.15.19 Act.15.20 Act.15.28 Act.15.29 Gen.9.3 Gen.9.4 | gentile noah | Does the earlier permission to eat meat include a limb taken from a living animal?
The letter to Gentile believers names things strangled and blood separately. Sanhedrin on Genesis contrasts permission for descendants of Noah with the exception concerning a limb taken from a living animal. With the recipients fixed, the imported permission is equivalent to absence of that exception. This comparison does not equate either phrase in the letter with the Talmudic category. -/
theorem living (fromLiving : Bool) :
    AdamWithoutMeatNoahWithMeat.meatPermitted true fromLiving = true ↔ fromLiving = false := by
  cases fromLiving
  · exact ⟨fun _ => rfl,fun _ => (AdamWithoutMeatNoahWithMeat.consequence true).2.1⟩
  · rw [(AdamWithoutMeatNoahWithMeat.consequence true).2.2]
    decide

/-! Act.15.19 Act.15.20 Act.15.21 Act.21.25 Gen.9.4 Gen.9.7 | gentile moses | Can a resemblance between the list in Acts and a Genesis verse settle how a prohibition is derived?
The letter is recalled in Jerusalem. A separate discussion in Sanhedrin distinguishes readings of the verses behind Noahide prohibitions. Even if a proposed act has been marked as listed, the imported derivation still requires the view that reads the verse as prohibitory. This keeps a comparison of lists separate from a claim about the origin of the letter. -/
theorem derivation (firstView : Bool) :
    NoahideVersesReadOtherwise.verseForbids firstView true = true ↔ firstView = true := by
  rw [(NoahideVersesReadOtherwise.consequence firstView true).2]
  simp

/-! Act.15.20 Act.15.29 Lev.17.10 Lev.17.11 Lev.17.12 |  | Does exemption from the technical rule of misuse settle the instruction to abstain from blood?
Acts lists blood among the things to avoid. Leviticus speaks of life and blood given for atonement on the altar. The separate question in Meilah is whether the rule of misuse of consecrated property applies. With consecration fixed, that rule applies in the model exactly when the atonement designation is absent. It is not a test for permission to eat blood. -/
theorem blood (atonement : Bool) :
    BloodGivenForAtonementNotMisuse.misuseApplies true atonement = true ↔ atonement = false := by
  rw [(BloodGivenForAtonementNotMisuse.textualCase true atonement).2]
  simp

/-! Act.15.20 Act.15.29 Lev.18.6 |  | What additional question about scope arises when the letter’s sexual prohibition is compared with Leviticus?
Acts names fornication. The discussion on the opening prohibition in Leviticus distinguishes a narrower reading concerning forbidden relations from a broader reading concerning closeness. Using the imported codes, a threshold accepting Rabbi Pedat’s scope but excluding Ulla’s must be exactly one. The comparison does not choose a scope for the letter. -/
theorem scope (limit : Nat) :
    ClosenessAndRelations.scope Talmud.Catalog.«rabbi-pedat» ≤ limit ∧ limit < ClosenessAndRelations.scope Talmud.Catalog.«ulla» ↔ limit = 1 := by
  rw [ClosenessAndRelations.textualCase.2,ClosenessAndRelations.consequence.2.1]
  omega

/-! Act.23.2 Act.23.3 Act.23.4 Act.23.5 Exo.22.28 | paul ananias-g0367i | What conditions does Makkot examine in the verse Paul cites after the rebuke?
Paul cites the prohibition about speaking evil of a ruler and says he had not recognized the high priest. Makkot reads the phrase “your people” in connection with the conduct of the person cursed. The model’s consequence requires both a curse and that further condition. The comparison supplies no judgement about the conduct of Ananias. -/
theorem ruler (curse conduct : Bool) :
    CursingOneWhoActsAsYourPeople.flogged curse conduct = true ↔ curse = true ∧ conduct = true := by
  cases conduct
  · rw [(CursingOneWhoActsAsYourPeople.consequence curse).2]
    simp
  · rw [(CursingOneWhoActsAsYourPeople.textualCase curse).2]
    simp

/-! Act.28.25 Act.28.26 Act.28.27 Act.28.28 Isa.6.9 Isa.6.10 | isaiah paul | Which inference about the need for healing enters the discussion of Isaiah?
Acts ends the quotation with turning and healing. Rosh Hashanah relates what needs healing to a sentence already passed. In that model the test with a need for healing fixed reduces to identifying a decree. The treatment of repentance applies even after the decree. Neither premise ascribes a decree to a named listener at Rome. -/
theorem healing (decree : Bool) :
    RepentanceTearsTheDecree.healingMeansDecree true decree = true ∧ RepentanceTearsTheDecree.decreeTorn true false = true ↔ decree = true := by
  rw [(RepentanceTearsTheDecree.consequence decree).2,(RepentanceTearsTheDecree.textualCase false).2]
  simp

end Bible.ActsAgreements

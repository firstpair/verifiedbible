import VerifiedTalmud.AbbahuRainAndGrowth
import VerifiedTalmud.AdamWithoutMeatNoahWithMeat
import VerifiedTalmud.AllThisAndOnlyPerhaps
import VerifiedTalmud.AngelsFromTheRiver
import VerifiedTalmud.AtonementBeforeSlaughter
import VerifiedTalmud.BaladanSonAndServantHonor
import VerifiedTalmud.BlemishAfterReceivingBlood
import VerifiedTalmud.BoatsOnTheFutureRiver
import VerifiedTalmud.CoinsWithoutAMoneyChanger
import VerifiedTalmud.CowsThatSangTowardTheArk
import VerifiedTalmud.EighthDayJoyAndGrief
import VerifiedTalmud.ElderWhoIsASage
import VerifiedTalmud.ElishaTwoPieces
import VerifiedTalmud.EzraTenOrdinancesAndTheThreeDays
import VerifiedTalmud.FestivalJourneyFirstAndSecondTemple
import VerifiedTalmud.FirstRainInKislevForTheSages
import VerifiedTalmud.FortyYearsToAMastersMind
import VerifiedTalmud.FourThingsTearUpTheDecree
import VerifiedTalmud.FromHisOwnNotFromTheCommunity
import VerifiedTalmud.GentileWhoRestsOnAnyDay
import VerifiedTalmud.HeadAndFeetNotIncluded
import VerifiedTalmud.HisdaAndTwoMinimumPeriods
import VerifiedTalmud.IronFloatsForMoses
import VerifiedTalmud.JobAfterMosesMustBeAnIsraelite
import VerifiedTalmud.JoshuaCurseScope
import VerifiedTalmud.LeaderOnAFastDay
import VerifiedTalmud.LeftHandPushesRightHandDraws
import VerifiedTalmud.MosesAaronCounterfactual
import VerifiedTalmud.NightAndDayOfTheNewMonth
import VerifiedTalmud.NoSongWhileDrowning
import VerifiedTalmud.NoahAltarRequirement
import VerifiedTalmud.NoahideVersesReadOtherwise
import VerifiedTalmud.OathOfAWifeAgainstOneWitness
import VerifiedTalmud.OilFrankincenseWheatAndBarley
import VerifiedTalmud.OneWitnessInference
import VerifiedTalmud.PartnersInTorah
import VerifiedTalmud.SinsThatBringLeprosy
import VerifiedTalmud.SisterOfAaronNotOfMoses
import VerifiedTalmud.SpareWifeForTheHighPriest
import VerifiedTalmud.SuspectingTheInnocent
import VerifiedTalmud.ThighHiddenAndWalkingHumbly
import VerifiedTalmud.TorahAndKindnessEarnTwoPortions
import VerifiedTalmud.TwoMajoritiesForASingleLog
import VerifiedTalmud.WhatIsSoldWithAShip
import VerifiedTalmud.WitnessMaySpeakForAcquittal
import VerifiedTalmud.WomanEquatedWithManForPunishments
import VerifiedTalmud.WrestlingTillDawnAndTheScholarAlone

namespace Bible.Parallels
open Talmud

/-! Ezk.27.5 Ezk.27.7 | ezekiel tyre | When does the sale of a ship include all seven categories?
Ezekiel names the mast and sail. The sale discussion counts four categories of fittings and three further categories that depend on the wording of the sale. -/
theorem shipSale (inclusive : Bool) :
    inclusive = true ↔ WhatIsSoldWithAShip.soldItems 4 3 inclusive = 7 := by
  obtain ⟨plain, full⟩ := WhatIsSoldWithAShip.textualCase.2
  cases inclusive
  · rw [plain]
    decide
  · rw [full]
    decide

/-! Ezk.47.5 Isa.33.21 | ezekiel isaiah | Which proposed crossings of the future river does the discussion rule out?
The discussion reads the two passages together. Its flags cover swimming, a small boat and a large ship. The empty selection means that none of these exclusions has been triggered. -/
theorem river (swim small large : Bool) :
    (swim = true ∨ small = true ∨ large = true) ↔
      BoatsOnTheFutureRiver.crossable swim small large = false := by
  obtain ⟨empty, swimming, boat⟩ := (BoatsOnTheFutureRiver.textualCase swim small large).2
  cases swim
  · cases small
    · cases large
      · rw [empty]
        decide
      · decide
    · rw [(BoatsOnTheFutureRiver.textualCase false true large).2.2.2]
      simp
  · rw [swimming]
    simp

/-! 2Ki.6.5 2Ki.6.6 | elisha elijah moses | What transfers from the floating iron to the argument about Moses?
The Talmud extends Elisha’s example to his teachers by a comparative argument. In its three-rank model, the result for Moses recovers the premise about Elisha as well. -/
theorem floating (exampleHolds : Bool) :
    exampleHolds = true ↔ IronFloatsForMoses.floatsFor 0 exampleHolds = true := by
  rw [(IronFloatsForMoses.consequence exampleHolds).2.1,
      (IronFloatsForMoses.textualCase exampleHolds).2]

/-! Exo.14.20 | moses | When does the commentary withhold permission for the angels to sing?
The interpretation hears a restraint on angelic song in the words about the night. It concerns the time of drowning, separately from the later human song. -/
theorem song (drowning : Bool) :
    drowning = true ↔ NoSongWhileDrowning.songAllowed drowning = false :=
  (NoSongWhileDrowning.textualCase drowning).2.symm

/-! Exo.15.20 | miriam aaron moses | What timing would explain Miriam’s designation as Aaron’s sister?
The discussion places her prophecy before Moses was born. Fix the prophecy as given and compare the two possible birth statuses. -/
theorem miriam (born : Bool) :
    born = false ↔ SisterOfAaronNotOfMoses.prophesiedEarly born true = true := by
  cases born
  · rw [SisterOfAaronNotOfMoses.textualCase.2]
    simp
  · rw [SisterOfAaronNotOfMoses.consequence.2]
    simp

/-! 1Ki.17.1 1Ki.17.7 | elijah | Does the dry brook by itself establish both parts of the oath?
The dry brook is attributed to missing rain. With rain fixed as absent, the full withholding of both dew and rain still depends on the dew. -/
theorem drought (dew : Bool) :
    dew = false ↔ JoshuaCurseScope.withheld dew false = true := by
  rw [(JoshuaCurseScope.consequence dew false).2]
  simp

/-! Deu.11.14 | moses | Which opinion puts the first rain one month later?
The biblical verse names the rains. With Nisan numbered one, the two dates supplied in the discussion are months eight and nine. -/
theorem firstRain (sages : Bool) :
    sages = true ↔ FirstRainInKislevForTheSages.firstRainMonth sages =
      FirstRainInKislevForTheSages.firstRainMonth false + 1 := by
  obtain ⟨later, earlier⟩ := FirstRainInKislevForTheSages.consequence.2
  cases sages
  · rw [earlier]
    decide
  · rw [later, earlier]
    decide

/-! Isa.55.10 | isaiah | How many ordered stages does the commentary identify in the rain image?
The four positions record descent, saturation, birth and growth. The ordering comes from the actual word positions in the imported passage. -/
theorem growth (n : Nat) :
    n = 4 ↔ AbbahuRainAndGrowth.phases.Pairwise (· < ·) ∧
      n = AbbahuRainAndGrowth.phases.length := by
  obtain ⟨ordered, count⟩ := AbbahuRainAndGrowth.textualCase.2
  rw [count]
  exact ⟨fun h => ⟨ordered, h⟩, fun h => h.2⟩

/-! Isa.55.1 Exo.15.22 | isaiah moses | At which of two neighboring intervals does the gap become too long?
The commentary identifies water with Torah and links the three days without water to the spacing of public reading. Compare only the two boundary cases. -/
theorem gap (days : Nat) (boundary : days = 2 ∨ days = 3) :
    days > 2 ↔ EzraTenOrdinancesAndTheThreeDays.withoutTorahTooLong days = true := by
  obtain ⟨three, two⟩ := EzraTenOrdinancesAndTheThreeDays.consequence.2
  rcases boundary with h | h
  · rw [h, two]
    decide
  · rw [h, three]
    decide

/-! Gen.32.24 | israel | How does the night at the ford enter the rule about going out alone?
The discussion reads the period before dawn as darkness. Compare the night restriction for a scholar with the darkness flag in the account of the solitary encounter. -/
theorem ford (dark : Bool) :
    WrestlingTillDawnAndTheScholarAlone.goesOutAlone true dark = false ↔
    WrestlingTillDawnAndTheScholarAlone.attacked true dark = true := by
  rw [(WrestlingTillDawnAndTheScholarAlone.textualCase dark).2,
      (WrestlingTillDawnAndTheScholarAlone.consequence dark).2]
  cases dark <;> decide

/-! Gen.8.20 | noah | What condition does Noah’s altar illustrate in the discussion?
The altar is a narrative detail in Genesis. The later discussion makes use of an altar the criterion in its specific liability question. -/
theorem altar (onAltar : Bool) :
    onAltar = true ↔ NoahAltarRequirement.liable onAltar = true :=
  (NoahAltarRequirement.consequence onAltar).2.symm

/-! Gen.9.3 Gen.9.4 Gen.1.29 | noah adam | How does the later permission to eat meat differ from the earlier provision?
The commentary contrasts Adam with Noah’s descendants and adds the restriction concerning a living animal. Both qualifications are needed in this model. -/
theorem food (later living : Bool) :
    (later = true ∧ living = false) ↔ AdamWithoutMeatNoahWithMeat.meatPermitted later living = true := by
  cases living
  · cases later
    · rw [(AdamWithoutMeatNoahWithMeat.textualCase false).2]
      decide
    · rw [(AdamWithoutMeatNoahWithMeat.consequence true).2.1]
      decide
  · rw [(AdamWithoutMeatNoahWithMeat.consequence later).2.2]
    simp

/-! Exo.12.18 | moses | How does the evening boundary give seven days?
The interval from the evening ending the fourteenth through the twenty-first counts dates fifteen to twenty-one inclusively. -/
theorem feast (duration : Nat) :
    duration = 21 - 14 ↔ duration = HeadAndFeetNotIncluded.days 15 21 := by
  rw [(HeadAndFeetNotIncluded.consequence 15 21).2 rfl rfl]

/-! 1Sa.6.12 |  | When do the two readings of the cows’ song differ?
One interpretation requires both turning and singing. The other requires singing alone. The only disagreement occurs with song and no turning. -/
theorem cows (turn sing : Bool) :
    (turn = false ∧ sing = true) ↔
    (CowsThatSangTowardTheArk.yohananReading turn sing = true ∧
     CowsThatSangTowardTheArk.zutraReading turn sing = false) := by
  have entails := (CowsThatSangTowardTheArk.textualCase turn sing).2
  constructor
  · rintro ⟨rfl, rfl⟩
    decide
  · rintro ⟨song, no⟩
    cases turn <;> cases sing <;> simp_all [CowsThatSangTowardTheArk.yohananReading,
      CowsThatSangTowardTheArk.zutraReading]

/-! 2Ki.2.12 | elisha elijah | How does the doubled cry relate to the two pieces of clothing?
Compare the commentary’s count of one for each parental term with the two pieces in the verse. The second imported result supplies the strict lower bound. -/
theorem pieces (n : Nat) :
    (n = 2 ∧ 1 < n) ↔ (n = 1 + 1 ∧ 1 < n) := by
  have count := (ElishaTwoPieces.textualCase 1 1).2 rfl rfl
  constructor
  · exact fun h => ⟨h.1.trans count.symm, h.2⟩
  · exact fun h => ⟨h.1.trans count, (ElishaTwoPieces.consequence n).2 (h.1.trans count)⟩

/-! 2Ki.5.23 2Ki.5.26 | gehazi elisha naaman | How many items in the rebuke go beyond what Gehazi received?
The discussion counts silver and garments as two categories in a list of eight. Compare the remainder with the count needed to complete the list. -/
theorem gifts (other : Nat) :
    other + 2 = 8 ↔ other = LeftHandPushesRightHandDraws.untaken 8 2 := by
  rw [LeftHandPushesRightHandDraws.consequence.2]
  omega

/-! 2Ki.5.23 2Ki.5.27 | gehazi naaman | Which of three examples is left when only the oath is in question?
The commentary associates Gehazi’s story with the oath example in a larger list. Only its classification in that list is modeled. -/
theorem oathCase (oath : Bool) :
    oath = false ↔ SinsThatBringLeprosy.leprosyFor false oath false = false := by
  rw [(SinsThatBringLeprosy.textualCase false oath false).2]
  simp

/-! Deu.19.15 | moses | What does the transferred witness count exclude?
In the comparison under discussion both counts equal the two-witness baseline. The imported inference excludes a single witness in the target case. -/
theorem witnesses (target : Nat) :
    target = 2 ↔ (1 < target ∧ target ≤ 2) := by
  constructor
  · exact fun h => ⟨(OneWitnessInference.consequence 2 target).2 rfl h, Nat.le_of_eq h⟩
  · omega

/-! Deu.19.15 |  | Does a single witness suffice to explain the oath under discussion?
The commentary raises two objections to classifying this oath as a Torah oath. Hold the land objection absent and examine the purpose of collection. -/
theorem collecting (collect : Bool) :
    collect = false ↔ OathOfAWifeAgainstOneWitness.torahOathPossible collect false = true := by
  obtain ⟨permitted, blocked⟩ := (OathOfAWifeAgainstOneWitness.consequence false).2
  cases collect
  · rw [permitted]
    simp
  · rw [blocked]
    decide

/-! Exo.12.18 Lev.23.32 | moses | Which account permits the midnight case to distinguish the two readings?
The discussion compares two scriptural endpoints. Its disagreement test requires the midnight case and the alternative to Abaye’s account. -/
theorem midnight (abaye midnightCase : Bool) :
    (midnightCase = true ∧ abaye = false) ↔
    NightAndDayOfTheNewMonth.viewsDiffer abaye midnightCase = true := by
  rw [(NightAndDayOfTheNewMonth.consequence abaye midnightCase).2]
  exact and_comm

/-! Exo.21.29 | moses | Does the distinction between men and women change the negative obligation in this comparison?
Fix the command as negative. The conclusion is uniform in the time restriction and applies in both cases of the personal distinction. -/
theorem obligation (timeBound : Bool) :
    WomanEquatedWithManForPunishments.bound true timeBound false = true ↔
    WomanEquatedWithManForPunishments.bound false timeBound false = true :=
  ⟨fun _ => (WomanEquatedWithManForPunishments.textualCase false timeBound).2,
   fun _ => (WomanEquatedWithManForPunishments.textualCase true timeBound).2⟩

/-! Ezk.15.4 | ezekiel | Why must the two measurements of a single log be checked separately?
Rav Pappa’s reading requires a strict majority in each dimension. Failure of either threshold excludes the combined judgment. -/
theorem measures (d t a c : Nat) :
    (d < t / 2 + 1 ∨ a < c / 2 + 1) ↔
    ¬ TwoMajoritiesForASingleLog.passes d t a c := by
  rw [(TwoMajoritiesForASingleLog.consequence d t a c).2]
  omega

/-! Ezr.2.64 | ezra | When does the festival travel discussion give the longer interval?
The assembly count supplies context for the comparison of Temple periods. Hold the ordinary ordering fixed. The two intervals of travel come from the commentary. -/
theorem interval (first : Bool) :
    first = true ↔ FestivalJourneyFirstAndSecondTemple.travelDays false first = 15 :=
  (FestivalJourneyFirstAndSecondTemple.textualCase first).2.symm

/-! Gen.8.22 | noah | Is the seventh day essential to the discussion’s example of rest?
The commentary tests its reading of unceasing day and night with a second weekday. Compare the two classifications for a fixed rest flag. -/
theorem weekday (rest : Bool) :
    GentileWhoRestsOnAnyDay.liable rest 2 = true ↔
    GentileWhoRestsOnAnyDay.liable rest 7 = true := by
  rw [(GentileWhoRestsOnAnyDay.textualCase rest).2]
  obtain ⟨yes, no⟩ := GentileWhoRestsOnAnyDay.consequence.2
  cases rest
  · rw [no]
  · rw [yes]

/-! Jol.2.13 Jon.3.10 | joel-h3100t jonah | Does an outward sign substitute for a change in conduct?
The fast-day discussion reads the appeal to rend the heart alongside Nineveh’s deeds. Varying the outward sign leaves the test of conduct unchanged. -/
theorem deeds (outward changed : Bool) :
    changed = true ↔ LeaderOnAFastDay.accepted outward changed = true := by
  obtain ⟨no, yes⟩ := (LeaderOnAFastDay.textualCase outward).2
  cases changed
  · rw [no]
  · rw [yes]

/-! Lev.16.14 | aaron | Which timing makes the stated blemish disqualifying in the commentary?
Hold the presence of the blemish fixed. The discussion distinguishes the cases by whether it preceded receipt of the blood. -/
theorem timing (earlier : Bool) :
    earlier = false ↔ BlemishAfterReceivingBlood.bullFit true earlier = true := by
  rw [(BlemishAfterReceivingBlood.textualCase earlier).2]
  cases earlier <;> decide

/-! Lev.16.6 | aaron | Why is the first atonement read as confession?
The commentary distinguishes verbal confession from a later rite by the absence of blood at this stage. -/
theorem confession (available : Bool) :
    available = false ↔ AtonementBeforeSlaughter.byWords available = true :=
  (AtonementBeforeSlaughter.textualCase available).2.symm

/-! Lev.16.6 | aaron | Does private ownership alone meet the source requirement?
Even with private ownership fixed, the commentary excludes purchase with tithe funds. -/
theorem funds (tithe : Bool) :
    tithe = false ↔ FromHisOwnNotFromTheCommunity.validSource true tithe = true :=
  (FromHisOwnNotFromTheCommunity.consequence tithe).2.symm

/-! Lev.16.6 | aaron | What changes when the household provision is extended to a second substitute?
The commentary counts a substitute priest in both views. Rabbi Yehuda’s view adds a second person. -/
theorem standIns (yehuda : Bool) :
    yehuda = true ↔ SpareWifeForTheHighPriest.standIns yehuda =
      SpareWifeForTheHighPriest.standIns false + 1 := by
  obtain ⟨two, one⟩ := SpareWifeForTheHighPriest.consequence.2
  cases yehuda
  · rw [one]
    decide
  · rw [two, one]
    decide

/-! Lev.5.11 |  | When is oil required in the comparison of meal offerings?
The discussion names two exceptions. Exclude the second to isolate the poor person’s offering for sin in this verse. -/
theorem oil (sinOffering : Bool) :
    sinOffering = false ↔ OilFrankincenseWheatAndBarley.requiresOil sinOffering false = true :=
  (OilFrankincenseWheatAndBarley.textualCase sinOffering).2.symm

/-! Lev.9.1 Lev.10.1 Lev.10.2 | aaron moses | How can grief on the eighth day affect an inference from its joy?
The commentary tests the inference with both events on the same day. Given joy, the refutation succeeds in the model only without the grief. -/
theorem eighthDay (grief : Bool) :
    grief = false ↔ EighthDayJoyAndGrief.refutes true grief = true := by
  rw [(EighthDayJoyAndGrief.textualCase grief).2]
  cases grief <;> decide

/-! Num.12.14 | miriam | When does the combination of the two minimum periods attain its lower bound?
The discussion gives two separate minima. Equality at the sum forces both terms to be minimal at once. -/
theorem periods (a b : Nat) (limits : HisdaAndTwoMinimumPeriods.terms a b) :
    (a = 30 ∧ b = 7) ↔ a + b = 37 :=
  ((HisdaAndTwoMinimumPeriods.textualCase a b).2 limits).2.symm

/-! Num.20.12 | moses aaron | What does the counterfactual say if the time is held fixed?
The argument supposes belief would have deferred the outcome. Given that the outcome is due now, its conditional requires absence of belief. -/
theorem meribah (believed : Bool) :
    believed = false ↔ MosesAaronCounterfactual.claim believed true :=
  (MosesAaronCounterfactual.consequence believed).2.symm

/-! Num.35.30 |  | How does the direction of an argument affect a witness’s role?
In the capital case considered, the discussion distinguishes speaking for acquittal from speaking for conviction. -/
theorem acquittal (favorable : Bool) :
    favorable = true ↔ WitnessMaySpeakForAcquittal.witnessMaySpeak favorable true = true := by
  rw [(WitnessMaySpeakForAcquittal.textualCase favorable).2]

/-! Sng.8.7 |  | Which timing distinguishes partnership from the later offer of payment?
The reading concerns support arranged before study. The prior agreement is both necessary and sufficient in this two-case comparison. -/
theorem partnership (prior : Bool) :
    prior = true ↔ PartnersInTorah.shares prior = true :=
  (PartnersInTorah.consequence prior).2.symm

/-! Zep.2.3 | zephaniah-h6846h | Why does the word perhaps matter even if everything asked has been done?
Hold full compliance fixed. The discussion’s reading preserves the uncertainty of the outcome. -/
theorem perhaps (certain : Bool) :
    certain = false ↔ AllThisAndOnlyPerhaps.onlyPerhaps true certain = true :=
  (AllThisAndOnlyPerhaps.consequence certain).2.symm

/-! Isa.55.1 Isa.32.20 | isaiah | How do the two readings of water as Torah compare?
One discussion tests the combination of study and kindness. The other associates the same pair with the two portions. The two tests agree for every assignment of the two flags. -/
theorem waterAndStudy (study kindness : Bool) :
    FortyYearsToAMastersMind.masters study kindness = true ↔
    TorahAndKindnessEarnTwoPortions.inherits study kindness = true := by
  apply Iff.trans (FortyYearsToAMastersMind.consequence study kindness).2
  obtain ⟨both, absent⟩ := (TorahAndKindnessEarnTwoPortions.consequence study).2
  cases kindness
  · rw [absent]
    simp
  · cases study
    · decide
    · rw [both]
      simp

/-! Lam.3.23 |  | How many new companies correspond to a span of mornings?
The image of renewal each morning is applied to angelic companies in the commentary. The count rests on the explicit assumption of one company per day. -/
theorem mornings (companies days : Nat) :
    companies = days ↔ companies = days * 1 :=
  ⟨fun h => by rw [h, Nat.mul_one], (AngelsFromTheRiver.textualCase companies days).2⟩

/-! Mal.1.6 | malachi | How does the commentary illustrate the honor shown to a father?
The account contrasts the ordinary single royal name with the son’s inclusion of his father’s name. The comparison concerns the example in the discussion. -/
theorem honor (includesFather : Bool) :
    includesFather = true ↔ BaladanSonAndServantHonor.namesWritten includesFather = 2 := by
  obtain ⟨two, one⟩ := BaladanSonAndServantHonor.textualCase.2
  cases includesFather
  · rw [one]
    decide
  · rw [two]
    simp

/-! Mic.6.8 | micah-h4318k | Does the call to modesty disappear when a deed is public by nature?
The commentary argues from public acts to private acts. Take exactly one of the two descriptions at a time and compare their requirements. -/
theorem modesty :
    ThighHiddenAndWalkingHumbly.modest true false = true ↔
    ThighHiddenAndWalkingHumbly.modest false true = true := by
  obtain ⟨publicAct, privateAct⟩ := (ThighHiddenAndWalkingHumbly.consequence false false).2
  exact ⟨fun _ => privateAct, fun _ => publicAct⟩

/-! Num.20.12 Exo.4.1 Exo.4.6 | moses | Why does the commentary make innocence part of the argument about suspicion?
The discussion compares Moses’ doubt in Exodus with the later rebuke. With suspicion fixed, the status of the people suspected decides the classification. -/
theorem suspicion (innocent : Bool) :
    innocent = true ↔ SuspectingTheInnocent.stricken true innocent = true := by
  rw [(SuspectingTheInnocent.textualCase true innocent).2]
  simp

/-! Gen.9.4 | noah | What would it take for this verse to establish a prohibition in the dispute?
Keep the act’s inclusion in the text separate from the decision to derive a rule here. The second reading denies this derivation without deciding all other grounds. -/
theorem derivation (derives listed : Bool) :
    (listed = true ∧ derives = true) ↔
    NoahideVersesReadOtherwise.verseForbids derives listed = true := by
  rw [(NoahideVersesReadOtherwise.consequence derives listed).2]
  exact and_comm

/-! 2Ki.2.12 | elisha elijah | How does the later lament use Elisha’s cry to describe the loss of a teacher?
Rabbi Akiva borrows the cry and speaks of coins with no one to assess them. Keep possession fixed and test the need for someone who can explain what was learned. -/
theorem teacher (changer : Bool) :
    changer = false ↔ CoinsWithoutAMoneyChanger.canExchange true changer = false :=
  (CoinsWithoutAMoneyChanger.textualCase changer).2.symm

/-! Jon.3.10 Jol.2.13 | jonah joel-h3100t | Do the two fast-day discussions agree on what matters at Nineveh?
The two models allow different outward observances. Their judgments coincide when the same change of deeds is in view. -/
theorem nineveh (sackcloth fast changed : Bool) :
    ElderWhoIsASage.atonementBy sackcloth changed = true ↔
    LeaderOnAFastDay.accepted fast changed = true := by
  have first : ElderWhoIsASage.atonementBy sackcloth changed = true ↔ changed = true := by
    rw [(ElderWhoIsASage.consequence sackcloth changed).2]
  apply first.trans
  obtain ⟨no, yes⟩ := (LeaderOnAFastDay.textualCase fast).2
  cases changed
  · rw [no]
  · rw [yes]

/-! Jon.3.10 | jonah | Does the extra example of changing place alter the count of responses to a decree?
Nineveh supplies the change of deeds among the four examples. The second opinion adds change of place, leaving the first four in the count. -/
theorem changeOfPlace (includePlace : Bool) :
    includePlace = true ↔ FourThingsTearUpTheDecree.tearing includePlace =
      FourThingsTearUpTheDecree.tearing false + 1 := by
  obtain ⟨four, five⟩ := FourThingsTearUpTheDecree.textualCase.2
  cases includePlace
  · rw [four]
    decide
  · rw [five, four]
    decide

/-! Job.2.10 Gen.34.7 Exo.33.16 | job moses | What difference does the proposed early date of Job make?
One reading connects the two expressions about folly and places Job in Jacob’s time. The other two dates in the discussion are later than Moses. The equivalence compares those three proposals only. -/
theorem jobPeriod (era : Nat) (proposals : era = 0 ∨ era = 1 ∨ era = 2) :
    era = 0 ↔ JobAfterMosesMustBeAnIsraelite.afterMoses era = false := by
  obtain ⟨sheba, chaldeans, patriarchs⟩ := JobAfterMosesMustBeAnIsraelite.textualCase.2
  rcases proposals with h | h | h
  · rw [h, patriarchs]
    simp
  · rw [h, sheba]
    decide
  · rw [h, chaldeans]
    decide

end Bible.Parallels

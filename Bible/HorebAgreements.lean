import VerifiedTalmud.YohananAndTheMissingAttributeOfTheJudges
import VerifiedTalmud.NeckBecauseBloodFlowsByBreaking
import VerifiedTalmud.SendYouAtYourOwnDiscretion
import VerifiedTalmud.DeathsInTheWildernessEnded
import VerifiedTalmud.HosheaRemovedTheRoadGuards
import VerifiedTalmud.SunHeldForMoses
import VerifiedTalmud.SunStoodForThree
import VerifiedTalmud.FirstSanctityLasting
import VerifiedTalmud.SixtyCitiesOfArgov
import VerifiedTalmud.UncleanBirdNotATzippor
import VerifiedTalmud.GrandchildrenAndLongDwelling
import VerifiedTalmud.AshiTwoOpenings
import VerifiedTalmud.NothingBesidesHim
import VerifiedTalmud.TwoKingshipVerses
import VerifiedTalmud.WhiteMulesAndSorcery
import VerifiedTalmud.TeacherExileAcademy
import VerifiedTalmud.JudgingWithoutWagesFromMoses
import VerifiedTalmud.CommandmentsTestify
import VerifiedTalmud.HeavenlyCouncilVerses
import VerifiedTalmud.BewareIsAProhibition
import VerifiedTalmud.InterruptingForTheGreatName
import VerifiedTalmud.TeachingASonAsIfFromHoreb
import VerifiedTalmud.BookOfTheUprightIsDeuteronomy
import VerifiedTalmud.ReturnedFieldAndTheUntornDeed
import VerifiedTalmud.MeirAudibleShema
import VerifiedTalmud.WholeSectionNeedsIntent
import VerifiedTalmud.ArmBeforeHeadAndHeadBeforeArm
import VerifiedTalmud.TodayForDoingTheCommandments
import VerifiedTalmud.TodayToDoTomorrowReward
import VerifiedTalmud.TodayToPerform
import VerifiedTalmud.HunaAndTheLimitOfTheVerse
import VerifiedTalmud.CarvedImageOfTheGentile
import VerifiedTalmud.NicknamesForIdolatrousPlaces
import VerifiedTalmud.JudahAndTheCourtOfShem
import VerifiedTalmud.BlessingBeforeAndAfter
import VerifiedTalmud.ExactingToAnOliveBulk
import VerifiedTalmud.TwoSourcesForInvitation
import VerifiedTalmud.MegillaShownToMosesAndTheMinor

namespace Bible.HorebAgreements
open Talmud

/-! Deu.1.13 Deu.1.15 |  | Which word disappears between the request and the appointments?
The Hebrew request includes understanding alongside wisdom and recognition. Removing the third word of the four-word phrase preserves the order of the other words and yields the reported list. -/
theorem judges (xs : List String) : YohananAndTheMissingAttributeOfTheJudges.requested.take 2 ++ YohananAndTheMissingAttributeOfTheJudges.requested.drop 3 = xs ↔ YohananAndTheMissingAttributeOfTheJudges.found = xs := by
  rw [YohananAndTheMissingAttributeOfTheJudges.textualCase.2.1]

/-! Deu.1.21 Deu.12.21 |  | Why cite the warning against dismay in a discussion of another verse?
The Hebrew warning supplies a parallel for a proposed sense of breaking. The discussion then tests whether both requirements of that explanation hold. One requirement by itself is insufficient. -/
theorem wordplay (a b : Bool) : NeckBecauseBloodFlowsByBreaking.slaughterPlace a b = true ↔ a = true ∧ b = true :=
  (NeckBecauseBloodFlowsByBreaking.consequence a b).2

/-! Deu.1.23 Num.13.3 |  | Whose approval does Moses report?
Numbers addresses the commission to Moses. His later account says that the proposal pleased him. The commentary distinguishes his approval from a claim that God chose the plan. -/
theorem scouts (names : List String) : SendYouAtYourOwnDiscretion.approvedBy true false = names ↔ names = ["Moses"] := by
  rw [SendYouAtYourOwnDiscretion.consequence.2,eq_comm]

/-! Deu.2.16 Deu.2.14 Deu.2.17 |  | What event links the crossing of Zared with renewed speech?
The journey to the torrent lasts thirty-eight years and marks the passing of a generation. The reading takes the end of those deaths as the condition for the renewed address to Moses. -/
theorem zared (e : Bool) : DeathsInTheWildernessEnded.speechToMoses e = true ↔ e = true := by
  cases e
  · rw [DeathsInTheWildernessEnded.consequence.2.1]
  · rw [DeathsInTheWildernessEnded.textualCase.2]

/-! Deu.2.16 Deu.2.17 |  | Do the two accounts agree about the last remaining man?
One account records whether the deaths have ended. The other contrasts one survivor with none. At each of these two points they agree on whether Moses receives the address. -/
theorem speech (e : Bool) : DeathsInTheWildernessEnded.speechToMoses e = true ↔ HosheaRemovedTheRoadGuards.spokenTo (if e then 0 else 1) = some Catalog.«moses» := by
  cases e
  · change DeathsInTheWildernessEnded.speechToMoses false = true ↔ HosheaRemovedTheRoadGuards.spokenTo 1 = _
    rw [DeathsInTheWildernessEnded.consequence.2.1,HosheaRemovedTheRoadGuards.textualCase.2.2]; decide
  · change DeathsInTheWildernessEnded.speechToMoses true = true ↔ HosheaRemovedTheRoadGuards.spokenTo 0 = _
    rw [DeathsInTheWildernessEnded.textualCase.2,HosheaRemovedTheRoadGuards.textualCase.2.1]; decide

/-! Deu.2.25 |  | When do explanations differ about needing a second verse?
The discussion asks whether the verse about Moses suffices by itself or whether Joshua’s story is also necessary. The two judgments about needing another text differ exactly when the judgments about sufficiency differ. -/
theorem sun (a b : Bool) : SunHeldForMoses.needsOtherVerse a ≠ SunHeldForMoses.needsOtherVerse b ↔ a ≠ b :=
  (SunHeldForMoses.consequence a b).2

/-! Deu.2.25 |  | How does the analogy support the story about Moses and the sun?
Three routes are considered for the account of the sun standing still. When direct citation and tradition are set aside, the inference depends on analogy. -/
theorem analogy (a : Bool) : SunStoodForThree.derived false false a = true ↔ a = true :=
  (SunStoodForThree.consequence a).2

/-! Deu.3.4 |  | Does the original consecration survive destruction?
The sixty cities of Argob enter a discussion of the duration of sanctity. In this comparison either a lasting consecration or the absence of destruction suffices. -/
theorem cities (l d : Bool) : FirstSanctityLasting.holyNow l d = true ↔ l = true ∨ d = false := by
  cases l
  · rw [(FirstSanctityLasting.textualCase d).2]; simp
  · rw [(FirstSanctityLasting.consequence d).2]; simp

/-! Deu.3.4 |  | When does the second account lack both grounds for sanctity?
The reading compares the list made by the returnees with the view that the first consecration endures. A city lacks both grounds only when neither applies. -/
theorem argob (r p : Bool) : SixtyCitiesOfArgov.stillHoly r p = false ↔ r = false ∧ p = false :=
  (SixtyCitiesOfArgov.textualCase r p).2.2

/-! Deu.4.17 |  | Why does the verse mention wings as well as a bird?
The discussion distinguishes the narrower word for bird from the wider description of winged creatures. The latter can bring a likeness within the prohibition independently. -/
theorem bird (t w : Bool) : UncleanBirdNotATzippor.likenessForbidden t w = true ↔ t = true ∨ w = true := by
  cases w
  · simp [UncleanBirdNotATzippor.likenessForbidden]
  · rw [(UncleanBirdNotATzippor.consequence t).2]; simp

/-! Deu.4.25 |  | How far do children’s children extend the sequence?
Counting a child as the next generation and a grandchild as the next after that places the grandchild two steps from the starting generation. -/
theorem generations (g c n k : Nat) (a : c = g + 1) (b : n = c + 1) : n = k ↔ g + 2 = k := by
  rw [(GrandchildrenAndLongDwelling.textualCase g c n).2 a b]

/-! Deu.4.34 Deu.4.7 |  | How many openings does the paragraph preserve?
The question about a great nation and the question about taking a people out of another nation appear in adjacent readings. Their two positions mark distinct openings. -/
theorem openings (n : Nat) : AshiTwoOpenings.hits.length = n ↔ n = 2 := by
  rw [AshiTwoOpenings.textualCase.2]
  exact eq_comm

/-! Deu.4.35 |  | Does the claim about independent power admit an exception for sorcery?
In this reading the phrase none besides him applies in both cases. The answer about an independent power stays the same when the example changes. -/
theorem power (s : Bool) : NothingBesidesHim.otherPower s = false ↔ NothingBesidesHim.otherPower (!s) = false := by
  rw [(NothingBesidesHim.textualCase s).2]

/-! Deu.4.35 |  | When do the two counts of kingship verses coincide?
Rabbi Yose accepts both candidate verses and Rabbi Yehuda excludes them in this comparison. For any selection of the two, the counts coincide only for the empty selection. -/
theorem kingship (n : Nat) (h : n ≤ 2) : TwoKingshipVerses.countFor Catalog.«rabbi-yose-b-chalafta» n = TwoKingshipVerses.countFor Catalog.«rabbi-yehudah-b-ilai» n ↔ n = 0 :=
  (TwoKingshipVerses.consequence n).2 h

/-! Deu.4.35 |  | How does the account explain protection in the face of a spell?
The discussion invokes exceptional merit in a story about the claim that there is none besides God. The model describes the conditions of that story. -/
theorem merit (c m : Bool) : WhiteMulesAndSorcery.sorceryWorks c m = true ↔ c = true ∧ m = false := by
  cases c
  · rw [(WhiteMulesAndSorcery.consequence m).2.2.2]; simp
  · cases m
    · rw [(WhiteMulesAndSorcery.consequence false).2.2.1]; decide
    · rw [(WhiteMulesAndSorcery.consequence true).2.1]; decide

/-! Deu.4.43 Deu.4.41 Deu.4.42 |  | Why would a school move with its teacher?
Moses sets apart three cities east of the Jordan as places of refuge. The discussion asks how study can continue in exile and takes the teacher’s exile as the condition for moving the academy. -/
theorem academy (t : Bool) : TeacherExileAcademy.academyMoves t = true ↔ t = true :=
  (TeacherExileAcademy.textualCase t).2

/-! Deu.4.5 |  | Which payment affects the ruling in this account?
Moses presents the statutes as teaching he received. The analogy to judging distinguishes a wage paid for judgment itself from other payments. -/
theorem wages (w j : Bool) : JudgingWithoutWagesFromMoses.rulingValid w j = false ↔ w = true ∧ j = true := by
  cases w
  · rw [(JudgingWithoutWagesFromMoses.textualCase j).2.2]; simp
  · cases j
    · decide
    · rw [(JudgingWithoutWagesFromMoses.textualCase true).2.1]; decide

/-! Deu.4.6 |  | How many roles do the commandments play in the account?
The discussion takes the nations’ response to Israel’s wisdom as part of a scene of testimony. It assigns one role to testimony for Israel and a second to the answer given to the nations. -/
theorem testimony (n : Nat) : 1 + 1 = n ↔ n = 2 := by
  rw [(CommandmentsTestify.textualCase 1 1).2 rfl rfl,eq_comm]

/-! Deu.4.7 2Sa.7.23 |  | What does the comparison with Samuel add to the question about nearness?
The two questions about a unique nation enter a discussion of divine counsel. In that reading the action follows consultation. -/
theorem council (c : Bool) : HeavenlyCouncilVerses.acts c = true ↔ c = true :=
  (HeavenlyCouncilVerses.consequence c).2

/-! Deu.4.9 |  | Which words can mark a prohibition?
The opening warning to guard oneself supplies one of three forms. In the rule being tested any one of the three expressions is sufficient. -/
theorem beware (b l n : Bool) : BewareIsAProhibition.isProhibition b l n = true ↔ b = true ∨ l = true ∨ n = true :=
  (BewareIsAProhibition.textualCase b l n).2

/-! Deu.4.9 |  | What response is singled out even during study of the chariot?
The discussion of teaching and remembrance considers an interruption to answer the proclamation of the great name. The subject being studied does not change the result for this response. -/
theorem interrupt (g c : Bool) : InterruptingForTheGreatName.interrupts g c = true ↔ g = true := by
  cases g
  · exact Iff.rfl
  · rw [(InterruptingForTheGreatName.textualCase c).2]

/-! Deu.4.9 Deu.4.10 |  | Why place teaching a child beside the day at Horeb?
The instruction to tell children is followed by the recollection of standing at Horeb. Given that a parent teaches a child, the comparison depends on Torah being taught. -/
theorem horeb (t : Bool) : TeachingASonAsIfFromHoreb.likeSinai true t = true ↔ t = true := by rw [(TeachingASonAsIfFromHoreb.consequence t).2]

/-! Deu.6.18 |  | Why identify Deuteronomy as the book of the upright?
This proposal takes the command to do what is right and good as the clue to the title. For Deuteronomy the proposed identification turns on that instruction. -/
theorem upright (s : Bool) : BookOfTheUprightIsDeuteronomy.calledUpright true s = true ↔ s = true := by
  cases s
  · rw [(BookOfTheUprightIsDeuteronomy.textualCase true).2.2]
  · rw [(BookOfTheUprightIsDeuteronomy.textualCase true).2.1]

/-! Deu.6.18 |  | Why does the old deed matter after a field is returned?
The duty to do what is right enters a discussion of returning a field. After repayment Rava attributes the loss to leaving the original deed intact without replacing it. -/
theorem deed (t : Bool) : ReturnedFieldAndTheUntornDeed.ownFault true t = true ↔ t = false := by
  cases t
  · rw [ReturnedFieldAndTheUntornDeed.textualCase.2.1]; decide
  · rw [ReturnedFieldAndTheUntornDeed.textualCase.2.2]; decide

/-! Deu.6.6 |  | When do attention and audibility give different answers?
With the Shema spoken, Rabbi Meir’s emphasis on attention and Rabbi Elazar ben Azaryah’s emphasis on hearing can be tested separately. The comparison concerns those tests alone. -/
theorem hearing (h f : Bool) : MeirAudibleShema.testFor Catalog.«rabbi-elazar-b-azaryah» h f ≠ MeirAudibleShema.testFor Catalog.«rabbi-meir» h f ↔ h ≠ f :=
  (MeirAudibleShema.textualCase h f).2

/-! Deu.6.6 |  | Where do the two scopes of attention agree?
One reading requires attention throughout the section and the other restricts that requirement to the first verse. The two include the same line when it lies in that opening verse. -/
theorem intent (v : Bool) : WholeSectionNeedsIntent.needsIntent false v = WholeSectionNeedsIntent.needsIntent true v ↔ v = true := by
  rw [(WholeSectionNeedsIntent.textualCase v).2]
  cases v <;> decide

/-! Deu.6.8 |  | Which sign must already be in place when the head sign is worn?
The order of the two signs is read as a constraint on the state between putting them on and taking them off. Whenever the head sign is present the arm sign must also be present. -/
theorem sign (a : Bool) : ArmBeforeHeadAndHeadBeforeArm.validState true a = true ↔ a = true := by rw [(ArmBeforeHeadAndHeadBeforeArm.consequence a).2]

/-! Deu.7.11 |  | What stays the same when both time and role change?
The reading places performance today and reward in the other period. Swapping both period and role preserves eligibility. The time distinction alone promises no payment. -/
theorem exchange (t d : Bool) : TodayForDoingTheCommandments.eligible (!t) (!d) = true ↔ TodayForDoingTheCommandments.eligible t d = true := by rw [(TodayForDoingTheCommandments.consequence t d).2]

/-! Deu.7.11 |  | What does tomorrow imply about the order of performance and reward?
Numbering tomorrow as the successor of today makes the reward later. Among later days no more than one day away, only the successor qualifies. -/
theorem tomorrow (d r : Nat) : r = d + 1 ↔ d < r ∧ r ≤ d + 1 := by
  refine ⟨fun h => ⟨(TodayToDoTomorrowReward.textualCase d r).2 h,Nat.le_of_eq h⟩, ?_⟩
  omega

/-! Deu.7.11 |  | Do the two readings agree on when performance belongs?
The first account tests whether the selected period permits performance. The second assigns doing to today and reward to the other period. Their performance tests give the same answer for both periods. -/
theorem today (t : Bool) : TodayForDoingTheCommandments.eligible t true = true ↔ TodayToPerform.doing t = true := by
  refine Iff.trans ?_ (TodayToPerform.textualCase t).2.symm
  rw [← (TodayForDoingTheCommandments.consequence t true).2]
  cases t <;> decide

/-! Deu.7.16 |  | Where does the verse distinguish a taking from a finding?
The discussion restricts an inference to the setting described by the verse. Outside that exception the two cases differ under the particular prohibition being considered. -/
theorem limit (d : Bool) : HunaAndTheLimitOfTheVerse.barred true d ≠ HunaAndTheLimitOfTheVerse.barred false d ↔ d = false :=
  (HunaAndTheLimitOfTheVerse.textualCase d).2

/-! Deu.7.25 |  | When does prior worship matter in the comparison?
Rabbi Akiva’s view distinguishes who owns the image. For the case of Jewish ownership in this model, prior worship determines the answer. -/
theorem image (w : Bool) : CarvedImageOfTheGentile.forbiddenNow true true w = true ↔ w = true := by rw [(CarvedImageOfTheGentile.textualCase w).2.2.1]

/-! Deu.7.26 |  | What kind of replacement name fits the reading?
The words of rejection in the verse are applied to names given to sites of worship. The proposed name must express disapproval and exclude praise. -/
theorem nickname (p d : Bool) : NicknamesForIdolatrousPlaces.fitNickname p d = true ↔ d = true ∧ p = false := by
  cases p
  · cases d
    · rw [NicknamesForIdolatrousPlaces.consequence.2]; decide
    · rw [(NicknamesForIdolatrousPlaces.textualCase true).2.1]; decide
  · rw [(NicknamesForIdolatrousPlaces.textualCase d).2.2]; simp

/-! Deu.7.4 Gen.38.24 |  | What rules out calling a prohibition new?
The discussion compares Judah’s judgment with the later rule. A prohibition already attributed to the court of Shem cannot be the new decree in this argument. -/
theorem decree (s : Bool) : JudahAndTheCourtOfShem.newDecree s true = true ↔ s = false := by
  cases s
  · rw [(JudahAndTheCourtOfShem.textualCase true).2.2]; decide
  · rw [(JudahAndTheCourtOfShem.textualCase true).2.1]; decide

/-! Deu.8.10 Deu.8.7 Deu.8.8 Deu.8.9 |  | Which blessing has an explicit instruction in the account of the good land?
The description moves from streams and crops to eating and satisfaction. The meal has an explicit blessing afterward, while the study comparison has one beforehand. The two remaining combinations need another argument. -/
theorem meal (m a : Bool) : BlessingBeforeAndAfter.explicitVerse m a = false ↔ m ≠ a :=
  (BlessingBeforeAndAfter.consequence m a).2

/-! Deu.8.10 Deu.10.17 |  | What if the eater has had less than a full meal?
The question about divine favor is answered by comparing satisfaction with the smaller measure accepted in practice. In this account either satisfaction or the olive-sized portion calls for a blessing. -/
theorem olive (s o : Bool) : ExactingToAnOliveBulk.mustBless s o = true ↔ s = true ∨ o = true := by
  cases s
  · cases o
    · rw [(ExactingToAnOliveBulk.textualCase false).2.2.2]; decide
    · rw [(ExactingToAnOliveBulk.textualCase true).2.2.1]; decide
  · rw [(ExactingToAnOliveBulk.textualCase o).2.1]; simp

/-! Deu.8.10 |  | What do the two sources agree on before the invitation to bless?
Each paragraph uses the same three-word gloss for the first blessing. The two occurrences lie on opposite sides of the paragraph boundary. -/
theorem invitation (n : Nat) : TwoSourcesForInvitation.hits.length = n ∧ TwoSourcesForInvitation.hits.headD 0 < TwoSourcesForInvitation.paragraph5.length ∧ TwoSourcesForInvitation.paragraph5.length ≤ TwoSourcesForInvitation.hits.getLast?.getD 0 ↔ n = 2 := by
  have h := TwoSourcesForInvitation.textualCase.2
  rw [h.1]
  exact ⟨fun p => p.1.symm, fun e => ⟨e.symm,h.2⟩⟩

/-! Deu.9.10 |  | How far does the interpretation extend the words on the tablets?
The phrase about all the words is read to include later developments such as the reading of the scroll. In this account either a scribal rule or a later innovation is included. -/
theorem tablets (s l : Bool) : MegillaShownToMosesAndTheMinor.shownAtSinai s l = true ↔ s = true ∨ l = true := by
  cases l
  · rw [(MegillaShownToMosesAndTheMinor.textualCase s).2.2]; simp
  · cases s
    · rw [(MegillaShownToMosesAndTheMinor.textualCase false).2.1]; decide
    · decide

end Bible.HorebAgreements

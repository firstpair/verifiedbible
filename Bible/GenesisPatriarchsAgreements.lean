import VerifiedTalmud.YearsFilledToTheDay
import VerifiedTalmud.MemoryOfTheRighteousNameOfTheWicked
import VerifiedTalmud.BlessingsForComfortersAndForIsrael
import VerifiedTalmud.DustAndAshesReversed
import VerifiedTalmud.TheYoungerTownInShabbat
import VerifiedTalmud.DeadManForTheWomanByHeaven
import VerifiedTalmud.ReturnTheMansWife
import VerifiedTalmud.CrierJudgedFirst
import VerifiedTalmud.CurseOfACommonPersonFulfilled
import VerifiedTalmud.BlindMyEyeTearMyGarment

import VerifiedTalmud.PrayerForAnotherAnsweredFirst
import VerifiedTalmud.ObstructionsOfTheHouseOfAbimelech
import VerifiedTalmud.SarahPluralQuestion
import VerifiedTalmud.RoshHashanaReadingsOnTwoDays
import VerifiedTalmud.ScholarDepartsWithTheSun
import VerifiedTalmud.LikeTheDonkeyNoBetrothal
import VerifiedTalmud.MaidservantOffspringValue
import VerifiedTalmud.PrivacyBeforeTheLiving
import VerifiedTalmud.ResurrectionAndTheLandOfIsrael
import VerifiedTalmud.WhatGodSawAndStayedThePlague

import VerifiedTalmud.KnifeOfAbrahamAndMalePriests
import VerifiedTalmud.SeatingInStudy
import VerifiedTalmud.JobForgaveTheHalfPeruta
import VerifiedTalmud.SilverOfScripture
import VerifiedTalmud.BoundariesAroundTheField
import VerifiedTalmud.WifeFromHeaven
import VerifiedTalmud.SarahAndAbrahamAtIsaacsBirth
import VerifiedTalmud.ThreeFirstsAgainstEsau
import VerifiedTalmud.EsauAndIshmaelInAbrahamsLifetime
import VerifiedTalmud.SeedThatHasNotRipened

import VerifiedTalmud.ThreeInPharaohsCounsel
import VerifiedTalmud.PharaohsDaughterWashes
import VerifiedTalmud.PatriarchsDidNotQuestion
import VerifiedTalmud.AvAdarLitigation
import VerifiedTalmud.GraspTheSmallerMeasure
import VerifiedTalmud.JacobReturnsToPrayAtThePlace
import VerifiedTalmud.SunForJacob
import VerifiedTalmud.StonesBecomeOne
import VerifiedTalmud.LadderWideAsFourAngels
import VerifiedTalmud.LadderAndFoldedLand

import VerifiedTalmud.YaakovAndTheTwoCrossings
import VerifiedTalmud.SignsPassedToLeah
import VerifiedTalmud.LeahFirstThanksgiving
import VerifiedTalmud.KeyToTheWomb

namespace Bible.GenesisPatriarchsAgreements
open Talmud Talmud.Catalog

/-! Gen.18.14 Gen.21.2 | sarah abraham | Was Isaac born in the month promised?
“According to appointment I will return to thee at this same time.” The years of the righteous are filled to the day. A birth falls in the promised month exactly when the two months agree. -/
theorem appointment (promisedNisan bornNisan : Bool) :
    YearsFilledToTheDay.diedInBirthMonth promisedNisan bornNisan = true ↔ promisedNisan = bornNisan :=
  (YearsFilledToTheDay.textualCase promisedNisan bornNisan).2

/-! Gen.18.14 |  | Could the next proposal fit?
Fifty days between the festivals are fewer than five months. -/
theorem fiftyDays (days : Nat) (h : days = 50) : days < 30 * 5 ↔ True :=
  ⟨fun _ => trivial, fun _ => (YearsFilledToTheDay.consequence days 5).2 h rfl⟩

/-! Gen.18.18 Gen.13.12 | abraham lot | Is the righteous blessed in his mention?
“He shall become a great and mighty nation.” Abraham is mentioned and blessed. The memory of the righteous is a blessing exactly when he is righteous and mentioned. -/
theorem memory (righteous mentioned : Bool) :
    MemoryOfTheRighteousNameOfTheWicked.blessed righteous mentioned = true ↔ righteous = true ∧ mentioned = true := by
  have k := (MemoryOfTheRighteousNameOfTheWicked.textualCase righteous).2
  revert k; cases righteous <;> cases mentioned <;> decide

/-! Gen.18.18 Gen.13.12 | lot | Does the name of the wicked rot?
Lot pitched his tent near Sodom, and Sodom is not named for good. The name rots when the wicked is named. -/
theorem rots (wicked named : Bool) :
    MemoryOfTheRighteousNameOfTheWicked.rots wicked named = true ↔ wicked = true ∧ named = true := by
  have k := (MemoryOfTheRighteousNameOfTheWicked.consequence named).2
  revert k; cases wicked <;> cases named <;> decide

/-! Gen.18.19 | abraham | How does the blessing for comforters end?
“He will command his children … to keep the way of the Lord.” Spoken for the comforters, it ends with the reward, not for all Israel. -/
theorem comforters (forComforters forAll : Bool) :
    BlessingsForComfortersAndForIsrael.endsWithReward forComforters forAll = true ↔ forComforters = true ∧ forAll = false := by
  have k := (BlessingsForComfortersAndForIsrael.textualCase forComforters).2
  revert k; cases forComforters <;> cases forAll <;> decide

/-! Gen.18.19 |  | How does the blessing for all Israel end?
For all Israel and not the comforters, it ends with the stopping of the plague. -/
theorem plague (forAll forComforters : Bool) :
    BlessingsForComfortersAndForIsrael.endsStopsPlague forAll forComforters = true ↔ forAll = true ∧ forComforters = false := by
  have k := (BlessingsForComfortersAndForIsrael.consequence forAll).2
  revert k; cases forAll <;> cases forComforters <;> decide

/-! Gen.18.27 Num.19.9 Num.5.17 | abraham | What did “dust and ashes” earn?
“Whereas I am dust and ashes.” His sons earned two commandments: the ashes of the red cow and the dust of the jealousy water. -/
theorem dustAndAshes :
    DustAndAshesReversed.atWords ["ואנכי", "עפר", "ואפר"] = [9] ↔ DustAndAshesReversed.atWords ["ועפר", "סוטה"] = [18] :=
  ⟨fun _ => DustAndAshesReversed.reversal.2.2.2.2, fun _ => DustAndAshesReversed.declaration.2.2.1⟩

/-! Gen.19.20 Gen.19.22 | lot | Is the little city the younger?
“It is a little one.” Comparing ages at one date reverses the order of founding: the younger town was founded later. -/
theorem younger (x y e : Nat) (hx : x ≤ e) (hy : y ≤ e) :
    TheYoungerTownInShabbat.age e x < TheYoungerTownInShabbat.age e y ↔ y < x :=
  (TheYoungerTownInShabbat.textualCase x y e).2 hx hy

/-! Gen.20.3 | abimelech-h0040g | By whose hand would Abimelech die?
“Lo thou shalt die for the woman.” A sin against God alone, told in a dream, brings death by Heaven, not by a court. -/
theorem byHeaven :
    DeadManForTheWomanByHeaven.deathBy true true = "Heaven" ↔ DeadManForTheWomanByHeaven.deathBy false true = "court" :=
  ⟨fun _ => DeadManForTheWomanByHeaven.consequence.2.2, fun _ => DeadManForTheWomanByHeaven.consequence.2.1⟩

/-! Gen.20.4 Gen.20.7 | abimelech-h0040g abraham | Must only a prophet’s wife be returned?
Abimelech pleads ignorance. Read alone the verse suggests only a prophet’s wife. On Rabbi Yonatan’s reading the man’s wife is returned in any case. -/
theorem returnWife (prophets yonatan : Bool) :
    ReturnTheMansWife.mustReturn prophets yonatan = true ↔ prophets = true ∨ yonatan = true := by
  have k := (ReturnTheMansWife.textualCase yonatan).2
  have k' := (ReturnTheMansWife.consequence prophets).2
  revert k k'; cases prophets <;> cases yonatan <;> decide

/-! Gen.20.16 Gen.27.1 | sarah abimelech-h0040g isaac | Who is judged first?
“This shall serve thee for a covering of the eyes.” The one who cries out is judged before the one cried against. -/
theorem crier (crier accused : Bool) : CrierJudgedFirst.judgedFirst crier accused = true ↔ crier = true := by
  have k := (CrierJudgedFirst.textualCase accused).2
  revert k; cases crier <;> cases accused <;> decide

/-! Gen.20.16 Gen.27.1 | sarah isaac | In whom was the curse fulfilled?
An ordinary man cursed Sarah with “a covering of the eyes,” and it fell on her son Isaac, whose eyes grew dim. -/
theorem covering : CurseOfACommonPersonFulfilled.fulfilledIn «sarah» = «isaac» ↔ CrierJudgedFirst.fulfilledIn «sarah» = «isaac» :=
  ⟨fun _ => CrierJudgedFirst.consequence.2, fun _ => CurseOfACommonPersonFulfilled.consequence.2⟩

/-! Gen.20.17 Gen.20.7 | abraham abimelech-h0040g | Is payment enough for forgiveness?
Abimelech paid, and Abraham prayed for him only when asked. Forgiveness needs both payment and asking. -/
theorem forgiven (paid asked : Bool) : BlindMyEyeTearMyGarment.forgiven paid asked = true ↔ paid = true ∧ asked = true := by
  have k := (BlindMyEyeTearMyGarment.textualCase paid).2
  revert k; cases paid <;> cases asked <;> decide

/-! Gen.20.17 |  | When is one liable for damage done on condition?
Bodily harm is always liable; other damage only when the condition does not exempt. -/
theorem condition (bodily exempt : Bool) :
    BlindMyEyeTearMyGarment.liable bodily exempt = true ↔ bodily = true ∨ exempt = false := by
  have k := (BlindMyEyeTearMyGarment.consequence exempt).2
  revert k; cases bodily <;> cases exempt <;> decide

/-! Gen.20.17 Gen.21.1 Job.42.10 | abraham job | Who prayed for another and was answered first?
“When Abraham prayed, God healed Abimelech,” and then the Lord visited Sara. Rava cites Abraham, Rabba bar Mari cites Job. -/
theorem prayer : PrayerForAnotherAnsweredFirst.proof «rava» ≠ PrayerForAnotherAnsweredFirst.proof «rabbah-b-mari» ↔ True :=
  ⟨fun _ => trivial, fun _ => PrayerForAnotherAnsweredFirst.consequence.2.2⟩

/-! Gen.20.18 | abimelech-h0040g sarah abraham | How many closures were there?
“The Lord had closed up every womb.” Rabbi Elazar counts one for men and two for women; Ravina three and four. -/
theorem closures :
    ObstructionsOfTheHouseOfAbimelech.closures 0 true = 2 ↔ ObstructionsOfTheHouseOfAbimelech.closures 2 true = 4 :=
  ⟨fun _ => ObstructionsOfTheHouseOfAbimelech.consequence.2.2.1, fun _ => ObstructionsOfTheHouseOfAbimelech.textualCase.2.2⟩

/-! Gen.21.7 Gen.21.8 | sarah abraham | Why “gave suck to children”?
“Sara gave suck to a son.” The plural is asked about twice in the passage. -/
theorem suckled :
    SarahPluralQuestion.hits.length = 2 ↔ SarahPluralQuestion.hits.getLast?.getD 0 + 1 = 14 :=
  ⟨fun _ => SarahPluralQuestion.consequence.2.1, fun _ => SarahPluralQuestion.textualCase.2.1⟩

/-! Gen.22.1 Gen.21.1 | abraham sarah | When is the binding read?
On a two-day festival the binding is read on the second day. -/
theorem akedah (secondDay : Bool) : RoshHashanaReadingsOnTwoDays.readsAkedah true secondDay = true ↔ secondDay = true := by
  rw [(RoshHashanaReadingsOnTwoDays.consequence secondDay).2]

/-! Gen.22.3 Gen.32.31 Gen.37.14 | abraham isaac israel | When may a scholar leave?
“Abraham rising up in the night.” A scholar does not set out by night. -/
theorem departs (night scholar : Bool) :
    ScholarDepartsWithTheSun.mayLeave night scholar = false ↔ night = true ∧ scholar = true := by
  have k := (ScholarDepartsWithTheSun.consequence scholar).2
  revert k; cases night <;> cases scholar <;> decide

/-! Gen.22.5 |  | Does betrothal take with a Canaanite maid?
“Stay you here with the ass.” Rav Huna reads it as a people likened to the ass, so betrothal does not take. -/
theorem donkey (maid free : Bool) : LikeTheDonkeyNoBetrothal.betrothalTakes maid free = true ↔ maid = false ∧ free = true := by
  have k := LikeTheDonkeyNoBetrothal.textualCase.2
  have k' := (LikeTheDonkeyNoBetrothal.consequence free).2
  revert k'; cases maid <;> cases free <;> simp_all [LikeTheDonkeyNoBetrothal.betrothalTakes]

/-! Gen.22.5 |  | Is the offspring paid for?
For a maidservant or a donkey, the offspring is paid. The rule is the same either way round. -/
theorem offspring (maid donkey : Bool) :
    MaidservantOffspringValue.paysOffspring maid donkey = MaidservantOffspringValue.paysOffspring donkey maid ↔ True :=
  ⟨fun _ => trivial, fun _ => (MaidservantOffspringValue.consequence maid donkey).2⟩

/-! Gen.22.5 |  | Before whom is privacy required?
Before slaves, not before mice. -/
theorem privacy (mice slaves : Bool) : PrivacyBeforeTheLiving.condemned mice slaves = true ↔ slaves = true :=
  (PrivacyBeforeTheLiving.textualCase mice slaves).2

/-! Gen.22.5 Isa.26.19 |  | Who rises?
“After we have worshipped, will return to you.” One buried in the land rises, and so does the stillborn. -/
theorem rises (inLand fetus : Bool) :
    ResurrectionAndTheLandOfIsrael.rises inLand fetus = true ↔ inLand = true ∨ fetus = true := by
  have k := (ResurrectionAndTheLandOfIsrael.textualCase fetus).2
  revert k; cases inLand <;> cases fetus <;> decide

/-! Gen.22.8 Gen.32.2 1Ch.21.15 | abraham isaac israel | What did God see when he stayed the plague?
“God will provide himself a victim.” He relented when he saw a merit while the angel destroyed: Jacob, or Isaac’s ashes. -/
theorem merit (jacob ashes : Bool) :
    WhatGodSawAndStayedThePlague.sawMerit jacob ashes = true ↔ jacob = true ∨ ashes = true := by
  have k := (WhatGodSawAndStayedThePlague.consequence jacob ashes).2
  revert k; cases jacob <;> cases ashes <;> decide

/-! Gen.22.8 1Ch.21.15 |  | Did he relent while the angel destroyed?
Having seen the merit, he relents exactly while the destruction is under way. -/
theorem relents (destroying : Bool) : WhatGodSawAndStayedThePlague.relents true destroying = true ↔ destroying = true := by
  rw [(WhatGodSawAndStayedThePlague.textualCase destroying).2]

/-! Gen.22.10 | abraham | With what is a burnt offering slaughtered?
“He … took the sword” (knife). For a burnt offering, slaughter is valid only with a knife. -/
theorem knife (k : Bool) : KnifeOfAbrahamAndMalePriests.validSlaughter true k = true ↔ k = true := by
  rw [(KnifeOfAbrahamAndMalePriests.textualCase k).2]

/-! Gen.22.10 Lev.6.18 |  | Who may eat an offering like a meal offering?
Only male priests. -/
theorem malePriests (male : Bool) : KnifeOfAbrahamAndMalePriests.mayEat male true = true ↔ male = true := by
  rw [(KnifeOfAbrahamAndMalePriests.consequence male).2]

/-! Gen.22.10 | abraham | Where did Rav sit?
In the study session, Rabbi sat before Rabbi Ḥiyya and Rabbi Ḥiyya before Rav, one place ahead. -/
theorem seating :
    SeatingInStudy.seat «rabi» < SeatingInStudy.seat «rabbi-chiyya» ↔ SeatingInStudy.seat «rav» = SeatingInStudy.seat «rabbi-chiyya» + 1 :=
  ⟨fun _ => SeatingInStudy.exchange.2, fun _ => SeatingInStudy.ordering.2.1⟩

/-! Gen.22.12 Job.1.1 | abraham job | Is Job praised more than Abraham?
“Now I know that thou fearest God.” Abraham is called God-fearing; Job is also perfect, upright and turning from evil. -/
theorem praise (n : Nat) :
    JobForgaveTheHalfPeruta.praiseCount true false false false + n < JobForgaveTheHalfPeruta.praiseCount true true true true + n ↔ True :=
  ⟨fun _ => trivial, fun _ => (JobForgaveTheHalfPeruta.textualCase n).2⟩

/-! Gen.22.12 Job.1.1 | job | What does the shopkeeper get from a forgiving Job?
Job waived what he was owed. Forgiving, the shopkeeper owes nothing. -/
theorem halfPeruta (h : Nat) : JobForgaveTheHalfPeruta.shopkeeperGets h true = 0 ↔ True :=
  ⟨fun _ => trivial, fun _ => (JobForgaveTheHalfPeruta.consequence h).2.1⟩

/-! Gen.23.16 | abraham ephron heth | In what coin did Abraham pay?
“Four hundred sicles of silver of common current money.” Ephron’s silver is reckoned in the largest unit. -/
theorem silver : SilverOfScripture.unitRank 1 true = 3 ↔ SilverOfScripture.unitRank 1 false = 1 :=
  ⟨fun _ => SilverOfScripture.textualCase.2.1, fun _ => SilverOfScripture.textualCase.2.2.2.2⟩

/-! Gen.23.16 |  | When is the book not hidden?
When a verse is found that permits it. -/
theorem hidden (found : Bool) : SilverOfScripture.hidden true found = false ↔ found = true :=
  (SilverOfScripture.consequence found).2

/-! Gen.23.17 | ephron machpelah mamre | What goes with a field in a sale?
“All the trees thereof in all its limits round about.” Trees within the boundary are included, unless they need a boundary of their own. -/
theorem trees (inside own : Bool) :
    BoundariesAroundTheField.includedInSale inside own = true ↔ inside = true ∧ own = false := by
  have k := (BoundariesAroundTheField.textualCase inside).2
  revert k; cases inside <;> cases own <;> decide

/-! Gen.23.17 |  | When do the boundaries count?
In a sale of a field when they are named in the verse. -/
theorem limits (sale named : Bool) :
    BoundariesAroundTheField.boundariesCount sale named = true ↔ sale = true ∧ named = true := by
  have k := (BoundariesAroundTheField.consequence sale).2
  revert k; cases sale <;> cases named <;> decide

/-! Gen.24.50 | laban bethuel | Is a wife given from Heaven?
“The word hath proceeded from the Lord.” If she is destined for him she will not go elsewhere, whatever is prayed. -/
theorem destined (d p : Bool) : WifeFromHeaven.obtains d p = true ↔ d = true := by
  rw [(WifeFromHeaven.textualCase d p).2]

/-! Gen.24.50 |  | From how many parts of Scripture?
Torah, Prophets and Writings, one verse each. -/
theorem threeParts (a b : Nat) (h1 : a = 1) (h2 : b = 1) (c : Nat) : a + b + c = 3 ↔ c = 1 :=
  ⟨fun h => by omega, fun h => (WifeFromHeaven.consequence a b c).2 h1 h2 h⟩

/-! Gen.25.19 Gen.17.17 Gen.21.5 | abraham isaac sarah | How old were Sarah and Abraham at Isaac’s birth?
Ninety and a hundred, ten years apart. Sarah is a hundred when Isaac is ten. -/
theorem ages (s a t : Nat) (h : SarahAndAbrahamAtIsaacsBirth.agesAtBirth s a) (ht : s + t = 100) : a + t = 110 ↔ True :=
  ⟨fun _ => trivial, fun _ => ((SarahAndAbrahamAtIsaacsBirth.consequence s a t).2 h ht).2⟩

/-! Gen.25.19 | abraham isaac | How far apart were they?
With ninety and a hundred, Abraham is ten years older. -/
theorem apart (s a : Nat) (h : SarahAndAbrahamAtIsaacsBirth.agesAtBirth s a) : a - s = 10 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SarahAndAbrahamAtIsaacsBirth.textualCase s a).2 h⟩

/-! Gen.25.25 | esau | Are three firsts kept for three firsts?
“He that came forth first … his name was called Esau.” Three firsts are kept, so three are given; two would fall short. -/
theorem firsts : ThreeFirstsAgainstEsau.rewarded 3 3 = true ↔ ThreeFirstsAgainstEsau.rewarded 2 3 = false :=
  ⟨fun _ => ThreeFirstsAgainstEsau.consequence.2.2, fun _ => ThreeFirstsAgainstEsau.textualCase.2⟩

/-! Gen.25.29 Gen.25.8 | esau israel abraham ishmael | Did Esau rebel in Abraham’s lifetime?
“Jacob boiled pottage” on the day Abraham died. In his lifetime the blessing is seen in Esau and in Ishmael. -/
theorem lifetime :
    EsauAndIshmaelInAbrahamsLifetime.blessedInLife «esau» true = true ↔ EsauAndIshmaelInAbrahamsLifetime.blessedInLife «ishmael» true = true :=
  ⟨fun _ => EsauAndIshmaelInAbrahamsLifetime.consequence.2.1, fun _ => EsauAndIshmaelInAbrahamsLifetime.textualCase.2.1⟩

/-! Gen.25.29 | esau israel | Who fathers a child?
Jacob “boiled” (vayazed); the word is read as ripening. One fathers who has seed that has ripened. -/
theorem ripened (seed ripe : Bool) : SeedThatHasNotRipened.fathers seed ripe = true ↔ seed = true ∧ ripe = true := by
  have k := (SeedThatHasNotRipened.consequence seed).2
  revert k; cases seed <;> cases ripe <;> decide

/-! Gen.25.29 Exo.18.11 | esau | Were they judged by water when they entered it?
“Boiled”: they were cooked in the pot they had prepared. The Egyptians entered the water themselves. -/
theorem boiled (theyEnter : Bool) : ThreeInPharaohsCounsel.byWater false theyEnter = true ↔ theyEnter = true := by
  have k := (ThreeInPharaohsCounsel.textualCase false theyEnter).2
  revert k; cases theyEnter <;> decide

/-! Gen.25.32 Exo.2.5 | esau | Does “walking” mean death?
“Lo I die.” “Walking” is read as an expression of death: the one walking does not survive. -/
theorem walking (w : Bool) : PharaohsDaughterWashes.survived w = false ↔ w = true :=
  (PharaohsDaughterWashes.consequence w).2

/-! Gen.26.3 Gen.26.20 Gen.28.13 | isaac abraham | Did Isaac question the promise?
“To thee and to thy seed I will give all these countries,” yet he had to dig for wells. Isaac did not question. -/
theorem isaac : PatriarchsDidNotQuestion.questioned «isaac» = false ↔ True :=
  ⟨fun _ => trivial, fun _ => PatriarchsDidNotQuestion.textualCase.2.1⟩

/-! Gen.27.27 | isaac israel | When should one litigate?
“The smell of a plentiful field.” In Adar, the month of fortune, not in Av. -/
theorem litigation (av adar : Bool) : AvAdarLitigation.advisable av adar = true ↔ av = false ∧ adar = true :=
  (AvAdarLitigation.textualCase av adar).2

/-! Gen.27.30 Gen.27.1 | isaac israel esau | Which measure is grasped?
Grasp the smaller: of a small and a large face, the small is taken, whichever is offered first. -/
theorem smaller : GraspTheSmallerMeasure.grasp 1 5 = GraspTheSmallerMeasure.grasp 5 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [GraspTheSmallerMeasure.textualCase.2.1, GraspTheSmallerMeasure.textualCase.2.2]⟩

/-! Gen.28.10 Gen.28.11 | israel beersheba haran | Why did Jacob return?
He had passed the place where his fathers prayed without praying, and returned. -/
theorem returns (passed prayed : Bool) :
    JacobReturnsToPrayAtThePlace.returnsToPray passed prayed = true ↔ passed = true ∧ prayed = false := by
  have k := (JacobReturnsToPrayAtThePlace.textualCase passed).2
  revert k; cases passed <;> cases prayed <;> decide

/-! Gen.28.10 Gen.28.11 | israel | Why did the sun set early?
“After sunset.” A righteous guest about to leave unlodged: the sun set so he would stay. -/
theorem sunset (leaving : Bool) : JacobReturnsToPrayAtThePlace.sunSetsEarly true leaving = true ↔ leaving = true := by
  rw [(JacobReturnsToPrayAtThePlace.consequence leaving).2]

/-! Gen.28.10 Gen.32.31 | israel | Did the sun shine for Jacob alone?
“The sun rose for him.” It was for him only if it did not shine for all. -/
theorem forHim (forAll : Bool) : SunForJacob.onlyForHim forAll = true ↔ forAll = false :=
  (SunForJacob.textualCase forAll).2

/-! Gen.28.11 Gen.28.18 | israel | How many stones?
“He took of the stones” and later “the stone.” A plural of at least two is not one. -/
theorem stones (p : Nat) (h : p ≥ 2) : p ≠ 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => (StonesBecomeOne.textualCase p 1).2 h rfl⟩

/-! Gen.28.12 | israel | How wide was the ladder?
“The angels also of God ascending and descending.” Two up and two down make four meeting, each two thousand parasangs wide. -/
theorem ladder :
    LadderWideAsFourAngels.angelsMeeting 2 2 = 4 ↔ LadderWideAsFourAngels.ladderWidth (LadderWideAsFourAngels.angelsMeeting 2 2) 2000 = 8000 :=
  ⟨fun _ => LadderWideAsFourAngels.consequence.2, fun _ => LadderWideAsFourAngels.textualCase.2⟩

/-! Gen.28.13 | abraham isaac israel | Which image does each angel look on?
Ascending ones look on the image above, descending ones on the image below. Two angels look at different images exactly when one ascends and the other descends. -/
theorem images (a b : Bool) : LadderAndFoldedLand.looksAbove a ≠ LadderAndFoldedLand.looksAbove b ↔ a ≠ b :=
  (LadderAndFoldedLand.textualCase a b).2

/-! Gen.28.15 Gen.32.7 | israel | Why did Jacob still fear?
“I will be thy keeper.” A promise may be defeated by sin. -/
theorem crossings (expected sin : Bool) :
    (expected = true ∧ (expected && !sin) = false) ↔ expected = true ∧ sin = true :=
  (YaakovAndTheTwoCrossings.consequence expected sin).2

/-! Gen.29.25 Gen.46.15 Gen.46.27 | laban leah rachel | Why was Leah not detected?
“Did not I serve thee for Rachel?” A bride who was not Rachel would be detected only if she did not know the signs; Rachel gave them to her. -/
theorem signs (knows : Bool) : SignsPassedToLeah.detected false knows = true ↔ knows = false :=
  (SignsPassedToLeah.textualCase knows).2

/-! Gen.29.35 | leah judah | Was Leah the first to give thanks?
“Now will I praise the Lord.” If hers is the earliest thanksgiving, any other is at least as late. -/
theorem thanks (thanks : Nat → Prop) (t u : Nat) (h : LeahFirstThanksgiving.earliest thanks t) (hu : thanks u) : t ≤ u ↔ True :=
  ⟨fun _ => trivial, fun _ => (LeahFirstThanksgiving.textualCase thanks t u).2 h hu⟩

/-! Gen.30.22 | rachel | Does a woman have a key?
“He … opened her womb.” With the analogy of a house that has a key, she has one. -/
theorem key (opens : Bool) : KeyToTheWomb.womanHasKey true opens = true ↔ opens = true := by
  rw [(KeyToTheWomb.textualCase opens).2]

end Bible.GenesisPatriarchsAgreements

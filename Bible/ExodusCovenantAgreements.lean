import VerifiedTalmud.ConspiringWitnessFromWhen
import VerifiedTalmud.SlanderersAndDisparagersOfFestivals
import VerifiedTalmud.TenRulesCount
import VerifiedTalmud.StudentsDistanceFromFalsehood
import VerifiedTalmud.RestingOfUtensils
import VerifiedTalmud.TowerNameAnalogy
import VerifiedTalmud.AppearanceInTheCourtyard
import VerifiedTalmud.FiveIntermediateDaysInTheArgument
import VerifiedTalmud.FirstMorningObjection
import VerifiedTalmud.FirstbornDonkeyAndMeatInMilk

import VerifiedTalmud.SeeingWithBothEyes
import VerifiedTalmud.AnsweringHereticsLikeRavIdit
import VerifiedTalmud.MosesBornAndDiedOnTheSeventhOfAdar
import VerifiedTalmud.YearsFilledToTheDay
import VerifiedTalmud.AbbahuOnAnimalsThatCameByThemselves
import VerifiedTalmud.BullsOrSheepAtSinai
import VerifiedTalmud.CovenantEntryRites
import VerifiedTalmud.LastingPrecedentAndDesertOffering
import VerifiedTalmud.SkyBlueLikeTheThrone
import VerifiedTalmud.WhiteThreadsAndTheClaySeal

import VerifiedTalmud.SumkhosHalfAndQuarter
import VerifiedTalmud.SowSixAndReleaseTheSeventh
import VerifiedTalmud.HaninaAndTheMissingDimensionOfTheCover
import VerifiedTalmud.CherubimFacing
import VerifiedTalmud.BoardsTaperingToAFinger
import VerifiedTalmud.StavesLoosenButDoNotSlip
import VerifiedTalmud.RavMeasuresTheCourtWithFiftyCubits
import VerifiedTalmud.SevenAdvisers
import VerifiedTalmud.VestmentsThatAtone
import VerifiedTalmud.PriestsTrousersHadNoOpening

import VerifiedTalmud.VestmentsAtoneLikeOfferings
import VerifiedTalmud.TrousersAndTheTenthOfAnEphah
import VerifiedTalmud.FingerMeansRightHand
import VerifiedTalmud.WavingAtHodu
import VerifiedTalmud.OwnersAtonedButMeatNotEaten
import VerifiedTalmud.BurnedInTheHolyPlace
import VerifiedTalmud.CongealedLibationsBurnedInSanctity
import VerifiedTalmud.NotarAndTheVerbalAnalogyOfSacred
import VerifiedTalmud.NotarLearnedFromAnAnalogy
import VerifiedTalmud.PiggulAndNotarCombine


namespace Bible.ExodusCovenantAgreements
open Talmud Talmud.Catalog

/-! Exo.23.1 Deu.19.19 |  | From when is a conspiring witness unfit?
“Neither shalt thou join thy hand to bear false witness.” For Rava the witness is unfit only from the finding that he conspired. -/
theorem conspiring (afterTestimony afterConviction : Bool) :
    ConspiringWitnessFromWhen.unfitRava afterTestimony afterConviction = true ↔ afterConviction = true := by
  rw [(ConspiringWitnessFromWhen.consequence afterTestimony afterConviction).2]

/-! Exo.23.1 Exo.34.17 Exo.34.18 |  | Is one who disparages the festivals like an idolater?
In the name of Rabbi Elazar ben Azarya, “you shall make no molten gods” is followed by the feast of unleavened bread. He is like an idolater exactly when he disparages the festivals. -/
theorem festivals (disparages : Bool) :
    SlanderersAndDisparagersOfFestivals.likeIdolatry «rabbi-elazar-b-azaryah» disparages = true ↔ disparages = true :=
  (SlanderersAndDisparagersOfFestivals.textualCase disparages).2

/-! Exo.23.1 |  | Who are thrown to the dogs?
“Thou shalt not receive the voice of a lie.” The one who speaks slander, the one who accepts it and the false witness make three. -/
theorem dogs : SlanderersAndDisparagersOfFestivals.thrownToDogs true true true = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => SlanderersAndDisparagersOfFestivals.consequence.2⟩

/-! Exo.23.2 Exo.23.6 |  | How many differences are counted?
The Mishnah states ten and the Gemara counts nine. Adding the judges’ unfitness as one makes ten. With nine counted, the stated number is ten exactly when one is missing. -/
theorem tenRules (stated : Nat) : stated - 9 = 1 ↔ stated = 10 :=
  ⟨fun h => by omega, fun h => (TenRulesCount.textualCase stated 9).2 h rfl⟩

/-! Exo.23.7 |  | Must a student who sees the poor man’s point speak up?
“Thou shalt fly lying.” A student who sees the point and keeps silent violates it. -/
theorem silent (sees silent : Bool) :
    StudentsDistanceFromFalsehood.violates sees silent = true ↔ sees = true ∧ silent = true := by
  have k := StudentsDistanceFromFalsehood.textualCase.2
  revert k; cases sees <;> cases silent <;> decide

/-! Exo.23.7 |  | May a student testify on his teacher’s word alone?
He may testify only if he saw the loan, not from trust alone. -/
theorem trust (saw trustOnly : Bool) :
    StudentsDistanceFromFalsehood.mayTestify saw trustOnly = true ↔ saw = true ∧ trustOnly = false := by
  have k := StudentsDistanceFromFalsehood.consequence.2
  revert k; cases saw <;> cases trustOnly <;> decide

/-! Exo.23.13 Exo.23.12 |  | Is there a concern on the sabbath?
“Keep all things that I have said to you.” Rabba gives noise as the reason and Rav Yosef the resting of utensils. There is no concern only if neither applies. -/
theorem utensils (noise rest : Bool) :
    RestingOfUtensils.concern noise rest = false ↔ noise = false ∧ rest = false :=
  (RestingOfUtensils.textualCase noise rest).2

/-! Exo.23.13 |  | Do the two schools agree on utensils?
Beit Shammai forbid and Beit Hillel permit, whatever the utensil does. Their rulings always differ. -/
theorem schools (a b : Bool) : RestingOfUtensils.shammaiForbids a ≠ RestingOfUtensils.hillelForbids b ↔ True :=
  ⟨fun _ => trivial, fun _ => (RestingOfUtensils.consequence a b).2⟩

/-! Exo.23.13 Gen.11.4 |  | When does an analogy of names hold?
“By the name of strange gods you shall not swear.” The analogy needs the shared word and the meaning established in the other verse. -/
theorem tower (shared there : Bool) :
    TowerNameAnalogy.inferred shared there = true ↔ shared = true ∧ there = true :=
  (TowerNameAnalogy.consequence shared there).2

/-! Exo.23.15 Exo.23.17 |  | On which days do the views differ?
“Thou shalt not appear before me empty.” They differ only on the other days, for a pilgrim who came without an offering. -/
theorem appearance (mainDay brought : Bool) :
    AppearanceInTheCourtyard.disputed mainDay brought = true ↔ mainDay = false ∧ brought = false := by
  have k := (AppearanceInTheCourtyard.textualCase brought).2
  revert k; cases mainDay <;> cases brought <;> decide

/-! Exo.23.15 |  | Do Rabbi Yoḥanan and Reish Lakish agree?
Rabbi Yoḥanan holds that appearing suffices, and Reish Lakish requires an offering. -/
theorem courtyard :
    AppearanceInTheCourtyard.mustBring «rabbi-yochanan-b-napacha» = AppearanceInTheCourtyard.mustBring «rabbi-shimon-b-lakish» ↔ False :=
  ⟨fun h => (by rw [AppearanceInTheCourtyard.consequence.2.1, AppearanceInTheCourtyard.consequence.2.2] at h; cases h), False.elim⟩

/-! Exo.23.15 |  | Which days lie between the first and the seventh?
“Seven days shalt thou eat unleavened bread.” Rabbi Yonatan contrasts the ends with the days between, days two to six. -/
theorem inner (d : Nat) : FiveIntermediateDaysInTheArgument.innerDay d ↔ 2 ≤ d ∧ d ≤ 6 :=
  (FiveIntermediateDaysInTheArgument.textualCase d).2

/-! Exo.23.18 |  | Which deadline comes before evening?
“Neither shall the fat of my solemnity remain until the morning.” Of the first and second mornings, only the first precedes the evening. -/
theorem firstMorning (a e b d : Nat) (h1 : a < e) (h2 : e < b) (h3 : d = a ∨ d = b) : d < e ↔ d = a :=
  (FirstMorningObjection.textualCase a e b d).2 h1 h2 h3

/-! Exo.23.19 Exo.34.20 |  | When is a firstborn donkey forbidden for benefit?
Rabbi Yehuda forbids it, and once its neck is broken all agree. It is permitted only if neither holds. -/
theorem donkey (neckBroken yehuda : Bool) :
    FirstbornDonkeyAndMeatInMilk.benefitForbidden neckBroken yehuda = false ↔ neckBroken = false ∧ yehuda = false :=
  (FirstbornDonkeyAndMeatInMilk.textualCase neckBroken yehuda).2

/-! Exo.23.19 Exo.34.26 Deu.14.21 |  | How many prohibitions does the kid in milk carry?
“Thou shalt not boil a kid in the milk of his dam” is written three times. Eating, benefit and cooking make three. -/
theorem threeTimes (eating benefit : Nat) (h1 : eating = 1) (h2 : benefit = 1) (cooking : Nat) :
    eating + benefit + cooking = 3 ↔ cooking = 1 :=
  ⟨fun h => by omega, fun h => (FirstbornDonkeyAndMeatInMilk.consequence eating benefit cooking).2 h1 h2 h⟩

/-! Exo.23.17 Exo.23.19 |  | Who must appear?
As one comes to see with both eyes, so one comes to be seen. -/
theorem bothEyes (left right : Bool) :
    SeeingWithBothEyes.obligatedToAppear left right = true ↔ left = true ∧ right = true :=
  (SeeingWithBothEyes.textualCase left right).2

/-! Exo.23.19 |  | Why milk and not fat?
Cooking in fat is not the usual way, so the verse must mean milk. Cooking in milk is forbidden exactly when it is the usual way. -/
theorem milk (usual : Bool) : SeeingWithBothEyes.prohibitedCooking true usual = true ↔ usual = true :=
  (SeeingWithBothEyes.consequence usual).2.2

/-! Exo.23.21 Exo.24.1 |  | Should one answer a heretic?
“Take notice of him, and hear his voice.” Facing a heretic, one answers only if one knows how, as Rav Idit did. -/
theorem heretic (knows : Bool) : AnsweringHereticsLikeRavIdit.shouldRespond knows true = true ↔ knows = true := by
  rw [(AnsweringHereticsLikeRavIdit.textualCase knows).2]

/-! Exo.23.21 Exo.33.15 |  | Is the angel accepted as guide?
“My name is in him,” but Israel would not accept even him as a guide. An angel is not accepted, and a guide who is not an angel is. -/
theorem angel (isAngel guide : Bool) :
    AnsweringHereticsLikeRavIdit.accepted isAngel guide = true ↔ isAngel = false ∧ guide = true := by
  have k := (AnsweringHereticsLikeRavIdit.consequence guide).2
  revert k; cases isAngel <;> cases guide <;> decide

/-! Exo.23.26 Deu.31.2 Deu.34.5 | moses | Were Moses’ years full?
“I will fill the number of thy days.” Moses was born and died on the seventh of Adar, so his hundred and twenty years were whole. -/
theorem fullYears (y : Nat) : MosesBornAndDiedOnTheSeventhOfAdar.fullYears 7 7 y = y ↔ True :=
  ⟨fun _ => trivial, fun _ => (MosesBornAndDiedOnTheSeventhOfAdar.consequence 7 y).2⟩

/-! Exo.23.26 |  | Did the righteous die in their birth month?
The years of the righteous are filled to the day. One dies in the birth month exactly when the two months agree. -/
theorem birthMonth (bornNisan diedNisan : Bool) :
    YearsFilledToTheDay.diedInBirthMonth bornNisan diedNisan = true ↔ bornNisan = diedNisan :=
  (YearsFilledToTheDay.textualCase bornNisan diedNisan).2

/-! Exo.24.5 Gen.8.20 Gen.7.16 | noah | Did Noah know which animals were pure?
For Rabbi Abbahu, the pure ones came by themselves. Noah knew an animal was pure exactly when it came alone. -/
theorem cameAlone (alone : Bool) : AbbahuOnAnimalsThatCameByThemselves.noahKnew «rabbi-abahu» alone = true ↔ alone = true := by
  rw [(AbbahuOnAnimalsThatCameByThemselves.textualCase alone).2]

/-! Exo.24.5 | israel | What was offered before Sinai?
They “offered holocausts, and sacrificed pacific victims.” Burnt offerings or peace offerings were brought. -/
theorem beforeSinai (burnt peace : Bool) :
    AbbahuOnAnimalsThatCameByThemselves.offeredBeforeSinai burnt peace = true ↔ burnt = true ∨ peace = true := by
  have k := (AbbahuOnAnimalsThatCameByThemselves.consequence peace).2
  revert k; cases burnt <;> cases peace <;> decide

/-! Exo.24.5 | israel | Is it uncertain whether “calves” belongs to both offerings?
For Rav Ḥisda it is uncertain, for Isi ben Yehuda it is obvious. It is uncertain exactly on Ḥisda’s view and not Isi’s. -/
theorem calves (hisda isi : Bool) :
    BullsOrSheepAtSinai.uncertain hisda isi = true ↔ hisda = true ∧ isi = false := by
  have k := BullsOrSheepAtSinai.textualCase.2
  have k' := (BullsOrSheepAtSinai.consequence hisda).2
  revert k'; cases hisda <;> cases isi <;> decide

/-! Exo.24.5 Exo.24.6 Exo.24.8 Exo.19.10 | israel | Did they immerse before the covenant?
Sprinkling of blood is not done without immersion, so those sprinkled were immersed. -/
theorem immersed (sprinkled : Bool) : CovenantEntryRites.immersed sprinkled = true ↔ sprinkled = true :=
  (CovenantEntryRites.consequence sprinkled).2

/-! Exo.24.5 |  | How many rites admit to the covenant?
Circumcision, immersion and sprinkling once each make three. -/
theorem rites (c i : Nat) (h1 : c = 1) (h2 : i = 1) (b : Nat) : c + i + b = 3 ↔ b = 1 :=
  ⟨fun h => by omega, fun h => (CovenantEntryRites.textualCase c i b).2 h1 h2 h⟩

/-! Exo.24.5 |  | Can a lasting practice be learned from the desert offering?
A practice for all generations can be derived only from a source that is itself lasting. -/
theorem lasting (source : Bool) : LastingPrecedentAndDesertOffering.derivable true source = true ↔ source = true :=
  (LastingPrecedentAndDesertOffering.textualCase source).2

/-! Exo.24.5 |  | Was it the burnt offering of appearance?
The House of Shammai’s reading and the other one differ exactly when the flags differ. -/
theorem appearanceOffering (a b : Bool) :
    LastingPrecedentAndDesertOffering.appearanceBeforeSinai a ≠ LastingPrecedentAndDesertOffering.appearanceBeforeSinai b ↔ a ≠ b :=
  (LastingPrecedentAndDesertOffering.consequence a b).2

/-! Exo.24.10 Num.15.38 | israel | Why sky-blue in the fringes?
“Under his feet as it were a work of sapphire stone, and as the heaven, when clear.” Blue is like the sea, the sea like the sky, the sky like the Throne. Each step is a likeness between neighbours, and blue does not resemble the Throne directly. -/
theorem skyBlue :
    SkyBlueLikeTheThrone.resembles "sea" "sky" = true ↔ SkyBlueLikeTheThrone.resembles "sky-blue" "Throne of Glory" = false :=
  ⟨fun _ => SkyBlueLikeTheThrone.consequence.2.2.2, fun _ => SkyBlueLikeTheThrone.consequence.2.1⟩

/-! Exo.24.10 |  | Is the penalty for the white threads greater?
The clay seal stands for the white threads, which are easy to obtain; failing them is punished more. -/
theorem claySeal (sealed failed : Bool) :
    WhiteThreadsAndTheClaySeal.penalty sealed failed = 0 ↔ failed = false := by
  have k := (WhiteThreadsAndTheClaySeal.consequence sealed).2
  revert k; cases sealed <;> cases failed <;> decide

/-! Exo.24.14 | aaron hur | What does Sumkhos pay for the cow and the calf?
“If any question shall arise, you shall refer it to them.” Unsure when the cow gave birth, he pays half for the cow and a quarter for the calf. For four and four that is three. -/
theorem sumkhos (calf : Nat) (h : calf = 4) : SumkhosHalfAndQuarter.sumkhosPayment 4 calf = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SumkhosHalfAndQuarter.textualCase 4 calf).2 rfl h⟩

/-! Exo.24.14 | aaron hur | Who must bring proof?
The one who claims from another must prove, unless he is in possession. -/
theorem proof (claimant possessor : Bool) :
    SumkhosHalfAndQuarter.mustProve claimant possessor = true ↔ claimant = true ∧ possessor = false :=
  (SumkhosHalfAndQuarter.consequence claimant possessor).2

/-! Exo.25.2 Lev.25.3 |  | How long is the cycle?
Sow six years and release the seventh. The cycle is one year longer than the years of sowing. -/
theorem cycle (s : Nat) : SowSixAndReleaseTheSeventh.cycle s 1 = 7 ↔ s = 6 := by
  rw [(SowSixAndReleaseTheSeventh.textualCase s).2.2]; omega

/-! Exo.25.2 Num.31.23 |  | What purifies a vessel?
Immersion in fire or in water purifies. Without fire, water alone decides. -/
theorem fireWater (fire water : Bool) :
    SowSixAndReleaseTheSeventh.purifies fire water = true ↔ fire = true ∨ water = true := by
  have k := (SowSixAndReleaseTheSeventh.consequence water).2
  revert k; cases fire <;> cases water <;> decide

/-! Exo.25.10 Exo.25.17 |  | How high is the propitiatory?
“The height, likewise, a cubit and a half”: nine handbreadths. With the cover the ark reaches ten exactly when the cover is one handbreadth. -/
theorem cover (h : Nat) : HaninaAndTheMissingDimensionOfTheCover.combined h = 10 ↔ h = 1 :=
  (HaninaAndTheMissingDimensionOfTheCover.textualCase h).2

/-! Exo.25.20 2Ch.3.13 |  | When do the cherubim face each other?
“Let them look one towards the other.” They face each other when Israel does the will of God. -/
theorem cherubim (doWill : Bool) : CherubimFacing.faceEachOther doWill = true ↔ doWill = true :=
  (CherubimFacing.textualCase doWill).2

/-! Exo.26.24 |  | Do the boards taper?
“Joined together from beneath unto the top.” A board a cubit at the bottom tapers to a finger at the top. In fingerbreadths, a top of one is less than a bottom of twenty-four. -/
theorem taper (top : Nat) (h : top = 1) : top < 24 ↔ True :=
  ⟨fun _ => trivial, fun _ => (BoardsTaperingToAFinger.textualCase 24 top).2 rfl h⟩

/-! Exo.27.7 Exo.25.15 |  | Do the staves move?
“Thou shalt draw them through rings.” Read with the other verse, the staves loosen but do not slip out. -/
theorem staves (loosens slips : Bool) :
    StavesLoosenButDoNotSlip.bothVerses loosens slips = true ↔ loosens = true ∧ slips = false := by
  have k := (StavesLoosenButDoNotSlip.textualCase loosens).2
  revert k; cases loosens <;> cases slips <;> decide

/-! Exo.27.7 Exo.25.15 |  | What does the first verse alone say?
Alone, it says the staves are fixed and cannot be taken out. -/
theorem fixed (isFixed removable : Bool) :
    StavesLoosenButDoNotSlip.firstVerseAlone isFixed removable = true ↔ isFixed = true ∧ removable = false := by
  have k := (StavesLoosenButDoNotSlip.consequence isFixed).2
  revert k; cases isFixed <;> cases removable <;> decide

/-! Exo.27.18 |  | How many fifty-cubit ropes measure the court?
“In length … a hundred cubits, in breadth fifty.” In ropes of fifty, the length is two and the breadth one. -/
theorem court (l w : Nat) : RavMeasuresTheCourtWithFiftyCubits.ropes l = 100 ∧ RavMeasuresTheCourtWithFiftyCubits.ropes w = 50 ↔ l = 2 ∧ w = 1 :=
  (RavMeasuresTheCourtWithFiftyCubits.textualCase l w).2

/-! Exo.27.18 |  | How many ropes measure all four sides?
Both pairs of sides need six ropes. -/
theorem perimeter (n : Nat) : RavMeasuresTheCourtWithFiftyCubits.ropes n = 2 * (100 + 50) ↔ n = 6 :=
  (RavMeasuresTheCourtWithFiftyCubits.consequence n).2

/-! Exo.28.20 Est.1.14 | tarshish-h8659j carshena shethar admatha meres marsena memucan | Is the adviser Tarshish the stone?
The fourth row has a chrysolite, in Hebrew tarshish. Rabbi Levi reads the seven names, and the word occurs twice, once for the stone. His roster has seven distinct advisers exactly when Tarshish is counted once. -/
theorem advisers :
    (SevenAdvisers.read «rabbi-levi» SevenAdvisers.paragraph).length = 7 ↔
      (SevenAdvisers.read «rabbi-levi» SevenAdvisers.paragraph).count «tarshish» = 1 :=
  ⟨fun _ => SevenAdvisers.naive.2.1, fun _ => SevenAdvisers.uniqueness.2⟩

/-! Exo.28.38 Exo.28.36 Exo.28.42 | aaron israel | Do the vestments atone?
As offerings atone, so do the vestments, since the passages are juxtaposed. -/
theorem vestments (offeringsAtone juxtaposed : Bool) :
    VestmentsThatAtone.atones offeringsAtone juxtaposed = true ↔ offeringsAtone = true ∧ juxtaposed = true :=
  (VestmentsThatAtone.textualCase offeringsAtone juxtaposed).2

/-! Exo.28.38 Exo.28.31 |  | For what does the robe atone?
The robe atones for malicious speech. When it atones, the sin was spoken. -/
theorem robe (malicious spoken : Bool) :
    VestmentsThatAtone.robeAtonesFor malicious spoken = true ↔ malicious = true ∧ spoken = true := by
  have k := (VestmentsThatAtone.consequence malicious spoken).2
  revert k; cases malicious <;> cases spoken <;> decide

/-! Exo.28.42 |  | Are tight trousers forbidden?
“Linen breeches, to cover the flesh.” Tight trousers are forbidden, but the priests’ trousers were not. -/
theorem trousers (tight priestly : Bool) :
    PriestsTrousersHadNoOpening.trousersForbidden tight priestly = true ↔ tight = true ∧ priestly = false := by
  have k := PriestsTrousersHadNoOpening.textualCase.2
  have k' := (PriestsTrousersHadNoOpening.consequence tight).2
  revert k'; cases tight <;> cases priestly <;> simp_all [PriestsTrousersHadNoOpening.trousersForbidden]

/-! Exo.28.42 Exo.28.43 |  | Do vestments atone like offerings?
The juxtaposition and the atonement of offerings together give atonement by the vestments. -/
theorem likeOfferings (juxtaposed offeringsAtone : Bool) :
    VestmentsAtoneLikeOfferings.vestmentsAtone juxtaposed offeringsAtone = true ↔ juxtaposed = true ∧ offeringsAtone = true :=
  (VestmentsAtoneLikeOfferings.textualCase juxtaposed offeringsAtone).2

/-! Exo.28.42 |  | How many vestments are counted?
Tunic, trousers, mitre and belt make four. -/
theorem fourVestments (t r m : Nat) (h1 : t = 1) (h2 : r = 1) (h3 : m = 1) (b : Nat) : t + r + m + b = 4 ↔ b = 1 :=
  ⟨fun h => by omega, fun h => (VestmentsAtoneLikeOfferings.consequence t r m b).2 h1 h2 h3 h⟩

/-! Exo.29.1 Lev.8.5 |  | What belongs to the consecration?
“Thou shalt also do this.” What is written in the portion, or included by “this is the thing,” belongs to it. -/
theorem consecration (inPortion included : Bool) :
    TrousersAndTheTenthOfAnEphah.includedInInauguration inPortion included = true ↔ inPortion = true ∨ included = true :=
  (TrousersAndTheTenthOfAnEphah.textualCase inPortion included).2

/-! Exo.29.1 Lev.8.5 |  | When does the analogy of “this” hold?
The word must stand in both places. -/
theorem zeh (here there : Bool) :
    TrousersAndTheTenthOfAnEphah.derivedByAnalogy here there = true ↔ here = true ∧ there = true :=
  (TrousersAndTheTenthOfAnEphah.consequence here there).2

/-! Exo.29.12 Lev.4.25 |  | When does a change of finger invalidate?
“With thy finger.” A change is invalid where the verse says finger and the change was made in that rite. -/
theorem finger (stated changed : Bool) :
    FingerMeansRightHand.invalid stated changed = true ↔ stated = true ∧ changed = true :=
  (FingerMeansRightHand.textualCase stated changed).2

/-! Exo.29.12 |  | When is only the right hand meant?
Where the verse states finger and priesthood, only the right hand serves. -/
theorem rightHand (finger priesthood : Bool) :
    FingerMeansRightHand.rightOnly finger priesthood = true ↔ finger = true ∧ priesthood = true :=
  (FingerMeansRightHand.consequence finger priesthood).2

/-! Exo.29.27 | aaron | How many directions does the waving reach?
“The consecrated breast, and the shoulder.” To and fro covers four winds, and up and down two more, making six. Beit Shammai add one more point to Beit Hillel’s three. -/
theorem waving :
    WavingAtHodu.directions true true = 6 ↔ WavingAtHodu.wavingPoints false = WavingAtHodu.wavingPoints true + 1 :=
  ⟨fun _ => WavingAtHodu.textualCase.2.2, fun _ => WavingAtHodu.consequence.2.1⟩

/-! Exo.29.33 |  | What is lost when impure blood is sprinkled deliberately?
“That it may be an atoning sacrifice.” Deliberate sprinkling of impure blood loses only the eating. The owners are still atoned. -/
theorem atoned (impure deliberate : Bool) :
    OwnersAtonedButMeatNotEaten.effects impure deliberate = 1 ↔ impure = true ∧ deliberate = true :=
  (OwnersAtonedButMeatNotEaten.textualCase impure deliberate).2.2

/-! Exo.29.33 |  | May a rabbinic decree uproot a Torah law?
Only when the decree is passive. -/
theorem uproot (rabbinic passive : Bool) :
    OwnersAtonedButMeatNotEaten.mayUproot rabbinic passive = true ↔ rabbinic = true ∧ passive = true :=
  (OwnersAtonedButMeatNotEaten.consequence rabbinic passive).2

/-! Exo.29.34 Lev.6.30 |  | What is burned in the holy place?
“Thou shalt burn the remainder with fire.” A sin offering is burned there, and the rule extends to other disqualified most-holy offerings. -/
theorem holyPlace (sinOffering disqualified : Bool) :
    BurnedInTheHolyPlace.burnInHoly sinOffering disqualified = true ↔ sinOffering = true ∨ disqualified = true := by
  have k := (BurnedInTheHolyPlace.textualCase disqualified).2
  revert k; cases sinOffering <;> cases disqualified <;> decide

/-! Exo.29.34 |  | Why is “they shall not be eaten” extended?
It is redundant for the leftover itself, so it is applied to all. -/
theorem extended (redundant covered : Bool) :
    BurnedInTheHolyPlace.extendsToAll redundant covered = true ↔ redundant = true := by
  have k := (BurnedInTheHolyPlace.consequence covered).2
  revert k; cases redundant <;> cases covered <;> decide

/-! Exo.29.34 |  | Is congealed wine burned in sanctity?
The word “sanctified” links congealed libations to leftovers. Without a leftover, it is burned in sanctity exactly when it is congealed wine. -/
theorem congealed (wine : Bool) : CongealedLibationsBurnedInSanctity.inSanctity false wine = true ↔ wine = true :=
  (CongealedLibationsBurnedInSanctity.consequence wine).2

/-! Exo.29.34 |  | When does the cleaning fall due?
The baraita counts every seventy years. -/
theorem seventy :
    CongealedLibationsBurnedInSanctity.cleaningDue 70 = true ↔ CongealedLibationsBurnedInSanctity.cleaningDue 35 = false :=
  ⟨fun _ => CongealedLibationsBurnedInSanctity.textualCase.2.2, fun _ => CongealedLibationsBurnedInSanctity.textualCase.2.1⟩

/-! Exo.29.34 Lev.19.8 |  | Is there karet for leftover meat?
The analogy of “sanctified” gives karet for notar, but not for an intent to eat outside the place. -/
theorem karet (notar outside : Bool) :
    NotarAndTheVerbalAnalogyOfSacred.karet notar outside = true ↔ notar = true ∧ outside = false := by
  have k := NotarAndTheVerbalAnalogyOfSacred.textualCase.2
  have k' := (NotarAndTheVerbalAnalogyOfSacred.consequence notar).2
  revert k k'; cases notar <;> cases outside <;> decide

/-! Exo.29.34 Lev.19.8 |  | On what does karet for notar rest?
There is no explicit verse, only the analogy. Either source would suffice. -/
theorem analogy (verbal explicit : Bool) :
    NotarLearnedFromAnAnalogy.karetForNotar verbal explicit = true ↔ verbal = true ∨ explicit = true := by
  have k := NotarLearnedFromAnAnalogy.textualCase.2
  have k' := (NotarLearnedFromAnAnalogy.consequence verbal).2
  revert k k'; cases verbal <;> cases explicit <;> decide

/-! Exo.29.34 |  | Do piggul and notar combine?
For impurity of the hands, which is rabbinic, they do not combine. -/
theorem combine (hands : Bool) : PiggulAndNotarCombine.combine hands = true ↔ hands = false :=
  (PiggulAndNotarCombine.consequence hands).2

end Bible.ExodusCovenantAgreements

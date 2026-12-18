import VerifiedTalmud.RedHeiferAndCorruption
import VerifiedTalmud.RedHeiferBoughtFromAGentile
import VerifiedTalmud.YokeAndOtherLabors
import VerifiedTalmud.RedHeiferOppositeTheEntrance
import VerifiedTalmud.BurningTheHeiferOppositeTheEntrance
import VerifiedTalmud.WipingTheFingerOnTheRimOfTheBowl
import VerifiedTalmud.LimbsCommonToAll
import VerifiedTalmud.TentLearnedFromTheTabernacle
import VerifiedTalmud.SealedEarthenwareAndTheSixBySixBed
import VerifiedTalmud.DegreesOfCorpseContact

import VerifiedTalmud.LimbOfACorpseWithoutABone
import VerifiedTalmud.MoistOrDryCorpseFlesh
import VerifiedTalmud.AradHeardThatAaronDied
import VerifiedTalmud.VowToConsecrateTheCities
import VerifiedTalmud.LookingUpwardInBattleAndInTheWilderness
import VerifiedTalmud.LedOnThePathHeWants
import VerifiedTalmud.FlatteryBringsWrath
import VerifiedTalmud.AwaitedRighteousDrop
import VerifiedTalmud.BalaksPassageInTheShema
import VerifiedTalmud.BloodOfTheSlain

import VerifiedTalmud.SpurtingBloodAndSeeds
import VerifiedTalmud.EntrancesNotAligned
import VerifiedTalmud.BalaamQuestionsTheKenite
import VerifiedTalmud.BalaamsWoeAndTheLegionFromKittim
import VerifiedTalmud.ShittimAndTheCallToSacrifices
import VerifiedTalmud.ZimriKozbiAndJethrosDaughter
import VerifiedTalmud.PinchasPrayedAndTheDeadFell
import VerifiedTalmud.SixMiraclesOfPinchas
import VerifiedTalmud.KorahsSonsSangInGehenna
import VerifiedTalmud.RamathaimAndTheSonsOfKorah

import VerifiedTalmud.MoreToTheLarger
import VerifiedTalmud.JoshuaAndCalebAndTheProtesters
import VerifiedTalmud.DeathbedGiftSources
import VerifiedTalmud.CloudyDayAndNightInheritance
import VerifiedTalmud.FacesOfMosesAndJoshua
import VerifiedTalmud.OptionalWarBeforeElazarThePriest
import VerifiedTalmud.SaulAndTheGibeonites
import VerifiedTalmud.WhoInquiresOfTheUrim

namespace Bible.BalaamAgreements
open Talmud Talmud.Catalog

/-! Num.19.2 Gen.6.12 |  | What corruption disqualifies the red cow?
The cow must be one “in which there is no blemish.” Corruption means licentiousness and idolatry, which disqualify wherever a blemish does. -/
theorem corruption (blemishDisqualifies corrupt : Bool) :
    RedHeiferAndCorruption.disqualifies blemishDisqualifies corrupt = true ↔ blemishDisqualifies = true ∧ corrupt = true :=
  (RedHeiferAndCorruption.textualCase blemishDisqualifies corrupt).2

/-! Num.19.2 Exo.25.2 |  | May the cow be bought from a gentile?
“Command the children of Israel, that they bring.” Rabbi Eliezer excludes gentiles. A purchase from a gentile is allowed unless both his view and such a purchase hold. -/
theorem fromGentile (eliezerView fromGentile : Bool) :
    RedHeiferAndCorruption.mayBuyFromGentile eliezerView fromGentile = true ↔ eliezerView = false ∨ fromGentile = false :=
  (RedHeiferAndCorruption.consequence eliezerView fromGentile).2

/-! Num.19.2 Exo.25.2 |  | Where is “take” written?
Sheila disqualifies an animal bought from a gentile only where the Torah writes “take,” as for the red cow. -/
theorem take (takingWritten : Bool) :
    RedHeiferBoughtFromAGentile.disqualifiedBySheila true takingWritten = true ↔ takingWritten = true :=
  (RedHeiferBoughtFromAGentile.textualCase takingWritten).2

/-! Num.19.2 |  | Which labor disqualifies the red cow?
The cow must not have “carried the yoke.” A yoke disqualifies whether or not work is done with it, and other labor only while working. -/
theorem yoke (isYoke duringWork : Bool) :
    YokeAndOtherLabors.disqualifies isYoke duringWork = true ↔ isYoke = true ∨ duringWork = true := by
  have k := YokeAndOtherLabors.textualCase.2
  revert k; cases isYoke <;> cases duringWork <;> decide

/-! Num.19.2 |  | Would a general term and a detail restrict the rule to the yoke?
Read as a general term followed by a detail, only the yoke would disqualify. The Gemara rejects this reading. Under that reading, other labor disqualifies only if the reading is not applied. -/
theorem generalDetail (isYoke generalDetail : Bool) :
    YokeAndOtherLabors.byGeneralDetail isYoke generalDetail = true ↔ (generalDetail = true → isYoke = true) := by
  have k := YokeAndOtherLabors.consequence.2
  revert k; cases isYoke <;> cases generalDetail <;> decide

/-! Num.19.3 Num.19.4 | eleazar | Must the cow be slaughtered facing the entrance?
Eleazar sprinkles the blood “over against the door of the tabernacle.” Slaughter and sprinkling are juxtaposed. On Rabbi Yoḥanan’s view the cow is valid only if slaughtered opposite the entrance. -/
theorem opposite (opposite yochananView : Bool) :
    RedHeiferOppositeTheEntrance.validHeifer opposite yochananView = true ↔ (yochananView = true → opposite = true) := by
  have k := (RedHeiferOppositeTheEntrance.textualCase yochananView).2
  have k' := (RedHeiferOppositeTheEntrance.consequence yochananView).2
  revert k k'; cases opposite <;> cases yochananView <;> decide

/-! Num.19.5 |  | Must the burning face the entrance?
“He shall burn her in the sight of all.” Rabbi Oshaya allows burning where she was slaughtered. The cow is fit on his view or when burned opposite the entrance. -/
theorem burning (oshayaView opposite : Bool) :
    BurningTheHeiferOppositeTheEntrance.heiferFit oshayaView opposite = true ↔ oshayaView = true ∨ opposite = true := by
  have k := (BurningTheHeiferOppositeTheEntrance.textualCase oshayaView).2
  have k' := (BurningTheHeiferOppositeTheEntrance.consequence opposite).2
  revert k k'; cases oshayaView <;> cases opposite <;> decide

/-! Num.19.4 Num.19.5 | eleazar | What does the priest wipe after sprinkling?
Having sprinkled seven times, he wipes his hand. Before finishing he wipes his finger. -/
theorem wipe (finished : Bool) : WipingTheFingerOnTheRimOfTheBowl.wipedPart finished = "hand" ↔ finished = true := by
  cases finished
  · rw [WipingTheFingerOnTheRimOfTheBowl.textualCase.2.2]; decide
  · rw [WipingTheFingerOnTheRimOfTheBowl.textualCase.2.1]; decide

/-! Num.19.4 Num.19.5 |  | Where does the priest wipe before finishing?
Abaye places the wiping before finishing on the rim of the bowl and after finishing on the body of the cow. -/
theorem rim (finished : Bool) :
    WipingTheFingerOnTheRimOfTheBowl.wipedOn finished = "rim of the bowl" ↔ finished = false := by
  cases finished
  · rw [WipingTheFingerOnTheRimOfTheBowl.consequence.2.2]; decide
  · rw [WipingTheFingerOnTheRimOfTheBowl.consequence.2.1]; decide

/-! Num.19.14 Isa.21.3 |  | Which limbs convey impurity in a tent?
“This is the law of a man that dieth in a tent.” A limb conveys tent impurity exactly when it is common to every person. -/
theorem commonLimb (common : Bool) : LimbsCommonToAll.tent common = true ↔ common = true :=
  (LimbsCommonToAll.textualCase common).2

/-! Num.19.14 |  | How many limbs complete the count?
The count of limbs is given as two hundred, forty and eight. With the first two parts fixed, the total is two hundred forty-eight exactly when the third is eight. -/
theorem limbs (third : Nat) : 200 + 40 + third = 248 ↔ third = 8 :=
  ⟨fun h => by omega, fun h => (LimbsCommonToAll.consequence 200 40 third).2 rfl rfl h⟩

/-! Num.19.14 |  | What else is called a tent?
Linen is called a tent, learned from the Tabernacle. Without linen, a material is called a tent exactly when the repeated word includes it. -/
theorem tent (included : Bool) : TentLearnedFromTheTabernacle.calledTent false included = true ↔ included = true :=
  (TentLearnedFromTheTabernacle.textualCase included).2.2

/-! Num.19.14 Exo.26.1 |  | Which parts are called the Tabernacle?
Only the curtains are called the Tabernacle, not the beams. -/
theorem curtains (curtains beams : Bool) :
    TentLearnedFromTheTabernacle.calledTabernacle curtains beams = true ↔ curtains = true ∧ beams = false := by
  have k := (TentLearnedFromTheTabernacle.consequence curtains).2
  revert k; cases curtains <;> cases beams <;> decide

/-! Num.19.15 |  | Is a sealed earthenware vessel impure by treading?
“The vessel that hath no cover, nor binding over it, shall be unclean.” A sealed earthenware vessel is pure even if designated for a menstruating wife. Treading impurity applies only to other vessels so designated. -/
theorem sealed (earthenware designated : Bool) :
    SealedEarthenwareAndTheSixBySixBed.treadingImpure earthenware designated = true ↔ earthenware = false ∧ designated = true := by
  have k := (SealedEarthenwareAndTheSixBySixBed.textualCase designated).2
  revert k; cases earthenware <;> cases designated <;> decide

/-! Num.19.15 Isa.61.11 |  | How many kinds of seed fit in the bed?
Isaias speaks of the garden that “causeth her seed to shoot forth.” With four kinds on the sides, five in all requires one in the middle. -/
theorem seeds (middle : Nat) : SealedEarthenwareAndTheSixBySixBed.seedKinds 4 middle = 5 ↔ middle = 1 :=
  ⟨fun h => by unfold SealedEarthenwareAndTheSixBySixBed.seedKinds at h; omega,
   fun h => (SealedEarthenwareAndTheSixBySixBed.consequence 4 middle).2 rfl h⟩

/-! Num.19.16 Num.19.22 |  | Which degree of contact is second?
“Whatsoever a person toucheth who is unclean, he shall make it unclean.” A degree is the second exactly when it is within two and not within one. -/
theorem degree (d : Nat) : (d ≤ 2 ∧ ¬ d ≤ 1) ↔ d = 2 :=
  (DegreesOfCorpseContact.textualCase d).2

/-! Num.19.16 |  | Does a limb without a bone make the Nazarite shave?
The verse lists the corpse, “his bone, or his grave.” Reish Lakish includes a limb without a bone. The Nazarite shaves when the limb has a barley-grain bone or on Reish Lakish’s view. -/
theorem limbWithoutBone (lakish barleyBone : Bool) :
    LimbOfACorpseWithoutABone.naziriteShaves lakish barleyBone = true ↔ barleyBone = true ∨ lakish = true := by
  have k := (LimbOfACorpseWithoutABone.textualCase barleyBone).2
  have k' := LimbOfACorpseWithoutABone.consequence.2.2
  revert k k'; cases lakish <;> cases barleyBone <;> decide

/-! Num.19.16 |  | Is dry corpse flesh impure?
“From any impurity” includes what separates from the dead. Moist or dry flesh is impure. -/
theorem moistOrDry (moist dry : Bool) :
    MoistOrDryCorpseFlesh.impureByAny moist dry = true ↔ moist = true ∨ dry = true :=
  (MoistOrDryCorpseFlesh.textualCase moist dry).2

/-! Num.20.30 Num.21.1 | aaron arad | Why did Arad attack when he heard?
The people mourned Aaron thirty days, and “king Arad … had heard this.” The clouds of glory departed with Aaron. Arad attacked when both Aaron had died and the clouds were gone. -/
theorem arad (aaronDied cloudsGone : Bool) :
    AradHeardThatAaronDied.attacks aaronDied cloudsGone = true ↔ aaronDied = true ∧ cloudsGone = true :=
  (AradHeardThatAaronDied.textualCase aaronDied cloudsGone).2

/-! Num.20.30 | aaron | Who saw that Aaron was dead?
“All the multitude seeing that Aaron was dead.” With the clouds gone, the people in the camp were visible. -/
theorem seeing (inCamp : Bool) : AradHeardThatAaronDied.visibleToAll false inCamp = true ↔ inCamp = true :=
  (AradHeardThatAaronDied.consequence inCamp).2.2

/-! Num.21.2 |  | When does Israel’s vow bind?
“If thou wilt deliver this people into my hand, I will utterly destroy their cities.” The vow binds only when the deliverance has come. -/
theorem vow (delivered vowed : Bool) :
    VowToConsecrateTheCities.mustConsecrate delivered vowed = true ↔ delivered = true ∧ vowed = true :=
  (VowToConsecrateTheCities.textualCase delivered vowed).2

/-! Num.21.8 Exo.17.11 | moses amalek | Did Moses’ hands win the battle?
“When Moses lifted up his hands, Israel overcame.” The hands only directed the people’s gaze. They prevailed when they looked upward and subjected their hearts. -/
theorem hands (lookedUpward heartsSubjugated : Bool) :
    LookingUpwardInBattleAndInTheWilderness.prevailed lookedUpward heartsSubjugated = true ↔ lookedUpward = true ∧ heartsSubjugated = true := by
  have k := (LookingUpwardInBattleAndInTheWilderness.textualCase heartsSubjugated lookedUpward).2
  revert k; cases lookedUpward <;> cases heartsSubjugated <;> decide

/-! Num.21.8 | moses | Did the brazen serpent heal?
“Whosoever being struck shall look on it, shall live.” Healing came from looking upward, not from the serpent. One struck lives exactly when he looks. -/
theorem serpent (bitten lookedUpward : Bool) :
    LookingUpwardInBattleAndInTheWilderness.lived bitten lookedUpward = true ↔ (bitten = true → lookedUpward = true) := by
  have k := (LookingUpwardInBattleAndInTheWilderness.consequence lookedUpward).2
  revert k; cases bitten <;> cases lookedUpward <;> decide

/-! Num.22.12 Num.22.20 | balaam | Is a person led on the path he wants?
First Balaam hears “thou shalt not go with them,” then “arise and go with them.” With a first refusal, permission comes exactly from the second request on. -/
theorem path (request : Nat) : LedOnThePathHeWants.allowed request false = true ↔ 2 ≤ request := by
  have k := LedOnThePathHeWants.consequence.2
  simp [LedOnThePathHeWants.allowed]

/-! Num.23.8 Job.36.13 | balaam | Does flattery bring a curse?
“How shall I curse him, whom God hath not cursed?” Job says dissemblers “prove the wrath of God.” A curse falls on the one who flatters. -/
theorem flattery (flatters inWomb : Bool) :
    FlatteryBringsWrath.cursedBy flatters inWomb = true ↔ flatters = true := by
  have k := (FlatteryBringsWrath.consequence inWomb).2
  revert k; cases flatters <;> cases inWomb <;> decide

/-! Job.36.13 Num.23.8 |  | Is the flatterer’s prayer heard?
Dissemblers “shall not cry when they are bound.” The prayer is heard exactly when the person does not flatter. -/
theorem prayer (flatters : Bool) : (FlatteryBringsWrath.outcome flatters).2 = true ↔ flatters = false := by
  cases flatters
  · rw [FlatteryBringsWrath.textualCase.2.2]; decide
  · rw [FlatteryBringsWrath.textualCase.2.1]; decide

/-! Num.23.10 | balaam israel | Which drop is still awaited?
“Who can count the dust of Jacob?” A drop from which a righteous person will be formed is awaited until it arrives. -/
theorem awaited (righteous arrived : Bool) :
    AwaitedRighteousDrop.awaited righteous arrived = true ↔ righteous = true ∧ arrived = false :=
  (AwaitedRighteousDrop.textualCase righteous arrived).2

/-! Num.23.22 Num.24.9 | balak balaam | Why is Balak’s passage not in the Shema?
It mentions the exodus and “lying down he hath slept as a lion,” themes of the Shema. Its length would burden the congregation. A passage would be fixed only with the theme and without the burden. -/
theorem shema (hasTheme burden : Bool) :
    BalaksPassageInTheShema.wouldFix hasTheme burden = true ↔ hasTheme = true ∧ burden = false := by
  have k := (BalaksPassageInTheShema.textualCase hasTheme).2
  revert k; cases hasTheme <;> cases burden <;> decide

/-! Num.23.22 Num.24.9 | balak | How many Shema themes does the passage share?
With the exodus counted, the passage shares two themes exactly when it also speaks of lying down and rising. -/
theorem themes (lieDown : Bool) : BalaksPassageInTheShema.themes true lieDown = 2 ↔ lieDown = true := by
  cases lieDown
  · rw [BalaksPassageInTheShema.consequence.2.2]; decide
  · rw [BalaksPassageInTheShema.consequence.2.1]; decide

/-! Num.23.24 |  | Which blood renders produce susceptible?
Israel shall “drink the blood of the slain.” On this reading the blood of the slain counts as a drink, but blood of ritual slaughter does not. -/
theorem slain (killed bySlaughter : Bool) :
    BloodOfTheSlain.rendersSusceptible killed bySlaughter = true ↔ killed = true ∧ bySlaughter = false :=
  (BloodOfTheSlain.textualCase killed bySlaughter).2

/-! Num.23.24 |  | What does the verse about the slain teach?
The Gemara reads the verse as permitting benefit rather than as a rule of susceptibility. -/
theorem benefit (aboutBenefit aboutSusceptibility : Bool) :
    BloodOfTheSlain.verseTeaches aboutBenefit aboutSusceptibility = true ↔ aboutBenefit = true ∧ aboutSusceptibility = false :=
  (BloodOfTheSlain.consequence aboutBenefit aboutSusceptibility).2

/-! Num.23.24 Deu.12.16 |  | Must the blood of forbidden animals be buried?
Their fleece and labor are forbidden, so one might think their blood needs burial. The verse excludes it. Burial is needed only when benefit is forbidden and no verse excludes it. -/
theorem burial (forbidden excluded : Bool) :
    SpurtingBloodAndSeeds.needsBurial forbidden excluded = true ↔ forbidden = true ∧ excluded = false := by
  have k := (SpurtingBloodAndSeeds.textualCase excluded).2
  revert k; cases forbidden <;> cases excluded <;> decide

/-! Num.23.24 |  | Does spurting blood render seeds susceptible?
“The blood of the slain” renders seeds susceptible but excludes blood that spurts out. -/
theorem spurting (killBlood spurt : Bool) :
    SpurtingBloodAndSeeds.rendersSusceptible killBlood spurt = true ↔ killBlood = true ∧ spurt = false := by
  have k := (SpurtingBloodAndSeeds.consequence killBlood).2
  revert k; cases killBlood <;> cases spurt <;> decide

/-! Num.24.2 Num.24.5 | balaam | Which entrances may open toward each other?
Balaam saw Israel “abiding in their tents by their tribes.” Their entrances did not face one another. An opening is allowed toward the public domain or where the entrances are not aligned. -/
theorem entrances (towardPublic aligned : Bool) :
    EntrancesNotAligned.mayOpen towardPublic aligned = true ↔ towardPublic = true ∨ aligned = false := by
  have k := (EntrancesNotAligned.textualCase aligned).2
  have k' := (EntrancesNotAligned.consequence towardPublic).2
  revert k k'; cases towardPublic <;> cases aligned <;> decide

/-! Num.24.21 Exo.1.22 | balaam jethro | Why does Balaam address the Cinite?
“Thy habitation indeed is strong.” Balaam and Jethro both sat in Pharaoh’s counsel. Jethro fled and was rewarded with a place among the mighty. -/
theorem kenite (atCounsel fled : Bool) :
    BalaamQuestionsTheKenite.seatedWithMighty atCounsel fled = true ↔ atCounsel = true ∧ fled = true := by
  have k := (BalaamQuestionsTheKenite.consequence fled).2
  revert k; cases atCounsel <;> cases fled <;> decide

/-! Num.24.23 | balaam | Who is endangered when God redeems his children?
“Alas, who shall live when God shall do these things?” At the time of redemption, a nation that interposes itself is endangered. -/
theorem woe (interposes : Bool) :
    BalaamsWoeAndTheLegionFromKittim.endangered interposes true = true ↔ interposes = true :=
  (BalaamsWoeAndTheLegionFromKittim.textualCase interposes).2

/-! Num.24.24 |  | Whom do the galleys from Italy kill?
The galleys “shall overcome the Assyrians.” Up to Assyria the conquerors kill, and from there on they enslave. A conquered people is killed exactly before Assyria. -/
theorem kittim (beforeAssyria : Bool) :
    BalaamsWoeAndTheLegionFromKittim.killed beforeAssyria true = true ↔ beforeAssyria = true := by
  cases beforeAssyria
  · rw [BalaamsWoeAndTheLegionFromKittim.consequence.2.2]
  · rw [BalaamsWoeAndTheLegionFromKittim.consequence.2.1]

/-! Num.25.1 Num.25.2 | shittim | Is Settim a place or a deed?
Israel “abode in Settim.” Rabbi Eliezer reads Shittim as a place name and Rabbi Yehoshua as engaging in folly. Their readings of the word never coincide. -/
theorem settim :
    ShittimAndTheCallToSacrifices.reading «rabbi-eliezer-b-hyrcanus» 1 = ShittimAndTheCallToSacrifices.reading «rabbi-yehoshua-b-hananyah» 1 ↔ False :=
  ⟨fun h => absurd h (by rw [ShittimAndTheCallToSacrifices.textualCase.2.1, ShittimAndTheCallToSacrifices.textualCase.2.2]; decide), False.elim⟩

/-! Num.25.5 Num.25.6 Exo.2.21 | moses zimri-h2174g cozbi zipporah | Is forbidding Cozbi consistent with Sephora?
Zimri challenges Moses: if Cozbi is forbidden, who permitted Jethro’s daughter? Forbidding one is consistent exactly when the other was not permitted. -/
theorem kozbi (permittedZipporah : Bool) :
    ZimriKozbiAndJethrosDaughter.consistent true permittedZipporah = true ↔ permittedZipporah = false := by
  rw [(ZimriKozbiAndJethrosDaughter.consequence permittedZipporah).2]
  cases permittedZipporah <;> decide

/-! Num.25.8 Psa.105.30 | phinehas | What stopped the plague?
“Phinees stood up, and pacified him: and the slaughter ceased.” The plague stopped when he both pleaded and acted with zeal. -/
theorem pacified (pleaded zealous : Bool) :
    PinchasPrayedAndTheDeadFell.plagueStopped pleaded zealous = true ↔ pleaded = true ∧ zealous = true := by
  have k := (PinchasPrayedAndTheDeadFell.textualCase zealous).2
  revert k; cases pleaded <;> cases zealous <;> decide

/-! Num.25.9 |  | How many fell in the plague?
“There were slain four and twenty thousand men.” Counting in thousands, twenty-four thousand fell exactly when the count is twenty-four. -/
theorem slainCount (thousands : Nat) : PinchasPrayedAndTheDeadFell.dead thousands = 24000 ↔ thousands = 24 := by
  have k := PinchasPrayedAndTheDeadFell.consequence.2
  unfold PinchasPrayedAndTheDeadFell.dead at *
  omega

/-! Num.25.8 Num.25.9 | phinehas zimri-h2174g cozbi | How is the plague count written?
The count is written with tens and units of thousands. The dead number twenty-four thousand exactly when the digits make twenty-four. -/
theorem digits (tens units : Nat) : SixMiraclesOfPinchas.plagueDead tens units = 24000 ↔ tens * 10 + units = 24 := by
  have k := SixMiraclesOfPinchas.consequence.2
  unfold SixMiraclesOfPinchas.plagueDead at *
  omega

/-! Num.26.11 | korah | How did Core’s sons survive?
“When Core perished, his sons did not perish.” A place was fortified for them in Gehenna. A son of Core survived when such a place was made. -/
theorem korahsSons (sonOfKorah placeFortified : Bool) :
    KorahsSonsSangInGehenna.survived sonOfKorah placeFortified = true ↔ sonOfKorah = true ∧ placeFortified = true := by
  have k := (KorahsSonsSangInGehenna.textualCase sonOfKorah).2
  revert k; cases sonOfKorah <;> cases placeFortified <;> decide

/-! Num.26.11 Num.16.33 | moses korah | What did the voices from below confess?
They said that Moses and his Torah are true and that they are liars. The confession holds when both are affirmed. -/
theorem confession (mosesTrue theyLie : Bool) :
    KorahsSonsSangInGehenna.confession mosesTrue theyLie = true ↔ mosesTrue = true ∧ theyLie = true := by
  have k := (KorahsSonsSangInGehenna.consequence mosesTrue).2
  revert k; cases mosesTrue <;> cases theyLie <;> decide

/-! 1Sa.1.1 Num.26.11 | elkanah | What does Ramathaimsophim mean?
Elcana was “of Ramathaimsophim.” The name means two heights that face each other. -/
theorem ramathaim (twoHeights facing : Bool) :
    RamathaimAndTheSonsOfKorah.ramathaim twoHeights facing = true ↔ twoHeights = true ∧ facing = true :=
  (RamathaimAndTheSonsOfKorah.textualCase twoHeights facing).2

/-! Num.26.11 1Sa.1.1 | korah elkanah | Did the sons of Core stand on a place set apart?
Standing on a place set apart in Gehenna, Core’s sons did not die. -/
theorem setApart (sonsOfKorah placeInGehenna : Bool) :
    RamathaimAndTheSonsOfKorah.survived sonsOfKorah placeInGehenna = true ↔ sonsOfKorah = true ∧ placeInGehenna = true :=
  (RamathaimAndTheSonsOfKorah.consequence sonsOfKorah placeInGehenna).2

/-! Num.26.54 |  | Does the larger tribe receive the larger portion?
“To the greater number thou shalt give a greater portion.” When shares follow numbers, the larger tribe does not receive the smaller share. -/
theorem larger (few many : Nat) : ¬ many ≤ few ↔ few < many :=
  ⟨fun h => by omega, (MoreToTheLarger.consequence few many).2⟩

/-! Num.27.3 Num.26.65 | zelophehad korah joshua caleb | Who inherited the shares of the protesters?
The daughters say their father “was not in the sedition … under Core.” On the juxtaposing view, Joshua and Caleb took the shares of Core’s assembly. -/
theorem protesters (juxtaposes inKorahsAssembly : Bool) :
    JoshuaAndCalebAndTheProtesters.inheritShare juxtaposes inKorahsAssembly = true ↔ juxtaposes = true ∧ inKorahsAssembly = true := by
  have k := (JoshuaAndCalebAndTheProtesters.textualCase inKorahsAssembly).2
  have k' := JoshuaAndCalebAndTheProtesters.consequence.2
  revert k k'; cases juxtaposes <;> cases inKorahsAssembly <;> decide

/-! Num.27.8 Num.27.9 |  | Do the verses on daughters and brothers come through the same chain?
The verse about a daughter is reported through Rav Zera from Rav, and the verse about brothers through Rav Naḥman from Rabbah bar Avuha. The two chains never coincide. -/
theorem chains :
    DeathbedGiftSources.tradent «rav-nachman-b-yaakov» = DeathbedGiftSources.tradent «rav-zera» ↔ False :=
  ⟨DeathbedGiftSources.consequence.2.2, False.elim⟩

/-! Num.27.11 |  | Is inheritance divided by night?
The inheritance “shall be given to them that are the next akin … by a perpetual law.” Adjudication of inheritance is by day. It is not divided exactly at night. -/
theorem byDay (day : Bool) : CloudyDayAndNightInheritance.divides day = false ↔ day = false :=
  (CloudyDayAndNightInheritance.consequence day).2

/-! Num.27.20 | moses joshua | How does Joshua’s glory compare with Moses’?
Moses gives Joshua “part of thy glory.” Moses’ face was like the sun and Joshua’s like the moon. On this scale Moses stands one level above Joshua. -/
theorem glory : FacesOfMosesAndJoshua.brightness «moses» = FacesOfMosesAndJoshua.brightness «joshua» + 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [FacesOfMosesAndJoshua.consequence.2.1, FacesOfMosesAndJoshua.consequence.2.2]⟩

/-! Num.27.21 | eleazar joshua | May the king go out to an optional war alone?
Joshua stands before Eleazar the priest, and they go out and go in at his word. The king may go to war only with the Sanhedrin. -/
theorem optionalWar (king sanhedrin : Bool) :
    OptionalWarBeforeElazarThePriest.mayGoToWar king sanhedrin = true ↔ king = true ∧ sanhedrin = true := by
  have k := (OptionalWarBeforeElazarThePriest.textualCase king).2
  revert k; cases king <;> cases sanhedrin <;> decide

/-! Num.27.21 2Sa.21.1 | david saul | Did David ask the Urim?
David “consulted the oracle of the Lord.” The shared word “presence” links it to the Urim before Eleazar. The inquiry was through the Urim when the word is shared and David sought. -/
theorem urim (sharedWord sought : Bool) :
    SaulAndTheGibeonites.viaUrim sharedWord sought = true ↔ sharedWord = true ∧ sought = true := by
  have k := (SaulAndTheGibeonites.textualCase sought).2
  revert k; cases sharedWord <;> cases sought <;> decide

/-! 2Sa.21.1 | saul | Why is Saul charged with the Gabaonites?
He killed the priests of Nob, who supplied the Gabaonites with food and water. He is culpable for killing directly or for killing their providers. -/
theorem gibeonites (killedDirectly killedProviders : Bool) :
    SaulAndTheGibeonites.culpable killedDirectly killedProviders = true ↔ killedDirectly = true ∨ killedProviders = true := by
  have k := (SaulAndTheGibeonites.consequence killedDirectly).2
  revert k; cases killedDirectly <;> cases killedProviders <;> decide

/-! Num.27.21 | eleazar | How many parties may inquire of the Urim?
The verse names the king, all Israel with him and the congregation. With two counted, the total is three exactly when the third is one. -/
theorem inquirers (third : Nat) : 1 + 1 + third = 3 ↔ third = 1 :=
  ⟨fun h => by omega, fun h => (WhoInquiresOfTheUrim.textualCase 1 1 third).2 rfl rfl h⟩

end Bible.BalaamAgreements

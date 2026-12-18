import VerifiedTalmud.GoldenAltarInitiatedInTheAfternoon
import VerifiedTalmud.IncenseBeforeDailyOffering
import VerifiedTalmud.LampsBeforeIncense
import VerifiedTalmud.ThornReplacedByCypress
import VerifiedTalmud.HinOfMoses
import VerifiedTalmud.OilAndTheSevenDays
import VerifiedTalmud.TwelveLogOfAnointingOil
import VerifiedTalmud.AnointingAndApplying
import VerifiedTalmud.AnyAmountOrOliveOfAnointingOil
import VerifiedTalmud.AnointingOilPurposes

import VerifiedTalmud.IncenseHalvesAndExtraPortions
import VerifiedTalmud.CircumcisionOnTheEighthDayEvenOnShabbat
import VerifiedTalmud.InheritanceSectionMerit
import VerifiedTalmud.ShabbatLaborProduct
import VerifiedTalmud.ShabbatProductEatenNotBenefit
import VerifiedTalmud.ShabbatGivenInPrivateAndTheExtraSoul
import VerifiedTalmud.IdolMadeButNotWorshipped
import VerifiedTalmud.ZehAndZehAndTheBearerOfBadNews
import VerifiedTalmud.MightyAsPatriarchs
import VerifiedTalmud.WhenIWishedYouDidNot

import VerifiedTalmud.PappaMarduSpelling
import VerifiedTalmud.FestivalOfferingWithThePaschalLamb
import VerifiedTalmud.NotSlaughteringOverLeaven
import VerifiedTalmud.OneOfTheGroupHasLeaven
import VerifiedTalmud.BurningForTheLawOrToSeparate
import VerifiedTalmud.TwoVersesForAnnullingVows
import VerifiedTalmud.PreciousStonesWithTheManna
import VerifiedTalmud.CarryingTheShofarSound
import VerifiedTalmud.ProclamationInTheCamp
import VerifiedTalmud.FortyLessOneCount

import VerifiedTalmud.SilverCollectedAndGiven
import VerifiedTalmud.TwistedThreadsOfTheRobe
import VerifiedTalmud.HaviviAndTheWeekdayOfNisan

namespace Bible.ExodusSanctuaryAgreements
open Talmud Talmud.Catalog

/-! Exo.30.7 Exo.30.8 | aaron | Which incense initiates the golden altar?
“Aaron shall burn sweet smelling incense upon it in the morning.” For Rabbi Shimon, only the afternoon incense initiates it. -/
theorem initiates (afternoon morning : Bool) :
    GoldenAltarInitiatedInTheAfternoon.initiatesAltar afternoon morning = true ↔ afternoon = true := by
  have k := (GoldenAltarInitiatedInTheAfternoon.textualCase morning).2
  revert k; cases afternoon <;> cases morning <;> decide

/-! Exo.30.7 Exo.30.8 | aaron | Does the morning cleaning follow the evening lighting?
If the lamps were cleaned in the morning, the cleaning follows the lighting exactly when they were lit in the evening. -/
theorem cleaning (lit : Bool) : GoldenAltarInitiatedInTheAfternoon.cleaningAfterLighting lit true = true ↔ lit = true := by
  rw [(GoldenAltarInitiatedInTheAfternoon.consequence lit).2]

/-! Exo.30.7 | aaron | Does the incense come before the daily offering?
The incense is mentioned twice and the other rite once. Where the other rite precedes the incense, the incense cannot precede it. -/
theorem incenseFirst (k t : Nat) (h : k < t) : t < k ↔ False :=
  ⟨(IncenseBeforeDailyOffering.consequence k t).2 h, False.elim⟩

/-! Exo.30.7 | aaron | How many mentions does each rite have?
With the incense mentioned twice, the other rite is mentioned less when it is mentioned once. -/
theorem mentions (t : Nat) (h : t = 1) : t < 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => (IncenseBeforeDailyOffering.textualCase 2 t).2 rfl h⟩

/-! Exo.30.7 | aaron | Do the lamps come before the incense?
“When he shall dress the lamps, he shall burn it.” On Abba Shaul’s view, the incense follows the lamps when the verse is read as giving the order. The Rabbis put the incense first. -/
theorem lamps (abbaShaul inOrder : Bool) :
    LampsBeforeIncense.incenseAfterLamps abbaShaul inOrder = true ↔ abbaShaul = true ∧ inOrder = true := by
  have k := (LampsBeforeIncense.textualCase inOrder).2
  have k' := (LampsBeforeIncense.consequence inOrder).2
  revert k k'; cases abbaShaul <;> cases inOrder <;> decide

/-! Exo.30.23 Isa.55.13 Est.2.5 | haman mordecai | Who is the fir tree instead of the shrub?
The principal myrrh is read as Mordecai, chief of spices. “Instead of the shrub, shall come up the fir tree”: Haman is replaced by Mordecai. -/
theorem cypress :
    ThornReplacedByCypress.replacedBy «haman» = some «mordekhai» ↔ ThornReplacedByCypress.grandfather «vashti» = some «nebuchadnezzar» :=
  ⟨fun _ => ThornReplacedByCypress.consequence.2, fun _ => ThornReplacedByCypress.textualCase.2⟩

/-! Exo.30.24 | moses | Was Moses’ hin kept?
“Of oil of olives the measure hin.” On the Rabbis’ view the vessel Moses made remained even without later need. -/
theorem hin (made : Bool) : HinOfMoses.hinKept made false false = true ↔ made = true :=
  (HinOfMoses.textualCase made).2

/-! Exo.30.24 | moses | When is the hin kept on Rabbi Shimon’s view?
He holds it was made for the moment, so only a continuing need would keep it. -/
theorem hinNeed (needed : Bool) : HinOfMoses.hinKept true needed true = true ↔ needed = true :=
  (HinOfMoses.consequence needed).2

/-! Exo.30.31 | israel | Did the oil stay at twelve log?
“This oil of unction shall be holy unto me throughout your generations.” Beginning and ending at twelve, any oil used must be restored. Without restoration, seven days of use leave it unchanged only if nothing was used. -/
theorem sevenDays (n : Nat) : OilAndTheSevenDays.unchanged (7 * n) 0 ↔ n = 0 :=
  (OilAndTheSevenDays.consequence n).2

/-! Exo.30.31 | israel | How was the oil preserved?
If the oil is unchanged, what is restored equals what is used. -/
theorem restored (used rest : Nat) : OilAndTheSevenDays.unchanged used rest ↔ rest = used := by
  constructor
  · intro h; exact ((OilAndTheSevenDays.textualCase used rest).2 h).1
  · intro h; unfold OilAndTheSevenDays.unchanged; omega

/-! Exo.30.31 | israel | How many log was the oil?
“This” (zeh) has the value twelve, the log of the original oil, and all twelve remain. -/
theorem twelveLog (used : Nat) :
    TwelveLogOfAnointingOil.logRemaining used = TwelveLogOfAnointingOil.gematria 1 + TwelveLogOfAnointingOil.gematria 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [(TwelveLogOfAnointingOil.consequence used).2, TwelveLogOfAnointingOil.textualCase.2]⟩

/-! Exo.30.32 |  | Who is barred from anointing?
“The flesh of man shall not be anointed therewith.” Two people are barred alike exactly when both are subject to the prohibition. -/
theorem barred (a b : Bool) : AnointingAndApplying.barred a = AnointingAndApplying.barred b ↔ a = b :=
  (AnointingAndApplying.textualCase a b).2

/-! Exo.30.32 |  | Is the grandson barred?
The grandson is not subject to it, and so not barred. -/
theorem grandson (s : Bool) : AnointingAndApplying.barred s = false ↔ s = false :=
  (AnointingAndApplying.consequence s).2

/-! Exo.30.33 |  | How much oil placed on a stranger makes one liable?
“Shall give thereof to a stranger.” For Rabbi Meir any amount suffices. For Rabbi Yehuda it is an olive-bulk. -/
theorem stranger (meir olive : Bool) :
    AnyAmountOrOliveOfAnointingOil.liableForPlacing meir olive = false ↔ meir = false ∧ olive = false :=
  (AnyAmountOrOliveOfAnointingOil.textualCase meir olive).2.2

/-! Exo.30.33 |  | On Rabbi Yehuda’s view, when is one liable?
Only on reaching an olive-bulk. -/
theorem olive (o : Bool) : AnyAmountOrOliveOfAnointingOil.liableForPlacing false o = true ↔ o = true :=
  (AnyAmountOrOliveOfAnointingOil.consequence o).2

/-! Exo.30.37 Exo.30.33 | moses | When is compounding the oil punishable?
“You shall not make such a composition for your own uses.” One is liable when it is made to anoint, not when it is made to hand to the public. -/
theorem compound (anoint forPublic : Bool) :
    AnointingOilPurposes.oilLiable anoint forPublic = true ↔ anoint = true ∧ forPublic = false :=
  (AnointingOilPurposes.textualCase anoint forPublic).2

/-! Exo.30.37 |  | Is half a measure punishable?
For incense half is punishable and for oil it is not. The two differ exactly when the substances differ. -/
theorem half (a b : Bool) : AnointingOilPurposes.halfLiable a ≠ AnointingOilPurposes.halfLiable b ↔ a ≠ b :=
  (AnointingOilPurposes.consequence a b).2

/-! Exo.30.37 Exo.30.7 Exo.30.8 |  | How is the maneh of incense divided?
Half is burned in the morning and half in the afternoon. A maneh twice a half leaves a half after the morning. -/
theorem halves (half : Nat) : 2 * half - half = half ↔ True :=
  ⟨fun _ => trivial, fun _ => (IncenseHalvesAndExtraPortions.textualCase (2 * half) half).2 rfl⟩

/-! Exo.30.37 |  | How many portions are made each year?
Three hundred and sixty-five daily portions and three more make three hundred and sixty-eight. -/
theorem portions (daily : Nat) : daily + 3 = 368 ↔ daily = 365 :=
  ⟨fun h => by omega, fun h => (IncenseHalvesAndExtraPortions.consequence daily).2 h⟩

/-! Exo.31.14 Lev.12.3 |  | Is circumcision on the sabbath permitted?
“He that shall profane it, shall be put to death.” On the sabbath, circumcision is permitted only on the eighth day. -/
theorem eighthDay (e : Bool) : CircumcisionOnTheEighthDayEvenOnShabbat.permittedOnShabbat e true = true ↔ e = true :=
  (CircumcisionOnTheEighthDayEvenOnShabbat.textualCase e).2

/-! Exo.31.14 |  | Which labour is punished by death?
Labour on the sabbath is punished by death unless it is circumcision. -/
theorem death (labor circumcision : Bool) :
    CircumcisionOnTheEighthDayEvenOnShabbat.deathPenalty labor circumcision = true ↔ labor = true ∧ circumcision = false :=
  (CircumcisionOnTheEighthDayEvenOnShabbat.consequence labor circumcision).2

/-! Exo.31.14 Num.15.35 Num.27.1 | moses zelophehad | Why did the inheritance section come through others?
A section came through others when it was occasioned by their merit. Moses knew the gatherer was liable to death, but not by which death. -/
theorem merit (others : Bool) : InheritanceSectionMerit.throughMoses others = false ↔ others = true :=
  (InheritanceSectionMerit.textualCase others).2

/-! Exo.31.14 Num.15.34 | moses | Was the gatherer’s case settled?
Knowing death was due, it is settled exactly when the mode is known too. -/
theorem settled (mode : Bool) : InheritanceSectionMerit.settled true mode = true ↔ mode = true := by
  rw [(InheritanceSectionMerit.consequence mode).2]

/-! Exo.31.14 |  | May one eat what was made by labour on the sabbath?
“For it is holy unto you.” What was made deliberately is forbidden to eat. -/
theorem product (deliberate : Bool) : ShabbatLaborProduct.forbiddenToEat deliberate = false ↔ deliberate = false :=
  (ShabbatLaborProduct.textualCase deliberate).2

/-! Exo.31.14 |  | Do the two disputants hold the same view?
One holds the biblical view and the other does not, though the paragraph does not say who. -/
theorem disputants (a b : Bool) : a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true) :=
  (ShabbatLaborProduct.consequence a b).2

/-! Exo.31.14 |  | Is the product forbidden for eating or for benefit?
“It is holy”: like consecrated food it may not be eaten when made deliberately, but other benefit is allowed. -/
theorem eatenNotBenefit (eating deliberate : Bool) :
    ShabbatProductEatenNotBenefit.forbidden eating deliberate = true ↔ eating = true ∧ deliberate = true := by
  have k := (ShabbatProductEatenNotBenefit.consequence eating deliberate).2
  revert k; cases eating <;> cases deliberate <;> decide

/-! Exo.31.17 Exo.31.13 | israel | Was the sabbath given in public?
“Between me and the children of Israel.” Every commandment was given publicly except the sabbath. -/
theorem privately (isShabbat : Bool) : ShabbatGivenInPrivateAndTheExtraSoul.givenPublicly isShabbat = false ↔ isShabbat = true :=
  (ShabbatGivenInPrivateAndTheExtraSoul.textualCase isShabbat).2

/-! Exo.31.17 | israel | On which day is the extra soul given?
“In the seventh he ceased from work”: the additional soul is given on the sabbath, not on the sixth day. -/
theorem extraSoul :
    ShabbatGivenInPrivateAndTheExtraSoul.extraSoul «rabbi-shimon-b-lakish» 7 = true ↔
      ShabbatGivenInPrivateAndTheExtraSoul.extraSoul «rabbi-shimon-b-lakish» 6 = false :=
  ⟨fun _ => ShabbatGivenInPrivateAndTheExtraSoul.consequence.2.2.2, fun _ => ShabbatGivenInPrivateAndTheExtraSoul.consequence.2.1⟩

/-! Exo.32.8 | israel egypt | Is a gentile liable for making an idol he did not worship?
“They have made to themselves a molten calf, and have adored it.” He is liable only on the view that reads the making. -/
theorem madeIdol (view : Nat) (h : view = 1 ∨ view = 2) :
    IdolMadeButNotWorshipped.liableForIdol view true false = true ↔ view = 1 := by
  have k := IdolMadeButNotWorshipped.consequence.2
  rcases h with rfl | rfl
  · simp [k.1]
  · simp [k.2]

/-! Exo.32.15 Num.13.17 | moses | How many times does “this” occur?
The tablets were written “on both sides,” on this side and on that. Both mentions count two. -/
theorem zeh : ZehAndZehAndTheBearerOfBadNews.zehCount true true = 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => ZehAndZehAndTheBearerOfBadNews.textualCase.2⟩

/-! Exo.32.15 | moses | Does a messenger carry bad news in person?
A messenger delivers in person only when the news is not bad. -/
theorem badNews (bad : Bool) : ZehAndZehAndTheBearerOfBadNews.deliversInPerson bad true = true ↔ bad = false :=
  (ZehAndZehAndTheBearerOfBadNews.consequence bad).2

/-! Exo.32.32 Isa.53.12 | moses abraham isaac israel | Who are the mighty?
“Strike me out of the book that thou hast written.” The mighty are Abraham, Isaac and Jacob, one each, three in all. -/
theorem mighty (a i : Nat) (h1 : a = 1) (h2 : i = 1) (j : Nat) : a + i + j = 3 ↔ j = 1 :=
  ⟨fun h => by omega, fun h => (MightyAsPatriarchs.textualCase a i j).2 h1 h2 h⟩

/-! Exo.32.32 Isa.53.12 | moses | How many clauses does the verse expound?
Counted with the dead of the wilderness, atoning for the calf and praying for sinners make three. -/
theorem clauses (a b : Nat) (h1 : a = 1) (h2 : b = 1) (c : Nat) : a + b + c = 3 ↔ c = 1 :=
  ⟨fun h => by omega, fun h => (MightyAsPatriarchs.consequence a b c).2 h1 h2 h⟩

/-! Exo.33.20 Exo.3.6 | moses | When is the face shown?
“Thou canst not see my face.” At the bush God was willing and Moses not, and now the reverse. It is shown only when both are willing. -/
theorem face (god moses : Bool) :
    WhenIWishedYouDidNot.shown god moses = true ↔ god = true ∧ moses = true :=
  (WhenIWishedYouDidNot.textualCase god moses).2.2.2

/-! Exo.33.20 Exo.3.6 | moses | How many rewards did Moses earn?
Each act of restraint earns one reward, so three acts earn three. -/
theorem threeRewards (a : Nat) (h : a = 3) : WhenIWishedYouDidNot.rewards a = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [(WhenIWishedYouDidNot.consequence a).2.2 h, h]⟩

/-! Exo.34.14 |  | How is the forbidden verb spelled?
“Adore not any strange god.” The permitted and forbidden forms differ only in the first letter. The forbidden one begins with samekh. -/
theorem spelling :
    PappaMarduSpelling.allowedWord.drop 1 = PappaMarduSpelling.forbiddenWord.drop 1 ↔ PappaMarduSpelling.forbiddenWord.head? = some 'ס' :=
  ⟨fun _ => PappaMarduSpelling.consequence.2.1, fun _ => PappaMarduSpelling.textualCase.2.2⟩

/-! Exo.34.25 Deu.16.4 | passover | Is the festival offering with the lamb eaten one day?
“Neither shall there remain in the morning any thing of the victim of the solemnity.” Ben Tema limits the festival offering brought with the Passover to one day. -/
theorem benTema :
    FestivalOfferingWithThePaschalLamb.eatenDays true true = 1 ↔ FestivalOfferingWithThePaschalLamb.eatenDays false true = 2 :=
  ⟨fun _ => FestivalOfferingWithThePaschalLamb.textualCase.2.2.1, fun _ => FestivalOfferingWithThePaschalLamb.textualCase.2.1⟩

/-! Exo.34.25 Deu.16.14 | passover | Does an offering on the fourteenth count for joy?
On the fourteenth, it counts only if brought for joy. -/
theorem joy (forJoy : Bool) : FestivalOfferingWithThePaschalLamb.counts true forJoy = true ↔ forJoy = true :=
  (FestivalOfferingWithThePaschalLamb.consequence forJoy).2

/-! Exo.34.25 | passover | May the lamb be slaughtered while leaven remains?
“Thou shalt not offer the blood of my sacrifice upon leaven.” Slaughter is forbidden exactly while leaven exists. -/
theorem overLeaven (leaven : Bool) : NotSlaughteringOverLeaven.slaughterForbidden leaven true = true ↔ leaven = true := by
  rw [(NotSlaughteringOverLeaven.textualCase leaven).2]

/-! Exo.34.25 | passover | By which hour must leaven be gone?
From the sixth hour, when slaughter begins. -/
theorem sixthHour (h : Nat) : NotSlaughteringOverLeaven.leavenMustBeGone h ↔ h ≥ 6 :=
  (NotSlaughteringOverLeaven.consequence h).2

/-! Exo.34.25 Exo.23.18 | passover | Whose leaven counts?
The verse says “leaven,” not “your leaven.” Even when the slaughterer has none, a member’s leaven violates it. -/
theorem member (m : Bool) : OneOfTheGroupHasLeaven.violates false m = true ↔ m = true :=
  (OneOfTheGroupHasLeaven.textualCase m).2

/-! Exo.34.25 | passover | Which member’s leaven is counted?
Only leaven of those who belong to the group for this offering. -/
theorem counted (has partOf : Bool) : OneOfTheGroupHasLeaven.counted has partOf = true ↔ has = true ∧ partOf = true :=
  (OneOfTheGroupHasLeaven.consequence has partOf).2

/-! Exo.35.3 | sabbath | Why is kindling singled out?
“You shall kindle no fire.” If it is to separate, each labour brings an offering and kindling adds one. If it is a simple prohibition it adds none. -/
theorem kindling :
    BurningForTheLawOrToSeparate.sinOfferings 1 2 true = BurningForTheLawOrToSeparate.sinOfferings 1 2 false + 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [BurningForTheLawOrToSeparate.consequence.2, BurningForTheLawOrToSeparate.textualCase.2]⟩

/-! Exo.35.5 Psa.118.106 |  | What supports the annulment of vows?
“Let every one that is willing and hath a ready heart.” Either Rabbi Yitzḥak’s verse or Ḥananya’s gives it support. -/
theorem vows (willing sworn : Bool) :
    TwoVersesForAnnullingVows.hasSupport willing sworn = true ↔ willing = true ∨ sworn = true :=
  (TwoVersesForAnnullingVows.textualCase willing sworn).2

/-! Exo.35.5 |  | How many verses are cited?
One verse each makes two. -/
theorem twoVerses (a b : Nat) (h : a = 1) : TwoVersesForAnnullingVows.verses a b = 2 ↔ b = 1 :=
  ⟨fun e => by unfold TwoVersesForAnnullingVows.verses at e; omega, fun e => (TwoVersesForAnnullingVows.consequence a b).2 h e⟩

/-! Exo.36.3 Exo.35.27 | israel moses | What did the people bring each morning?
“The people daily in the morning offered.” Precious stones fell with the manna, and the donors brought them. With the manna, the stones fell exactly when they fell with it. -/
theorem stones (s : Bool) : PreciousStonesWithTheManna.morningFall true s = true ↔ s = true := by
  rw [(PreciousStonesWithTheManna.textualCase s).2]

/-! Exo.36.6 | moses | Which shofar is valid?
The shofar is blown at its natural narrow end, and one whose ends were reshaped is not valid. -/
theorem shofar (narrow reshaped : Bool) :
    CarryingTheShofarSound.properShofar narrow reshaped = true ↔ narrow = true ∧ reshaped = false := by
  have k := (CarryingTheShofarSound.textualCase narrow).2
  revert k; cases narrow <;> cases reshaped <;> decide

/-! Exo.36.6 Lev.25.9 | moses | Is the shofar sounded by the analogy to Moses?
“Moses therefore commanded proclamation to be made.” The analogy to his proclamation gives a sounding. -/
theorem sounded (analogy hand : Bool) :
    CarryingTheShofarSound.sounded analogy hand = true ↔ analogy = true ∨ hand = false := by
  have k := (CarryingTheShofarSound.consequence hand).2
  revert k; cases analogy <;> cases hand <;> decide

/-! Exo.36.6 Exo.36.7 | moses | Was the proclamation about carrying on the sabbath?
“Let neither man nor woman offer any more.” Carrying out from private to public is forbidden on the sabbath. -/
theorem carrying (shabbat privToPub : Bool) :
    ProclamationInTheCamp.forbiddenCarry shabbat privToPub = true ↔ shabbat = true ∧ privToPub = true := by
  have k := ProclamationInTheCamp.textualCase.2
  have k' := (ProclamationInTheCamp.consequence privToPub).2
  revert k k'; cases shabbat <;> cases privToPub <;> decide

/-! Exo.36.7 Gen.39.11 | joseph | How many categories of labour are there?
“The things that were offered did suffice.” Forty less one: thirty-nine. -/
theorem fortyLessOne (c : Nat) : c + 1 = 40 ↔ c = 39 :=
  ⟨(FortyLessOneCount.textualCase c).2, fun h => by omega⟩

/-! Exo.36.7 Gen.39.11 | joseph | Do the two verses about work agree?
The verse about Joseph and the verse about the work sufficing are read by opposed views. -/
theorem work (a b : Bool) : a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true) :=
  (FortyLessOneCount.consequence a b).2

/-! Exo.38.26 Exo.38.25 Exo.38.27 |  | Was half the silver handed over?
“There were moreover a hundred talents of silver.” Of two hundred and one, a hundred went to the sockets. The gap is a hundred and one, so not a full half was given. -/
theorem silver : SilverCollectedAndGiven.gap 201 100 = 101 ↔ ¬ SilverCollectedAndGiven.fullHalfGiven 201 100 :=
  ⟨fun _ => SilverCollectedAndGiven.consequence.2, fun _ => SilverCollectedAndGiven.textualCase.2⟩

/-! Exo.39.22 Exo.26.31 |  | How many threads are in the robe’s pomegranates?
“Fine twisted linen”: from the curtain, twenty-four threads, eight of each of three colours. -/
theorem threads (p : Nat) : TwistedThreadsOfTheRobe.threads 3 p = 24 ↔ p = 8 :=
  ⟨fun h => by unfold TwistedThreadsOfTheRobe.threads at h; omega, (TwistedThreadsOfTheRobe.textualCase p).2⟩

/-! Exo.39.22 |  | When is “twisted” learned from the curtain?
By the absence of gold, unless it is compared as a garment. -/
theorem curtain (garment : Bool) : TwistedThreadsOfTheRobe.fromCurtain true garment = true ↔ garment = false := by
  rw [(TwistedThreadsOfTheRobe.consequence garment).2]; cases garment <;> decide

/-! Exo.40.15 Exo.40.2 |  | On which weekday did Nisan begin?
“The first day of the month, the tabernacle was set up,” on the first day of the week. In the four-day reckoning only Wednesday leads to Sunday. -/
theorem weekday (d : Nat) (h : d < 7) : HaviviAndTheWeekdayOfNisan.shift d 4 = 0 ↔ d = 3 :=
  (HaviviAndTheWeekdayOfNisan.textualCase d).2 h

/-! Exo.40.15 |  | Does adding whole weeks change the day?
Wednesday plus four days and any whole number of weeks gives Sunday. -/
theorem weeks (n : Nat) : HaviviAndTheWeekdayOfNisan.shift 3 (4 + 7 * n) = 0 ↔ True :=
  ⟨fun _ => trivial, fun _ => (HaviviAndTheWeekdayOfNisan.consequence n).2⟩

end Bible.ExodusSanctuaryAgreements

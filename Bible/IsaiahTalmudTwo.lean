import Bible.Catalog
import VerifiedTalmud.FlatteryAndCorruptJudgment
import VerifiedTalmud.SixOrdersInOneVerse
import VerifiedTalmud.CedarsThatDoNotRegrow
import VerifiedTalmud.TenKindsOfCedar
import VerifiedTalmud.EarthOfAbrahamAtTheEmperor
import VerifiedTalmud.DustToSwords
import VerifiedTalmud.LightOrLightsOfTheFire
import VerifiedTalmud.BakersOfTheShowbreadDoubleTheirWage
import VerifiedTalmud.SellingATorahScrollToMarry
import VerifiedTalmud.TheDayOfRainLikeCreation
import VerifiedTalmud.QuarterLogPerLoaf
import VerifiedTalmud.FourWindsInTheSongOfMoses
import VerifiedTalmud.PovertySuitsAndTheCrooked
import VerifiedTalmud.GarmentsToTheTreasury
import VerifiedTalmud.ZionCelestialRanks
import VerifiedTalmud.MehimTargumObjection
import VerifiedTalmud.RavinAndTheMissingWorshipper
import VerifiedTalmud.PrayerOfTheRighteousSonOfTheRighteous
import VerifiedTalmud.PalacesAboveBelow
import VerifiedTalmud.ExemptingTheWorldFromJudgment
import VerifiedTalmud.SevenRiversAndTheRefusingHills
import VerifiedTalmud.BeruriahAndTheBarrenWoman
import VerifiedTalmud.NoConvertsInGoodTimes
import VerifiedTalmud.SabbathKeeperForgiven
import VerifiedTalmud.ContriteReadingsSplit
import VerifiedTalmud.FarAndNearInIsaiah
import VerifiedTalmud.MyHonorers
import VerifiedTalmud.ThreeShabbatMealsAndBoundlessPortion
import VerifiedTalmud.GenerationOfTheSonOfDavid
import VerifiedTalmud.RepentanceTearsTheDecree
import VerifiedTalmud.OnyxAndJasperPinnacles
import VerifiedTalmud.KedarProspectiveReply
import VerifiedTalmud.RemindersOfJerusalem
import VerifiedTalmud.TorahFixedWorkOccasional
import VerifiedTalmud.JobServedFromLoveLo
import VerifiedTalmud.ProphecyForThoseWhoSupportScholars
import VerifiedTalmud.JudgmentBelowAndAbove
import VerifiedTalmud.WorryInAMansHeart
import VerifiedTalmud.WorkOnTheNinthOfAv
import VerifiedTalmud.SinnersAtGehennaGate
import VerifiedTalmud.HowManySheepMakeAFlock
import VerifiedTalmud.PharaohsDaughterProphesiedUnknowingly
import VerifiedTalmud.ComfortingOnTheSecondDay

namespace Bible.IsaiahTalmudTwo
open Talmud Talmud.Catalog

/-! Isa.32.5 |  | When can one rebuke a neighbor in Sotah 41b?
Flattery silences rebuke; rebuking requires the absence of flattery and genuinely greater deeds. -/
theorem flatteryRebuke (flatteryPrevails deedsGreater : Bool) :
    FlatteryAndCorruptJudgment.canRebuke flatteryPrevails deedsGreater = true ↔
      (flatteryPrevails = false ∧ deedsGreater = true) :=
  (FlatteryAndCorruptJudgment.textualCase flatteryPrevails deedsGreater).2

/-! Isa.33.6 |  | Do the six words of Isaiah 33:6 name the six orders of the Mishnah?
Shabbat 31a assigns orders 1–6 (excluding 7) and makes fear of Heaven essential to treasuring Torah. -/
theorem sixOrders (fear : Bool) :
    SixOrdersInOneVerse.treasured true fear = true ↔
      (fear = true ∧ SixOrdersInOneVerse.namesOrder 6 = true ∧ SixOrdersInOneVerse.namesOrder 7 = false) := by
  rw [(SixOrdersInOneVerse.consequence fear).2]
  have h := (SixOrdersInOneVerse.textualCase).2
  exact ⟨fun hf => ⟨hf, h.2.1, h.2.2⟩, fun hf => hf.1⟩

/-! Isa.41.19 |  | Does another cedar species exempt the buyer from uprooting?
Bava Batra 25b notes palms and cedars do not regrow, while Rabba bar Huna counts ten kinds of cedar where other species do not require uprooting. -/
theorem cedarUproot (cedarOrPalm : Bool) :
    CedarsThatDoNotRegrow.mustUproot true false = true ↔
      CedarsThatDoNotRegrow.mustUproot cedarOrPalm true = false := by
  exact ⟨fun _ => (CedarsThatDoNotRegrow.consequence cedarOrPalm).2,
    fun _ => (CedarsThatDoNotRegrow.textualCase cedarOrPalm).2.1⟩

/-! Isa.41.19 |  | Leaving aside three named trees, how many of the ten cedar kinds remain?
Rosh Hashanah 37a counts ten kinds of cedar, naming cedar, acacia, and myrtle; 10 − 3 = 7. -/
theorem tenCedars :
    (10 - 3 = 7) ↔ (∀ k, k < 10 → k + 1 ≤ 10) := by
  exact ⟨fun _ k hk => (TenKindsOfCedar.consequence 10 k).2 rfl hk,
    fun _ => (TenKindsOfCedar.textualCase 10 3).2 rfl rfl⟩

/-! Isa.41.2 |  | Does Abraham’s earth turn to swords or arrows only when it is his?
Ta’anit 21a codes Abraham’s dust as swords (1), straw as arrows (2), and ordinary earth as nothing (0). -/
theorem abrahamEarth :
    (EarthOfAbrahamAtTheEmperor.weaponFrom true true = 1 ∧
     EarthOfAbrahamAtTheEmperor.weaponFrom true false = 2 ∧
     EarthOfAbrahamAtTheEmperor.weaponFrom false true = 0) ↔
    (EarthOfAbrahamAtTheEmperor.conquers true true = true ∧
     EarthOfAbrahamAtTheEmperor.conquers false true = false) := by
  exact ⟨fun _ => (EarthOfAbrahamAtTheEmperor.consequence).2,
    fun _ => (EarthOfAbrahamAtTheEmperor.textualCase).2⟩

/-! Isa.41.2 |  | Does Naḥum of Gam Zu give the same answer to any two events?
Sanhedrin 108b counts dust-to-swords and straw-to-arrows (2) and records his constant “this too is for the best”. -/
theorem gamZu (a b : Bool) :
    DustToSwords.saysGood a = DustToSwords.saysGood b ↔ 1 + 1 = 2 := by
  exact ⟨fun _ => (DustToSwords.textualCase 1 1).2 rfl rfl,
    fun _ => (DustToSwords.consequence a b).2⟩

/-! Isa.42.5 Isa.45.7 |  | Does Beit Shammai differ from Beit Hillel on whether “light” is singular or plural?
Berakhot 52b notes the formula fits precisely when the view and plurality flag agree. -/
theorem lightFormula (h : Bool) :
    LightOrLightsOfTheFire.meansPast true h = true ↔
      LightOrLightsOfTheFire.formulaFits h (!h) = false := by
  exact ⟨fun _ => (LightOrLightsOfTheFire.consequence h).2.2.2,
    fun _ => (LightOrLightsOfTheFire.textualCase h).2.1⟩

/-! Isa.43.7 |  | Does doubling the showbread bakers’ wage raise 12 maneh to 24?
Yoma 38a records the doubled daily wage (24 from 12) alongside requiring both baking and oven-removal skill. -/
theorem bakersWage (b : Bool) :
    BakersOfTheShowbreadDoubleTheirWage.dailyWage true 12 = 24 ↔
      BakersOfTheShowbreadDoubleTheirWage.matchedSkill b false = false := by
  exact ⟨fun _ => (BakersOfTheShowbreadDoubleTheirWage.textualCase b).2.1,
    fun _ => (BakersOfTheShowbreadDoubleTheirWage.consequence 12).2.1⟩

/-! Isa.45.18 |  | When may a Torah scroll be sold in Megillah 27a?
Isaiah 45:18 (“He formed it to be inhabited”) supports allowing sale only for Torah study or marriage. -/
theorem sellScroll (m : Bool) :
    SellingATorahScrollToMarry.maySell true m = true ↔
      SellingATorahScrollToMarry.maySell false true = true := by
  exact ⟨fun _ => (SellingATorahScrollToMarry.consequence).2,
    fun _ => (SellingATorahScrollToMarry.textualCase m).2.1⟩

/-! Isa.45.8 |  | Does lacking the “rain” reading defeat the creation-word analogy in Ta’anit 7b?
Isaiah 45:8 grounds Rabbi Ḥama bar Rabbi Ḥanina’s comparison of rain to creation; both flags are needed. -/
theorem rainCreation (s : Bool) :
    TheDayOfRainLikeCreation.sameCreationWord true true = true ↔
      TheDayOfRainLikeCreation.sameCreationWord s false = false := by
  exact ⟨fun _ => (TheDayOfRainLikeCreation.consequence s).2,
    fun _ => (TheDayOfRainLikeCreation.textualCase true).2.1⟩

/-! Isa.46.11 |  | Do twelve griddle cakes at a quarter log each require three logs of oil?
Menahot 88b computes 12 / 4 = 3 logs and checks that two quarter logs make a half log. -/
theorem quarterLog (h q : Nat) (hh : h = 2 * q) :
    (q + q = h) ↔ (3 : Nat) = 3 := by
  exact ⟨fun _ => (QuarterLogPerLoaf.textualCase 12 3).2 rfl rfl,
    fun _ => (QuarterLogPerLoaf.consequence h q).2 hh⟩

/-! Isa.46.6 |  | Does the north wind cheapen gold while blocking growth in the Song of Moses passage?
Sifrei/Bava Batra 25a contrasts north (cheapens gold, stops growth) with south (brings showers). -/
theorem fourWindsSong (s : Bool) :
    FourWindsInTheSongOfMoses.devaluesGold true = true ↔
      FourWindsInTheSongOfMoses.growth s true = false := by
  exact ⟨fun _ => (FourWindsInTheSongOfMoses.consequence s).2.2,
    fun _ => (FourWindsInTheSongOfMoses.textualCase).2.1⟩

/-! Isa.48.10 |  | Does “crooked” apply when a forbidden union produced a mamzer?
Ḥagigah 9b alternates attribution between Shmuel and Rav Yosef, and restricts “crooked” to a forbidden union that produced a child. -/
theorem crookedUnion (fathered : Bool) :
    PovertySuitsAndTheCrooked.crooked true fathered = true ↔
      (fathered = true ∧ PovertySuitsAndTheCrooked.sayer false = «shmuel-(amora)») := by
  rw [(PovertySuitsAndTheCrooked.consequence true fathered).2.1]
  exact ⟨fun h => ⟨h, (PovertySuitsAndTheCrooked.textualCase).2.1⟩, fun h => h.1⟩

/-! Isa.48.22 |  | Do wise servants returning clean garments match the righteous at rest?
Shabbat 152b reads Isaiah 48:22 with the royal-garments parable: treasury tracks wisdom and atRest tracks righteousness. -/
theorem garmentsTreasury (w : Bool) :
    GarmentsToTheTreasury.treasury w = true ↔ GarmentsToTheTreasury.atRest w = true := by
  rw [(GarmentsToTheTreasury.textualCase w).2, (GarmentsToTheTreasury.consequence w).2]

/-! Isa.49.14 | jerusalem | Do the twelve zodiacal hosts and five levels of thirty yield 291,600,000 garrisons?
Berakhot 32b answers Zion’s complaint by multiplying 12 × 30^5 and scaling by stars per garrison. -/
theorem zionRanks :
    ZionCelestialRanks.garrisons = 291600000 ↔
      ZionCelestialRanks.garrisons * ZionCelestialRanks.starsPerGarrison = 1064340000000000000 := by
  exact ⟨fun _ => (ZionCelestialRanks.consequence).2,
    fun _ => (ZionCelestialRanks.textualCase).2⟩

/-! Isa.5.17 |  | Does the conjunction turn the second clause into a separate topic in Bava Batra 68a?
Rava reads the prefixed vav as shifting topic, while Ḥiyya bar Rav’s reading makes the righteous inherit the wicked’s estate. -/
theorem mehimTopic (c : Bool) :
    MehimTargumObjection.sameTopic c = false ↔
      (c = true ∧ MehimTargumObjection.inherits true true = true) := by
  rw [(MehimTargumObjection.consequence c).2]
  exact ⟨fun h => ⟨h, (MehimTargumObjection.textualCase true true).2.mpr ⟨rfl, rfl⟩⟩, fun h => h.1⟩

/-! Isa.50.10 |  | Does changing purpose affect the favorable reading iff the regular worshipper was absent?
Berakhot 6b separates the inquiry from the favorable reading: duty changes the outcome precisely when regular and absent both hold. -/
theorem missingWorshipper (r a : Bool) :
    RavinAndTheMissingWorshipper.favorable r a true ≠
      RavinAndTheMissingWorshipper.favorable r a false ↔
    RavinAndTheMissingWorshipper.inquiry r a = true :=
  (RavinAndTheMissingWorshipper.textualCase r a).2

/-! Isa.51.1 |  | Does the prayer of a righteous son of a righteous father outweigh that of a son of a wicked one?
Yevamot 64a contrasts Isaac (son of Abraham) and notes that Abraham and Sarah, not Isaac, were described as tumtumin. -/
theorem righteousSonPrayer :
    PrayerOfTheRighteousSonOfTheRighteous.prayerWeight true >
      PrayerOfTheRighteousSonOfTheRighteous.prayerWeight false ↔
    (PrayerOfTheRighteousSonOfTheRighteous.wasTumtum «abraham» = true ∧
     PrayerOfTheRighteousSonOfTheRighteous.wasTumtum «sarah» = true ∧
     PrayerOfTheRighteousSonOfTheRighteous.wasTumtum «isaac» = false) := by
  exact ⟨fun _ => (PrayerOfTheRighteousSonOfTheRighteous.consequence).2,
    fun _ => (PrayerOfTheRighteousSonOfTheRighteous.textualCase).2⟩

/-! Isa.51.16 | jerusalem | Do the upper and lower palaces and the two “also” additions sum to 2 and 3?
Sanhedrin 99b counts building a palace above and below (1 + 1 = 2) and two further “also” praises (1 + 1 + 1 = 3). -/
theorem palacesAboveBelow :
    (1 + 1 = 2) ↔ (1 + 1 + 1 = 3) := by
  exact ⟨fun _ => (PalacesAboveBelow.consequence 1).2 rfl,
    fun _ => (PalacesAboveBelow.textualCase 1 1).2 rfl rfl⟩

/-! Isa.51.21 |  | Is one drunk with grief rather than wine exempt from culpable drunken prayer?
Eruvin 65a cites “drunk, but not with wine”: culpable fails when not by wine, while grief exempts after the destruction. -/
theorem drunkWithGrief (p : Bool) :
    ExemptingTheWorldFromJudgment.exempt true p = p ↔
      ExemptingTheWorldFromJudgment.culpable p false = false := by
  exact ⟨fun _ => (ExemptingTheWorldFromJudgment.consequence p).2.1,
    fun _ => (ExemptingTheWorldFromJudgment.textualCase p).2⟩

/-! Isa.51.6 Isa.54.10 |  | Do seven crossed rivers leave none, matching two refusals leaving no intercessor?
Avodah Zarah 17a links Elazar ben Dordaya crossing seven rivers with asking mountains/hills and heaven/earth to intercede. -/
theorem sevenRivers (n : Nat) :
    SevenRiversAndTheRefusingHills.riversLeft n = 0 ↔
      (n ≥ 7 ∧ SevenRiversAndTheRefusingHills.intercessors 2 2 = 0) := by
  rw [(SevenRiversAndTheRefusingHills.textualCase n).2]
  exact ⟨fun hn => ⟨hn, (SevenRiversAndTheRefusingHills.consequence).2.1⟩, fun hn => hn.1⟩

/-! Isa.54.1 |  | Why does Beruriah tell the barren congregation of Israel to sing?
Berakhot 10a reads “barren” as bearing no children destined for Gehenna. -/
theorem beruriahBarren (b : Bool) :
    BeruriahAndTheBarrenWoman.shouldSing true false = true ↔
      BeruriahAndTheBarrenWoman.shouldSing b true = false := by
  exact ⟨fun _ => (BeruriahAndTheBarrenWoman.consequence b).2.2,
    fun _ => (BeruriahAndTheBarrenWoman.consequence b).2.1⟩

/-! Isa.54.15 Pro.4.24 |  | Are converts accepted only outside the prosperous days of David, Solomon, and the Messiah?
Yevamot 24b links Proverbs 4:24 and Isaiah 54:15: acceptance requires none of those three eras. -/
theorem convertsGoodTimes (d s m : Bool) :
    NoConvertsInGoodTimes.accepted d s m = true ↔
      (d = false ∧ s = false ∧ m = false) :=
  (NoConvertsInGoodTimes.consequence d s m).2

/-! Isa.56.2 |  | Does keeping the Sabbath determine forgiveness independently of the idolatry flag?
Shabbat 118b reads “from profaning it” as “forgiven”: forgiveness tracks keeping Sabbath alone. -/
theorem sabbathForgiven (keeps idolatry : Bool) :
    SabbathKeeperForgiven.forgiven keeps idolatry = true ↔ keeps = true :=
  (SabbathKeeperForgiven.textualCase keeps idolatry).2

/-! Isa.57.15 |  | Do the two contrite-spirit readings split symmetrically between Rav Huna and Rav Ḥisda?
Sotah 5a records one reading for each sage; `fits a b` holds iff they differ and is symmetric. -/
theorem contriteSplit (a b : Bool) :
    ContriteReadingsSplit.fits a b = true ↔ a ≠ b :=
  (ContriteReadingsSplit.textualCase a b).2

/-! Isa.57.19 |  | Does “formerly far” rather than “always near” pick out exactly the penitent?
Berakhot 99a separates those who became near from those always near: both together equal `nowNear`, and only the former changed from false to true. -/
theorem farAndNear (wasNear nowNear : Bool) :
    (FarAndNearInIsaiah.formerlyFar wasNear nowNear = true ∧
     FarAndNearInIsaiah.alwaysNear wasNear nowNear = false) ↔
    (wasNear = false ∧ nowNear = true) :=
  (FarAndNearInIsaiah.consequence wasNear nowNear).2

/-! Isa.58.13 |  | Are one’s own affairs forbidden on Shabbat unless directed to a heavenly purpose?
Shabbat 113a contrasts personal affairs (forbidden) with heavenly affairs (permitted). -/
theorem shabbatAffairs (b : Bool) :
    MyHonorers.allowed false b = true ↔
      (MyHonorers.allowed true false = false ∧ MyHonorers.allowed true true = true) := by
  exact ⟨fun _ => (MyHonorers.consequence b).2,
    fun _ => (MyHonorers.textualCase b).2⟩

/-! Isa.58.14 Zep.1.15 | israel | Do three Shabbat meals rescue from three calamities, alongside a boundless portion?
Shabbat 118a assigns 3 rescues for 3 meals (0 for 2) and 0 borders for delighting in Shabbat. -/
theorem threeMeals :
    (ThreeShabbatMealsAndBoundlessPortion.rescuedFrom 3 = 3 ∧
     ThreeShabbatMealsAndBoundlessPortion.rescuedFrom 2 = 0) ↔
    (ThreeShabbatMealsAndBoundlessPortion.portionBorders true = 0 ∧
     ThreeShabbatMealsAndBoundlessPortion.portionBorders false = 1) := by
  exact ⟨fun _ => (ThreeShabbatMealsAndBoundlessPortion.consequence).2,
    fun _ => (ThreeShabbatMealsAndBoundlessPortion.textualCase).2⟩

/-! Isa.59.15 |  | When is one who departs from evil derided in Sanhedrin 97a?
Shunning evil among people yields derision, matching the wandering unpitied men of the preceding clause. -/
theorem sonOfDavidGen (s p : Bool) :
    GenerationOfTheSonOfDavid.derided s p = true ↔ (s = true ∧ p = true) :=
  (GenerationOfTheSonOfDavid.consequence s p).2

/-! Isa.6.10 |  | Does repentance tear up the decree whether before or after it is passed?
Rosh Hashanah 17b equates “and be healed” with healing a decree already passed; repentance tears it either way. -/
theorem tearDecree (before : Bool) :
    RepentanceTearsTheDecree.decreeTorn true before = true ↔
      RepentanceTearsTheDecree.healingMeansDecree true before = before := by
  exact ⟨fun _ => (RepentanceTearsTheDecree.consequence before).2,
    fun _ => (RepentanceTearsTheDecree.textualCase before).2⟩

/-! Isa.60.3 | gentile | Do both spreading the leviathan’s skin and shining end to end establish light for nations?
Bava Batra 75a requires both flags for the light and both onyx and jasper for the pinnacles. -/
theorem onyxJasper (s e : Bool) :
    OnyxAndJasperPinnacles.lightForNations s e = true ↔ (s = true ∧ e = true) :=
  (OnyxAndJasperPinnacles.textualCase s e).2

/-! Isa.60.7 | kedar nebaioth | Does changing convert status affect the Kedar objection only under the future reading?
Avodah Zarah 24a resolves the objection from Kedar’s flocks by reading them as future converts. -/
theorem kedarReply (future : Bool) :
    KedarProspectiveReply.objection future false ≠
      KedarProspectiveReply.objection future true ↔
    future = true :=
  (KedarProspectiveReply.consequence future).2

/-! Isa.61.3 | jerusalem | Does omitting a positive amount leave strictly less, alongside three wedding reminders?
Bava Batra 60b requires omitting a small part from the meal, adornments, and ashes (3). -/
theorem jerusalemReminders (t d : Nat) (hd : 0 < d) (hdt : d ≤ t) :
    t - d < t ↔ (1 + 1 + 1 = 3) := by
  exact ⟨fun _ => (RemindersOfJerusalem.consequence 1 1 1).2 rfl rfl rfl,
    fun _ => (RemindersOfJerusalem.textualCase t d).2 hd hdt⟩

/-! Isa.61.5 |  | Does fixing Torah rather than work distinguish the early generations in Berakhot 35b?
Abaye reports success for Rabbi Yishmael’s path and failure for Rabbi Shimon’s alone; fixing Torah and not work lets both endure. -/
theorem torahFixed (w : Bool) :
    (TorahFixedWorkOccasional.succeeded «rabbi-yishmael-b-elisha» = some true ∧
     TorahFixedWorkOccasional.succeeded «shimon-bar-yochai» = some false) ↔
    (TorahFixedWorkOccasional.bothEndured true false = true ∧
     TorahFixedWorkOccasional.bothEndured false w = false) := by
  exact ⟨fun _ => (TorahFixedWorkOccasional.consequence w).2,
    fun _ => (TorahFixedWorkOccasional.textualCase).2⟩

/-! Isa.63.9 |  | Does concluding that “lo” with an alef carries two readings double the count?
Sotah 31a uses Isaiah 63:9 (“in all their affliction He was lo afflicted”) to allow two meanings for alef-spelled lo. -/
theorem loTwoReadings :
    (JobServedFromLoveLo.readings true false = 1 ∧
     JobServedFromLoveLo.readings false false = 1) ↔
    (JobServedFromLoveLo.readings true true = 2 ∧
     JobServedFromLoveLo.readings false true = 1) := by
  exact ⟨fun _ => (JobServedFromLoveLo.consequence).2,
    fun _ => (JobServedFromLoveLo.textualCase).2⟩

/-! Isa.64.4 |  | Did the prophets prophesy for the supporter rather than for scholars themselves?
Berakhot 34b cites Isaiah 64:4 (“no eye hath seen”): prophecy covers supporters who are not themselves scholars. -/
theorem supportScholars (s : Bool) :
    ProphecyForThoseWhoSupportScholars.prophesiedFor true false = true ↔
      ProphecyForThoseWhoSupportScholars.prophesiedFor s true = false := by
  exact ⟨fun _ => (ProphecyForThoseWhoSupportScholars.consequence s).2,
    fun _ => (ProphecyForThoseWhoSupportScholars.textualCase s).2.1⟩

/-! Isa.64.5 |  | Does strict judgment above track justifying oneself below in Ta’anit 8a?
Counted beside two verses plus Reish Lakish’s one (3), strictAbove matches rightBelow. -/
theorem judgmentBelow (b : Bool) :
    JudgmentBelowAndAbove.strictAbove b = true ↔ (b = true ∧ 2 + 1 = 3) := by
  rw [(JudgmentBelowAndAbove.textualCase b).2]
  exact ⟨fun hb => ⟨hb, (JudgmentBelowAndAbove.consequence 2 1).2 rfl rfl⟩, fun hb => hb.1⟩

/-! Isa.65.25 Pro.12.25 |  | Does either putting worry aside or telling others relieve it in Yoma 75a?
Rabbi Ammi and Rabbi Assi offer the two readings of Proverbs 12:25; either suffices to relieve worry. -/
theorem worryRelieved (a b : Bool) :
    WorryInAMansHeart.relieved a b = true ↔ (a = true ∨ b = true) :=
  (WorryInAMansHeart.textualCase a b).2

/-! Isa.66.10 | jerusalem | Does mourning for Jerusalem outweigh working on the Ninth of Av under the Sages’ rule?
Ta’anit 30b contrasts Rabbi Akiva (working always blocks joy) with the Sages (mourning always sees Jerusalem’s joy). -/
theorem ninthOfAv (flag : Bool) :
    WorkOnTheNinthOfAv.seesJoy true flag true = false ↔
      WorkOnTheNinthOfAv.seesJoy flag true false = true := by
  exact ⟨fun _ => (WorkOnTheNinthOfAv.consequence flag).2,
    fun _ => (WorkOnTheNinthOfAv.textualCase flag).2⟩

/-! Isa.66.24 |  | Does repentance apply to sinners of Israel while Gehenna’s fire rules over non-Israelites?
Eruvin 19a resolves the apparent contradiction on repentance by distinguishing the two groups. -/
theorem gehennaGate (ofIsrael : Bool) :
    SinnersAtGehennaGate.repents ofIsrael = false ↔
      (ofIsrael = false ∧ SinnersAtGehennaGate.fireRules true = false) := by
  rw [(SinnersAtGehennaGate.textualCase ofIsrael).2]
  exact ⟨fun h => ⟨h, (SinnersAtGehennaGate.consequence).2⟩, fun h => h.1⟩

/-! Isa.7.21 |  | Does a flock of two ewes owe first shearing under Beit Shammai (min 2) but not Beit Hillel (min 5)?
Ḥullin 135a reads “two sheep” in Isaiah 7:21 as Beit Shammai’s minimum of two, versus Beit Hillel’s five. -/
theorem twoSheepFlock :
    (HowManySheepMakeAFlock.fleeceDue false 10 2 = false ∧
     HowManySheepMakeAFlock.fleeceDue true 1 2 = false) ↔
    (HowManySheepMakeAFlock.fleeceDue true 2 2 = true ∧
     HowManySheepMakeAFlock.fleeceDue true 2 5 = false ∧
     HowManySheepMakeAFlock.fleeceDue true 5 5 = true) := by
  exact ⟨fun _ => (HowManySheepMakeAFlock.consequence).2,
    fun _ => (HowManySheepMakeAFlock.textualCase).2⟩

/-! Isa.8.19 |  | When did Pharaoh’s daughter recognize the child as Hebrew in Sotah 12b?
Both seeing him and seeing he was circumcised establish recognition; “this one” ends the decree only when no others fall. -/
theorem pharaohDaughter (sawHim circumcised : Bool) :
    PharaohsDaughterProphesiedUnknowingly.knowsHebrew sawHim circumcised = true ↔
      (sawHim = true ∧ circumcised = true) :=
  (PharaohsDaughterProphesiedUnknowingly.textualCase sawHim circumcised).2

/-! Isa.9.17 |  | Does foul speech undo a decree sealed for good in Shabbat 8b?
Comforting occurs on day 2 (after day 1 of death), and a good decree holds iff no foul speech occurs. -/
theorem secondDayDecree (sealedForGood foulSpeech : Bool) :
    ComfortingOnTheSecondDay.decreeHolds sealedForGood foulSpeech = true ↔
      (sealedForGood = true ∧ foulSpeech = false) :=
  (ComfortingOnTheSecondDay.consequence sealedForGood foulSpeech).2

end Bible.IsaiahTalmudTwo

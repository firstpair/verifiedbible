import VerifiedTalmud.WarningAboutSpeakingToJacob
import VerifiedTalmud.ShepherdWhoLeftHisFlock
import VerifiedTalmud.WheatLeftInGullet
import VerifiedTalmud.SciaticNerveOfAForbiddenAnimal
import VerifiedTalmud.WidenTheRoad
import VerifiedTalmud.GodCalledJacobEl
import VerifiedTalmud.WashingTheBabyOnTheThirdDay
import VerifiedTalmud.WomanAndTheCommandToMultiply
import VerifiedTalmud.ReubenDidNotSin
import VerifiedTalmud.BowingFaceKneesAndFullLength
import VerifiedTalmud.KiddaKeriaAndProstration
import VerifiedTalmud.JudgmentWithPeace
import VerifiedTalmud.VestmentsAtoneLikeOfferings
import VerifiedTalmud.VestmentsThatAtone
import VerifiedTalmud.ErAndOnanAndTheSameDeath
import VerifiedTalmud.TamarAtTheOpeningOfEyes
import VerifiedTalmud.ModestBrideAndTheBrothersAmoz
import VerifiedTalmud.LeakingFloorBetweenStories
import VerifiedTalmud.PotipharSpellings
import VerifiedTalmud.HorayotLotAndShechem
import VerifiedTalmud.MitzvaPrecedesTransgressionBinds
import VerifiedTalmud.EmptyHouseOnTheirFestival
import VerifiedTalmud.FortyLessOneCount
import VerifiedTalmud.HerodsBuilding
import VerifiedTalmud.JosephBeforeTheFamine
import VerifiedTalmud.FastAfterTroublePassed
import VerifiedTalmud.JosephReturnedWithABeard
import VerifiedTalmud.WritingsHintedInTorah
import VerifiedTalmud.SignsNotDivination
import VerifiedTalmud.BikkurimExcludedFromMatza
import VerifiedTalmud.JosephTastedNoWine
import VerifiedTalmud.NimretzetAndNitztadak
import VerifiedTalmud.TenDonkeysOfOldWine
import VerifiedTalmud.StudyOnTheRoad
import VerifiedTalmud.MountainsOfIsraelBeloved
import VerifiedTalmud.LeviWithoutAHoldingIsNoCongregation
import VerifiedTalmud.WritingHandBindsTheTefillin
import VerifiedTalmud.YasharAsTheBookOfPatriarchs
import VerifiedTalmud.BalaamAndSamsonLame
import VerifiedTalmud.EyeThatTookNothing
import VerifiedTalmud.JosephOnTheStonesOfTheEphod
import VerifiedTalmud.MiriamsProphecyAndJacobsProcession
import VerifiedTalmud.GodRegretsOrIsComforted

namespace Bible.GenesisJosephAgreements
open Talmud Talmud.Catalog

/-! Gen.31.29 Gen.31.24 | laban israel | Was even good speech to Jacob forbidden?
“Take heed thou speak not any thing harshly.” Bad speech is excluded in any case; good speech too only when it would harm. -/
theorem speaking (harm : Bool) :
    (WarningAboutSpeakingToJacob.excluded false harm = true ∧ WarningAboutSpeakingToJacob.excluded true harm = true) ↔ harm = true :=
  (WarningAboutSpeakingToJacob.textualCase harm).2

/-! Gen.31.40 | israel laban | Did Jacob owe extra watching?
“Day and night was I parched with heat.” He promised Laban extra watching, like a town watchman. -/
theorem watchman (town promised : Bool) :
    ShepherdWhoLeftHisFlock.extraGuard town promised = true ↔ town = true ∨ promised = true := by
  have k := (ShepherdWhoLeftHisFlock.textualCase town).2
  revert k; cases town <;> cases promised <;> decide

/-! Gen.31.40 |  | When is a shepherd liable?
When he left the flock and could have saved it. -/
theorem shepherd (couldSave left : Bool) :
    ShepherdWhoLeftHisFlock.shepherdLiable couldSave left = true ↔ couldSave = true ∧ left = true := by
  have k := (ShepherdWhoLeftHisFlock.consequence left).2
  revert k; cases couldSave <;> cases left <;> decide

/-! Gen.32.1 | israel | Is a slaughter valid when the upper rings are left?
On the first view, exactly when something was left. -/
theorem gullet (left touched : Bool) : WheatLeftInGullet.firstView left touched = true ↔ left = true :=
  (WheatLeftInGullet.textualCase left touched).2

/-! Gen.32.32 | israel | Is the sinew of an unclean animal forbidden?
“The children of Israel … eat not the sinew.” Liability needs permitted meat and a forbidden sinew. -/
theorem sinew (nerve : Bool) : SciaticNerveOfAForbiddenAnimal.nerveLiable true nerve = true ↔ nerve = true := by
  rw [(SciaticNerveOfAForbiddenAnimal.consequence nerve).2]

/-! Gen.33.14 Gen.33.17 | seir esau israel | Why name a farther place?
“Until I come to my lord in Seir,” but he went to Socoth. Told and went differ. -/
theorem seir (told went : Bool) (h : told = true ∧ went = false) : told ≠ went ↔ True :=
  ⟨fun _ => trivial, fun _ => (WidenTheRoad.consequence told went).2 h⟩

/-! Gen.33.14 |  | Is the stated road longer?
A farther place stated than the real one leaves a margin. -/
theorem road (real stated : Nat) (h : real < stated) : stated - real > 0 ↔ True :=
  ⟨fun _ => trivial, fun _ => (WidenTheRoad.textualCase real stated).2 h⟩

/-! Gen.33.20 | israel | Did God call Jacob El?
“He invoked upon it the most mighty God of Israel.” The reading fits unless it speaks only of the altar. -/
theorem el (altar named : Bool) : GodCalledJacobEl.readingFits altar named = true ↔ altar = false ∨ named = true :=
  (GodCalledJacobEl.consequence altar named).2

/-! Gen.34.25 | dinah simeon levi israel | How may the baby be washed?
“The third day, when the pain of the wound was greatest.” By hand, not with a vessel. -/
theorem sprinkle (vessel : Bool) : WashingTheBabyOnTheThirdDay.sprinkle true vessel = true ↔ vessel = false := by
  rw [(WashingTheBabyOnTheThirdDay.textualCase vessel).2]; cases vessel <;> decide

/-! Gen.35.11 |  | Is a woman commanded to multiply?
“Increase thou and be multiplied.” The man in any case; both on Rabbi Yoḥanan ben Beroka’s view. -/
theorem multiply (man beroka : Bool) :
    WomanAndTheCommandToMultiply.commanded man beroka = true ↔ man = true ∨ beroka = true :=
  (WomanAndTheCommandToMultiply.textualCase man beroka).2

/-! Gen.35.11 | israel | Why is the command singular?
A singular verb addressed to Jacob. -/
theorem singular (s j : Bool) : WomanAndTheCommandToMultiply.singularCommand s j = true ↔ s = true ∧ j = true :=
  (WomanAndTheCommandToMultiply.consequence s j).2

/-! Gen.35.22 Gen.35.23 | reuben bilhah israel | Did Reuben sin?
“Now the sons of Jacob were twelve.” Reuben stays counted among them. -/
theorem twelve (n : Nat) (h : n = 12) : ReubenDidNotSin.counted n = 11 + 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => (ReubenDidNotSin.textualCase n).2 h⟩

/-! Gen.37.10 | joseph israel | What does each bowing touch?
“Shall I and thy mother and thy brethren worship thee upon the earth?” Kidda is on the face, keria on the knees, prostration full length. -/
theorem bowing :
    BowingFaceKneesAndFullLength.touches 1 1 = true ↔ BowingFaceKneesAndFullLength.touches 3 3 = true :=
  ⟨fun _ => BowingFaceKneesAndFullLength.consequence.2.1, fun _ => BowingFaceKneesAndFullLength.textualCase.2.1⟩

/-! Gen.37.10 |  | Is spreading hands and feet prostration?
Whatever else, spread limbs make prostration. -/
theorem prostration (f k : Bool) : KiddaKeriaAndProstration.bowKind f k true = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => (KiddaKeriaAndProstration.consequence f k).2⟩

/-! Gen.37.26 | judah | Who blesses Judah blasphemes?
“What will it profit us to kill our brother?” On Rabbi Meir’s reading, blessing Judah for it is blasphemy. -/
theorem profit (b : Bool) : JudgmentWithPeace.blasphemes b true = true ↔ b = true :=
  (JudgmentWithPeace.textualCase b).2

/-! Gen.37.26 |  | Why is mediation a mitzva?
It joins judgment and peace. -/
theorem mediation (j p : Bool) : JudgmentWithPeace.mediation j p = true ↔ j = true ∧ p = true :=
  (JudgmentWithPeace.consequence j p).2

/-! Gen.37.31 Lev.8.7 | joseph | Do the vestments atone?
“They dipped his coat in the blood of a kid.” Juxtaposed with the offerings, the vestments atone as they do. -/
theorem coat (j o : Bool) : VestmentsAtoneLikeOfferings.vestmentsAtone j o = true ↔ VestmentsThatAtone.atones o j = true := by
  rw [(VestmentsAtoneLikeOfferings.textualCase j o).2, (VestmentsThatAtone.textualCase o j).2]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

/-! Gen.37.31 |  | How many vestments of the ordinary priest?
Tunic, trousers, mitre and belt. -/
theorem four (t r m b : Nat) (h1 : t = 1) (h2 : r = 1) (h3 : m = 1) (h4 : b = 1) : t + r + m + b = 4 ↔ True :=
  ⟨fun _ => trivial, fun _ => (VestmentsAtoneLikeOfferings.consequence t r m b).2 h1 h2 h3 h4⟩

/-! Gen.38.9 Gen.38.10 | onan | Is it like Er and Onan?
“He spilled his seed upon the ground.” Only spilling together with the unnatural manner. -/
theorem onan (s : Bool) : ErAndOnanAndTheSameDeath.likeErOnan s false = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (ErAndOnanAndTheSameDeath.textualCase s).2.1⟩

/-! Gen.38.10 | onan | Was it the same sin?
“He killed him also.” The same death shows the same sin. -/
theorem also (o : Bool) : ErAndOnanAndTheSameDeath.sameSin true o = true ↔ o = true := by
  rw [(ErAndOnanAndTheSameDeath.consequence o).2]

/-! Gen.38.14 | judah shelah-h7956 timnah enaim | What is the opening of Einayim?
Abraham’s doorway, which all eyes looked to, or a place called Einayim. -/
theorem einayim : TamarAtTheOpeningOfEyes.einayim true false = 1 ↔ TamarAtTheOpeningOfEyes.einayim false true = 2 :=
  ⟨fun _ => TamarAtTheOpeningOfEyes.textualCase.2.2, fun _ => TamarAtTheOpeningOfEyes.textualCase.2.1⟩

/-! Gen.38.15 | judah | Why did Judah not know her?
“She had covered her face.” A modest bride merits kings. -/
theorem modest (b m : Bool) : ModestBrideAndTheBrothersAmoz.meritsKings b m = true ↔ b = true ∧ m = true :=
  (ModestBrideAndTheBrothersAmoz.consequence b m).2

/-! Gen.38.15 Isa.1.1 |  | Was Isaiah of royal descent?
Amoz was Amaziah’s brother and Isaiah his son. -/
theorem amoz (a p : Bool) : ModestBrideAndTheBrothersAmoz.brothersOfKings a p = true ↔ a = true ∧ p = true :=
  (ModestBrideAndTheBrothersAmoz.textualCase a p).2

/-! Gen.39.1 | joseph potiphar egypt pharaoh-h6547h ishmael | Who repairs the floor between stories?
The upper one, when the water comes from above and the injurer must distance himself. -/
theorem floor (w d : Bool) : LeakingFloorBetweenStories.upperFixes w d = true ↔ w = true ∧ d = true :=
  (LeakingFloorBetweenStories.textualCase w d).2

/-! Gen.39.1 Gen.41.45 | potiphar | How are the two names spelled?
Putiphar and Putiphare differ by one letter. -/
theorem potiphar (a b : Nat) (ha : a = 6) (hb : b = 7) : b = a + 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => (PotipharSpellings.consequence a b).2 ha hb⟩

/-! Gen.39.7 Gen.19.33 | joseph lot | Do Horayot and Nazir share the passage?
After Lot, both tractates share thirty-eight words. -/
theorem shechem : HorayotLotAndShechem.shared = HorayotLotAndShechem.earlier ↔ HorayotLotAndShechem.shared.length = 38 :=
  ⟨fun _ => HorayotLotAndShechem.textualCase.2.2.1, fun _ => HorayotLotAndShechem.textualCase.2.1⟩

/-! Gen.39.10 | joseph | What escorts a man?
“He refused … to lie with her or be with her.” A mitzva escorts him ahead; a transgression ties him like a dog on the second view. -/
theorem escort (second : Bool) : MitzvaPrecedesTransgressionBinds.escort second false = 0 ↔ True :=
  ⟨fun _ => trivial, fun _ => (MitzvaPrecedesTransgressionBinds.textualCase second).2.1⟩

/-! Gen.39.11 Gen.39.12 | joseph | Why was no one home?
“Without any man” in the house: it was their festival. -/
theorem empty (n : Nat) : EmptyHouseOnTheirFestival.menInHouse true n = 0 ↔ True :=
  ⟨fun _ => trivial, fun _ => (EmptyHouseOnTheirFestival.textualCase n).2⟩

/-! Gen.39.11 Exo.28.21 | joseph | Is Joseph’s name on the ephod?
Among his brothers, his name stays when he resisted. -/
theorem ephod (r : Bool) : EmptyHouseOnTheirFestival.nameOnEphod true r = true ↔ r = true := by
  rw [(EmptyHouseOnTheirFestival.consequence r).2]

/-! Gen.39.11 Exo.36.7 |  | How many labours?
“Was doing some business”: the word for labour, counted to forty less one. -/
theorem labours (c : Nat) (h : c + 1 = 40) : c = 39 ↔ True :=
  ⟨fun _ => trivial, fun _ => (FortyLessOneCount.textualCase c).2 h⟩

/-! Gen.41.43 | joseph egypt | What does “avrekh” mean?
The crier before Joseph. It means kingship, shown by either verse. -/
theorem avrekh (d j : Bool) : HerodsBuilding.meansKingship d j = false ↔ d = false ∧ j = false :=
  (HerodsBuilding.textualCase d j).2

/-! Gen.41.50 | joseph asenath potiphera on | Why were the sons born before the famine?
Relations are restricted in famine once there are children; the exception for the childless applies exactly at zero. -/
theorem childless (n : Nat) :
    (¬ JosephBeforeTheFamine.restriction true n ∧ JosephBeforeTheFamine.restriction true (n+1)) ↔ n = 0 :=
  (JosephBeforeTheFamine.consequence n).2

/-! Gen.42.1 | israel egypt | When need one not fast?
“Why are ye careless?” When neither the place left nor the place reached is fasting. -/
theorem fast (o d : Bool) : FastAfterTroublePassed.mustFast o d = false ↔ o = false ∧ d = false :=
  (FastAfterTroublePassed.textualCase o d).2

/-! Gen.42.1 | esau ishmael | May the sated appear before others?
Not before Esau and Ishmael. -/
theorem appear (b : Bool) : FastAfterTroublePassed.mayAppear true b = true ↔ b = false :=
  (FastAfterTroublePassed.consequence b).2

/-! Gen.42.8 | joseph | Why did the brothers not know him?
“He was not known by them.” He left beardless and returned bearded. -/
theorem beard (a b : Bool) : JosephReturnedWithABeard.recognized a b = true ↔ a = b :=
  (JosephReturnedWithABeard.textualCase a b).2.2

/-! Gen.42.28 Pro.19.3 |  | Is the Writings hinted in the Torah?
“What is this that God hath done to us?” Proverbs is alluded to here. -/
theorem hinted (t : Bool) : WritingsHintedInTorah.hinted true t = true ↔ t = true :=
  (WritingsHintedInTorah.textualCase t).2

/-! Gen.42.36 | israel joseph simeon benjamin | Are signs divination?
Three occurrences establish a sign, two do not. -/
theorem signs : SignsNotDivination.established 3 = true ↔ SignsNotDivination.established 2 = false :=
  ⟨fun _ => SignsNotDivination.consequence.2.2, fun _ => SignsNotDivination.consequence.2.1⟩

/-! Gen.43.34 Deu.12.17 | benjamin | Does “carrying” mean eating?
“Taking the messes.” Impure tithe cannot be eaten, so it is redeemed. -/
theorem carrying (j : Bool) : BikkurimExcludedFromMatza.redeemable true j = true ↔ BikkurimExcludedFromMatza.redeemable false j = false :=
  ⟨fun _ => (BikkurimExcludedFromMatza.textualCase j).2.2, fun _ => (BikkurimExcludedFromMatza.textualCase j).2.1⟩

/-! Gen.43.34 Gen.49.26 | joseph | Who drank no wine?
“They drank and were merry with him.” Joseph abstained; with the brothers twelve. -/
theorem wine : JosephTastedNoWine.abstainers true = 12 ↔ JosephTastedNoWine.abstainers false = 1 :=
  ⟨fun _ => JosephTastedNoWine.textualCase.2, fun _ => JosephTastedNoWine.consequence.2.1⟩

/-! Gen.44.16 | judah | How many words for “justly to allege”?
Five letters, none skipped, five words. -/
theorem nitztadak (l k : Nat) (hl : l = 5) (hk : k = 0) : NimretzetAndNitztadak.expansion l k = 5 ↔ True :=
  ⟨fun _ => trivial, fun _ => (NimretzetAndNitztadak.textualCase l k).2 hl hk⟩

/-! Gen.45.23 | joseph egypt | What did Joseph send?
Ten laden asses, with old wine that pleases the elderly. -/
theorem donkeys : TenDonkeysOfOldWine.donkeysSent 10 true = 10 ↔ TenDonkeysOfOldWine.oldWine true true = true :=
  ⟨fun _ => TenDonkeysOfOldWine.consequence.2, fun _ => TenDonkeysOfOldWine.textualCase.2⟩

/-! Gen.45.24 | joseph | May one study on the road?
“Be not angry in the way.” Recitation is fine; analysis in depth is not. -/
theorem way (a : Bool) : StudyOnTheRoad.proper true a = false ↔ a = true :=
  (StudyOnTheRoad.consequence a).2

/-! Gen.47.21 | joseph egypt | Why move all the people?
“From one end of the borders of Egypt to the other”: so his brothers would not be called exiles. -/
theorem exiles (b : Bool) : MountainsOfIsraelBeloved.calledExiles true b = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (MountainsOfIsraelBeloved.consequence b).2.1⟩

/-! Gen.48.4 | israel | Is Levi a congregation?
“A multitude of people”: a tribe with a holding is a congregation, Levi is not. -/
theorem kahal (h : Bool) : LeviWithoutAHoldingIsNoCongregation.calledKahal h true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (LeviWithoutAHoldingIsNoCongregation.textualCase h).2.1⟩

/-! Gen.48.17 | joseph ephraim manasseh israel | Is “yad” the right hand?
“His right hand upon the head of Ephraim.” Only with the qualifier “yemino”. -/
theorem rightHand (q : Bool) : WritingHandBindsTheTefillin.isRightHand true q = true ↔ q = true := by
  rw [(WritingHandBindsTheTefillin.textualCase q).2.1]

/-! Gen.48.17 |  | Which hand binds the tefillin?
The writing hand ties them. -/
theorem tefillin (w : Bool) : WritingHandBindsTheTefillin.handFor true w = true ↔ w = true := by
  rw [(WritingHandBindsTheTefillin.consequence w).2.1]

/-! Gen.48.19 Jos.10.13 | ephraim joshua | What is the Book of the Upright?
“His younger brother shall be greater.” Genesis, the book of the upright patriarchs. -/
theorem yashar (p : Bool) : YasharAsTheBookOfPatriarchs.bookOfYashar p false = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (YasharAsTheBookOfPatriarchs.textualCase p).2.2⟩

/-! Gen.48.19 Jos.10.13 | joshua | How does his seed fill the nations?
The sun stood still for Joshua. -/
theorem sunStood (j : Bool) : YasharAsTheBookOfPatriarchs.fillsNations false j = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (YasharAsTheBookOfPatriarchs.consequence j).2.2⟩

/-! Gen.49.17 Num.23.3 | dan-h1835h samson balaam | Who was lame in both legs?
“A serpent in the path” (shefifon): Samson, lame in both, Balaam in one. -/
theorem lame : BalaamAndSamsonLame.soundLegs true = 0 ↔ BalaamAndSamsonLame.soundLegs false = 1 :=
  ⟨fun _ => BalaamAndSamsonLame.textualCase.2.2, fun _ => BalaamAndSamsonLame.consequence.2.2⟩

/-! Gen.49.22 | joseph | Whose eye took nothing?
“Comely to behold.” His eye neither fed on nor enjoyed what was not his. -/
theorem eye (f e : Bool) : EyeThatTookNothing.restrained f e = true ↔ f = false ∧ e = false :=
  (EyeThatTookNothing.textualCase f e).2

/-! Gen.49.22 Jos.18.1 |  | Where were lesser offerings eaten?
Within sight of Shiloh, in the land of other tribes. -/
theorem shiloh (s o : Bool) : EyeThatTookNothing.eatenAbroad s o = true ↔ s = true ∧ o = true :=
  (EyeThatTookNothing.consequence s o).2

/-! Gen.49.24 | israel joseph | Was Joseph engraved on the stones?
“By the hands of the mighty one of Jacob.” Having withstood the trial. -/
theorem stones : JosephOnTheStonesOfTheEphod.engraved «joseph» true = true ↔ JosephOnTheStonesOfTheEphod.engraved «joseph» false = false :=
  ⟨fun _ => JosephOnTheStonesOfTheEphod.consequence.2.2, fun _ => JosephOnTheStonesOfTheEphod.consequence.2.1⟩

/-! Gen.50.14 Gen.50.7 Gen.50.8 | joseph egypt | Who went first in the procession?
Going up, the Egyptians led; returning, Joseph’s house. -/
theorem procession (s j : Bool) :
    MiriamsProphecyAndJacobsProcession.egyptiansFirst s j = true ↔ (s = true ∧ j = false) ∨ (s = false ∧ j = true) :=
  (MiriamsProphecyAndJacobsProcession.consequence s j).2

/-! Gen.50.21 Gen.6.6 | joseph | Did God regret or was he comforted?
“He comforted them.” On Rav Dimi’s reading God approved the prepared graves. -/
theorem comforted (g : Bool) : GodRegretsOrIsComforted.approves true g = true ↔ g = true := by
  rw [(GodRegretsOrIsComforted.textualCase g).2]

end Bible.GenesisJosephAgreements

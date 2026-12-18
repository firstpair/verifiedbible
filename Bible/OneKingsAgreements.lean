import VerifiedTalmud.AbishagAndBathshebaInTheNarrativeSequence
import VerifiedTalmud.AdonijahAndHisRunners
import VerifiedTalmud.AdonijahWhomTheCrownDidNotFit
import VerifiedTalmud.IsaacComfortedThenAbraham
import VerifiedTalmud.BowingFaceKneesAndFullLength
import VerifiedTalmud.KiddaKeriaAndProstration
import VerifiedTalmud.ThreeKindsOfBowing
import VerifiedTalmud.WheatLeftInGullet
import VerifiedTalmud.ColdWaterUponAWearySoul
import VerifiedTalmud.JoabAtTheAltar
import VerifiedTalmud.FeetAsGuarantors
import VerifiedTalmud.SolomonsAdditionalOfficer
import VerifiedTalmud.MenasyaAndTheProverbsOfSolomon
import VerifiedTalmud.KingsCountedFromNisanAndSihon
import VerifiedTalmud.PatriarchsBornInNisan
import VerifiedTalmud.TempleDatum
import VerifiedTalmud.PaintedCherubimSecondTemple
import VerifiedTalmud.TempleAndPalaceStones
import VerifiedTalmud.TwoHandbreadthsForTheScroll
import VerifiedTalmud.MichaelOffersInZevul
import VerifiedTalmud.KingBeforeCongregationInJudgment
import VerifiedTalmud.PrayingDailyForTheSick
import VerifiedTalmud.DavidAtTheDedicationInMoedKatan
import VerifiedTalmud.DavidsForgivenessAndIsraels
import VerifiedTalmud.EyesDownWhenPraying
import VerifiedTalmud.SolomonInclinationAction
import VerifiedTalmud.JoabSixMonthsInEdom
import VerifiedTalmud.RehoboamSeatedInTheCourt
import VerifiedTalmud.DanCalvesAndThreeWarnings
import VerifiedTalmud.WhoWalksAtTheHead
import VerifiedTalmud.PharaohsAstrologersAndJeroboam
import VerifiedTalmud.OnlyTheMatterOfUriah
import VerifiedTalmud.AsaLetterLineage
import VerifiedTalmud.AsaAndTheConscripts
import VerifiedTalmud.AhabWroteOnTheDoorsOfSamaria
import VerifiedTalmud.ThreeKeysNotEntrusted
import VerifiedTalmud.DewIsNotWithheld
import VerifiedTalmud.KingInTheThirdTroop
import VerifiedTalmud.WhoSlaughteredForJehoshaphat
import VerifiedTalmud.NavotCursedGodAndKing
import VerifiedTalmud.PropertyOfThoseExecutedByTheKing
import VerifiedTalmud.WasteWaterNotUrineByTheWall

namespace Bible.OneKingsAgreements
open Talmud Talmud.Catalog

/-! 1Ki.1.1 1Ki.1.3 1Ki.1.15 | david abishag bathsheba | Where does the exact name stand in the sequence?
“Now king David was old.” The unprefixed two-word name occurs twice, the first just after the summons. -/
theorem abishag : AbishagAndBathshebaInTheNarrativeSequence.hits.length = 2 ↔ AbishagAndBathshebaInTheNarrativeSequence.hits.headD 0 + 2 < 71 :=
  ⟨fun _ => AbishagAndBathshebaInTheNarrativeSequence.consequence.2.1, fun _ => AbishagAndBathshebaInTheNarrativeSequence.textualCase.2.1⟩

/-! 1Ki.1.5 | adonijah haggith | Did the crown fit Adonias?
“I will be king.” He sought it, and it fitted only if it also fit him. -/
theorem crown (s f : Bool) : AdonijahAndHisRunners.fitted s f = true ↔ s = true ∧ f = true :=
  (AdonijahAndHisRunners.textualCase s f).2.2

/-! 1Ki.1.5 | adonijah | How remarkable were the fifty runners?
Each with a spleen removed and two soles hollowed: a hundred and fifty marks among fifty. -/
theorem runners (r s o : Nat) (hr : r = 50) (hs : s = r) (ho : o = 2 * r) : s + o = 150 ↔ True :=
  ⟨fun _ => trivial, fun _ => (AdonijahAndHisRunners.consequence r s o).2 hr hs ho⟩

/-! 1Ki.1.5 | adonijah | Does claiming the kingship make the crown fit?
For a claimant it fits exactly when it fits him. -/
theorem claimant (f : Bool) : AdonijahWhomTheCrownDidNotFit.crownFits true f = true ↔ f = true := by
  rw [(AdonijahWhomTheCrownDidNotFit.textualCase f).2.2]

/-! 1Ki.1.26 Gen.24.67 | nathan zadok benaiah solomon adonijah | Why was Nathan hurt?
“Me thy servant … he hath not invited.” Hurt is hearing the feast without being invited. -/
theorem notInvited (h i : Bool) : IsaacComfortedThenAbraham.hurt h i = true ↔ h = true ∧ i = false :=
  (IsaacComfortedThenAbraham.textualCase h i).2

/-! 1Ki.1.26 Gen.25.1 |  | When did Abraham remarry?
After the son married and the mother was dead. -/
theorem remarried (m d : Bool) : IsaacComfortedThenAbraham.remarried m d = true ↔ m = true ∧ d = true :=
  (IsaacComfortedThenAbraham.consequence m d).2

/-! 1Ki.1.31 | bathsheba david | How did Bethsabee bow?
“Bowing with her face to the earth”: kidda touches the face, not the knees. -/
theorem kidda : BowingFaceKneesAndFullLength.touches 1 1 = true ↔ BowingFaceKneesAndFullLength.touches 1 2 = false :=
  ⟨fun _ => BowingFaceKneesAndFullLength.textualCase.2.2.2, fun _ => BowingFaceKneesAndFullLength.textualCase.2.1⟩

/-! 1Ki.1.31 | bathsheba | What kind is full prostration?
With limbs spread it is the third kind, whatever else. -/
theorem prostration (f k : Bool) : KiddaKeriaAndProstration.bowKind f k true = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => (KiddaKeriaAndProstration.consequence f k).2⟩

/-! 1Ki.1.31 |  | How many kinds of bowing?
Kidda, keria and hishtaḥava’a: three; full prostration needs hands and legs spread. -/
theorem threeKinds (h : Bool) : ThreeKindsOfBowing.fullProstration h false = false ↔ ThreeKindsOfBowing.bowKinds 1 1 1 = 3 :=
  ⟨fun _ => ThreeKindsOfBowing.textualCase.2, fun _ => (ThreeKindsOfBowing.consequence h).2.2⟩

/-! 1Ki.2.25 | solomon benaiah adonijah | When is a cut valid on the first view?
“Banaias … slew him.” Exactly when something was left. -/
theorem gullet (l t : Bool) : WheatLeftInGullet.firstView l t = true ↔ l = true :=
  (WheatLeftInGullet.textualCase l t).2

/-! 1Ki.2.25 |  | When do the two views differ?
Exactly when something was left or touched. -/
theorem views (l t : Bool) : WheatLeftInGullet.marView l t ≠ WheatLeftInGullet.firstView l t ↔ (l = true ∨ t = true) :=
  (WheatLeftInGullet.consequence l t).2

/-! 1Ki.2.26 2Sa.17.29 | abiathar anathoth david | Why was Abiathar spared?
“Because thou wast afflicted in all wherein my father was afflicted”: hungry, thirsty and weary, where weary with “upon” means unwashed. -/
theorem afflicted : ColdWaterUponAWearySoul.davidAfflicted true true true = true ↔ ColdWaterUponAWearySoul.meansWashing 1 = true :=
  ⟨fun _ => ColdWaterUponAWearySoul.consequence.2.1, fun _ => ColdWaterUponAWearySoul.textualCase.2.1⟩

/-! 1Ki.2.28 1Ki.2.30 1Ki.2.31 | joab benaiah solomon adonijah | Why did Joab cling to the altar?
“I will not come forth, but here I will die.” If killed by the king and the property goes to him, the heirs lose it. -/
theorem altar (k : Bool) : JoabAtTheAltar.heirsInherit k true = true ↔ k = false :=
  (JoabAtTheAltar.textualCase k).2

/-! 1Ki.2.31 1Ki.2.33 | joab | Does the curse stay on Joab?
Not if he is killed. -/
theorem curse (k : Bool) : JoabAtTheAltar.curseStaysOnJoab k = false ↔ k = true :=
  (JoabAtTheAltar.consequence k).2

/-! 1Ki.4.3 | elihoreph ahijah solomon | How many stood before Solomon?
The two sons of Sisa, scribes: one each, two. -/
theorem twoScribes (a b : Nat) (ha : a = 1) (hb : b = 1) : a + b = 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => (FeetAsGuarantors.textualCase a b).2 ha hb⟩

/-! 1Ki.4.7 | solomon | How many officers had Solomon?
Twelve governors, each his month: with the additional one, thirteen on either reading. -/
theorem thirteen (x : Bool) : SolomonsAdditionalOfficer.monthly x + SolomonsAdditionalOfficer.supervisor x = 13 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SolomonsAdditionalOfficer.textualCase x).2⟩

/-! 1Ki.4.7 |  | Does the reading change the monthly count?
The two readings give the same monthly count exactly when they agree. -/
theorem readings (x y : Bool) : SolomonsAdditionalOfficer.monthly x = SolomonsAdditionalOfficer.monthly y ↔ x = y :=
  (SolomonsAdditionalOfficer.consequence x y).2

/-! 1Ki.4.32 Pro.30.6 | solomon | How many parables?
“Three thousand parables.” Using at most one leaves at least two thousand nine hundred ninety-nine. -/
theorem parables (n : Nat) : 2999 ≤ MenasyaAndTheProverbsOfSolomon.room n ↔ n ≤ 1 :=
  (MenasyaAndTheProverbsOfSolomon.textualCase n).2

/-! 1Ki.6.1 | solomon egypt | How many years after the Exodus?
“The four hundred and eightieth year”: four hundred and eighty. -/
theorem fourEighty (a b : Nat) (ha : a = 400) (hb : b = 80) : KingsCountedFromNisanAndSihon.yearsFromExodus a b = 480 ↔ True :=
  ⟨fun _ => trivial, fun _ => (KingsCountedFromNisanAndSihon.textualCase a b).2 ha hb⟩

/-! 1Ki.6.1 Num.21.21 | sihon | Was Sehon killed in the fortieth year?
After Aaron’s death and before Nisan. -/
theorem sihon (a n : Bool) : KingsCountedFromNisanAndSihon.stillFortiethYear a n = true ↔ a = true ∧ n = true :=
  (KingsCountedFromNisanAndSihon.consequence a n).2

/-! 1Ki.6.1 | solomon | In which month were the patriarchs born?
“In the month Zio, which is the second month.” Nisan for Rabbi Yehoshua, Tishrei for Rabbi Eliezer. -/
theorem nisan : PatriarchsBornInNisan.bornIn false 1 = true ↔ PatriarchsBornInNisan.bornIn true 7 = true :=
  ⟨fun _ => PatriarchsBornInNisan.consequence.2.1, fun _ => PatriarchsBornInNisan.textualCase.2.1⟩

/-! 1Ki.6.2 1Ki.6.20 | solomon | How are thirty and twenty cubits reconciled?
“Thirty cubits in height”; the oracle “twenty cubits in height.” Measured from ten, they meet at thirty. -/
theorem heights (x t : Nat) : TempleDatum.reconcile «king-solomon» «rabbi-chanina-b-chama» x t ↔ x = 10 ∧ t = 30 :=
  TempleDatum.unique x t

/-! 1Ki.6.29 | solomon | What is shown without the ark?
Carved cherubims on the walls: with no ark, shown exactly when painted. -/
theorem cherubims (p : Bool) : PaintedCherubimSecondTemple.shown false p = true ↔ p = true :=
  (PaintedCherubimSecondTemple.textualCase p).2

/-! 1Ki.7.9 | solomon | Whose account of the stones is preferred?
“Costly stones, which were sawed by a certain rule.” Rabbi Nehemiah for the palace, exactly when not the Temple. -/
theorem stones (t : Bool) : TempleAndPalaceStones.preferred t = «rabbi-nehemiyah» ↔ t = false :=
  (TempleAndPalaceStones.consequence t).2

/-! 1Ki.8.9 Exo.25.16 | moses sinai | What was in the ark?
“Nothing else but the two tables of stone.” A restriction after a restriction amplifies, and two handbreadths remain. -/
theorem twoHandbreadths (left : Nat) (h : left = TwoHandbreadthsForTheScroll.arkWidth - TwoHandbreadthsForTheScroll.tabletsWidth - 1) :
    left = 2 ↔ TwoHandbreadthsForTheScroll.amplifies true true = true :=
  ⟨fun _ => (TwoHandbreadthsForTheScroll.textualCase true).2.1, fun _ => (TwoHandbreadthsForTheScroll.consequence left).2 h⟩

/-! 1Ki.8.13 Isa.63.15 | solomon | Who offers in Zevul?
“A house for thy dwelling.” In Zevul, the offering is Michael’s. -/
theorem zevul (m : Bool) : MichaelOffersInZevul.offers true m = true ↔ m = true := by
  rw [(MichaelOffersInZevul.textualCase m).2]

/-! 1Ki.8.13 |  | When do the angels of Maon sing?
At night. -/
theorem maon (n : Bool) : MichaelOffersInZevul.sings n true = true ↔ n = true := by
  rw [(MichaelOffersInZevul.consequence n).2.1]

/-! 1Ki.8.59 | solomon | Who enters judgment first?
“That he may do judgment for his servant, and for his people Israel.” The king before the congregation, and both before the nations. -/
theorem kingFirst : KingBeforeCongregationInJudgment.entersBefore 0 1 = true ↔ KingBeforeCongregationInJudgment.entersBefore 1 2 = true :=
  ⟨fun _ => KingBeforeCongregationInJudgment.textualCase.2.1, fun _ => KingBeforeCongregationInJudgment.consequence.2.1⟩

/-! 1Ki.8.59 |  | Does prayer avail daily?
“Day and night … every day.” With daily judgment it avails; otherwise only if crying helps after the verdict. -/
theorem daily : PrayingDailyForTheSick.prayerAvails true false = true ↔ PrayingDailyForTheSick.prayerAvails false true = true :=
  ⟨fun _ => PrayingDailyForTheSick.consequence.2.1, fun _ => PrayingDailyForTheSick.textualCase.2⟩

/-! 1Ki.8.66 | david solomon | To whom does the personal reading apply?
“For all the good things that the Lord had done for David his servant.” Only to David, and only the personal reading. -/
theorem forDavid (p : Person) (n : Bool) : DavidsForgivenessAndIsraels.applies p n = true ↔ p = «king-david» ∧ n = false :=
  (DavidsForgivenessAndIsraels.consequence p n).2

/-! 1Ki.8.66 | david | Do the two tractates agree on the dedication?
Twenty-seven words in common; the personal reading for David alone. -/
theorem dedication (p : Person) : DavidsForgivenessAndIsraels.applies p false = true ↔ p = «king-david» :=
  ((DavidAtTheDedicationInMoedKatan.textualCase p).2).2

/-! 1Ki.9.3 | solomon | Where are eyes and heart in prayer?
“My eyes and my heart shall be there.” Proper only with eyes down and heart up. -/
theorem eyesDown (e : Bool) : EyesDownWhenPraying.proper e false = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (EyesDownWhenPraying.consequence e).2⟩

/-! 1Ki.11.4 | solomon david | Did Solomon go after strange gods?
“His heart was turned away”: the turning of the heart without the act refutes inferring one from the other. -/
theorem turned (t w : Bool) : SolomonInclinationAction.reading t w ↔ ¬ (t = true → w = true) :=
  (SolomonInclinationAction.textualCase t w).2

/-! 1Ki.11.16 | joab edom david | How long was Joab in Edom?
“Six months … till he had slain every male in Edom.” -/
theorem sixMonths : SolomonInclinationAction.reading true false ↔ JoabSixMonthsInEdom.months = 6 :=
  ⟨fun _ => JoabSixMonthsInEdom.textualCase.2, fun _ => ⟨rfl, rfl⟩⟩

/-! 1Ki.11.16 1Ki.11.21 | joab david | Before whom did Joab come?
Before David alone. -/
theorem before (q : Person) : JoabSixMonthsInEdom.cameBefore «yoav» q = true ↔ q = «king-david» :=
  ⟨JoabSixMonthsInEdom.consequence.2.2 q, fun h => h ▸ JoabSixMonthsInEdom.consequence.2.1⟩

/-! 1Ki.12.28 1Ki.12.27 | jeroboam rehoboam | Why the golden calves?
Rehoboam seated in the court: sitting or standing, Jeroboam feared either judgment. -/
theorem dilemma (s : Bool) : (RehoboamSeatedInTheCourt.dilemma s).1 ≠ (RehoboamSeatedInTheCourt.dilemma s).2 ↔ True :=
  ⟨fun _ => trivial, fun _ => ((RehoboamSeatedInTheCourt.consequence s).2).2⟩

/-! 1Ki.12.29 Jer.8.16 | jeroboam bethel dan | How many calves?
“The one in Bethel, and the other in Dan”: two; three warnings. -/
theorem twoCalves (b d : Nat) (hb : b = 1) (hd : d = 1) : b + d = 2 ↔ 1 + 1 + 1 = 3 :=
  ⟨fun _ => (DanCalvesAndThreeWarnings.consequence 1 1 1).2 rfl rfl rfl, fun _ => (DanCalvesAndThreeWarnings.textualCase b d).2 hb hd⟩

/-! 1Ki.13.33 | jeroboam | Who walks at the head?
“Jeroboam came not back from his wicked way.” Three named once each; he would not if David leads. -/
theorem atHead (i v : Bool) : WhoWalksAtTheHead.lectures i v = false ↔ i = true ∧ v = true :=
  (WhoWalksAtTheHead.consequence i v).2

/-! 1Ki.13.34 | jeroboam | Why was Jeroboam’s house cut off?
Seeing water but not knowing it was Meribah is the error; erred exactly when not knowing. -/
theorem meribah (k : Bool) : PharaohsAstrologersAndJeroboam.erred true k = true ↔ k = false := by
  rw [(PharaohsAstrologersAndJeroboam.textualCase k).2]; cases k <;> decide

/-! 1Ki.13.34 |  | When is one excluded from both worlds?
Cut off in this world, excluded exactly when also from the world to come. -/
theorem bothWorlds (w : Bool) : PharaohsAstrologersAndJeroboam.excluded true w = true ↔ w = true := by
  rw [(PharaohsAstrologersAndJeroboam.consequence w).2]

/-! 1Ki.15.5 | david uriah | Was David’s only sin Urias?
“Except the matter of Urias the Hethite.” Without other matters, a sin is found exactly in Urias. -/
theorem uriah (u : Bool) : OnlyTheMatterOfUriah.sinFound u false = true ↔ u = true :=
  (OnlyTheMatterOfUriah.textualCase u).2

/-! 1Ki.15.5 2Sa.16.4 | david | When is there a contradiction?
Only Urias, yet slander accepted: both together. -/
theorem slander (o s : Bool) : OnlyTheMatterOfUriah.contradiction o s = true ↔ o = true ∧ s = true :=
  (OnlyTheMatterOfUriah.consequence o s).2

/-! 1Ki.15.18 | asa ben-hadad | Whose lineage has two links?
“Benadad the son of Tabremon, the son of Hezion.” Only the recipient reaches a grandfather. -/
theorem lineage (x : AsaLetterLineage.Role) : ((AsaLetterLineage.parent x).bind AsaLetterLineage.parent = some .grandfather) ↔ x = .recipient :=
  (AsaLetterLineage.textualCase x).2

/-! 1Ki.15.22 1Ki.15.23 | asa ramah baasha | Was anyone excused?
“Let no man be excused.” Neither groom nor bride: no exemptions. -/
theorem noneExcused (a b c : Nat) (ha : a = 1) (hb : b = 1) (hc : c = 1) : a + b + c = 3 ↔ AsaAndTheConscripts.exemptions false false = 0 :=
  ⟨fun _ => AsaAndTheConscripts.consequence.2, fun _ => (AsaAndTheConscripts.textualCase a b c).2 ha hb hc⟩

/-! 1Ki.16.33 | ahab samaria | How did Achab provoke more?
He denied, and wrote it on the doors of Samaria. -/
theorem doors (d w : Bool) : AhabWroteOnTheDoorsOfSamaria.noShare d w = true ↔ d = true ∧ w = true :=
  (AhabWroteOnTheDoorsOfSamaria.textualCase d w).2

/-! 1Ki.16.33 |  | What replaced the excised name?
An idol written in its place. -/
theorem replaced (e w : Bool) : AhabWroteOnTheDoorsOfSamaria.replaced e w = true ↔ e = true ∧ w = true :=
  (AhabWroteOnTheDoorsOfSamaria.consequence e w).2

/-! 1Ki.17.17 1Ki.18.1 | elijah | Which key was given Elias?
Three keys not entrusted; two given to the student leaves one. -/
theorem keys (k s : Nat) (hk : k = 3) (hs : s = 2) : k - s = 1 ↔ ThreeKeysNotEntrusted.expoundedAbout «rabbi-yose-b-chalafta» = some «elijah» :=
  ⟨fun _ => ThreeKeysNotEntrusted.consequence.2, fun _ => (ThreeKeysNotEntrusted.textualCase k s).2 hk hs⟩

/-! 1Ki.18.1 1Ki.17.1 | elijah ahab | Why is dew not restored?
“That I may give rain.” Elias swore by two, dew and rain; one was promised, one unrestored because dew was never withheld. -/
theorem dew (s p : Nat) (hs : s = 2) (hp : p = 1) : DewIsNotWithheld.unrestored s p = 1 ↔ DewIsNotWithheld.mustMention 0 true = true :=
  ⟨fun _ => (DewIsNotWithheld.textualCase true).2.2.2.2, fun _ => (DewIsNotWithheld.consequence s p).2 hs hp⟩

/-! 1Ki.19.11 1Ki.19.12 | elijah | In which troop does the King come?
Not in the wind, the earthquake or the fire: quietly, in the third. -/
theorem thirdTroop : KingInTheThirdTroop.kingComes false 3 = true ↔ KingInTheThirdTroop.kingComes true 1 = false :=
  ⟨fun _ => KingInTheThirdTroop.consequence.2.1, fun _ => KingInTheThirdTroop.consequence.2.2.2⟩

/-! 1Ki.19.11 |  | When does one run to greet a king?
For a gentile king as well. -/
theorem greet (g : Bool) : KingInTheThirdTroop.runToGreet false g = true ↔ g = true :=
  (KingInTheThirdTroop.textualCase g).2

/-! 1Ki.19.18 1Ki.18.3 | elijah obadiah ahab jehoshaphat baal | Could Abdias slaughter it all?
“Seven thousand … whose knees have not been bowed before Baal.” Not in abundance. -/
theorem abundance (a : Bool) : WhoSlaughteredForJehoshaphat.manages «obadiah» a = true ↔ a = false := by
  rw [(WhoSlaughteredForJehoshaphat.textualCase a).2]; cases a <;> decide

/-! 1Ki.21.13 | naboth | Why mention the king?
“Naboth hath blasphemed God and the king.” Either the king inherits, or to increase the anger. -/
theorem mentionKing (k : Bool) : NavotCursedGodAndKing.mentionKing k true = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (NavotCursedGodAndKing.consequence k).2.1⟩

/-! 1Ki.21.18 1Ki.21.16 | ahab naboth samaria | To whom does Naboth’s vineyard go?
“To take possession of it”: executed by the king, to the king, unless Rabbi Yehuda. -/
theorem vineyard (k : Bool) : PropertyOfThoseExecutedByTheKing.toKing k true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (PropertyOfThoseExecutedByTheKing.consequence k).2⟩

/-! 1Ki.21.21 | ahab | Must one distance from another’s wall?
“Him that pisseth against the wall.” Only for poured waste water. -/
theorem wall (u : Bool) : WasteWaterNotUrineByTheWall.mustDistance u true = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (WasteWaterNotUrineByTheWall.consequence u).2⟩

end Bible.OneKingsAgreements

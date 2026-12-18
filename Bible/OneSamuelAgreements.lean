import VerifiedTalmud.TortaShilohTwoCharges
import VerifiedTalmud.BadReportLashes
import VerifiedTalmud.FamilyThatDiedAtEighteen
import VerifiedTalmud.AbahuAndTheConditionAddressedToSamuel
import VerifiedTalmud.FleeingIsTheBeginningOfFalling
import VerifiedTalmud.FourteenYearsAfterTheCitySmitten
import VerifiedTalmud.ScrollBesideTheArkNotInsideIt
import VerifiedTalmud.GazingAtTheArk
import VerifiedTalmud.SaulSamuelAndEsther
import VerifiedTalmud.PatriarchsUnderRebuke
import VerifiedTalmud.SaulOneYearOldInSin
import VerifiedTalmud.RollAGreatStoneToMeToday
import VerifiedTalmud.KnifeInspectionSource
import VerifiedTalmud.AshiAndTheTwoCountingTexts
import VerifiedTalmud.BestOfTheAmalekiteFlock
import VerifiedTalmud.EstablishedDangerOnMitzvaErrand
import VerifiedTalmud.MitzvaEmissariesFixedDanger
import VerifiedTalmud.MitzvahEmissaryDanger
import VerifiedTalmud.SixBlessings
import VerifiedTalmud.FinsAndScales
import VerifiedTalmud.MidwifeHousesUnordered
import VerifiedTalmud.MerabGivenToAdriel
import VerifiedTalmud.PuritySpellingCounts
import VerifiedTalmud.ShewbreadForDavid
import VerifiedTalmud.ModestyThatSparedSaul
import VerifiedTalmud.ModestyInTheCave
import VerifiedTalmud.CapitalCasesStartFromSide
import VerifiedTalmud.JusticeAndTheStaggeringPriests
import VerifiedTalmud.WomanSpeaksToSaul
import VerifiedTalmud.ShameAndSaulAtEndor

namespace Bible.OneSamuelAgreements
open Talmud Talmud.Catalog

/-! 1Sa.2.22 1Sa.2.23 | eli hophni phinehas-h6372h | Is the charge against Heli’s sons repeated?
“He heard all that his sons did … and how they lay with the women that waited at the door.” In the discussion the first charge occurs twice, with the second between. -/
theorem twoCharges : TortaShilohTwoCharges.hits.length = 2 ↔ TortaShilohTwoCharges.hits.all (· < 24) = true :=
  ⟨fun _ => TortaShilohTwoCharges.consequence.2.1, fun _ => TortaShilohTwoCharges.textualCase.2.1⟩

/-! 1Sa.2.24 | eli | When does the verse of the bad report apply?
“It is no good report that I hear.” It applies exactly when there is a bad report, and two cases differ exactly when their reports differ. -/
theorem badReport (a b : Bool) : BadReportLashes.lashes a ≠ BadReportLashes.lashes b ↔ a ≠ b :=
  (BadReportLashes.consequence a b).2

/-! 1Sa.2.33 | eli | Who dies when they come to man’s estate?
“A great part of thy house shall die when they come to man’s estate.” Of Heli’s house, those who do not study. -/
theorem eighteen (studies : Bool) : FamilyThatDiedAtEighteen.diesYoung true studies = true ↔ studies = false := by
  rw [(FamilyThatDiedAtEighteen.textualCase studies).2]; cases studies <;> decide

/-! 1Sa.2.33 | eli | Does study save Heli’s descendant?
One who studies does not die young. -/
theorem studySaves (f : Bool) : FamilyThatDiedAtEighteen.diesYoung f true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (FamilyThatDiedAtEighteen.consequence f).2⟩

/-! 1Sa.3.17 1Sa.3.18 1Sa.8.3 | eli samuel | Did Samuel withhold anything?
“May God do so and so to thee … if thou hide from me one word.” Samuel told him all; the conditional holds with fulfilment and its converse fails exactly when nothing was withheld. -/
theorem hideNothing (w : Bool) :
    (AbahuAndTheConditionAddressedToSamuel.conditional w true = true ∧ AbahuAndTheConditionAddressedToSamuel.conditional true w = false) ↔ w = false :=
  (AbahuAndTheConditionAddressedToSamuel.textualCase w).2

/-! 1Sa.4.17 1Sa.31.1 | eli hophni phinehas-h6372h philistia | Is flight the beginning of falling?
“Israel has fled before the Philistines, and there has been a great slaughter.” Falling follows exactly when they fled and were slain, and two verses prove it. -/
theorem fleeing (f s : Bool) : FleeingIsTheBeginningOfFalling.falls f s = true ↔ f = true ∧ s = true :=
  (FleeingIsTheBeginningOfFalling.textualCase f s).2

/-! 1Sa.4.17 1Sa.31.1 |  | How many verses prove it?
Two verses suffice; one does not. -/
theorem twoVerses : FleeingIsTheBeginningOfFalling.proven 2 = true ↔ FleeingIsTheBeginningOfFalling.proven 1 = false :=
  ⟨fun _ => FleeingIsTheBeginningOfFalling.consequence.2.2, fun _ => FleeingIsTheBeginningOfFalling.consequence.2.1⟩

/-! 1Sa.4.18 Ezk.40.1 | eli | How long did the Tabernacle stand at Nob and Gabaon?
“He judged Israel forty years.” Seven of conquest and seven of division make fourteen; Nob and Gabaon together make fifty-seven. -/
theorem nobGibeon : FourteenYearsAfterTheCitySmitten.settlement 7 7 = 14 ↔ FourteenYearsAfterTheCitySmitten.tabernacleYears 13 44 = 57 :=
  ⟨fun _ => FourteenYearsAfterTheCitySmitten.consequence.2, fun _ => FourteenYearsAfterTheCitySmitten.textualCase.2⟩

/-! 1Sa.6.8 | philistia | Where did the golden vessels go?
“Into a little box, at the side thereof.” Beside the ark, not inside it: placed so exactly when beside and not inside. -/
theorem besideArk (s : Bool) : ScrollBesideTheArkNotInsideIt.placement s true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (ScrollBesideTheArkNotInsideIt.textualCase s).2.2⟩

/-! 1Sa.6.8 |  | What did the ark hold?
Two tablets, and with the included item three. -/
theorem arkHolds : ScrollBesideTheArkNotInsideIt.arkHolds true true = 3 ↔ ScrollBesideTheArkNotInsideIt.arkHolds true false = 2 :=
  ⟨fun _ => ScrollBesideTheArkNotInsideIt.consequence.2.2, fun _ => ScrollBesideTheArkNotInsideIt.consequence.2.1⟩

/-! 1Sa.6.19 | beth-shemesh | Why were the men of Bethsames struck?
“Because they had seen the ark of the Lord.” Gazing alone did not warrant it; gazing with disrespect did. -/
theorem gazing : GazingAtTheArk.struck true false = false ↔ GazingAtTheArk.struck true true = true :=
  ⟨fun _ => GazingAtTheArk.consequence.2, fun _ => GazingAtTheArk.textualCase.2⟩

/-! 1Sa.10.16 Job.36.8 | saul samuel esther | Who learned Saul’s silence?
“Of the matter of the kingdom … he told him not.” The report fixes Samuel as source and Saul as ancestor; the roles cannot be swapped. -/
theorem silence (speaker a b : Person) (h : SaulSamuelAndEsther.report speaker a b) :
    speaker = «samuel-(prophet)» ↔ ¬ SaulSamuelAndEsther.report speaker b a :=
  ⟨fun _ => ((SaulSamuelAndEsther.textualCase speaker a b).2 h).2, fun _ => ((SaulSamuelAndEsther.textualCase speaker a b).2 h).1⟩

/-! 1Sa.12.7 | samuel | Could the fathers stand in strict judgment?
“That I may plead in judgment against you … concerning all the kindness of the Lord.” Under strict judgment none stands. -/
theorem strict (j : Bool) : PatriarchsUnderRebuke.stands j = false ↔ j = true :=
  (PatriarchsUnderRebuke.textualCase j).2

/-! 1Sa.12.7 |  | How are the three fathers split?
Any split of three into two groups sums back to three. -/
theorem threeFathers (n s j : Nat) (hn : n = 3) (hs : s ≤ n) (hj : j = n - s) : s + j = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => (PatriarchsUnderRebuke.consequence n s j).2 hn hs hj⟩

/-! 1Sa.13.1 | saul | Was Saul a child of one year?
“Saul was a child of one year when he began to reign”: like a one-year-old who has not tasted sin. -/
theorem oneYear : SaulOneYearOldInSin.sinless 1 = true ↔ SaulOneYearOldInSin.sinless 2 = false :=
  ⟨fun _ => SaulOneYearOldInSin.consequence.2.1, fun _ => SaulOneYearOldInSin.textualCase.2⟩

/-! 1Sa.14.33 | saul | Why a great stone “now”?
“Roll here to me now a great stone.” Where the place demands it, slaughter is valid exactly when by day. -/
theorem byDay (d : Bool) : RollAGreatStoneToMeToday.slaughterTimeOk d true = true ↔ d = true := by
  rw [(RollAGreatStoneToMeToday.textualCase d).2.1]

/-! 1Sa.14.33 |  | When do the two verses conflict?
With the day verse given, exactly when the night verse also applies. -/
theorem dayNight (n : Bool) : RollAGreatStoneToMeToday.conflict true n = n ↔ True :=
  ⟨fun _ => trivial, fun _ => (RollAGreatStoneToMeToday.consequence n).2⟩

/-! 1Sa.14.34 | saul | May one eat after slaughtering with a fit knife?
“Slay them upon this stone, and eat.” Given the slaughter, eating follows inspection. -/
theorem inspect (i : Bool) : KnifeInspectionSource.mayEat i true = true ↔ i = true := by
  rw [(KnifeInspectionSource.consequence i).2]

/-! 1Sa.14.34 |  | Is a knife edge like an awn fit?
Always fit. -/
theorem awn (s : Bool) : KnifeInspectionSource.fit true s = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (KnifeInspectionSource.textualCase s).2⟩

/-! 1Sa.15.4 | saul judah | Did Saul count the people as lambs?
“He numbered them as lambs: two hundred thousand footmen, and ten thousand of the men of Juda.” Both readings give evidence exactly when the lambs proof is available. -/
theorem lambs (l : Bool) : (AshiAndTheTwoCountingTexts.evidence false l = true ∧ AshiAndTheTwoCountingTexts.evidence true l = true) ↔ l = true :=
  (AshiAndTheTwoCountingTexts.consequence l).2

/-! 1Sa.15.4 |  | When does the objection matter?
The two readings differ exactly when the lambs proof is unavailable. -/
theorem objection (l : Bool) : AshiAndTheTwoCountingTexts.evidence true l ≠ AshiAndTheTwoCountingTexts.evidence false l ↔ l = false :=
  (AshiAndTheTwoCountingTexts.textualCase l).2

/-! 1Sa.15.15 | saul amalek | Were the best of Amalec’s flock acceptable?
“The people spared the best of the sheep … that they might be sacrificed.” From a gentile, acceptable only if bought from a Jew. -/
theorem flock : BestOfTheAmalekiteFlock.acceptable true true = true ↔ BestOfTheAmalekiteFlock.acceptable true false = false :=
  ⟨fun _ => (BestOfTheAmalekiteFlock.textualCase true).2.2.1, fun _ => (BestOfTheAmalekiteFlock.textualCase true).2.1⟩

/-! 1Sa.15.15 |  | May the proceeds be offered?
The proceeds, not the animal itself. -/
theorem proceeds (p : Bool) : BestOfTheAmalekiteFlock.offered p true = false ↔ BestOfTheAmalekiteFlock.offered true false = true :=
  ⟨fun _ => (BestOfTheAmalekiteFlock.consequence p).2.1, fun _ => (BestOfTheAmalekiteFlock.consequence p).2.2⟩

/-! 1Sa.16.2 | samuel saul | Is a messenger on a mitzva safe?
“How shall I go? for Saul will hear of it, and he will kill me.” On an errand, safe exactly when the danger is not established. -/
theorem errand (d : Bool) : EstablishedDangerOnMitzvaErrand.safe true d = true ↔ d = false :=
  (EstablishedDangerOnMitzvaErrand.textualCase d).2

/-! 1Sa.16.2 | samuel | Does a fixed danger override the errand?
Where danger is fixed, no errand is safe. -/
theorem fixedDanger (e : Bool) : MitzvaEmissariesFixedDanger.safe e true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (MitzvaEmissariesFixedDanger.consequence e).2⟩

/-! 1Sa.16.2 | samuel | When is the emissary shielded?
On a mitzva errand where harm is not common. -/
theorem shielded (m c : Bool) : MitzvahEmissaryDanger.shielded m c = true ↔ m = true ∧ c = false :=
  (MitzvahEmissaryDanger.textualCase m c).2

/-! 1Sa.16.2 |  | Is the return journey covered?
The answer is withheld exactly for the return. -/
theorem returning (r : Bool) : MitzvahEmissaryDanger.answer r = none ↔ r = true :=
  (MitzvahEmissaryDanger.consequence r).2

/-! 1Sa.16.2 1Sa.16.5 | samuel saul | Did Samuel sin by fearing?
One who saw the fall sinned, unless the verse is read of the grandson. -/
theorem sawFall (s : Bool) : EstablishedDangerOnMitzvaErrand.sinned s false = true ↔ s = true :=
  (EstablishedDangerOnMitzvaErrand.consequence s).2.2

/-! 1Sa.16.18 | david jesse bethlehem | How many praises are said of David?
“A skilful player, and one of great strength, and a man fit for war, and prudent in his words, and a comely person: and the Lord is with him.” Six two-word praises for six recipients of blessing. -/
theorem sixPraises : SixBlessings.recipients.length = 6 ↔ SixBlessings.descriptions.length = 2 * SixBlessings.recipients.length :=
  ⟨fun _ => SixBlessings.phrases.2, fun _ => SixBlessings.recipientsDistinct.2⟩

/-! 1Sa.17.5 Isa.42.21 | goliath | Does a coat of scales imply fins?
“A coat of mail with scales.” Every fish with scales has fins, so among possible fish the rule by scales alone is the rule by both. -/
theorem scales (f s : Bool) (h : FinsAndScales.possible f s = true) : FinsAndScales.kosherFish f s = (f && s) ↔ True :=
  ⟨fun _ => trivial, fun _ => (FinsAndScales.consequence f s).2 h⟩

/-! 1Sa.17.12 | david jesse bethlehem | Whose houses did the midwives found?
“David was the son of that Ephrathite.” Whichever view is royal, David is in exactly one reading. -/
theorem houses (b : Bool) :
    («king-david» ∈ MidwifeHousesUnordered.reading b «rav») ↔ («king-david» ∉ MidwifeHousesUnordered.reading b «shmuel-(amora)») :=
  ((MidwifeHousesUnordered.textualCase b).2).1

/-! 1Sa.18.19 1Sa.18.25 | merab adriel saul david | To whom was Merob given?
“She was given to Hadriel the Molathite.” The condition for Michol was a hundred, and David brought them. -/
theorem merob (required brought : Nat) (hr : required = 100) (hb : brought = 100) : required ≤ brought ↔ MerabGivenToAdriel.givenTo «merab» = some «adriel» :=
  ⟨fun _ => MerabGivenToAdriel.textualCase.2, fun _ => (MerabGivenToAdriel.consequence required brought).2 hr hb⟩

/-! 1Sa.20.26 | saul david | How many extra letters did the speakers use?
“He was not clean, nor purified.” Counting letters, only one speaker’s phrase has sixteen more than “impure.” -/
theorem purified (p : Person) : PuritySpellingCounts.extra p = 16 ↔ p = «rav-aha-b-yaakov» :=
  PuritySpellingCounts.unique p

/-! 1Sa.21.6 | david | Could the priest give David the loaves?
“Which had been taken away from before the face of the Lord.” Bread removed from the table may be given; so may loaves placed today. -/
theorem loaves (t : Bool) : ShewbreadForDavid.mayGive true t = true ↔ ShewbreadForDavid.mayGive false true = true :=
  ⟨fun _ => ShewbreadForDavid.consequence.2, fun _ => (ShewbreadForDavid.textualCase t).2⟩

/-! 1Sa.24.4 | saul david engedi | Why was Saul spared?
A pursuer may be killed; he was spared exactly because of his modesty in the cave. -/
theorem modesty (m : Bool) : ModestyThatSparedSaul.spared true m = true ↔ m = true :=
  (ModestyThatSparedSaul.textualCase m).2

/-! 1Sa.24.4 |  | How secluded was Saul?
A fence within a fence, a cave within a cave, and covered. -/
theorem secluded (f c s : Bool) : ModestyThatSparedSaul.secluded f c s = true ↔ f = true ∧ c = true ∧ s = true :=
  (ModestyThatSparedSaul.consequence f c s).2

/-! 1Sa.24.11 | david saul | Was the sparing by modesty?
“My eye hath spared thee.” Able to kill, he spared exactly when modest. -/
theorem eyeSpared (m : Bool) : ModestyInTheCave.spared true m = m ↔ ModestyInTheCave.yielded true m = m :=
  ⟨fun _ => (ModestyInTheCave.textualCase m).2, fun _ => (ModestyInTheCave.consequence m).2⟩

/-! 1Sa.25.13 | david nabal | Who girded first?
“Let every man gird on his sword … And David also girded on his sword.” His men come first, as in capital cases the greatest does not open. -/
theorem sideFirst (g : Bool) : CapitalCasesStartFromSide.opens g = true ↔ g = false :=
  (CapitalCasesStartFromSide.textualCase g).2

/-! 1Sa.25.13 |  | Are the men mentioned before David?
If David immediately follows his men, they precede him. -/
theorem menBefore (m d : Nat) (h : m + 1 = d) : (m < d ∧ ¬ d < m) ↔ True :=
  ⟨fun _ => trivial, fun _ => (CapitalCasesStartFromSide.consequence m d).2 h⟩

/-! 1Sa.25.31 | abigail david | Who deserves favour in judgment?
“This shall not be an occasion of grief … that thou hast shed innocent blood.” One who engaged in Torah and did not err. -/
theorem deserves : JusticeAndTheStaggeringPriests.deserves true false = true ↔ JusticeAndTheStaggeringPriests.deserves true true = false :=
  ⟨fun _ => (JusticeAndTheStaggeringPriests.consequence true).2, fun _ => (JusticeAndTheStaggeringPriests.textualCase false).2.1⟩

/-! 1Sa.28.13 | saul | Where is Saul named in the passage?
“The woman said to Saul: I saw gods ascending out of the earth.” Saul’s name stands at word nine. -/
theorem endorWoman : WomanSpeaksToSaul.witness «king-saul» = [9] ↔ True :=
  ⟨fun _ => trivial, fun _ => WomanSpeaksToSaul.premise.1⟩

/-! 1Sa.28.15 Ezk.16.63 | samuel saul | Why did Saul not mention the Urim?
“God would not hear me, neither by the hand of prophets, nor by dreams.” Ashamed for Nob, he omits the Urim; shame brings forgiveness. -/
theorem ashamed (a : Bool) : ShameAndSaulAtEndor.forgiven true a = true ↔ a = true := by
  rw [(ShameAndSaulAtEndor.textualCase a).2]

/-! 1Sa.28.15 |  | When are the Urim omitted?
Exactly when he killed Nob and is ashamed. -/
theorem urim : ShameAndSaulAtEndor.mentionsUrim true true = false ↔ ShameAndSaulAtEndor.mentionsUrim false true = true :=
  ⟨fun _ => ShameAndSaulAtEndor.consequence.2.2, fun _ => ShameAndSaulAtEndor.consequence.2.1⟩

end Bible.OneSamuelAgreements

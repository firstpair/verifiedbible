import VerifiedTalmud.MourningPrepositions
import VerifiedTalmud.BookOfTheUpright
import VerifiedTalmud.MatOverThePit
import VerifiedTalmud.JoabFifthRibDefense
import VerifiedTalmud.PaltiWalkedWeepingToBahurim
import VerifiedTalmud.SinsThatBringLeprosy
import VerifiedTalmud.AbnerDelayInHalfYears
import VerifiedTalmud.DestroyThenComfort
import VerifiedTalmud.BeaconsMeanBurning
import VerifiedTalmud.FixedPlaceForPrayer
import VerifiedTalmud.AxeHandleProverb
import VerifiedTalmud.SmallLimbAndBrokenScreen
import VerifiedTalmud.KingsWidowPrecedent
import VerifiedTalmud.RetroactiveDivorceOfBathsheba
import VerifiedTalmud.DebtorGladAfterPayment
import VerifiedTalmud.DavidMourningInference
import VerifiedTalmud.AmnonTwoGlosses
import VerifiedTalmud.TamarsFence
import VerifiedTalmud.RendingWhileStanding
import VerifiedTalmud.AbsalomTwoIntervals
import VerifiedTalmud.HebronSeventhOfZoan
import VerifiedTalmud.DavidAndTheRepeatedChainOfTransmission
import VerifiedTalmud.MosesInTheTorah
import VerifiedTalmud.ParchedGrainAndPreserves
import VerifiedTalmud.ColdWaterUponAWearySoul
import VerifiedTalmud.AbsalomHungByHair
import VerifiedTalmud.AbsalomAndManasseh
import VerifiedTalmud.AmasaDidNotSuspect
import VerifiedTalmud.SixFingersAndSixToes
import VerifiedTalmud.IshbiAndOrpahsName
import VerifiedTalmud.BrotherInDeception
import VerifiedTalmud.RachelWarnsJacobOfTheDeceiver
import VerifiedTalmud.SignsToAwaitHim
import VerifiedTalmud.DavidsNameAndTheYoke
import VerifiedTalmud.DavidSonOfJesseParallel
import VerifiedTalmud.RulerOverTheRuler
import VerifiedTalmud.AraunahThreshingSledge
import VerifiedTalmud.ThreshingSledgesAsNewWood
import VerifiedTalmud.DavidAndDanielAsRecipients

namespace Bible.TwoSamuelAgreements
open Talmud Talmud.Catalog

/-! 2Sa.1.12 | saul jonathan | For whom did they mourn?
“For Saul, and for Jonathan his son, and for the people of the Lord, and for the house of Israel.” Saul is named at word twelve and Jonathan at fourteen in the discussion of the repeated “for.” -/
theorem mourning : MourningPrepositions.witness «king-saul» = [12] ↔ MourningPrepositions.witness «jonathan1» = [14] :=
  ⟨fun _ => MourningPrepositions.relation.2.1, fun _ => MourningPrepositions.repetition.1⟩

/-! 2Sa.1.18 | judah | Does the Book of the Just allude to the bow?
“Teach the children of Juda the use of the bow, as it is written in the book of the just.” Only when both the hand and the nape are named. -/
theorem bow (h n : Bool) : BookOfTheUpright.alludesToBow h n = true ↔ h = true ∧ n = true :=
  (BookOfTheUpright.consequence h n).2

/-! 2Sa.1.18 |  | Who are the upright?
Abraham, Isaac and Jacob: three. -/
theorem threeUpright (a i j : Nat) (ha : a = 1) (hi : i = 1) (hj : j = 1) : a + i + j = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => (BookOfTheUpright.textualCase a i j).2 ha hi hj⟩

/-! 2Sa.2.21 2Sa.2.19 | abner asahel | When does turning aside avoid the pit?
“Go to the right hand or to the left.” With a pit ahead, one avoids it exactly by turning aside. -/
theorem turnAside (t : Bool) : MatOverThePit.avoids true t = true ↔ t = true := by
  rw [(MatOverThePit.textualCase t).2.1]

/-! 2Sa.2.23 | abner asahel | Was Abner justified?
“He struck him with his spear with a back stroke in the groin.” Against a pursuer, justified exactly when he could not have maimed instead. -/
theorem fifthRib (c : Bool) : JoabFifthRibDefense.justified true c = true ↔ c = false :=
  (JoabFifthRibDefense.textualCase c).2

/-! 2Sa.3.16 | palti michal bahurim abner | How was Phaltiel her husband?
“Her husband followed her, weeping as far as Bahurim.” Like a husband: affection without consummation. -/
theorem likeHusband (a c : Bool) : PaltiWalkedWeepingToBahurim.likeHusband a c = true ↔ a = true ∧ c = false :=
  (PaltiWalkedWeepingToBahurim.textualCase a c).2

/-! 2Sa.3.29 | joab | What brings leprosy on Joab’s house?
“Let there not fail from the house of Joab … a leper.” Bloodshed is among the sins that bring it; with none of them, no leprosy. -/
theorem leprosy (b v r : Bool) : SinsThatBringLeprosy.leprosyFor b v r = false ↔ b = false ∧ v = false ∧ r = false :=
  (SinsThatBringLeprosy.textualCase b v r).2

/-! 2Sa.3.34 | abner | How long did the protest delay?
“Thy hands were not bound.” In half-years with remainder under two, five half-years is exactly two years and one half. -/
theorem halfYears (y e : Nat) (he : e < 2) : AbnerDelayInHalfYears.delayed y e = 5 ↔ y = 2 ∧ e = 1 :=
  (AbnerDelayInHalfYears.textualCase y e).2 he

/-! 2Sa.3.35 | david abner | To destroy or to comfort?
“When all the people came to take meat with David.” The written form fits the beginning, the read form the end. -/
theorem destroyComfort : DestroyThenComfort.fits true true = true ↔ DestroyThenComfort.fits false true = false :=
  ⟨fun _ => DestroyThenComfort.consequence.2.1, fun _ => DestroyThenComfort.textualCase.2.1⟩

/-! 2Sa.5.21 1Ch.14.12 | david philistia | What was done with the idols?
“They left there their idols: which David and his men took away”; the parallel says they burned them, so lifting means burning. -/
theorem beacons : BeaconsMeanBurning.sense true = 2 ↔ BeaconsMeanBurning.sense true ≠ BeaconsMeanBurning.sense false :=
  ⟨fun _ => BeaconsMeanBurning.consequence.2, fun _ => BeaconsMeanBurning.textualCase.2⟩

/-! 2Sa.7.10 | nathan david | Why a fixed place?
“I will appoint a place for my people Israel.” With a fixed place, enemies fall exactly when one prays. -/
theorem fixedPlace (p : Bool) : FixedPlaceForPrayer.enemiesFall true p = true ↔ p = true := by
  rw [(FixedPlaceForPrayer.textualCase p).2]

/-! 2Sa.7.10 |  | When is the aim destruction?
“Neither shall the children of iniquity afflict them any more as before.” First affliction, in the end destruction. -/
theorem atEnd (e : Bool) : FixedPlaceForPrayer.aimIsDestruction true e = false ↔ FixedPlaceForPrayer.aimIsDestruction false true = true :=
  ⟨fun _ => (FixedPlaceForPrayer.consequence e).2.1, fun _ => (FixedPlaceForPrayer.consequence e).2.2⟩

/-! 2Sa.8.2 | david moab | Whence comes the blow?
“He measured them with a line.” The axe handle comes from the wood it cuts: from within exactly when source and target agree. -/
theorem axeHandle (a b : Bool) : AxeHandleProverb.fromWithin a b = true ↔ a = b :=
  (AxeHandleProverb.consequence a b).2

/-! 2Sa.11.2 | david bathsheba | How was Bethsabee seen?
“He saw from the roof of his house a woman washing herself.” Behind a screen, seen only if the screen broke. -/
theorem screen (s b : Bool) : SmallLimbAndBrokenScreen.seen s b = false ↔ s = true ∧ b = false :=
  (SmallLimbAndBrokenScreen.consequence s b).2

/-! 2Sa.11.2 |  | Is the small limb sated?
Starved, sated; fed, hungry. -/
theorem smallLimb (s f : Bool) : SmallLimbAndBrokenScreen.sated s f = true ↔ s = true ∧ f = false :=
  (SmallLimbAndBrokenScreen.textualCase s f).2

/-! 2Sa.12.8 | nathan david saul | May a king marry a king’s widow?
“And gave thee thy master’s house and thy master’s wives.” David married Saul’s widow: David at word thirteen, Saul at seventeen. -/
theorem widow : KingsWidowPrecedent.witness «king-david» = [13] ↔ KingsWidowPrecedent.witness «king-saul» = [17] :=
  ⟨fun _ => KingsWidowPrecedent.precedent.2.2.1, fun _ => KingsWidowPrecedent.precedent.2.1⟩

/-! 2Sa.12.9 | nathan david uriah bathsheba | Was Urias properly executed?
“Thou hast killed Urias the Hethite with the sword.” A rebel, but proper only if the Sanhedrin judged him. -/
theorem uriah (j : Bool) : RetroactiveDivorceOfBathsheba.properExecution true j = true ↔ j = true := by
  rw [(RetroactiveDivorceOfBathsheba.textualCase j).2]

/-! 2Sa.12.9 |  | Was the taking valid?
If divorced, valid exactly when taken afterward. -/
theorem divorced (t : Bool) : RetroactiveDivorceOfBathsheba.takingValid true t = true ↔ t = true := by
  rw [(RetroactiveDivorceOfBathsheba.consequence t).2]

/-! 2Sa.12.11 | nathan david | When is the debtor glad?
“I will raise up evil against thee out of thy own house.” With the burden pending, glad exactly when it is resolved. -/
theorem debtor (r : Bool) : DebtorGladAfterPayment.glad true r = true ↔ r = true :=
  (DebtorGladAfterPayment.textualCase r).2

/-! 2Sa.12.24 2Sa.12.20 | david bathsheba solomon | What does David’s comforting imply?
“David comforted Bethsabee his wife.” If the act marks a change, before it was forbidden. -/
theorem comforted (before : Bool) : DavidMourningInference.consistent before true true ↔ before = false :=
  (DavidMourningInference.textualCase before).2

/-! 2Sa.12.24 |  | When do both earlier states fit?
Exactly when no change is required. -/
theorem noChange (changed : Bool) :
    (DavidMourningInference.consistent true true changed ∧ DavidMourningInference.consistent false true changed) ↔ changed = false :=
  (DavidMourningInference.consequence changed).2

/-! 2Sa.13.15 | amnon tamar | Why did Amnon hate her?
“The hatred … was greater than the love.” The accepted gloss: no hair tangled by itself, she tied it. -/
theorem amnon (a b : Bool) : AmnonTwoGlosses.accepted a b = true ↔ a = false ∧ b = true :=
  (AmnonTwoGlosses.consequence a b).2

/-! 2Sa.13.19 Ezk.16.14 | tamar | Did Thamar have hair?
“She put ashes on her head.” An Israelite has it exactly when her mother was a captive. -/
theorem fence (d : Bool) : TamarsFence.hasHair true d = true ↔ d = true :=
  (TamarsFence.textualCase d).2

/-! 2Sa.13.31 Job.1.20 | david | Must one rend while standing?
“The king rose up, and rent his garments.” Binding when written and not beyond duty. -/
theorem standing (e : Bool) : RendingWhileStanding.binding true e = true ↔ e = false :=
  (RendingWhileStanding.textualCase e).2

/-! 2Sa.13.31 |  | Is rising a duty?
Alike with the extra act, which is no duty: so rising is not shown to be one. -/
theorem rising (r : Bool) : RendingWhileStanding.alike r false = true ↔ r = false :=
  (RendingWhileStanding.consequence r).2

/-! 2Sa.15.7 2Sa.13.38 2Sa.14.28 | absalom david hebron | How long between Absalom’s flight and revolt?
Three years in Gessur and two in Jerusalem make five; from forty, thirty-five remain. -/
theorem fiveYears (a b c : Nat) (h : AbsalomTwoIntervals.chronology a b c) : c - a = 5 ↔ True :=
  ⟨fun _ => trivial, fun _ => (AbsalomTwoIntervals.textualCase a b c).2 h⟩

/-! 2Sa.15.7 Num.13.23 | absalom hebron zoan | Is Hebron poorer than Tanis?
Built seven times over, Hebron is smaller; rocky, it is good for pasture, not crops. -/
theorem rocky (c : Bool) : HebronSeventhOfZoan.goodFor true c = true ↔ c = false :=
  (HebronSeventhOfZoan.consequence c).2

/-! 2Sa.15.32 | hushai david | Is the chain of transmission repeated?
“When David was come to the top of the mountain, where he was about to adore.” The five-word formula occurs once; the four-word core twice. -/
theorem chain : DavidAndTheRepeatedChainOfTransmission.chain = [0] ↔ True :=
  ⟨fun _ => trivial, fun _ => DavidAndTheRepeatedChainOfTransmission.textualCase.2⟩

/-! 2Sa.15.32 Deu.31.18 | hushai | What letters sum alike?
Mem, shin and he make three hundred forty-five, as do beth, shin, gimel and mem. -/
theorem gematria (m s h : Nat) (hm : m = 40) (hs : s = 300) (hh : h = 5) : m + s + h = 345 ↔ 2 + s + 3 + m = 345 :=
  ⟨fun _ => (MosesInTheTorah.consequence 2 s 3 m).2 rfl hs rfl hm, fun _ => (MosesInTheTorah.textualCase m s h).2 hm hs hh⟩

/-! 2Sa.17.28 | shobi machir-h4353h barzillai david mahanaim | How often is parched corn named?
“Meal, and parched corn, and beans, and lentils, and fried pulse”: twice, after flour and after lentils. -/
theorem parched (first second : Nat) (h1 : first = 1) (h2 : second = 1) : first + second = 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => (ParchedGrainAndPreserves.textualCase first second).2 h1 h2⟩

/-! 2Sa.17.28 |  | When are preserves forbidden?
Exactly when wine is known to have been added. -/
theorem preserves (k : Bool) : ParchedGrainAndPreserves.benefitAllowed k = false ↔ k = true :=
  (ParchedGrainAndPreserves.consequence k).2

/-! 2Sa.17.29 1Ki.2.26 | david | Was David weary?
“Faint with hunger and thirst in the wilderness.” Afflicted with all three, not with two. -/
theorem weary : ColdWaterUponAWearySoul.davidAfflicted true true true = true ↔ ColdWaterUponAWearySoul.meansWashing 1 = true :=
  ⟨fun _ => ColdWaterUponAWearySoul.consequence.2.1, fun _ => ColdWaterUponAWearySoul.textualCase.2.1⟩

/-! 2Sa.18.9 | absalom | Who hung by his hair?
“His head stuck in the oak: and … he hung between the heaven and the earth.” Only Absalom. -/
theorem hungByHair (p : Person) : AbsalomHungByHair.hung p = true ↔ p = «absalom» :=
  ⟨(AbsalomHungByHair.consequence.2 p), fun h => h ▸ AbsalomHungByHair.textualCase.2⟩

/-! 2Sa.18.15 2Ki.21.16 | absalom joab | When has one no share?
“Ten young men … striking him slew him.” Struck here and slain for the next world. -/
theorem noShare (a b : Bool) : AbsalomAndManasseh.noShare a b = true ↔ a = true ∧ b = true :=
  (AbsalomAndManasseh.textualCase a b).2

/-! 2Sa.20.10 | amasa joab | Was Amasa on guard?
“Amasa did not take notice of the sword.” Without suspicion, not guarded even seeing it. -/
theorem amasa (s : Bool) : AmasaDidNotSuspect.guarded false s = false ↔ AmasaDidNotSuspect.guarded true true = true :=
  ⟨fun _ => AmasaDidNotSuspect.consequence.2.2, fun _ => (AmasaDidNotSuspect.textualCase s).2⟩

/-! 2Sa.21.15 2Sa.21.20 | david philistia | How many digits had the giant?
Six on each of four limbs: twenty-four. -/
theorem sixAndSix (n : Nat) (h : n = SixFingersAndSixToes.totalDigits 6) : n = 24 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SixFingersAndSixToes.textualCase n).2 h⟩

/-! 2Sa.21.15 |  | Is one with extra digits fit for service?
Exactly when the verse is read as praise. -/
theorem fit (r : Bool) : SixFingersAndSixToes.fitForService r true = true ↔ r = true := by
  rw [(SixFingersAndSixToes.consequence r).2]

/-! 2Sa.21.17 2Sa.21.16 | abishai zeruiah ishbi-benob david | When did David’s strength fail?
“Jesbibenob … attempted to kill David.” Not unless his mother was named and dead. -/
theorem ishbi (d : Bool) : IshbiAndOrpahsName.strengthFailed false d = false ↔ IshbiAndOrpahsName.strengthFailed true true = true :=
  ⟨fun _ => IshbiAndOrpahsName.consequence.2, fun _ => (IshbiAndOrpahsName.textualCase d).2⟩

/-! 2Sa.22.27 Gen.29.12 | david | May the righteous outwit?
“With the perverse thou wilt be perverted.” When facing a deceiver. -/
theorem perverse (r : Bool) : BrotherInDeception.mayOutwit r true = true ↔ BrotherInDeception.mayOutwit true false = false :=
  ⟨fun _ => (BrotherInDeception.consequence r).2.2, fun _ => (BrotherInDeception.consequence r).2.1⟩

/-! 2Sa.22.27 Gen.29.12 |  | When does she fear deceit?
When her father deceives and the suitor cannot match him. -/
theorem fearsDeceit (f : Bool) : BrotherInDeception.fearsDeceit f true = false ↔ BrotherInDeception.fearsDeceit true false = true :=
  ⟨fun _ => (BrotherInDeception.textualCase f).2.1, fun _ => (BrotherInDeception.textualCase f).2.2⟩

/-! 2Sa.22.27 Gen.29.12 |  | May the younger marry first?
Not while the elder is unmarried. -/
theorem younger (y o : Bool) : RachelWarnsJacobOfTheDeceiver.mayMarry y o = false ↔ y = true ∧ o = true :=
  (RachelWarnsJacobOfTheDeceiver.consequence y o).2

/-! 2Sa.22.28 | david | What signs await him?
“The poor people thou wilt save.” A dwindling generation or one beset with troubles. -/
theorem await (t : Bool) : SignsToAwaitHim.await true t = true ↔ SignsToAwaitHim.await t true = true :=
  ⟨fun _ => (SignsToAwaitHim.consequence t).2, fun _ => (SignsToAwaitHim.textualCase t).2⟩

/-! 2Sa.23.1 | david jesse | How is David son of Isai named?
“David the son of Isai said.” The four-word name is kept verbatim before the ending changes. -/
theorem yoke : DavidsNameAndTheYoke.textAt 12 4 = DavidsNameAndTheYoke.textAt 20 4 ↔ (DavidsNameAndTheYoke.textAt 24 4).length = 4 :=
  ⟨fun _ => DavidsNameAndTheYoke.consequence.2.2, fun _ => DavidsNameAndTheYoke.textualCase.2.1⟩

/-! 2Sa.23.1 | david jesse | Do the two tractates agree?
Twenty-seven words in common after different openings. -/
theorem parallel : DavidSonOfJesseParallel.body.length = 27 ↔ DavidSonOfJesseParallel.body = DavidSonOfJesseParallel.parallelText.drop 1 :=
  ⟨fun _ => DavidSonOfJesseParallel.textualCase.2.1, fun _ => DavidSonOfJesseParallel.textualCase.2.2.1⟩

/-! 2Sa.23.3 | david | Who rules over the ruler?
“The just ruler in the fear of God.” A decree stands unless a righteous man annuls it. -/
theorem ruler (d a : Bool) : RulerOverTheRuler.stands d a = true ↔ d = true ∧ a = false :=
  (RulerOverTheRuler.textualCase d a).2

/-! 2Sa.24.22 Isa.41.15 | ornan david | Could Areuna offer?
“Let my lord the king take, and offer.” A resident alien may offer. -/
theorem araunah (r : Bool) : AraunahThreshingSledge.mayOffer r = true ↔ r = true :=
  (AraunahThreshingSledge.textualCase r).2

/-! 2Sa.24.22 Isa.41.15 |  | Was the wood fit?
New sledges were fit; used wood is not. -/
theorem newWood (u : Bool) : ThreshingSledgesAsNewWood.fitWood u true = true ↔ ThreshingSledgesAsNewWood.fitWood true false = false :=
  ⟨fun _ => (ThreshingSledgesAsNewWood.textualCase u).2.2, fun _ => (ThreshingSledgesAsNewWood.textualCase u).2.1⟩

/-! 2Sa.24.23 Dan.6.26 | ornan david darius | Who received the blessings?
“The Lord thy God receive thy vow”: Areuna to David, as Darius to Daniel. Four names without the verb. -/
theorem recipients :
    (DavidAndDanielAsRecipients.blessings.flatten.filter (· != "דברכיה".toList)).eraseDups.length = 4 ↔ True :=
  ⟨fun _ => trivial, fun _ => DavidAndDanielAsRecipients.consequence.2⟩

end Bible.TwoSamuelAgreements

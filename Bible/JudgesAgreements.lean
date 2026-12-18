import VerifiedTalmud.BookOfJasharAsJudges
import VerifiedTalmud.ArkSongAndDebir
import VerifiedTalmud.AdviceSilenceAndDeparture
import VerifiedTalmud.CalebsSuburbsOfHebron
import VerifiedTalmud.SevenActsFromTheVerse
import VerifiedTalmud.DeborahMadeWicks
import VerifiedTalmud.HornetAndMarten
import VerifiedTalmud.TheWellYouDrankFromAndBaraksCondition
import VerifiedTalmud.BetrothedToAMinorWhoLooksAdult
import VerifiedTalmud.YoursOLordIsTheGreatness
import VerifiedTalmud.CurseMerozForNotComing
import VerifiedTalmud.SevenActsAndNoBenefit
import VerifiedTalmud.GrainAndTheJudgesVerses
import VerifiedTalmud.BullSetAsideSevenYears
import VerifiedTalmud.FirstFruitsBroughtAsWine
import VerifiedTalmud.WhoIsARobber
import VerifiedTalmud.SamsonBetweenZorahAndEshtaol
import VerifiedTalmud.ShimonHatzaddikAndTheSouthernNazirite
import VerifiedTalmud.ManoahWalkedAfterHisWife
import VerifiedTalmud.ManoahWalkedBehindHisWife
import VerifiedTalmud.TimnahUpAndDown
import VerifiedTalmud.LotLiftedHisEyesForTransgression
import VerifiedTalmud.WifeFromHeaven
import VerifiedTalmud.SamsonsFoxesThatTurnBack
import VerifiedTalmud.OliveGroveIsNoPlainVineyard
import VerifiedTalmud.OliveVineyardAndAllCropsOfTheSickle
import VerifiedTalmud.DelilahPressedHimToDeath
import VerifiedTalmud.DelilahRecognizes
import VerifiedTalmud.PunishedInWhatTheyRebelled
import VerifiedTalmud.GrindingInThePrisonHouse
import VerifiedTalmud.ExpertPhysicianException
import VerifiedTalmud.RivalWifeMarriesAfterHer
import VerifiedTalmud.ShmuelNaziriteBamaDispute
import VerifiedTalmud.HolyAndProfaneNamesOfLotAndNaboth
import VerifiedTalmud.FearOfTheGentileOrTheKingdom

namespace Bible.JudgesAgreements
open Talmud Talmud.Catalog

/-! Jdg.1.1 Jdg.17.6 Jdg.3.2 | judah | Is Judges the Book of the Upright?
“Who shall go up for us first? … Judah shall go up.” Each did what was right in his own eyes, and the war needed teaching: the bow is taught to Judah when Judah goes up and war needs teaching. -/
theorem upright (judah teaching : Bool) :
    BookOfJasharAsJudges.taughtBow judah teaching = true ↔ judah = true ∧ teaching = true := by
  have k := (BookOfJasharAsJudges.textualCase teaching).2
  have k' := (BookOfJasharAsJudges.consequence judah).2
  revert k k'; cases judah <;> cases teaching <;> decide

/-! Jdg.1.11 Jos.15.15 Num.10.35 | caleb othniel | How many names has Dabir?
“Dabir, the ancient name of which was Cariath-Sepher.” Two names for one city leave one name over. -/
theorem debir (names cities : Nat) (hn : names = 2) (hc : cities = 1) : names - cities = 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => (ArkSongAndDebir.consequence names cities).2 hn hc⟩

/-! Jdg.1.11 Num.10.35 |  | Is the song of the ark attached here?
The reading holds exactly when the verse is the setting out of the ark. -/
theorem arkSong (a : Bool) : ArkSongAndDebir.attachedHere a = true ↔ a = true :=
  (ArkSongAndDebir.textualCase a).2

/-! Jdg.1.16 Exo.18.27 | jethro | Who left Pharaoh’s counsel by flight?
“The children of the Cinite, the kinsman of Moses, went up from the city of palms.” Balaam advised, Job was silent; of the three, one who neither advised nor kept silent is Jethro. -/
theorem departure (p : Person) (h3 : AdviceSilenceAndDeparture.three p) (h0 : AdviceSilenceAndDeparture.response p ≠ 0) :
    AdviceSilenceAndDeparture.response p ≠ 1 ↔ p = «yitro» :=
  (AdviceSilenceAndDeparture.consequence p).2 h3 h0

/-! Jdg.1.20 Jos.15.14 Jos.21.12 | caleb anak | What part of Hebron was Caleb’s?
“They gave Hebron to Caleb … who destroyed out of it the three sons of Enac.” Caleb holds the suburbs, not the city of refuge itself. -/
theorem suburbs (suburb refuge : Bool) : CalebsSuburbsOfHebron.calebsPart suburb refuge = true ↔ suburb = true ∧ refuge = false :=
  (CalebsSuburbsOfHebron.consequence suburb refuge).2

/-! Jdg.1.20 Jos.15.14 | caleb anak ahiman | How many sons of Enac?
Sesai, Ahiman and Tholmai, one each: three. -/
theorem anak (a b c : Nat) (ha : a = 1) (hb : b = 1) (hc : c = 1) : CalebsSuburbsOfHebron.sonsOfAnak a b c = 3 ↔ True :=
  ⟨fun _ => trivial, fun _ => (CalebsSuburbsOfHebron.textualCase a b c).2 ha hb hc⟩

/-! Jdg.3.24 Jdg.5.27 1Sa.24.4 | ehud eglon-h5700h sisera jael | Is “covering his feet” literal?
Each objection is answered by reading the verse as a euphemism; read so, it is not literal. -/
theorem euphemism (e : Bool) : SevenActsFromTheVerse.literal e = false ↔ e = true :=
  (SevenActsFromTheVerse.consequence e).2

/-! Jdg.5.27 Jdg.3.24 | sisera jael | How many acts are counted?
“Between her feet he fell … he bowed … he lay”: three of bowing, three of falling, one of lying make seven. -/
theorem sevenActs (k n s : Nat) (hk : k = 3) (hn : n = 3) (hs : s = 1) : k + n + s = 7 ↔ SevenActsAndNoBenefit.harmed true true = true :=
  ⟨fun _ => (SevenActsAndNoBenefit.consequence true true).2.mpr ⟨rfl, rfl⟩, fun _ => (SevenActsFromTheVerse.textualCase k n s).2 hk hn hs⟩

/-! Jdg.5.27 | jael sisera | When does good from the wicked harm the righteous?
Exactly when it is good of the wicked and given to the righteous. -/
theorem noBenefit (good righteous : Bool) : SevenActsAndNoBenefit.harmed good righteous = true ↔ good = true ∧ righteous = true :=
  (SevenActsAndNoBenefit.consequence good righteous).2

/-! Jdg.4.4 | deborah lappidoth | Is Debbora counted a prophetess?
“Debbora a prophetess.” Named and called a prophetess by the verse, she is counted. -/
theorem prophetess (named called : Bool) :
    DeborahMadeWicks.countedProphetess named called = true ↔ named = true ∧ called = true := by
  have k := (DeborahMadeWicks.textualCase named).2
  revert k; cases named <;> cases called <;> decide

/-! Jdg.4.4 | deborah lappidoth | Why “wife of Lapidoth”?
She made wicks for the sanctuary, whose flames are lappidot. -/
theorem wicks (made forSanctuary : Bool) :
    DeborahMadeWicks.calledLappidoth made forSanctuary = true ↔ made = true ∧ forSanctuary = true := by
  have k := (DeborahMadeWicks.consequence made).2
  revert k; cases made <;> cases forSanctuary <;> decide

/-! Jdg.4.6 | deborah barak | Was Debbora haughty?
“She sent and called Barac,” instead of going to him. Clothed in spirit and royalty, a prophetess; the hornet and the marten are two who were haughty. -/
theorem hornet (n : Nat) : HornetAndMarten.haughty n 0 = n ↔ HornetAndMarten.haughty 1 1 = 2 :=
  ⟨fun _ => (HornetAndMarten.consequence n).2.1, fun _ => (HornetAndMarten.consequence n).2.2⟩

/-! Jdg.4.6 Est.5.1 | deborah | Who is clothed as a prophetess?
One clothed in spirit and in royalty. -/
theorem clothed (spirit royalty : Bool) : HornetAndMarten.prophetess spirit royalty = true ↔ spirit = true ∧ royalty = true := by
  have k := (HornetAndMarten.textualCase royalty).2
  revert k; cases spirit <;> cases royalty <;> decide

/-! Jdg.4.8 Deu.23.7 | barak deborah | When may a nation be abhorred?
“If thou wilt come with me, I will go.” One whose well you drank from, or a kinsman, may not be abhorred. -/
theorem abhor (drank kin : Bool) : TheWellYouDrankFromAndBaraksCondition.mayAbhor drank kin = true ↔ drank = false ∧ kin = false := by
  have k := (TheWellYouDrankFromAndBaraksCondition.textualCase drank kin).2
  revert k; cases drank <;> cases kin <;> decide

/-! Jdg.4.8 | barak | Is the load lifted?
Barac’s condition: only if both go is the load lifted. -/
theorem load : TheWellYouDrankFromAndBaraksCondition.loadLifted true true = true ↔
    TheWellYouDrankFromAndBaraksCondition.loadLifted true false = false :=
  ⟨fun _ => TheWellYouDrankFromAndBaraksCondition.consequence.2.1, fun _ => TheWellYouDrankFromAndBaraksCondition.consequence.2.2⟩

/-! Jdg.5.16 | reuben | When is the rumour suppressed?
“Why dwellest thou between two borders?” The rumour is suppressed when the father has minor sons and the son was not specified. -/
theorem rumor (minor unspecified : Bool) :
    BetrothedToAMinorWhoLooksAdult.suppressRumor minor unspecified = true ↔ minor = true ∧ unspecified = true := by
  have k := (BetrothedToAMinorWhoLooksAdult.textualCase unspecified).2
  revert k; cases minor <;> cases unspecified <;> decide

/-! Jdg.5.16 |  | Does looking adult validate betrothal?
Only being adult does. -/
theorem looksAdult (adult looks : Bool) : BetrothedToAMinorWhoLooksAdult.betrothalValid adult looks = true ↔ adult = true := by
  have k := (BetrothedToAMinorWhoLooksAdult.consequence looks).2
  revert k; cases adult <;> cases looks <;> decide

/-! Jdg.5.20 Ezk.38.3 Isa.63.3 |  | What does each attribute refer to?
“From heaven was war made against them: the stars … fought against Sisara.” On Akiva’s view each attribute refers to a later event than on the first view. -/
theorem greatness (a : Nat) : YoursOLordIsTheGreatness.refersTo true a ≠ YoursOLordIsTheGreatness.refersTo false a ↔ True :=
  ⟨fun _ => trivial, fun _ => (YoursOLordIsTheGreatness.consequence a).2.2.2⟩

/-! Jdg.5.23 | meroz | Who is cursed?
“Curse ye the land of Meroz … because they came not to the help of the Lord.” The ban falls on one summoned who did not come. -/
theorem meroz : CurseMerozForNotComing.banned true false = true ↔ CurseMerozForNotComing.banned true true = false :=
  ⟨fun _ => CurseMerozForNotComing.textualCase.2.2.2, fun _ => CurseMerozForNotComing.textualCase.2.2.1⟩

/-! Jdg.5.23 | meroz | How many derivations of ostracism?
One each, five in all. -/
theorem fiveRules (a b c d e : Nat) (h1 : a = 1) (h2 : b = 1) (h3 : c = 1) (h4 : d = 1) (h5 : e = 1) :
    CurseMerozForNotComing.derivations a b c d e = 5 ↔ True :=
  ⟨fun _ => trivial, fun _ => (CurseMerozForNotComing.consequence a b c d e).2 h1 h2 h3 h4 h5⟩

/-! Jdg.6.3 Jdg.6.6 Jdg.6.4 | gideon midian | Are the verses cited in order?
“When Israel had sown, Madian … came up … and Israel was humbled exceedingly.” The three citations follow the chapter in order. -/
theorem grain : GrainAndTheJudgesVerses.stages.getLast? = some 6 ↔ GrainAndTheJudgesVerses.stages.Pairwise (· < ·) :=
  ⟨fun _ => GrainAndTheJudgesVerses.textualCase.2.1, fun _ => GrainAndTheJudgesVerses.textualCase.2.2⟩

/-! Jdg.6.25 | gideon | How long may an animal be set aside for idolatry?
“Another bull of seven years.” Seven years makes it forbidden; six does not. -/
theorem sevenYears : BullSetAsideSevenYears.prohibitedSetAside 7 = true ↔ BullSetAsideSevenYears.prohibitedSetAside 6 = false :=
  ⟨fun _ => BullSetAsideSevenYears.textualCase.2.2, fun _ => BullSetAsideSevenYears.textualCase.2.1⟩

/-! Jdg.6.25 |  | How many irregularities are unnamed?
Eight in all, three named: five remain. -/
theorem eight (total named : Nat) (ht : total = 8) (hn : named = 3) : total - named = 5 ↔ True :=
  ⟨fun _ => trivial, fun _ => (BullSetAsideSevenYears.consequence total named).2 ht hn⟩

/-! Jdg.9.13 | jotham-h3147g | Over what is song said?
“Can I forsake my wine, that cheereth God and men?” Song is said over an offering with its wine. -/
theorem song (o w : Bool) : FirstFruitsBroughtAsWine.songOver o w = true ↔ o = true ∧ w = true := by
  have k := (FirstFruitsBroughtAsWine.textualCase o).2
  revert k; cases o <;> cases w <;> decide

/-! Jdg.9.13 |  | May first fruits come as wine?
Fruit or pressed grapes are valid. -/
theorem pressed (fruit grapes : Bool) :
    FirstFruitsBroughtAsWine.validFirstFruits fruit grapes = true ↔ fruit = true ∨ grapes = true := by
  have k := (FirstFruitsBroughtAsWine.consequence grapes).2
  revert k; cases fruit <;> cases grapes <;> decide

/-! Jdg.9.25 2Sa.23.21 | abimelech shechem | Who is a robber?
“They set an ambush against him in the top of the mountains.” One who robs openly; on Rabbi Yoḥanan’s view, also one who hides to ambush. -/
theorem robber (ambush yochanan : Bool) : WhoIsARobber.isRobber false ambush yochanan = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (WhoIsARobber.textualCase ambush yochanan).2.1⟩

/-! Jdg.9.25 |  | Who is treated more severely?
One who honours the servant above the master. -/
theorem servant (s m : Bool) : WhoIsARobber.treatedMoreSeverely s m = true ↔ s = true ∧ m = false := by
  have k := (WhoIsARobber.consequence s).2
  revert k; cases s <;> cases m <;> decide

/-! Jdg.13.5 Jdg.13.25 Exo.28.35 | samson zorah eshtaol | Why is Samson like a bell?
“The spirit of the Lord began to move him (lefaamo) between Saraa and Esthaol,” the root of the bell (paamon). The verses compare when the root is shared. -/
theorem bell (root : Bool) : SamsonBetweenZorahAndEshtaol.likeABell root 2 = true ↔ root = true :=
  (SamsonBetweenZorahAndEshtaol.textualCase root).2

/-! Jdg.13.5 | samson | Was Samson a vowed Nazirite?
Announced by an angel, his naziriteship was not vowed. -/
theorem announced (byAngel : Bool) : ShimonHatzaddikAndTheSouthernNazirite.vowedNazirite byAngel = true ↔ byAngel = false := by
  rw [(ShimonHatzaddikAndTheSouthernNazirite.consequence byAngel).2]; cases byAngel <;> decide

/-! Jdg.13.5 Num.6.9 |  | Whose guilt offering did Shimon the Righteous eat?
Of an impure nazirite only if his intent was pure. -/
theorem southerner (pure : Bool) : ShimonHatzaddikAndTheSouthernNazirite.ateGuiltOffering true pure = true ↔ pure = true := by
  rw [(ShimonHatzaddikAndTheSouthernNazirite.textualCase pure).2]

/-! Jdg.13.11 2Ki.4.30 | manoah | Did Manue walk behind his wife?
“Manue rose up, and followed his wife.” Read literally, walking behind marks an ignoramus. -/
theorem afterWife (literal : Bool) : ManoahWalkedAfterHisWife.ignorant true literal = true ↔ literal = true := by
  have k := (ManoahWalkedAfterHisWife.consequence true).2
  have k' := ManoahWalkedAfterHisWife.textualCase.2
  revert k; cases literal <;> simp_all

/-! Jdg.13.11 Pro.11.21 | manoah | What is the proper order?
The man walks ahead, whether or not she is his wife. -/
theorem order (ahead wife : Bool) : ManoahWalkedBehindHisWife.properOrder ahead wife = true ↔ ahead = true := by
  have k := (ManoahWalkedBehindHisWife.textualCase wife).2
  revert k; cases ahead <;> cases wife <;> decide

/-! Jdg.14.1 Gen.38.12 | samson timnah judah | Why “went down” to Thamnatha?
Samson was disgraced there and went down; Juda was elevated and went up. Two travellers differ in descent exactly when they differ in disgrace. -/
theorem timnah (a b : Bool) : TimnahUpAndDown.descent a ≠ TimnahUpAndDown.descent b ↔ a ≠ b :=
  (TimnahUpAndDown.textualCase a b).2

/-! Jdg.14.3 Gen.13.10 | samson lot | Was the act for a mitzva?
“Take this woman for me, for she hath pleased my eyes.” With the language of lust, it is not for a mitzva. -/
theorem lustful (intent : Bool) : LotLiftedHisEyesForTransgression.forMitzva intent true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (LotLiftedHisEyesForTransgression.textualCase intent).2⟩

/-! Jdg.14.4 Gen.24.50 Pro.19.14 | samson | Is a wife from the Lord?
“His parents knew not that the thing was done by the Lord.” If destined, she is obtained whatever is prayed. -/
theorem destined (d p : Bool) : WifeFromHeaven.obtains d p = true ↔ d = true := by
  rw [(WifeFromHeaven.textualCase d p).2]

/-! Jdg.15.4 | samson | Why foxes?
Foxes turn back, as the Philistines went back on their oath: given the broken oath, the animal fits when it turns back. -/
theorem foxes (turns : Bool) : SamsonsFoxesThatTurnBack.fitting turns true = true ↔ turns = true := by
  rw [(SamsonsFoxesThatTurnBack.textualCase turns).2]

/-! Jdg.15.5 | samson | Is an olive grove a plain vineyard?
“The vineyards and the oliveyards” are named apart: a plain vineyard is a vine, not an olive. -/
theorem oliveGrove : OliveGroveIsNoPlainVineyard.plainVineyard true false = true ↔ OliveGroveIsNoPlainVineyard.plainVineyard false true = false :=
  ⟨fun _ => OliveGroveIsNoPlainVineyard.consequence.2.1, fun _ => OliveGroveIsNoPlainVineyard.consequence.2.2⟩

/-! Jdg.15.5 |  | When is an olive called a vineyard?
Only when qualified as an olive vineyard. -/
theorem qualified (q : Bool) : OliveVineyardAndAllCropsOfTheSickle.calledVineyard true q = true ↔ q = true := by
  have k := (OliveVineyardAndAllCropsOfTheSickle.textualCase q).2
  revert k; cases q <;> simp_all

/-! Jdg.15.5 |  | May the labourer eat?
From a sickle crop or from a vineyard or grain. -/
theorem labourer (s v : Bool) : OliveVineyardAndAllCropsOfTheSickle.laborerMayEat s v = true ↔ s = true ∨ v = true := by
  have k := (OliveVineyardAndAllCropsOfTheSickle.consequence v s).2
  revert k; cases s <;> cases v <;> decide

/-! Jdg.16.16 | delilah samson | How was Samson pressed?
“She pressed him … and his soul was wearied even unto death”: nagging together with withdrawing. -/
theorem pressedToDeath (n w : Bool) : DelilahPressedHimToDeath.pressure n w = true ↔ n = true ∧ w = true := by
  have k := (DelilahPressedHimToDeath.textualCase w).2
  have k' := (DelilahPressedHimToDeath.consequence n).2
  revert k k'; cases n <;> cases w <;> decide

/-! Jdg.16.17 | delilah samson | How did Delilah know he told the truth?
Abaye: “I am a Nazirite of God”; he would not take God’s name in vain. Only on his account does the evidence contain the name. -/
theorem recognizes (p : Person) : "אלהים" ∈ DelilahRecognizes.evidence p «delilah» ↔ p = «abaye» :=
  DelilahRecognizes.reason p

/-! Jdg.16.19 1Sa.31.4 2Ki.25.7 | samson absalom zedekiah | In what was each punished?
Samson in his strength, Saul in his neck, Absalom in his hair, Sedecias in his eyes. -/
theorem rebelled : PunishedInWhatTheyRebelled.punishedBy «samson» = 1 ↔ PunishedInWhatTheyRebelled.punishedBy «zedekiah» = 4 :=
  ⟨fun _ => PunishedInWhatTheyRebelled.consequence.2.2, fun _ => PunishedInWhatTheyRebelled.textualCase.2.1⟩

/-! Jdg.16.21 Job.31.9 Job.31.10 | samson | Why “grinding in the prison”?
Measure for measure: the wife strays when the husband strays. -/
theorem grinding (h m : Bool) : GrindingInThePrisonHouse.wifeStrays h m = true ↔ h = true ∧ m = true :=
  (GrindingInThePrisonHouse.textualCase h m).2

/-! Jdg.16.21 | samson | Why bring wives to him?
For a child: brought, and to conceive. -/
theorem conceive (b c : Bool) : GrindingInThePrisonHouse.broughtForChild b c = true ↔ b = true ∧ c = true :=
  (GrindingInThePrisonHouse.consequence b c).2

/-! Jdg.16.30 | samson | Who may be treated by a heretic?
An expert physician who is not targeted. Samson died with the Philistines; one who will die anyway is no safety. -/
theorem physician (t : Bool) : ExpertPhysicianException.safe true t = false ↔ t = true :=
  (ExpertPhysicianException.consequence t).2

/-! Jdg.16.30 | samson | May the rival wife marry?
“Let me die with the Philistines.” On one’s own view, or once the testifier has married. -/
theorem rival (own married : Bool) : RivalWifeMarriesAfterHer.rivalMayMarry own married = true ↔ own = true ∨ married = true := by
  have k := (RivalWifeMarriesAfterHer.textualCase married).2
  revert k; cases own <;> cases married <;> decide

/-! Jdg.17.6 1Sa.1.11 | micah samuel | Which offerings are disputed on a high place?
“Every one did that which seemed right to himself.” Burnt and peace offerings are disputed; sin and guilt offerings are not. -/
theorem bama (b s : Bool) : ShmuelNaziriteBamaDispute.disputed b s = true ↔ b = true ∧ s = false := by
  have k := (ShmuelNaziriteBamaDispute.textualCase b).2
  revert k; cases b <;> cases s <;> decide

/-! Jdg.17.6 |  | What may be offered on the great high place?
Public offerings, or those not obligatory. -/
theorem greatBama (p o : Bool) : ShmuelNaziriteBamaDispute.mayOfferOnGreatBama p o = true ↔ p = true ∨ o = false := by
  have k := (ShmuelNaziriteBamaDispute.consequence o).2
  revert k; cases p <;> cases o <;> decide

/-! Jdg.18.31 Gen.19.18 | micah | Are the names in the story sacred?
“The house of God was in Silo.” In such stories names are profane by default, and only the stated exception is sacred. -/
theorem names (e : Bool) : HolyAndProfaneNamesOfLotAndNaboth.sacredName false e = true ↔ e = true := by
  rw [(HolyAndProfaneNamesOfLotAndNaboth.textualCase e).2]

/-! Jdg.20.11 | benjamin israel | When is the testimony credible?
“All Israel gathered … as one man.” Credible when a gentile is present. -/
theorem gentile (g : Bool) : FearOfTheGentileOrTheKingdom.credible g = true ↔ g = true := by
  rw [(FearOfTheGentileOrTheKingdom.textualCase g).2.2.2]

end Bible.JudgesAgreements

import VerifiedTalmud.TwoPlannedOneCreated
import VerifiedTalmud.CreatedAtFullStature
import VerifiedTalmud.CleaveExclusions
import VerifiedTalmud.JudahGenesisRejoinder
import VerifiedTalmud.WhatTreeWasIt
import VerifiedTalmud.SnakeCursedSevenFold
import VerifiedTalmud.DustAndTheTwelveMonths
import VerifiedTalmud.SorceryAndGreatMerit
import VerifiedTalmud.MaleAndFemaleInThought
import VerifiedTalmud.FloodGenerationErasedTwice

import VerifiedTalmud.MosesInTheTorah
import VerifiedTalmud.SatanInclinationAndAngelOfDeath
import VerifiedTalmud.NoahAlsoUnderTheDecree
import VerifiedTalmud.FloodGenerationSealed
import VerifiedTalmud.NoahideVersesReadOtherwise
import VerifiedTalmud.GentileNakednessAndShema
import VerifiedTalmud.YehudahReadingAcrossGroups
import VerifiedTalmud.GevihaBenPesisaBeforeAlexander
import VerifiedTalmud.ThreeFactionsOfTheTower
import VerifiedTalmud.SarahHadNoWomb

import VerifiedTalmud.GodOfAbrahamIsaacAndJacob
import VerifiedTalmud.TwoGoodShoots
import VerifiedTalmud.WindowsClosedInThePlague
import VerifiedTalmud.JobAndAbrahamRestraint
import VerifiedTalmud.MosesQuestionedAbrahamDidNot
import VerifiedTalmud.WalkingTheLengthAndBreadth
import VerifiedTalmud.TenYearsWithoutChildren
import VerifiedTalmud.DragWoodAfterTheRich
import VerifiedTalmud.AbrahamLineageChallenge
import VerifiedTalmud.SeedOfTheFirstAndOfTheSecond

import VerifiedTalmud.HermaphroditeAndTheRedHeifer
import VerifiedTalmud.AchanAndTheCovenant
import VerifiedTalmud.IshmaelEsauAndKeturah
import VerifiedTalmud.WhereCircumcisionIsPerformed
import VerifiedTalmud.FourThingsTearUpTheDecree

namespace Bible.GenesisBeginningsAgreements
open Talmud Talmud.Catalog

/-! Gen.1.27 Gen.5.2 | adam | Were two planned and one created?
“Male and female he created them,” yet “he created him.” Two were intended and one was made at first. A count that follows either the plan or the act is two exactly when it is not one. -/
theorem planned (c : Nat) (h : c = 2 ∨ c = 1) : c = 2 ↔ c ≠ 1 :=
  (TwoPlannedOneCreated.consequence 2 1 c).2 rfl rfl h

/-! Gen.1.27 Gen.2.21 | adam | How many more were planned than made?
Two were planned and one made, a difference of one. -/
theorem difference (made : Nat) (h : made = 1) : 2 - made = 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => (TwoPlannedOneCreated.textualCase 2 made).2 rfl h⟩

/-! Gen.2.1 Gen.1.12 |  | Does the verse fix the season of creation?
“So the heavens and the earth were finished.” Read as a blessing for later generations, it fits a creation in Tishrei. On the Tishrei view it fits only as such a blessing. -/
theorem tishrei (blessing : Bool) : CreatedAtFullStature.fitsTishrei blessing true = true ↔ blessing = true := by
  have k := (CreatedAtFullStature.textualCase true).2
  revert k; cases blessing <;> decide

/-! Gen.2.1 Gen.1.12 |  | Was there fruit at creation?
Things were created at full stature, or creation was in Nisan. Either gives fruit at creation. -/
theorem fruit (fullStature nisan : Bool) :
    CreatedAtFullStature.fruitAtCreation fullStature nisan = true ↔ fullStature = true ∨ nisan = true := by
  have k := (CreatedAtFullStature.consequence nisan).2
  revert k; cases fullStature <;> cases nisan <;> decide

/-! Gen.2.24 |  | What does “leave father and mother” add?
“A man shall leave father and mother, and shall cleave to his wife.” Read of his literal father it adds nothing, so it teaches only when read otherwise. -/
theorem leave (literal : Bool) : CleaveExclusions.addsTeaching literal = true ↔ literal = false :=
  (CleaveExclusions.consequence literal).2

/-! Gen.2.24 |  | How many unions are excluded by “his wife” and “cleave”?
A male, another man’s wife and animals, one each, three. -/
theorem exclusions (a b : Nat) (h1 : a = 1) (h2 : b = 1) (c : Nat) : a + b + c = 3 ↔ c = 1 :=
  ⟨fun h => by omega, fun h => (CleaveExclusions.textualCase a b c).2 h1 h2 h⟩

/-! Gen.2.24 |  | How often is the verse cited in the rejoinder?
The passage cites “they shall be two in one flesh” twice, once for the objection and once after Rav Yehuda. -/
theorem rejoinder :
    JudahGenesisRejoinder.hits.length = 2 ↔
      (JudahGenesisRejoinder.hits.headD 0 < 20 ∧ 20 < JudahGenesisRejoinder.hits.reverse.headD 0 ∧ JudahGenesisRejoinder.hits.reverse.headD 0 < 24) :=
  ⟨fun _ => JudahGenesisRejoinder.consequence.2, fun _ => JudahGenesisRejoinder.textualCase.2⟩

/-! Gen.3.7 Gen.2.17 |  | Was the tree a fig?
“They sewed together fig leaves.” They are mended by what they sinned with when they sinned with the fig and sewed its leaves. -/
theorem fig (sinned sewed : Bool) : WhatTreeWasIt.mendedBySame sinned sewed = true ↔ sinned = true ∧ sewed = true := by
  have k := (WhatTreeWasIt.consequence sinned).2
  revert k; cases sinned <;> cases sewed <;> decide

/-! Gen.3.7 |  | Was it wheat?
On Rabbi Yehuda’s view, wheat gives knowledge exactly when a child speaks only after tasting grain. -/
theorem wheat (childSpeaks yehuda : Bool) :
    WhatTreeWasIt.wheatIsKnowledge childSpeaks yehuda = true ↔ yehuda = true ∧ childSpeaks = true := by
  have k := (WhatTreeWasIt.textualCase childSpeaks).2
  revert k; cases childSpeaks <;> cases yehuda <;> decide

/-! Gen.3.14 |  | What do the words “and beasts of the earth” add?
“Cursed among all cattle, and beasts of the earth.” If cursed more than cattle and beasts rank below cattle, the curse over beasts already follows. -/
theorem serpent (fromCattle below : Bool) :
    SnakeCursedSevenFold.implied fromCattle below = true ↔ fromCattle = true ∧ below = true := by
  have k := (SnakeCursedSevenFold.textualCase below).2
  revert k; cases fromCattle <;> cases below <;> decide

/-! Gen.3.14 |  | How long does the serpent carry its young?
Seven times the cattle’s term. With twelve months for cattle, the serpent’s term is seven years. -/
theorem sevenYears (g : Nat) (h : g = 12) : SnakeCursedSevenFold.snakeMonths g / 12 = 7 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SnakeCursedSevenFold.consequence g).2 h⟩

/-! Gen.3.19 |  | Do the righteous return to dust?
“Into dust thou shalt return.” For the righteous, only in the hour before the resurrection. -/
theorem dust (righteous before : Bool) :
    DustAndTheTwelveMonths.toDust righteous before = true ↔ (righteous = true → before = true) := by
  have k := (DustAndTheTwelveMonths.textualCase before).2
  revert k; cases righteous <;> cases before <;> decide

/-! Gen.3.19 |  | Who can be raised?
One who died within twelve months, or whose soul is not stored beneath the Throne. -/
theorem raised (within under : Bool) :
    DustAndTheTwelveMonths.canBeRaised within under = true ↔ within = true ∨ under = false := by
  have k := (DustAndTheTwelveMonths.consequence under).2
  revert k; cases within <;> cases under <;> decide

/-! Gen.3.24 | adam eden | Who is harmed by sorcery?
“A flaming sword, turning every way” is read as sorcery. It harms only one without great merit. -/
theorem sorcery (merit sorcery : Bool) :
    SorceryAndGreatMerit.harmed merit sorcery = true ↔ merit = false ∧ sorcery = true :=
  (SorceryAndGreatMerit.textualCase merit sorcery).2

/-! Gen.3.24 |  | Are the two words the same art?
The two words name two arts, the work of demons and sorcery. -/
theorem arts : SorceryAndGreatMerit.art 1 ≠ SorceryAndGreatMerit.art 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => SorceryAndGreatMerit.consequence.2.2.2⟩

/-! Gen.5.2 Gen.1.27 | adam | Does “male and female” fit “he created him”?
On the view that the side was a face, the verse fits as written. Otherwise it fits only if two were created in thought. -/
theorem thought (twoInThought : Bool) : MaleAndFemaleInThought.fitsVerse false twoInThought = true ↔ twoInThought = true := by
  rw [(MaleAndFemaleInThought.consequence twoInThought).2]

/-! Gen.6.3 Gen.7.23 |  | How many erasures has the generation of the flood?
“He destroyed” and “they were destroyed”: this world and the world to come. -/
theorem erased (b : Nat) : FloodGenerationErasedTwice.erasures 1 b = 2 ↔ b = 1 :=
  ⟨fun h => by unfold FloodGenerationErasedTwice.erasures at h; omega,
   fun h => (FloodGenerationErasedTwice.textualCase 1 b).2 rfl h⟩

/-! Gen.6.3 |  | Whose souls afflict?
“My spirit shall not remain in man for ever.” Those of the flood generation who would be revived. -/
theorem afflict (revived flood : Bool) :
    FloodGenerationErasedTwice.soulsAfflict revived flood = true ↔ revived = true ∧ flood = true :=
  (FloodGenerationErasedTwice.consequence revived flood).2

/-! Gen.6.3 Deu.31.17 | moses | Where is Moses alluded to in the Torah?
“Because he is flesh” (beshagam) has the value of Moses’ name, three hundred and forty-five. The name Moses also sums to it. -/
theorem moshe (m s h : Nat) (h1 : m = 40) (h2 : s = 300) (h3 : h = 5) : m + s + h = 345 ↔ True :=
  ⟨fun _ => trivial, fun _ => (MosesInTheTorah.textualCase m s h).2 h1 h2 h3⟩

/-! Gen.6.3 | moses | Does beshagam sum to the same?
Beth two, shin three hundred, gimel three and mem forty make three hundred and forty-five. -/
theorem beshagam (b s g m : Nat) (h1 : b = 2) (h2 : s = 300) (h3 : g = 3) (h4 : m = 40) : b + s + g + m = 345 ↔ True :=
  ⟨fun _ => trivial, fun _ => (MosesInTheTorah.consequence b s g m).2 h1 h2 h3 h4⟩

/-! Gen.6.5 Job.2.6 | job | How many aspects has the Satan?
“All the thought of their heart was bent upon evil.” Reish Lakish makes the Satan also the evil inclination and the angel of death. As the angel of death he has one aspect more. -/
theorem aspects (inclination : Bool) :
    SatanInclinationAndAngelOfDeath.aspects inclination true = SatanInclinationAndAngelOfDeath.aspects inclination false + 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SatanInclinationAndAngelOfDeath.consequence inclination).2⟩

/-! Gen.6.7 Gen.6.8 | noah | Was Noah under the decree too?
“I will destroy man.” The decree was sealed against Noah too, but he found favour. With the decree sealed, he is saved exactly when he found favour. -/
theorem noah (favour : Bool) : NoahAlsoUnderTheDecree.saved true favour = true ↔ favour = true := by
  rw [(NoahAlsoUnderTheDecree.consequence favour).2]

/-! Gen.6.7 Ezk.7.11 |  | What was to be left of them?
Nothing of them or of their multitude. Nothing is left only if neither remains. -/
theorem nothingLeft (them multitude : Bool) :
    NoahAlsoUnderTheDecree.nothingLeft them multitude = true ↔ them = false ∧ multitude = false := by
  have k := (NoahAlsoUnderTheDecree.textualCase multitude).2
  revert k; cases them <;> cases multitude <;> decide

/-! Gen.6.12 Gen.6.13 |  | For what was the sentence sealed?
“All flesh had corrupted its way.” They transgressed everything, but the sentence was sealed for robbery. -/
theorem robbery (others robbed : Bool) : FloodGenerationSealed.sealed others robbed = true ↔ robbed = true :=
  (FloodGenerationSealed.consequence others robbed).2

/-! Gen.6.12 |  | How many places show the corruption?
Three places are named, one each. -/
theorem places (g t : Nat) (h1 : g = 1) (h2 : t = 1) (b : Nat) : g + t + b = 3 ↔ b = 1 :=
  ⟨fun h => by omega, fun h => (FloodGenerationSealed.textualCase g t b).2 h1 h2 h⟩

/-! Gen.9.7 Gen.9.4 Gen.9.6 | noah | Do these verses forbid anything to Noah’s sons?
“Increase you and multiply.” On the first view, a verse forbids an act it lists. On the other it is a blessing. -/
theorem noahide (firstView listed : Bool) :
    NoahideVersesReadOtherwise.verseForbids firstView listed = true ↔ firstView = true ∧ listed = true :=
  (NoahideVersesReadOtherwise.consequence firstView listed).2

/-! Gen.9.23 | shem japheth noah | Is gentile flesh nakedness?
Sem and Japheth “covered the nakedness of their father.” Noah’s body is called nakedness, so before a naked gentile the Shema is forbidden too. -/
theorem nakedness (isGentile : Bool) : GentileNakednessAndShema.shemaForbidden true isGentile true = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (GentileNakednessAndShema.consequence isGentile).2⟩

/-! Gen.9.23 |  | Where do the narrow and extended rules differ?
They differ only for an exposed person who is not an Israelite. -/
theorem acrossGroups (exposed israelite : Bool) :
    YehudahReadingAcrossGroups.narrow exposed israelite ≠ YehudahReadingAcrossGroups.extendedRule exposed ↔
      exposed = true ∧ israelite = false :=
  (YehudahReadingAcrossGroups.consequence exposed israelite).2

/-! Gen.9.25 | canaan-h3667g noah | Does a slave keep what he acquires?
“Cursed be Chanaan, a servant of servants.” What a slave acquires belongs to his master. -/
theorem slave (isSlave acquired : Bool) :
    GevihaBenPesisaBeforeAlexander.slaveKeeps isSlave acquired = true ↔ isSlave = false ∧ acquired = true := by
  have k := (GevihaBenPesisaBeforeAlexander.textualCase acquired).2
  revert k; cases isSlave <;> cases acquired <;> decide

/-! Gen.9.25 |  | Did the Canaanites use up their three days?
They asked three days, found no answer and fled. Of three days granted, none are left exactly when three are used. -/
theorem threeDays (used : Nat) (h : used ≤ 3) : GevihaBenPesisaBeforeAlexander.daysLeft 3 used = 0 ↔ used = 3 := by
  have k := (GevihaBenPesisaBeforeAlexander.consequence used).2.2
  unfold GevihaBenPesisaBeforeAlexander.daysLeft at *; omega

/-! Gen.11.9 Gen.11.2 Gen.11.4 | babylon | Does the valley defeat the aim of heaven?
“They found a plain.” If the aim was height, building in a valley makes no sense. The objection needs both. -/
theorem valley (aim valley : Bool) :
    ThreeFactionsOfTheTower.westObjection aim valley = true ↔ aim = true ∧ valley = true :=
  (ThreeFactionsOfTheTower.textualCase aim valley).2

/-! Gen.11.9 | babylon | How many factions built the tower?
One to dwell above, one to worship, one to make war, three in all. -/
theorem factions (a b : Nat) (h1 : a = 1) (h2 : b = 1) (c : Nat) : ThreeFactionsOfTheTower.factions a b c = 3 ↔ c = 1 :=
  ⟨fun h => by unfold ThreeFactionsOfTheTower.factions at h; omega,
   fun h => (ThreeFactionsOfTheTower.consequence a b c).2 h1 h2 h⟩

/-! Gen.11.30 Isa.51.1 | sarah | How could Sarai bear?
“Sarai was barren, and had no children.” One born without organs could bear only if they were fashioned for her. -/
theorem womb (fashioned : Bool) : SarahHadNoWomb.couldBear true fashioned = true ↔ fashioned = true := by
  rw [(SarahHadNoWomb.textualCase fashioned).2.1]

/-! Gen.11.30 | sarah | Why does the verse say both?
Barrenness or the lack of a womb would each mean no child. Without a womb there is no child either way. -/
theorem noChild (barren : Bool) : SarahHadNoWomb.noChild barren true = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (SarahHadNoWomb.consequence barren).2.1⟩

/-! Gen.12.2 | abraham isaac israel | How do the three clauses answer the first blessing?
“I will make of thee a great nation, and I will bless thee, and magnify thy name.” Three clauses for three patriarchs. The blessing ends with Abraham alone. -/
theorem threeClauses :
    GodOfAbrahamIsaacAndJacob.patriarchs.length = 3 ↔ GodOfAbrahamIsaacAndJacob.sealsWith «abraham» = true :=
  ⟨fun _ => GodOfAbrahamIsaacAndJacob.consequence.2.1, fun _ => GodOfAbrahamIsaacAndJacob.textualCase.2.1⟩

/-! Gen.12.3 Gen.18.18 Rut.4.13 | ruth | Who are the two good shoots?
“In thee shall all the kindred of the earth be blessed.” Ruth and Naamah the Ammonite are the two, different persons, with no third. -/
theorem shoots : TwoGoodShoots.shoot 0 ≠ TwoGoodShoots.shoot 1 ↔ TwoGoodShoots.shoot 2 = none :=
  ⟨fun _ => TwoGoodShoots.consequence.2.2, fun _ => TwoGoodShoots.consequence.2.1⟩

/-! Gen.12.10 | abraham egypt | When should one stay inside?
“There came a famine … Abram went down into Egypt.” In a plague one shuts the windows. In a famine one leaves. -/
theorem windows (plague famine : Bool) :
    WindowsClosedInThePlague.stayInside plague famine = true ↔ plague = true ∧ famine = false := by
  have k := (WindowsClosedInThePlague.textualCase famine).2
  have k' := (WindowsClosedInThePlague.consequence plague).2
  revert k k'; cases plague <;> cases famine <;> decide

/-! Gen.12.11 Job.31.1 | abraham sarah job | Did Abraham look at his own wife?
“I know that thou art a beautiful woman.” Job did not look at other women; Abraham did not look even at his own. -/
theorem restraint :
    WindowsClosedInThePlague.stayInside false false = false ∧ JobAndAbrahamRestraint.looked «abraham» true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨(WindowsClosedInThePlague.textualCase false).2.2, JobAndAbrahamRestraint.consequence.2.2.2⟩⟩

/-! Gen.12.11 Job.1.1 | job | Did Job return more than he took?
He took a field, improved it and returned it. With an improvement, what he returned exceeds the field. -/
theorem improved (field improvement : Nat) (h : 0 < improvement) : field < field + improvement ↔ True :=
  ⟨fun _ => trivial, fun _ => (JobAndAbrahamRestraint.textualCase field improvement (field + improvement)).2 rfl h⟩

/-! Gen.13.17 Gen.23.16 Exo.6.3 | abraham moses | Did Abraham question the promise?
“Arise and walk through the land … for I will give it to thee.” He later paid four hundred sicles for a grave and did not question. Moses did. -/
theorem abraham : MosesQuestionedAbrahamDidNot.questioned «abraham» = false ↔ True :=
  ⟨fun _ => trivial, fun _ => MosesQuestionedAbrahamDidNot.consequence.2.1⟩

/-! Gen.13.17 |  | Does walking the land acquire it?
For Rabbi Eliezer, walking its length and breadth acquires. The Rabbis require an act of possession. -/
theorem walking (walked eliezer : Bool) :
    WalkingTheLengthAndBreadth.acquires walked false eliezer = true ↔ walked = true ∧ eliezer = true := by
  have k := (WalkingTheLengthAndBreadth.textualCase walked eliezer).2
  revert k; cases walked <;> cases eliezer <;> decide

/-! Gen.16.3 | abraham sarah hagar canaan egypt | Why ten years?
“Ten years after they first dwelt in the land of Chanaan.” Only years in the land count. Twelve years with three abroad count as nine, not yet ten. -/
theorem tenYears :
    TenYearsWithoutChildren.countedYears 12 3 = 9 ↔ TenYearsWithoutChildren.mustTakeAnother 9 true = false :=
  ⟨fun _ => TenYearsWithoutChildren.textualCase.2.2.1, fun _ => TenYearsWithoutChildren.consequence.2.1⟩

/-! Gen.16.5 Gen.13.5 | abraham sarah | Who is punished first for crying to Heaven?
“The Lord judge between me and thee.” Sarai handed the judgment to Heaven when a court on earth was available. -/
theorem judge (handsOver court : Bool) :
    DragWoodAfterTheRich.punishedFirst «rav-hanan» handsOver court = true ↔ handsOver = true ∧ court = true :=
  (DragWoodAfterTheRich.consequence handsOver court).2

/-! Gen.16.5 Gen.13.5 |  | Who asked and who answered?
Rava asked and Rabba bar Mari answered from Lot. -/
theorem askedBy : DragWoodAfterTheRich.askedBy true ≠ DragWoodAfterTheRich.askedBy false ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [DragWoodAfterTheRich.textualCase.2.1, DragWoodAfterTheRich.textualCase.2.2]; decide⟩

/-! Gen.17.7 | abraham | What is the warning to Abraham’s seed?
“To be a God to thee, and to thy seed after thee.” Rav Pappa reads it as a warning that the seed not follow another. -/
theorem lineage :
    AbrahamLineageChallenge.atWords ["אלא", "מעתה", "גבי", "אברהם"] = [4] ↔ AbrahamLineageChallenge.atWords ["דלא", "ליזיל", "זרעך", "בתרה"] = [31] :=
  ⟨fun _ => AbrahamLineageChallenge.analysis.2.2.2, fun _ => AbrahamLineageChallenge.premise.2.2.1⟩

/-! Gen.17.7 |  | Must a remarrying woman wait?
“Thy seed after thee”: to tell the seed of the first from the second. She waits exactly when she may be pregnant. -/
theorem wait (pregnant : Bool) : SeedOfTheFirstAndOfTheSecond.mustWait true pregnant = true ↔ pregnant = true := by
  rw [(SeedOfTheFirstAndOfTheSecond.textualCase pregnant).2]

/-! Gen.17.10 |  | Is a minor fit to sanctify the water?
“All the male kind of you.” Rabbi Yehuda permits a minor. -/
theorem minor (m : Bool) : HermaphroditeAndTheRedHeifer.fitToSanctify «rabbi-yehudah-b-ilai» m = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (HermaphroditeAndTheRedHeifer.textualCase m).2⟩

/-! Gen.17.10 |  | Is the hermaphrodite excluded?
Rav Naḥman bar Yitzḥak shows it from the Mishnah when Rabbi Yehuda excludes the hermaphrodite from the male kind. -/
theorem hermaphrodite (excluded : Bool) :
    HermaphroditeAndTheRedHeifer.shownFromMishna «rav-nahman-b-yitzhak» excluded = true ↔ excluded = true :=
  (HermaphroditeAndTheRedHeifer.consequence excluded).2

/-! Gen.17.14 Jos.7.11 |  | Did Achan break the covenant of circumcision?
“He hath broken my covenant.” The word covenant stands in both verses, and the inference needs both. -/
theorem achan (first second : Bool) : AchanAndTheCovenant.sharedTerm first second = true ↔ first = true ∧ second = true :=
  (AchanAndTheCovenant.textualCase first second).2

/-! Gen.17.14 Gen.21.12 |  | Who is obliged to circumcise?
Through the full line of Isaac, or from Keturah. Ishmael and Esau are excluded. -/
theorem keturah (isaac keturah : Bool) :
    IshmaelEsauAndKeturah.obliged isaac keturah = true ↔ isaac = true ∨ keturah = true := by
  have k := (IshmaelEsauAndKeturah.textualCase keturah).2
  have k' := (IshmaelEsauAndKeturah.consequence isaac).2
  revert k k'; cases isaac <;> cases keturah <;> decide

/-! Gen.17.14 |  | Where is circumcision performed?
“The flesh of his foreskin.” From the verse itself, at the place that shows male from female. -/
theorem place (fruit : Bool) : WhereCircumcisionIsPerformed.validPlace fruit true false = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (WhereCircumcisionIsPerformed.consequence fruit).2⟩

/-! Gen.17.15 Gen.12.1 | abraham sarah | How many things tear up a decree?
“Sarai thy wife thou shalt not call Sarai, but Sara.” A change of name is one of four, and some add a change of place, making five. -/
theorem tearing : FourThingsTearUpTheDecree.tearing false = 4 ↔ FourThingsTearUpTheDecree.tearing true = 5 :=
  ⟨fun _ => FourThingsTearUpTheDecree.textualCase.2.2, fun _ => FourThingsTearUpTheDecree.textualCase.2.1⟩

end Bible.GenesisBeginningsAgreements

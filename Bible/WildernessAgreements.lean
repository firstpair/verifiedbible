import VerifiedTalmud.EldersInEveryAge
import VerifiedTalmud.JudgesLikeYou
import VerifiedTalmud.JudgesSimilarToMoses
import VerifiedTalmud.PharaohAstrologersWater
import VerifiedTalmud.MannaOfJoshuaAgainstAllIsrael
import VerifiedTalmud.YoseSolitaryStudyVerses
import VerifiedTalmud.SpiesNamedForTheirDeeds
import VerifiedTalmud.AhimanBuiltAnat
import VerifiedTalmud.SlanderNeedsTruthAtTheStart
import VerifiedTalmud.CalebQuietsThePeople

import VerifiedTalmud.OliveAndTheSpiesWords
import VerifiedTalmud.SpiesDiedForTheReport
import VerifiedTalmud.TwoWeepings
import VerifiedTalmud.WeepingForGenerations
import VerifiedTalmud.MosesGaveMeLife
import VerifiedTalmud.ForgottenDaysCountTheYear
import VerifiedTalmud.SpiesShareAndTheEye
import VerifiedTalmud.FringesMadeByOthers
import VerifiedTalmud.LibationsByKindNotAge
import VerifiedTalmud.MatzaMustBeYours

import VerifiedTalmud.BrideWithBeautifulEyes
import VerifiedTalmud.ExtraVerseForTheCommunalBull
import VerifiedTalmud.PriestWhoSprinkledInError
import VerifiedTalmud.WhyNotHikkaretTikkaret
import VerifiedTalmud.WoodGathererIdentified
import VerifiedTalmud.YehudaAndTheBorrowedCloak
import VerifiedTalmud.OathBetweenThemBoth
import VerifiedTalmud.GehennaCreatedBeforeTheWorld
import VerifiedTalmud.CainAndTheMouthOfTheEarth
import VerifiedTalmud.ThreeEntrancesInEruvin

import VerifiedTalmud.NonPriestDiesByHeaven
import VerifiedTalmud.MyTerumotPluralOrSingular
import VerifiedTalmud.TerumaFromAnotherKindAbaye
import VerifiedTalmud.PriestsDedicationsInTheOwnersHouse
import VerifiedTalmud.FirstbornLikeItsMother
import VerifiedTalmud.HoshayaAndTheAlternativeGroundsForLiability
import VerifiedTalmud.BlemishedFirstbornFleshToThePriest
import VerifiedTalmud.LevitesCalledPriestsAndTitheAnywhere
import VerifiedTalmud.TenTakenAtOnceAsTithe
import VerifiedTalmud.InferiorTerumahAndFiveWomen

namespace Bible.WildernessAgreements
open Talmud Talmud.Catalog

/-! Num.11.16 Exo.3.16 Gen.15.2 Gen.24.1 Gen.24.2 Gen.27.1 Gen.48.10 | moses abraham isaac israel eliezer-h0461g | Who are the elders named in the passage?
Moses gathers seventy of “the ancients of Israel.” The Talmud traces elders through every age and names Abraham, Isaac, Jacob and Eliezer. A person counts as a named elder exactly when he is one of these four. -/
theorem elders (p : Person) :
    EldersInEveryAge.elder p = true ↔ p = «abraham» ∨ p = «isaac» ∨ p = «jacob» ∨ p = «eliezer» := by
  have k := EldersInEveryAge.consequence.2
  simp [EldersInEveryAge.elder, or_assoc]

/-! Num.11.16 Num.11.17 | moses | When is the court liable for an erroneous ruling?
The elders “stand there with thee” and “bear with thee the burden.” “With you” means judges like you. The court is liable only when all its judges are fit and it ruled in error. -/
theorem judges (allFit ruledInError : Bool) :
    JudgesLikeYou.liable allFit ruledInError = true ↔ allFit = true ∧ ruledInError = true := by
  have k := (JudgesLikeYou.textualCase ruledInError).2
  revert k; cases allFit <;> cases ruledInError <;> decide

/-! Num.11.16 | moses | Must the judges be free of blemish like Moses?
“With thee” requires judges similar to Moses. A judge resembling Moses is unblemished exactly when Moses himself is. -/
theorem likeMoses (similar mosesBlemished : Bool) :
    JudgesSimilarToMoses.unblemished similar mosesBlemished = true ↔ similar = true ∧ mosesBlemished = false :=
  (JudgesSimilarToMoses.textualCase similar mosesBlemished).2

/-! Num.11.21 | moses | How many footmen does Moses count?
Moses says “there are six hundred thousand footmen of this people.” Multiplying out six, a hundred and a thousand gives six hundred thousand. -/
theorem footmen (n : Nat) : n = 6 * 100 * 1000 ↔ n = 600000 :=
  ⟨(PharaohAstrologersWater.consequence n).2, fun h => by omega⟩

/-! Num.11.21 Num.20.13 Exo.1.22 | moses | What did Pharaoh’s astrologers foresee?
They saw only that water would be involved. That could be the river decree or the Water of contradiction, Meribah. The prediction is fulfilled by either. -/
theorem astrologers (river meribah : Bool) :
    PharaohAstrologersWater.byWater river meribah = true ↔ river = true ∨ meribah = true := by
  have k := (PharaohAstrologersWater.textualCase river meribah).2
  revert k; cases river <;> cases meribah <;> decide

/-! Num.12.3 Num.27.18 | moses joshua | When does one man’s share equal everyone else’s?
Moses was meek above all men, and Josue “a man in whom is the Spirit.” Joshua alone received manna equal to the rest of Israel. A share equals the whole of the others exactly for Joshua, or when the rest amount to one. -/
theorem manna (isJoshua : Bool) (others : Nat) :
    MannaOfJoshuaAgainstAllIsrael.share isJoshua others = others ↔ isJoshua = true ∨ others = 1 := by
  cases isJoshua
  · rw [(MannaOfJoshuaAgainstAllIsrael.textualCase others).2.2]
    exact ⟨fun h => .inr h.symm, fun h => h.elim (fun e => nomatch e) Eq.symm⟩
  · rw [(MannaOfJoshuaAgainstAllIsrael.textualCase others).2.1]
    exact ⟨fun _ => .inl rfl, fun _ => rfl⟩

/-! Num.12.11 Jer.50.36 | aaron moses | Where do the two verb forms for folly occur?
Aaron confesses the sin “which we have foolishly committed,” and Jeremias says the diviners “shall be foolish.” The passage contains the formula twice, the first ending at word 28. -/
theorem folly : YoseSolitaryStudyVerses.hits.length = 2 ↔ YoseSolitaryStudyVerses.hits.headD 0 + 3 = 28 :=
  ⟨fun _ => YoseSolitaryStudyVerses.textualCase.2.2.1, fun _ => YoseSolitaryStudyVerses.textualCase.2.1⟩

/-! Num.13.5 Num.13.14 | sethur | How many of the spies’ names are interpreted?
Sthur the son of Michael is interpreted as named for his deed. Adding one more name leaves ten of the twelve uninterpreted exactly when one name is added. -/
theorem names (added : Nat) : 12 - SpiesNamedForTheirDeeds.interpreted 1 added = 10 ↔ added = 1 := by
  have k := SpiesNamedForTheirDeeds.consequence.2
  unfold SpiesNamedForTheirDeeds.interpreted at *
  omega

/-! Num.13.23 Gen.10.6 | ahiman hebron canaan ham | Can Hebron have been built before Tanis for a younger son?
Hebron “was built seven years before Tanis.” Genesis lists Chanaan after Mesram, so Chanaan is the younger. The literal reading holds only if no father built first for his younger son. -/
theorem hebron (builtForYoungerFirst : Bool) :
    AhimanBuiltAnat.literalReadingHolds true builtForYoungerFirst = true ↔ builtForYoungerFirst = false :=
  (AhimanBuiltAnat.consequence builtForYoungerFirst).2

/-! Num.13.28 Num.13.31 Num.13.32 | caleb | Why do the spies begin with milk and honey?
The report opens with something true and then turns; Caleb answers it before the others speak ill of the land. Slander endures only when a true opening precedes the falsehood. -/
theorem slander (truthAtStart : Bool) :
    SlanderNeedsTruthAtTheStart.slanderEndures truthAtStart true = true ↔ truthAtStart = true :=
  (SlanderNeedsTruthAtTheStart.consequence truthAtStart).2

/-! Num.13.26 Num.13.28 |  | Did the spies set out with evil counsel?
The verse likens their going to their coming. They returned with evil counsel, so they went with it exactly when both premises hold. -/
theorem counsel (cameWithEvilPlan likened : Bool) :
    SlanderNeedsTruthAtTheStart.wentWithEvilPlan cameWithEvilPlan likened = true ↔ cameWithEvilPlan = true ∧ likened = true :=
  (SlanderNeedsTruthAtTheStart.textualCase cameWithEvilPlan likened).2

/-! Num.13.31 | caleb moses | Why were the people silent when Caleb spoke?
Caleb rose “to still the murmuring of the people that rose against Moses.” They fell silent because they expected him to disparage Moses. -/
theorem caleb (expectDisparagement : Bool) :
    CalebQuietsThePeople.silent expectDisparagement = true ↔ expectDisparagement = true :=
  (CalebQuietsThePeople.textualCase expectDisparagement).2

/-! Num.13.32 Jer.11.16 |  | Whom do the spies say the people are stronger than?
Douay has “they are stronger than we.” The Hebrew can be read as “stronger than He,” which makes the report a boast against God. -/
theorem strongerThan (thanUs thanHim : Bool) :
    OliveAndTheSpiesWords.spiesBoast thanUs thanHim = true ↔ thanUs = false ∧ thanHim = true :=
  (OliveAndTheSpiesWords.consequence thanUs thanHim).2

/-! Num.13.32 Jer.11.16 |  | Why is Israel called an olive tree?
Jeremias calls the people “a plentiful olive tree.” The heavenly voice answers that the olive’s best comes at its end. The remedy is shown exactly when the voice answers and the end is good. -/
theorem olive (voiceAnswered endIsGood : Bool) :
    OliveAndTheSpiesWords.remedyShown voiceAnswered endIsGood = true ↔ voiceAnswered = true ∧ endIsGood = true :=
  (OliveAndTheSpiesWords.textualCase voiceAnswered endIsGood).2

/-! Num.13.32 Num.14.36 Num.14.37 |  | Was the spies’ sentence sealed by their slander?
Rabba cites the verse that ties their death to the report of the land. With that verse, the sentence turns on the slander alone. -/
theorem report (slander blasphemy : Bool) :
    SpiesDiedForTheReport.sealedBy slander blasphemy true = true ↔ slander = true := by
  have k := (SpiesDiedForTheReport.consequence blasphemy).2
  revert k; cases slander <;> cases blasphemy <;> decide

/-! Num.14.1 |  | Why does the verse speak of weeping twice?
“The whole multitude crying wept that night.” Counting one for each verb form gives two. Given one, the total reaches two exactly when the other is one. -/
theorem weepings (second : Nat) : 1 + second = 2 ↔ second = 1 :=
  ⟨fun h => by omega, fun h => (TwoWeepings.textualCase 1 second).2 rfl h⟩

/-! Num.14.1 |  | Why is weeping fixed for that night?
They wept that night for nothing. Weeping was fixed for all generations exactly because it was in vain and on that day. -/
theorem forGenerations (inVain thatDay : Bool) :
    WeepingForGenerations.weepingFixed inVain thatDay = true ↔ inVain = true ∧ thatDay = true :=
  (WeepingForGenerations.consequence inVain thatDay).2

/-! Num.14.20 Num.14.21 | moses | What brought the pardon?
“I have forgiven according to thy word.” Forgiveness follows when Moses pleaded and his words pleased God. -/
theorem forgiven (pleaded pleased : Bool) :
    MosesGaveMeLife.forgiven pleaded pleased = true ↔ pleaded = true ∧ pleased = true :=
  (MosesGaveMeLife.textualCase pleaded pleased).2

/-! Num.14.34 |  | When does a year count for nothing?
“Year shall be counted for a day.” One who sins even one day in a year is reckoned as if he sinned the whole year. The year counts for nothing only if no day was sinned or the year itself is empty. -/
theorem yearForDay (days sinned : Nat) :
    ForgottenDaysCountTheYear.countedDays days sinned = 0 ↔ sinned = 0 ∨ days = 0 := by
  cases sinned with
  | zero => simp [ForgottenDaysCountTheYear.countedDays]
  | succ n => rw [(ForgottenDaysCountTheYear.textualCase days n).2]; simp

/-! Num.14.38 Num.26.65 | joshua caleb | How many shares did the spies take?
Of the twelve who viewed the land, Josue and Caleb lived. The ten shares taken correspond exactly to two survivors. -/
theorem shares (survivors : Nat) : SpiesShareAndTheEye.sharesTaken 12 survivors = 10 ↔ survivors = 2 := by
  have k := SpiesShareAndTheEye.consequence.2
  unfold SpiesShareAndTheEye.sharesTaken at *
  omega

/-! Num.15.2 Num.15.38 |  | Does the maker of the fringes matter?
The children of Israel are told to make fringes for themselves. On the version reported here, fringes made by a gentile are fit. The maker does not affect fitness. -/
theorem fringes (gentile : Bool) : FringesMadeByOthers.fitMaker gentile = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (FringesMadeByOthers.consequence gentile).2⟩

/-! Num.15.5 Num.15.9 Num.15.11 |  | Does the wine libation depend on the animal’s age?
A lamb has a fourth of a hin, a ram a third and an ox a half. Measured in log, a sheep’s libation equals the ram’s exactly from the second year on. -/
theorem libations (age : Nat) :
    LibationsByKindNotAge.wineLogs 1 age = LibationsByKindNotAge.wineLogs 1 2 ↔ 2 ≤ age := by
  have k := LibationsByKindNotAge.consequence.2
  unfold LibationsByKindNotAge.wineLogs at *
  split <;> simp_all <;> omega

/-! Num.15.19 Num.15.20 |  | Must the matza be one’s own?
The firstfruits of the dough are separated from “your” bread. As dough for ḥalla must be yours, so must matza. -/
theorem yours (own : Bool) : MatzaMustBeYours.fulfils own = true ↔ own = true :=
  (MatzaMustBeYours.textualCase own).2

/-! Num.15.20 Deu.14.23 |  | Is dough of second tithe exempt from ḥalla?
On the exempting view second tithe is not “your” dough. Ḥalla is not due exactly for second tithe on that view. -/
theorem secondTithe (secondTithe exemptingView : Bool) :
    MatzaMustBeYours.hallahDue secondTithe exemptingView = false ↔ secondTithe = true ∧ exemptingView = true := by
  have k := (MatzaMustBeYours.consequence exemptingView).2
  revert k; cases secondTithe <;> cases exemptingView <;> decide

/-! Num.15.24 |  | When must the whole people be examined?
The Hebrew speaks of an error hidden “from the eyes of the congregation,” the leaders. A bride is examined exactly when her eyes are not beautiful. -/
theorem eyes (isBride eyesBeautiful : Bool) :
    BrideWithBeautifulEyes.needsExamination isBride eyesBeautiful = true ↔ isBride = true ∧ eyesBeautiful = false := by
  have k := (BrideWithBeautifulEyes.consequence eyesBeautiful).2
  revert k; cases isBride <;> cases eyesBeautiful <;> decide

/-! Num.15.24 Num.15.25 |  | May a law learned by juxtaposition teach onward?
A matter learned by juxtaposition cannot teach further unless a verse writes the law into it directly. The communal bull has such a verse. -/
theorem teachOnward (hekeshSource extraVerse : Bool) :
    ExtraVerseForTheCommunalBull.mayTeachOnward hekeshSource extraVerse = true ↔ (hekeshSource = true → extraVerse = true) := by
  have k := (ExtraVerseForTheCommunalBull.textualCase hekeshSource).2
  have k' := (ExtraVerseForTheCommunalBull.consequence hekeshSource).2
  revert k k'; cases hekeshSource <;> cases extraVerse <;> decide

/-! Num.15.28 |  | Is an offering sprinkled in error pleasing?
Douay says “he sinned ignorantly before the Lord.” Rav Naḥman holds the inadvertent offering pleasing and Rav Sheshet does not. It is pleasing exactly when inadvertent and Rav Sheshet’s view is not followed. -/
theorem sprinkled (inadvertent sheshetView : Bool) :
    PriestWhoSprinkledInError.pleasing inadvertent sheshetView = true ↔ inadvertent = true ∧ sheshetView = false := by
  have k := (PriestWhoSprinkledInError.textualCase sheshetView).2
  revert k; cases inadvertent <;> cases sheshetView <;> decide

/-! Num.15.28 Num.15.30 |  | Which service bars the priest on Rav Sheshet’s reading?
He reads stumbling as inadvertent and iniquity as deliberate. Either kind of service bars the priest. -/
theorem barred (inadvertent deliberate : Bool) :
    PriestWhoSprinkledInError.barred inadvertent deliberate = true ↔ inadvertent = true ∨ deliberate = true := by
  have k := (PriestWhoSprinkledInError.consequence deliberate inadvertent).2
  revert k; cases inadvertent <;> cases deliberate <;> decide

/-! Num.15.31 |  | Is iniquity borne after excision?
Douay says “he shall be destroyed, and shall bear his iniquity.” If iniquity remains after excision here, it is borne in the world to come. -/
theorem iniquity (excisedHere iniquityRemains : Bool) :
    WhyNotHikkaretTikkaret.worldToCome excisedHere iniquityRemains = true ↔ excisedHere = true ∧ iniquityRemains = true := by
  have k := (WhyNotHikkaretTikkaret.textualCase excisedHere).2
  revert k; cases excisedHere <;> cases iniquityRemains <;> decide

/-! Num.15.31 |  | Does the doubled verb prove two excisions?
Abaye notes that the reply “the Torah speaks in human language” would defeat a proof from a doubled verb. The proof stands exactly when the verb is doubled and that reply is not accepted. -/
theorem doubled (doubleVerb humanLanguage : Bool) :
    WhyNotHikkaretTikkaret.provesTwo doubleVerb humanLanguage = true ↔ doubleVerb = true ∧ humanLanguage = false := by
  have k := (WhyNotHikkaretTikkaret.consequence humanLanguage).2
  revert k; cases doubleVerb <;> cases humanLanguage <;> decide

/-! Num.15.32 Num.27.3 | zelophehad | Was the wood gatherer the father of the daughters?
The gatherer was found “in the wilderness,” and Salphaad “died in the desert … in his own sin.” The identification rests on the shared word appearing in both passages. -/
theorem woodGatherer (wordHere wordThere : Bool) :
    WoodGathererIdentified.sameMan wordHere wordThere = true ↔ wordHere = true ∧ wordThere = true :=
  (WoodGathererIdentified.textualCase wordHere wordThere).2

/-! Num.15.38 |  | Until which day is a borrowed cloak exempt from fringes?
The command is to make fringes for “their garments.” Rav Yehuda exempts a borrowed cloak for thirty days. The last exempt day whose successor is not exempt is the thirtieth. -/
theorem cloak (day : Nat) :
    (YehudaAndTheBorrowedCloak.exemptDay day ∧ ¬ YehudaAndTheBorrowedCloak.exemptDay (day + 1)) ↔ day = 30 :=
  (YehudaAndTheBorrowedCloak.textualCase day).2

/-! Num.16.26 Exo.22.11 | moses | On whom does a false oath fall?
Moses tells the people to depart from the tents of the wicked. Exodus places “an oath between them.” The punishment avoids neither the one who swore nor the one who administered it. -/
theorem oath (swore administered : Bool) :
    OathBetweenThemBoth.punishedForFalseOath swore administered = false ↔ swore = false ∧ administered = false :=
  (OathBetweenThemBoth.textualCase swore administered).2.2

/-! Num.16.29 Num.16.30 | korah | Did the mouth of the earth need to be created for Core?
Moses says “if the Lord do a new thing, and the earth opening her mouth swallow them.” Gehenna is among things created before the world. Something must be created now exactly when it is needed and does not already exist. -/
theorem newThing (alreadyCreated needed : Bool) :
    GehennaCreatedBeforeTheWorld.mustBeCreatedNow alreadyCreated needed = true ↔ needed = true ∧ alreadyCreated = false := by
  have k := (GehennaCreatedBeforeTheWorld.textualCase alreadyCreated).2
  revert k; cases alreadyCreated <;> cases needed <;> decide

/-! Num.16.32 Gen.4.11 | cain abel korah | Why did the earth open its mouth again?
The earth opened her mouth for Abel’s blood and again for Core’s company. It opened again for harm and not for good. -/
theorem mouth (forHarm forGood : Bool) :
    CainAndTheMouthOfTheEarth.openedAgain forHarm forGood = true ↔ forHarm = true ∧ forGood = false :=
  (CainAndTheMouthOfTheEarth.consequence forHarm forGood).2

/-! Num.16.33 | korah | How many entrances does Gehenna have?
Core’s company “went down alive into hell” in the wilderness. Rabbi Yirmeya lists entrances in the wilderness, the sea and Jerusalem. Each region has one entrance exactly when the three total three and each is represented. -/
theorem entrances (desert sea city : Nat) :
    ThreeEntrancesInEruvin.entrances desert sea city ↔ desert + sea + city = 3 ∧ 0 < desert ∧ 0 < sea ∧ 0 < city := by
  constructor
  · intro h
    have total := (ThreeEntrancesInEruvin.textualCase desert sea city).2 h
    unfold ThreeEntrancesInEruvin.entrances at h
    omega
  · intro ⟨t, d, s, c⟩
    exact (ThreeEntrancesInEruvin.consequence desert sea city).2 t d s c

/-! Num.17.13 Num.18.7 | aaron | How does a non-priest who serves die?
“Whosoever approacheth … he dieth,” and “if any stranger shall approach, he shall be slain.” The verbal analogy fixes the death as by Heaven when a non-priest served. -/
theorem stranger (nonPriestServed analogy : Bool) :
    NonPriestDiesByHeaven.deathByHeaven nonPriestServed analogy = true ↔ nonPriestServed = true ∧ analogy = true :=
  (NonPriestDiesByHeaven.consequence nonPriestServed analogy).2

/-! Num.18.8 | aaron | Which teruma must be guarded?
The Lord gives Aaron “the charge of my firstfruits.” Read in the plural, the verse covers pure teruma and teruma in doubt. Teruma is guarded when it is pure or the plural reading is followed. -/
theorem guarded (readPlural pure : Bool) :
    MyTerumotPluralOrSingular.guarded readPlural pure = true ↔ readPlural = true ∨ pure = true := by
  have k := (MyTerumotPluralOrSingular.consequence pure).2
  revert k; cases readPlural <;> cases pure <;> decide

/-! Num.18.12 |  | Is teruma from another kind valid?
“All the best of the oil, and of the wine, and of the corn” gives a first part for each kind. Teruma is valid only when separated from the same kind. -/
theorem sameKind (sameKind separated : Bool) :
    TerumaFromAnotherKindAbaye.validTeruma sameKind separated = true ↔ separated = true ∧ sameKind = true := by
  have k := (TerumaFromAnotherKindAbaye.textualCase separated).2
  revert k; cases sameKind <;> cases separated <;> decide

/-! Num.18.12 |  | Does a transgression take effect on Abaye’s view?
Abaye holds that a forbidden act takes effect, unless a verse is repeated to exclude it. -/
theorem effective (abayeView repeated : Bool) :
    TerumaFromAnotherKindAbaye.transgressionEffective abayeView repeated = true ↔ abayeView = true ∧ repeated = false := by
  have k := (TerumaFromAnotherKindAbaye.consequence repeated).2
  revert k; cases abayeView <;> cases repeated <;> decide

/-! Num.18.14 Lev.27.28 | aaron | Can a dedication for the priests be redeemed?
“Every thing … by vow, shall be thine.” Dedications for priests have no redemption. Property is redeemable when consecrated and not dedicated to the priests. -/
theorem priestsDedication (priestsCherem consecrated : Bool) :
    PriestsDedicationsInTheOwnersHouse.redeemable priestsCherem consecrated = true ↔ consecrated = true ∧ priestsCherem = false := by
  have k := (PriestsDedicationsInTheOwnersHouse.textualCase consecrated).2
  revert k; cases priestsCherem <;> cases consecrated <;> decide

/-! Num.18.14 |  | When is a dedication for priests treated as consecrated?
While still in the owner’s house it is like consecrated property, and once given to the priest it is like ordinary property. -/
theorem ownersHouse (priestsCherem givenToPriest : Bool) :
    PriestsDedicationsInTheOwnersHouse.treatedAsConsecrated priestsCherem givenToPriest = true ↔ priestsCherem = true ∧ givenToPriest = false := by
  have k := (PriestsDedicationsInTheOwnersHouse.consequence givenToPriest).2
  revert k; cases priestsCherem <;> cases givenToPriest <;> decide

/-! Num.18.17 |  | Is a lamb born to a goat a firstborn?
The verse names “the firstling of a cow and of a sheep and of a goat.” “But” limits the rule. An offspring of another kind is a firstborn exactly when it has some of its mother’s signs. -/
theorem likeMother (someSigns : Bool) :
    FirstbornLikeItsMother.firstbornHoly 2 3 someSigns = true ↔ someSigns = true :=
  (FirstbornLikeItsMother.consequence someSigns).2

/-! Num.18.17 Job.31.20 |  | When does counting the father change the match of kinds?
Counting paternal descent changes the result exactly when only the father accounts for the kind, as with a ewe and a buck. -/
theorem father (maternal paternal : Bool) :
    HoshayaAndTheAlternativeGroundsForLiability.matchKind true maternal paternal ≠ HoshayaAndTheAlternativeGroundsForLiability.matchKind false maternal paternal ↔
      maternal = false ∧ paternal = true :=
  (HoshayaAndTheAlternativeGroundsForLiability.textualCase maternal paternal).2

/-! Num.18.17 Num.18.18 | aaron | Does the plural “their blood” cover the blemished firstborn?
On Rabbi Yose’s view the plural covers three offerings. Since owners eat the tithe and the Paschal offering, the verse teaches about the blemished firstborn. Both premises are needed. -/
theorem blemished (yoseView ownersEat : Bool) :
    BlemishedFirstbornFleshToThePriest.verseCoversBlemished yoseView ownersEat = true ↔ yoseView = true ∧ ownersEat = true := by
  have k := (BlemishedFirstbornFleshToThePriest.consequence ownersEat).2
  revert k; cases yoseView <;> cases ownersEat <;> decide

/-! Num.18.26 Ezk.44.15 |  | May a priest receive the first tithe?
Ezechiel speaks of “the priests, and Levites, the sons of Sadoc.” In twenty-four places priests are called Levites. A Levite or one called a Levite may receive. -/
theorem levites (levite calledLevite : Bool) :
    LevitesCalledPriestsAndTitheAnywhere.mayReceive levite calledLevite = true ↔ levite = true ∨ calledLevite = true := by
  have k := (LevitesCalledPriestsAndTitheAnywhere.textualCase calledLevite).2
  revert k; cases levite <;> cases calledLevite <;> decide

/-! Num.18.31 |  | Does Rabbi Akiva give the tithe to a priest?
“You shall eat them in all your places.” A priest may not eat in a cemetery, so on Rabbi Akiva’s view the tithe goes to one who can eat anywhere and is not a priest. -/
theorem anywhere (eatsAnywhere priest : Bool) :
    LevitesCalledPriestsAndTitheAnywhere.akivaGives eatsAnywhere priest = true ↔ eatsAnywhere = true ∧ priest = false := by
  have k := (LevitesCalledPriestsAndTitheAnywhere.consequence eatsAnywhere).2
  revert k; cases eatsAnywhere <;> cases priest <;> decide

/-! Num.18.26 Num.18.27 |  | Can ten animals be taken at once as tithe?
The tithe of the tithe “may be reckoned to you as an oblation of firstfruits.” The anonymous baraita requires each tithe animal to be counted tenth. Without Rabbi Yose’s view, one is tithe exactly when taken alone. -/
theorem atOnce (taken : Nat) : TenTakenAtOnceAsTithe.isTithe false taken = true ↔ taken = 1 := by
  have k := TenTakenAtOnceAsTithe.textualCase.2
  simp [TenTakenAtOnceAsTithe.isTithe]

/-! Num.18.29 Num.18.32 |  | Is inferior produce set aside for superior valid?
Douay warns against “reserving the choicest and fat things to yourselves.” Bearing sin for it implies the separation took effect. Inferior and superior produce are equally valid. -/
theorem inferior : InferiorTerumahAndFiveWomen.valid true = InferiorTerumahAndFiveWomen.valid false ↔ True :=
  ⟨fun _ => trivial, fun _ => (InferiorTerumahAndFiveWomen.textualCase true).2⟩

end Bible.WildernessAgreements

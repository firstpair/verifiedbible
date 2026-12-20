import VerifiedTalmud.KingWhoActedAsIfHeKnewNotJoseph
import VerifiedTalmud.NewKingOrNewDecrees
import VerifiedTalmud.BrickOnPharaohsNeck
import VerifiedTalmud.JudgedByWaterOnOneNation
import VerifiedTalmud.BirthstoolSignsForTheMidwives
import VerifiedTalmud.MidwifeHousesUnordered
import VerifiedTalmud.SlapAndRaisedHand
import VerifiedTalmud.AhaExodusRedistribution
import VerifiedTalmud.KnotOfTefillinShown
import VerifiedTalmud.MosesThreeAppeals

import VerifiedTalmud.AaronPriestLevite
import VerifiedTalmud.HearingTheNameInVain
import VerifiedTalmud.RidingAndSittingInCleanSpeech
import VerifiedTalmud.MosesQuestionedAbrahamDidNot
import VerifiedTalmud.PatriarchsDidNotQuestion
import VerifiedTalmud.AmramMarriedHisPaternalAunt
import VerifiedTalmud.AaronsStaffSwallowedTheirStaffs
import VerifiedTalmud.HowTheCampWasStruck
import VerifiedTalmud.CelebrateOrSacrifice
import VerifiedTalmud.OfferingsBeforeSinaiFromGentiles

import VerifiedTalmud.PleaseInTheEarsOfThePeople
import VerifiedTalmud.ShushanGateAndTheFearOfKingship
import VerifiedTalmud.MosesOnTheNewMoonOfNisan
import VerifiedTalmud.NewYearForShekelsFromNisan
import VerifiedTalmud.RavaReconcilesRabbahBarShmuel
import VerifiedTalmud.PaschalLambOfEgyptAndOfGenerations
import VerifiedTalmud.TwoVersesForAgencyInOfferings
import VerifiedTalmud.ChildDiscernsPebbleNut
import VerifiedTalmud.BlemishAfterReceivingBlood
import VerifiedTalmud.HizkiyahSecondMorning

import VerifiedTalmud.EclipseOmens
import VerifiedTalmud.MidnightAnalogy
import VerifiedTalmud.FacilitatingActsOnFestival
import VerifiedTalmud.ThreeSourcesForFestivalOfferings
import VerifiedTalmud.LukewarmKneadingFromItShallBe
import VerifiedTalmud.DestroyerDoesNotDistinguish
import VerifiedTalmud.PaschalNameInAndOutOfTime
import VerifiedTalmud.GevihaAndTheEgyptiansClaim
import VerifiedTalmud.AkivaTefillinAndTheSign
import VerifiedTalmud.FourPassagesOnOneHide

import VerifiedTalmud.SagesOfPafunya

namespace Bible.ExodusEgyptAgreements
open Talmud Talmud.Catalog

/-! Exo.1.8 | joseph egypt | Did a new king arise, or the same king with new decrees?
“There arose a new king over Egypt, that knew not Joseph.” If it was the same king, “knew not Joseph” holds only if his decrees were new. A new king simply did not know him. -/
theorem knewNot (sameKing newDecrees : Bool) :
    KingWhoActedAsIfHeKnewNotJoseph.knewNotJoseph sameKing newDecrees = true ↔ (sameKing = true → newDecrees = true) := by
  have k := (KingWhoActedAsIfHeKnewNotJoseph.textualCase newDecrees).2
  revert k; cases sameKing <;> cases newDecrees <;> decide

/-! Exo.1.8 Exo.1.9 Exo.8.4 | pharaoh-h6547i pharaoh | Which of the two sages read “new” literally?
One sage reads a new king, the other new decrees. The readings fit the dispute exactly when one reads literally and the other does not. -/
theorem newKing (a b : Bool) :
    NewKingOrNewDecrees.fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true) :=
  (NewKingOrNewDecrees.textualCase a b).2

/-! Exo.1.9 Exo.8.4 | pharaoh-h6547i pharaoh | Is the punishment measure for measure?
He spoke first to his people, and the frogs come first “to thee and to thy people.” The measure fits exactly when the order of advice and the order of striking agree. -/
theorem measure (advisedFirst struckFirst : Bool) :
    NewKingOrNewDecrees.measure advisedFirst struckFirst = true ↔ advisedFirst = struckFirst :=
  (NewKingOrNewDecrees.consequence advisedFirst struckFirst).2

/-! Exo.1.10 Exo.1.11 | pharaoh-h6547i pithom raamses | Whose curse is “depart out of the land”?
Pharao says, “lest they … depart out of the land.” Rabbi Abba bar Kahana reads it as a curse on Egypt itself, hung on another. A deflected curse needs both the self-curse and its transfer. -/
theorem deflected (cursesSelf hangsOnOther : Bool) :
    BrickOnPharaohsNeck.curseDeflected cursesSelf hangsOnOther = true ↔ cursesSelf = true ∧ hangsOnOther = true :=
  (BrickOnPharaohsNeck.textualCase cursesSelf hangsOnOther).2

/-! Exo.1.11 | pharaoh-h6547i | Why could no Israelite plead that he was delicate?
Masters of the works set them to build. Pharao himself wore the brick mould, so the plea was refused when both held. -/
theorem brick (claimsDelicate pharaohWorked : Bool) :
    BrickOnPharaohsNeck.excuseRefused claimsDelicate pharaohWorked = true ↔ claimsDelicate = true ∧ pharaohWorked = true :=
  (BrickOnPharaohsNeck.consequence claimsDelicate pharaohWorked).2

/-! Exo.1.10 Exo.1.22 Gen.9.11 | pharaoh-h6547i egypt nile | Why did Pharao choose water?
“Come, let us wisely oppress them.” God judges with fire and the sword, so those were ruled out. He swore not to flood the world, but Egypt reasoned he might still bring water on one nation. A flood is possible only for one nation and not the whole world. -/
theorem water (wholeWorld oneNation : Bool) :
    JudgedByWaterOnOneNation.floodPossible wholeWorld oneNation = true ↔ wholeWorld = false ∧ oneNation = true := by
  have k := (JudgedByWaterOnOneNation.consequence oneNation).2
  revert k; cases wholeWorld <;> cases oneNation <;> decide

/-! Exo.1.10 |  | Which means did Egypt think were left?
Fire and the sword are means by which God judges. A means was usable only if it was neither. -/
theorem means (fire sword : Bool) :
    JudgedByWaterOnOneNation.usableMeans fire sword = true ↔ fire = false ∧ sword = false := by
  have k := (JudgedByWaterOnOneNation.textualCase sword fire).2
  revert k; cases fire <;> cases sword <;> decide

/-! Exo.1.16 Exo.1.15 | shiphrah puah-h6326 | How would the midwives know the time of delivery?
Douay says, “when the time of delivery is come.” The signs are the kneeling and the thighs growing cold like stones. Both together mark the moment. -/
theorem birthstool (kneeling thighsCold : Bool) :
    BirthstoolSignsForTheMidwives.aboutToDeliver kneeling thighsCold = true ↔ kneeling = true ∧ thighsCold = true := by
  have k := (BirthstoolSignsForTheMidwives.textualCase kneeling thighsCold).2
  revert k; cases kneeling <;> cases thighsCold <;> decide

/-! Exo.1.16 |  | How could they tell a son at birth?
A son emerges face downward. A born child is a son exactly when its face is down. -/
theorem faceDown (born faceDown : Bool) :
    BirthstoolSignsForTheMidwives.isSon born faceDown = true ↔ born = true ∧ faceDown = true := by
  have k := (BirthstoolSignsForTheMidwives.consequence faceDown).2
  revert k; cases born <;> cases faceDown <;> decide

/-! Exo.1.21 | moses aaron david | Which houses were built for the midwives?
“Because the midwives feared God, he built them houses.” One sage says royal houses, from David, and the other priestly and Levite houses, from Aaron and Moses. David is in one reading exactly when he is not in the other. -/
theorem houses (b : Bool) :
    («king-david» ∈ MidwifeHousesUnordered.reading b «rav») ↔ («king-david» ∉ MidwifeHousesUnordered.reading b «shmuel-(amora)») :=
  (MidwifeHousesUnordered.textualCase b).2.1

/-! Exo.2.13 | moses | Is raising a hand already wicked?
Moses says to the one who did wrong, “Why strikest thou thy neighbour?” The verse speaks before the blow. Raising the hand or striking is enough to be called wicked. -/
theorem raisedHand (raised struck : Bool) :
    SlapAndRaisedHand.calledWicked raised struck = true ↔ raised = true ∨ struck = true := by
  have k := (SlapAndRaisedHand.consequence raised).2
  revert k; cases raised <;> cases struck <;> decide

/-! Exo.2.13 | moses | When does a slap affront the Divine Presence?
A slap given to a fellow Israelite is as if against the Divine Presence. Both the slap and the victim are needed. -/
theorem slap (slapped victimIsJew : Bool) :
    SlapAndRaisedHand.affrontsShekhina slapped victimIsJew = true ↔ slapped = true ∧ victimIsJew = true := by
  have k := (SlapAndRaisedHand.textualCase victimIsJew).2
  revert k; cases slapped <;> cases victimIsJew <;> decide

/-! Exo.3.5 Exo.3.2 Exo.3.3 Exo.3.4 | moses | How are the readings of the burning bush redistributed?
The question adds verse five, and the revised sequence still has three days. It is the old sequence with verse five added, and the first day now has two verses. -/
theorem redistribution :
    AhaExodusRedistribution.revised.flatten = AhaExodusRedistribution.initial.flatten ++ [5] ↔
      AhaExodusRedistribution.revised.map List.length = [2, 1, 1] :=
  ⟨fun _ => AhaExodusRedistribution.consequence.2.2, fun _ => AhaExodusRedistribution.textualCase.2.2⟩

/-! Exo.3.6 Exo.33.23 | moses abraham isaac israel | How many rewards answer Moses’ three acts?
“Moses hid his face: for he durst not look at God.” Each of his acts has a reward. With three acts, the rewards equal the acts exactly when they number three. -/
theorem rewards (acts rewards : Nat) (h : acts = 3) : rewards = acts ↔ rewards = 3 :=
  ⟨fun e => (KnotOfTefillinShown.textualCase acts rewards).2 h e, fun e => e.trans h.symm⟩

/-! Exo.4.2 Exo.4.1 | moses | How many times does Moses’ question recur?
The four-word question is found three times in the passage. Three hits occur exactly at offsets 18, 30 and 42. -/
theorem appeals : MosesThreeAppeals.hits.length = 3 ↔ MosesThreeAppeals.hits = [18, 30, 42] :=
  ⟨fun _ => MosesThreeAppeals.consequence.2, fun _ => MosesThreeAppeals.textualCase.2⟩

/-! Exo.4.14 | moses aaron levi | Why is Aaron called the Levite?
“The Lord being angry at Moses, said Aaron the Levite is thy brother.” Rabbi Shimon ben Yoḥai reads an exchange of roles: Aaron would be the priest instead of Moses. The roles are exchanged exactly when Aaron becomes priest. -/
theorem levite (swapped : Bool) : AaronPriestLevite.roles swapped = (false, true) ↔ swapped = true :=
  (AaronPriestLevite.consequence swapped).2

/-! Exo.4.19 | moses midian egypt | When must a listener ostracize himself?
Hearing the name of God in vain, one who does not ostracize the speaker must ostracize himself. -/
theorem inVain (heard ostracized : Bool) :
    HearingTheNameInVain.listenerOstracized heard ostracized = true ↔ heard = true ∧ ostracized = false :=
  (HearingTheNameInVain.textualCase heard ostracized).2

/-! Exo.4.19 | moses | Does neither death nor poverty befall?
“They are all dead that sought thy life.” Poverty is equated with death. Neither befalls only if both are absent. -/
theorem deadOrPoor (death poverty : Bool) :
    HearingTheNameInVain.befalls death poverty = false ↔ death = false ∧ poverty = false :=
  (HearingTheNameInVain.consequence death poverty).2

/-! Exo.4.20 | moses | Why does the verse say Moses set his wife on the ass?
For a woman Scripture otherwise says “sitting,” the cleaner word. Riding is said for a woman only when it is the normal way, as on a camel. -/
theorem riding (onCamel : Bool) : RidingAndSittingInCleanSpeech.saysRiding false onCamel = true ↔ onCamel = true := by
  rw [(RidingAndSittingInCleanSpeech.textualCase onCamel).2]

/-! Exo.5.23 Exo.6.3 | moses abraham | Did Abraham question as Moses did?
Moses says, “thou hast not delivered them.” Abraham bought a grave for four hundred sicles and did not question. Moses and Abraham differ on this point. -/
theorem questioned :
    MosesQuestionedAbrahamDidNot.questioned «moses» = MosesQuestionedAbrahamDidNot.questioned «abraham» ↔ False :=
  ⟨MosesQuestionedAbrahamDidNot.consequence.2.2, False.elim⟩

/-! Exo.5.23 Exo.6.4 | isaac israel | Did Isaac and Jacob question?
Neither patriarch questioned the promise. Isaac and Jacob are alike in this. -/
theorem patriarchs :
    PatriarchsDidNotQuestion.questioned «isaac» = PatriarchsDidNotQuestion.questioned «jacob» ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [PatriarchsDidNotQuestion.textualCase.2.1, PatriarchsDidNotQuestion.textualCase.2.2]⟩

/-! Exo.6.20 | amram jochebed aaron moses | Could Amram marry his aunt?
“Amram took to wife Jochabed his aunt by the father’s side.” A Noahide may marry a paternal aunt but not a maternal one. An aunt is permitted exactly when she is not on the mother’s side. -/
theorem aunt (isAunt maternal : Bool) :
    AmramMarriedHisPaternalAunt.permittedToNoahide isAunt maternal = true ↔ (isAunt = true → maternal = false) := by
  have k := (AmramMarriedHisPaternalAunt.consequence maternal).2
  revert k; cases isAunt <;> cases maternal <;> decide

/-! Exo.7.12 | aaron | When did Aaron’s rod swallow the others?
“Aaron’s rod devoured their rods.” It swallowed them after turning back into a rod. The swallowing by the rod needs both Aaron’s rod and its form as a rod. -/
theorem staff (aaronStaff asStaff : Bool) :
    AaronsStaffSwallowedTheirStaffs.swallowed aaronStaff asStaff = true ↔ aaronStaff = true ∧ asStaff = true := by
  have k := AaronsStaffSwallowedTheirStaffs.textualCase.2
  revert k; cases aaronStaff <;> cases asStaff <;> decide

/-! Exo.7.12 | aaron | How many miracles are there in the rod?
It became a serpent, and as a rod it swallowed the others. Counting each, a miracle within a miracle makes two. -/
theorem twoMiracles : AaronsStaffSwallowedTheirStaffs.miracles true true = 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => AaronsStaffSwallowedTheirStaffs.consequence.2⟩

/-! Exo.8.19 Exo.14.31 | pharaoh | Is “the finger of God” the same as the hand?
The magicians say, “This is the finger of God.” One sage speaks of a hand and another of a finger. Their accounts differ. -/
theorem finger :
    HowTheCampWasStruck.meansOf «rabbi-eliezer-b-hyrcanus» ≠ HowTheCampWasStruck.meansOf «rabbi-yehoshua-b-hananyah» ↔ True :=
  ⟨fun _ => trivial, fun _ => by rw [HowTheCampWasStruck.textualCase.2.1, HowTheCampWasStruck.textualCase.2.2]; decide⟩

/-! Exo.10.25 Exo.10.9 | moses | Is the feast in the desert an offering?
Moses says, “Thou shalt give us also sacrifices and burnt offerings.” Once sacrifices are named, the celebration is an offering. -/
theorem celebrate (sacrificesNamed celebration : Bool) :
    CelebrateOrSacrifice.isOffering sacrificesNamed celebration = true ↔ sacrificesNamed = true := by
  have k := CelebrateOrSacrifice.textualCase.2
  have k' := (CelebrateOrSacrifice.consequence celebration).2
  revert k k'; cases sacrificesNamed <;> cases celebration <;> decide

/-! Exo.10.25 Exo.18.12 | jethro moses aaron | Could Jethro’s offering be accepted?
“Jethro … offered holocausts and sacrifices.” On Rabbi Eliezer’s rule, an animal from a gentile is accepted only before the giving of the law. -/
theorem jethro (beforeSinai : Bool) :
    OfferingsBeforeSinaiFromGentiles.accepted beforeSinai true = true ↔ beforeSinai = true :=
  (OfferingsBeforeSinaiFromGentiles.textualCase beforeSinai).2

/-! Exo.11.2 Exo.12.35 |  | Is “ask” a command or a request?
The Hebrew adds “please.” On the reading of Rabbi Yannai’s school, it marks a request. -/
theorem please (na school : Bool) :
    PleaseInTheEarsOfThePeople.request na school = true ↔ na = true ∧ school = true := by
  have k := (PleaseInTheEarsOfThePeople.textualCase na).2
  revert k; cases na <;> cases school <;> decide

/-! Exo.11.2 |  | How many vessels are asked?
Every one asks “vessels of silver, and of gold.” The count is silver plus gold, and without gold it is the silver alone. -/
theorem vessels (silver gold : Nat) :
    PleaseInTheEarsOfThePeople.borrowVessels silver gold = silver ↔ gold = 0 := by
  have k := (PleaseInTheEarsOfThePeople.consequence silver gold).2.1
  omega

/-! Exo.11.8 Gen.42.6 | moses pharaoh | Does each disputant give one reason?
Moses says Pharao’s servants will bow, not Pharao. One sage gives remembering their origin and the other the fear of kingship. Each gives exactly one reason. -/
theorem reasons (originView aweView : Bool) :
    ShushanGateAndTheFearOfKingship.oneReasonEach originView aweView = true ↔ originView ≠ aweView := by
  have k := (ShushanGateAndTheFearOfKingship.textualCase originView).2
  revert k; cases originView <;> cases aweView <;> decide

/-! Exo.11.8 | moses pharaoh | Is a wicked king honored?
Moses does not say that Pharao himself will bow. Kingship is honored even when the king is wicked. -/
theorem honor (wicked isKing : Bool) :
    ShushanGateAndTheFearOfKingship.honorKing wicked isKing = true ↔ isKing = true := by
  have k := (ShushanGateAndTheFearOfKingship.consequence wicked).2
  revert k; cases wicked <;> cases isKing <;> decide

/-! Exo.12.2 Num.9.10 | moses | Does speaking of the Passover a month ahead set a rule?
“This month shall be to you the beginning of months.” Moses, once speaking about the Passover, finished its related matters. -/
theorem newMoon (speaking related : Bool) :
    MosesOnTheNewMoonOfNisan.finishesTopic speaking related = true ↔ speaking = true ∧ related = true := by
  have k := (MosesOnTheNewMoonOfNisan.textualCase related).2
  revert k; cases speaking <;> cases related <;> decide

/-! Exo.12.2 | moses | How long before the feast does he warn?
Standing on the new moon and warning of the Passover gives two weeks. -/
theorem twoWeeks (stands warns : Bool) :
    MosesOnTheNewMoonOfNisan.twoWeeks stands warns = true ↔ stands = true ∧ warns = true := by
  have k := (MosesOnTheNewMoonOfNisan.consequence warns).2
  revert k; cases stands <;> cases warns <;> decide

/-! Exo.12.2 Num.28.14 |  | When does the new shekel fund begin?
The year begins with Nisan, and offerings are brought from the new collection. -/
theorem shekels (nisanBegins offeringDue : Bool) :
    NewYearForShekelsFromNisan.newFund nisanBegins offeringDue = true ↔ nisanBegins = true ∧ offeringDue = true :=
  (NewYearForShekelsFromNisan.textualCase nisanBegins offeringDue).2

/-! Exo.12.2 Num.28.14 |  | When is an analogy between the verses valid?
Each verse speaks of a year together with months. The analogy holds when both do. -/
theorem analogy (aHasMonths bHasMonths : Bool) :
    NewYearForShekelsFromNisan.validAnalogy aHasMonths bHasMonths = true ↔ aHasMonths = true ∧ bHasMonths = true :=
  (NewYearForShekelsFromNisan.consequence aHasMonths bHasMonths).2

/-! Exo.12.2 |  | May the month be sanctified without sighting?
“This month”: see it like this and sanctify. For Rabbah bar Shmuel, sanctifying follows sighting. -/
theorem sighting (seen : Bool) :
    RavaReconcilesRabbahBarShmuel.mayAct «rabbah-bar-shmuel» false seen = true ↔ seen = true := by
  rw [(RavaReconcilesRabbahBarShmuel.textualCase seen).2]

/-! Exo.12.3 Exo.12.6 |  | When must the Egyptian lamb be taken?
“On the tenth day of this month let every man take a lamb.” The lamb of Egypt was taken on the tenth. The Egyptian lamb is taken on its day exactly when the day is the tenth. -/
theorem tenth (day : Nat) : PaschalLambOfEgyptAndOfGenerations.takenOnTenth true day = true ↔ day = 10 := by
  have k := PaschalLambOfEgyptAndOfGenerations.consequence.2
  simp [PaschalLambOfEgyptAndOfGenerations.takenOnTenth]

/-! Exo.12.3 Exo.12.15 |  | How long was leaven forbidden in Egypt?
The Egyptian Passover was eaten in one night, and later the ban lasts all seven days. -/
theorem leavenDays : PaschalLambOfEgyptAndOfGenerations.leavenBanDays true 7 < PaschalLambOfEgyptAndOfGenerations.leavenBanDays false 7 ↔ True :=
  ⟨fun _ => trivial, fun _ => by
    rw [PaschalLambOfEgyptAndOfGenerations.textualCase.2.1, PaschalLambOfEgyptAndOfGenerations.textualCase.2.2]; decide⟩

/-! Exo.12.3 Exo.12.21 |  | Which agent does the second verse cover?
“Let every man take a lamb by their families.” An agent with a share is covered by the first verse, and the second verse covers an agent without one. -/
theorem agent (secondVerse hasShare : Bool) :
    TwoVersesForAgencyInOfferings.agentCase secondVerse hasShare = true ↔ hasShare = true ∨ secondVerse = true := by
  have k := (TwoVersesForAgencyInOfferings.textualCase secondVerse).2
  revert k; cases secondVerse <;> cases hasShare <;> decide

/-! Exo.12.4 |  | When is a child counted for the lamb on Rabbi Yehuda’s view?
They join “according to the number of souls which may be enough to eat the lamb.” On Rabbi Yehuda’s view, a child who can eat an olive-bulk counts only if he can tell food from a pebble. -/
theorem child (discerns : Bool) : ChildDiscernsPebbleNut.pesachForChild true discerns true = true ↔ discerns = true := by
  have k := ChildDiscernsPebbleNut.consequence.2
  revert k; cases discerns <;> decide

/-! Exo.12.5 |  | Does a blemish after the blood is received disqualify?
“A lamb without blemish.” A slit ear before receiving the blood disqualifies, but not after. -/
theorem slitEar (beforeReceiving : Bool) : BlemishAfterReceivingBlood.bullFit true beforeReceiving = true ↔ beforeReceiving = false := by
  have k := (BlemishAfterReceivingBlood.textualCase beforeReceiving).2
  revert k; cases beforeReceiving <;> decide

/-! Exo.12.10 |  | How often does “until morning” recur?
“Neither shall there remain any thing of it until morning.” The phrase occurs four times, two of them in the questions. -/
theorem morning :
    HizkiyahSecondMorning.hits.length = 4 ↔
      ((HizkiyahSecondMorning.hits.filter (fun i => 15 < i && i < 29)).length = 2 ∧ HizkiyahSecondMorning.hits.getLast?.getD 0 < 37) :=
  ⟨fun _ => HizkiyahSecondMorning.consequence.2, fun _ => HizkiyahSecondMorning.textualCase.2⟩

/-! Exo.12.12 | egypt | Is an eclipse at the luminary’s entry slow?
“Against all the gods of Egypt I will execute judgments.” An eclipse at the entry is slow to come. -/
theorem eclipse (atEntry : Bool) : EclipseOmens.slow atEntry = true ↔ atEntry = true :=
  (EclipseOmens.textualCase atEntry).2

/-! Exo.12.12 Exo.12.8 | egypt | How far does the analogy from “that night” reach?
The phrase is carried over to another verse: as there until midnight, so here until midnight. The teaching makes two limits. -/
theorem midnight :
    (MidnightAnalogy.limits «rav-yosef-b-chiyya» «rabbi-elazar-b-azaryah»).length = 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => MidnightAnalogy.supplement.2.2.2⟩

/-! Exo.12.16 |  | Which preparations does Rabbi Yehuda allow?
“Except those things that belong to eating.” On his expansive reading, an act is permitted only if it could not have been done before the festival. -/
theorem facilitating (possibleBefore : Bool) :
    FacilitatingActsOnFestival.permittedAct true possibleBefore = true ↔ possibleBefore = false :=
  (FacilitatingActsOnFestival.consequence possibleBefore).2

/-! Exo.12.16 Num.28.10 |  | Which burnt offering may be brought on the sabbath?
“The burnt offering of the sabbath on its sabbath” excludes a weekday offering. On a sabbath only its own offering is brought. -/
theorem sabbathOffering (shabbatOffering dayIsShabbat : Bool) :
    ThreeSourcesForFestivalOfferings.offeredOn shabbatOffering dayIsShabbat = true ↔ (dayIsShabbat = true → shabbatOffering = true) := by
  have k := (ThreeSourcesForFestivalOfferings.textualCase shabbatOffering).2
  revert k; cases shabbatOffering <;> cases dayIsShabbat <;> decide

/-! Exo.12.16 |  | Is preparing food allowed with food itself?
“That alone may be done for you.” Food itself is allowed, but not what enables it. -/
theorem foodItself (food enabling : Bool) :
    ThreeSourcesForFestivalOfferings.allowedOnFestival food enabling = true ↔ food = true ∧ enabling = false := by
  have k := (ThreeSourcesForFestivalOfferings.consequence food).2
  revert k; cases food <;> cases enabling <;> decide

/-! Exo.12.17 |  | What does the longer word teach?
“You shall observe the feast of the unleavened bread.” Reading the longer form as “preserve it” adds a second lesson, kneading with lukewarm water. The second lesson is derived exactly when the extra word is there. -/
theorem lukewarm (extraWord : Bool) : LukewarmKneadingFromItShallBe.derived 1 extraWord = true ↔ extraWord = true := by
  have k := LukewarmKneadingFromItShallBe.textualCase.2
  revert k; cases extraWord <;> decide

/-! Exo.12.22 Exo.12.23 |  | Why must no one go out until morning?
Once permission is given to the destroyer, it does not distinguish the righteous from the wicked. -/
theorem destroyer (permission : Bool) :
    DestroyerDoesNotDistinguish.destroyerStrikes permission true = DestroyerDoesNotDistinguish.destroyerStrikes permission false ↔ True :=
  ⟨fun _ => trivial, fun _ => (DestroyerDoesNotDistinguish.consequence permission).2⟩

/-! Exo.12.27 |  | When does slaughter under another name disqualify the Paschal lamb?
“It is the victim of the passage of the Lord.” At its time, slaughter under another name disqualifies. Outside its time it does not. -/
theorem otherName (inTime otherName : Bool) :
    PaschalNameInAndOutOfTime.fit inTime otherName = false ↔ inTime = true ∧ otherName = true := by
  have k := (PaschalNameInAndOutOfTime.consequence otherName).2
  revert k; cases inTime <;> cases otherName <;> decide

/-! Exo.12.40 Exo.12.37 | egypt israel | What wages did Geviha ben Pesisa claim?
“The abode of the children of Israel … in Egypt, was four hundred and thirty years.” Six hundred thousand men working four hundred and thirty years is 258,000,000 man-years. The Egyptians, finding no answer within three days, fled. -/
theorem wages :
    GevihaAndTheEgyptiansClaim.manYears 600000 430 = 258000000 ↔ GevihaAndTheEgyptiansClaim.fled false 3 = true :=
  ⟨fun _ => GevihaAndTheEgyptiansClaim.consequence.2.1, fun _ => GevihaAndTheEgyptiansClaim.textualCase.2⟩

/-! Exo.13.9 | egypt | When are tefillin required?
“It shall be as a sign in thy hand.” Tefillin are needed only where a sign is needed. A day that is itself a sign does not require them. -/
theorem sign (dayIsSign tefillinTime : Bool) :
    AkivaTefillinAndTheSign.tefillinRequired dayIsSign tefillinTime = true ↔ dayIsSign = false ∧ tefillinTime = true := by
  have k := (AkivaTefillinAndTheSign.textualCase tefillinTime).2
  have k' := (AkivaTefillinAndTheSign.consequence tefillinTime).2
  revert k k'; cases dayIsSign <;> cases tefillinTime <;> decide

/-! Exo.13.9 Exo.13.16 |  | When is the head tefillin valid?
The four passages sit in four compartments, and the groove between them must be visible. -/
theorem compartments (four groove : Bool) :
    FourPassagesOnOneHide.validHead four groove = true ↔ four = true ∧ groove = true := by
  have k := (FourPassagesOnOneHide.textualCase four).2
  revert k; cases four <;> cases groove <;> decide

/-! Exo.13.9 |  | Are women bound by time-bound positive commandments?
Tefillin are a positive commandment bound to a time. Women are exempt exactly when a commandment is both. -/
theorem women (positive timeBound : Bool) :
    SagesOfPafunya.womenObligated positive timeBound = false ↔ positive = true ∧ timeBound = true := by
  have k := (SagesOfPafunya.consequence timeBound).2
  revert k; cases positive <;> cases timeBound <;> decide

end Bible.ExodusEgyptAgreements

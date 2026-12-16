import VerifiedTalmud.ImpureInTheSanctuary
import VerifiedTalmud.SendingOutTheImpureAFortiori
import VerifiedTalmud.ZavimInTheCourtyardAtAnImpurePassover
import VerifiedTalmud.ZavimSentOutWithTheCorpseImpure
import VerifiedTalmud.HomebornWomenAndYomKippur
import VerifiedTalmud.ManAndWomanEqualInPenalties
import VerifiedTalmud.WomanEquatedForPunishments
import VerifiedTalmud.WomanJudgedByTheLowerSign
import VerifiedTalmud.NoTannaWithBothStringencies
import VerifiedTalmud.ForgivingOneselfTheDebt
import VerifiedTalmud.PriestCannotKeepHisDedicatedField
import VerifiedTalmud.WarningBeforeSeclusion
import VerifiedTalmud.AbsentWitnessesAndWater
import VerifiedTalmud.BlindLameOrHandless
import VerifiedTalmud.ConcealedImpliesHeOnceKnew
import VerifiedTalmud.SecludedMeansDefiled
import VerifiedTalmud.BeitShammaiAndTheDocumentToBeCollected
import VerifiedTalmud.MealOfferingBeforeTheWaters
import VerifiedTalmud.TwoScholarsOnTheRoadToTheTemple
import VerifiedTalmud.BarrenWomanAndTheSotaWaters
import VerifiedTalmud.MeritSuspendsThreeNineTwelve
import VerifiedTalmud.WaterTestsOnlyACleanHusband

namespace Bible.CampAgreements
open Talmud

/-! Num.5.2 Num.5.3 | moses | Does removal from part of the camp count?
The discussion distinguishes a boundary inside the camp from its outer edge. Where the whole camp is not barred, the remaining question is whether a particular part is barred. -/
theorem boundary (part : Bool) :
    ImpureInTheSanctuary.sentOut false part = true ↔ part = true := by
  constructor
  · exact id
  · rintro rfl
    exact (ImpureInTheSanctuary.consequence false).2.1

/-! Num.5.2 |  | Why name all three categories if the least would suffice?
Reish Lakish ranks the categories by the extent of exclusion. Given the rule for contact with the dead, the inference reaches both higher ranks. The converse here recovers the premise from the two conclusions in that model. -/
theorem ranks (corpse : Bool) :
    (SendingOutTheImpureAFortiori.sentOut "zav" corpse = true ∧ SendingOutTheImpureAFortiori.sentOut "leper" corpse = true) ↔ corpse = true := by
  constructor
  · intro h
    cases corpse <;> simp_all [SendingOutTheImpureAFortiori.sentOut]
  · rintro rfl
    exact ⟨SendingOutTheImpureAFortiori.consequence.2.1,SendingOutTheImpureAFortiori.consequence.2.2.1⟩

/-! Num.5.2 |  | When do two discussions of Passover agree on liability?
Both passages use the period when people impure through contact with the dead are sent out. Holding the entry of a zav fixed, the two rulings give the same answer even in the exceptional period. -/
theorem passover (period : Bool) :
    ImpureInTheSanctuary.zavLiable period true = true ↔ ZavimInTheCourtyardAtAnImpurePassover.liable period true = true := by
  cases period
  · rw [(ImpureInTheSanctuary.textualCase true).2.1, (ZavimInTheCourtyardAtAnImpurePassover.consequence true).2.1]
  · rw [(ImpureInTheSanctuary.textualCase true).2.2, (ZavimInTheCourtyardAtAnImpurePassover.consequence true).2.2]

/-! Num.5.2 Num.5.3 |  | What makes the linked exclusions apply together?
The reading groups a zav and a person with the named skin condition. For someone in this group the period of exclusion follows the rule for contact with the dead. -/
theorem linked (period : Bool) :
    ZavimSentOutWithTheCorpseImpure.sentOut true period = true ↔ period = true := by
  rw [(ZavimSentOutWithTheCorpseImpure.textualCase period).2]

/-! Num.5.6 |  | How is the phrase “man or woman” used in a discussion of the Day of Atonement?
The comparison starts from a penalty already established for men. In the imported reasoning the bridge to women is the principle equating liability, distinct from a rule about positive duties. -/
theorem extension (equated : Bool) :
    HomebornWomenAndYomKippur.womenLiable true equated = true ↔ equated = true := by
  exact (HomebornWomenAndYomKippur.consequence equated).2

/-! Num.5.6 Num.5.7 |  | Does changing the offender’s sex change liability?
Keep the transgression fixed. Rav’s reading of the two subjects gives each the same liability, including when the transgression is absent. -/
theorem liability (offence : Bool) :
    ManAndWomanEqualInPenalties.liable true offence = true ↔ ManAndWomanEqualInPenalties.liable false offence = true := by
  rw [(ManAndWomanEqualInPenalties.textualCase offence).2]

/-! Num.5.6 |  | What if an interpreter declines to derive the rule from a conjunction?
The teaching considers a second source for equality in penalties. Once the first derivation is set aside, the second must carry the argument. -/
theorem otherSource (alternative : Bool) :
    WomanEquatedForPunishments.derives false alternative = true ↔ alternative = true := by
  exact (WomanEquatedForPunishments.textualCase alternative).2

/-! Num.5.6 |  | Does the second sign change the legal classification in this reading?
A discussion of legal majority extends the comparison of men and women to a further question. With the lower sign fixed, the Yavne reading gives the same answer with or without the upper sign. -/
theorem majority (lower : Bool) :
    WomanJudgedByTheLowerSign.adultWoman lower true = true ↔ WomanJudgedByTheLowerSign.adultWoman lower false = true := by
  rw [(WomanJudgedByTheLowerSign.consequence lower).2]

/-! Num.5.7 |  | How does the payee clause figure in a chain of debts?
Rabbi Natan’s reading considers a debtor who is also a creditor. Given the original debt, collection from the third party depends on a second debt running back to the debtor. -/
theorem thirdParty (second : Bool) :
    NoTannaWithBothStringencies.collectsFromThird true second = true ↔ second = true := by
  cases second
  · rw [(NoTannaWithBothStringencies.textualCase true).2.2]
  · rw [(NoTannaWithBothStringencies.textualCase true).2.1]

/-! Num.5.7 Num.5.8 |  | Does the discussion of a missing heir give a single view on forgiving one’s own debt?
Rabbi Yohanan assigns the two teachings to different authorities. The codes distinguish the attributions only. The subsequent reading identifies a convert as the person without a redeemer. -/
theorem attributions (n : Nat) :
    (n = ForgivingOneselfTheDebt.view Catalog.«rabbi-yose-hagelili» ∨ n = ForgivingOneselfTheDebt.view Catalog.«rabbi-akiva») ↔
    (n = 1 ∨ n = 2) := by
  rw [ForgivingOneselfTheDebt.textualCase.2.1, ForgivingOneselfTheDebt.textualCase.2.2.1]

/-! Num.5.9 Num.5.10 Lev.27.21 |  | Can a priest treat a dedicated field like a personal sacred gift?
The field discussion limits the analogy with the priest’s own gifts. Given dedication by the priest, the model ties transfer to the priests collectively to the Jubilee. -/
theorem field (jubilee : Bool) :
    PriestCannotKeepHisDedicatedField.goesToPriests true jubilee = true ↔ jubilee = true := by
  rw [(PriestCannotKeepHisDedicatedField.consequence jubilee).2]

/-! Num.5.12 Num.5.13 Num.5.14 |  | Why does the discussion give weight to one witness?
The reading looks for grounds predating the testimony. Even with seclusion assumed, its special rule for a single witness depends on an earlier warning. This concerns testimony, not a finding of guilt. -/
theorem warning (prior : Bool) :
    WarningBeforeSeclusion.oneWitnessBelieved prior true = true ↔ prior = true := by
  cases prior
  · rw [(WarningBeforeSeclusion.textualCase true).2.2]
  · rw [(WarningBeforeSeclusion.textualCase true).2.1]

/-! Num.5.13 |  | Does an absent witness count as no witness?
Rav Sheshet’s reading concerns anyone with knowledge, even far away. A witness’s absence from the hearing does not establish the condition in this interpretation. -/
theorem distant (known : Bool) :
    AbsentWitnessesAndWater.waterTests known = true ↔ known = false := by
  exact (AbsentWitnessesAndWater.consequence known).2

/-! Num.5.13 Num.5.29 |  | How does the discussion extend an exclusion from one spouse to the other?
The ancient interpretation makes the listed exclusions reciprocal. In its two-flag model, either spouse’s exclusion suffices to put the case outside the rule. -/
theorem spouses (husband wife : Bool) :
    BlindLameOrHandless.drinks husband wife = true ↔ husband = false ∧ wife = false := by
  exact (BlindLameOrHandless.consequence husband wife).2

/-! Num.5.13 Num.5.31 |  | What changes when concealment is read as a change of state?
Rava distinguishes becoming hidden from being hidden. Abaye raises this passage as an objection to inferring a husband’s prior knowledge. The equivalence states the proposed linguistic inference, leaving the objection visible. -/
theorem concealment (became : Bool) :
    ConcealedImpliesHeOnceKnew.knewBefore became false = true ↔ became = true := by
  cases became
  · rw [(ConcealedImpliesHeOnceKnew.textualCase false).2.2.2]
  · rw [(ConcealedImpliesHeOnceKnew.textualCase false).2.1]

/-! Num.5.13 Num.5.14 |  | Does seclusion alone establish the alleged act?
The discussion distinguishes the wording about secrecy from the act it interprets. Even with seclusion given, the allegation could still be false. -/
theorem seclusion (act : Bool) :
    SecludedMeansDefiled.defiled true act = true ↔ act = true := by
  cases act
  · rw [(SecludedMeansDefiled.consequence true).2.2]
  · rw [(SecludedMeansDefiled.consequence true).2.1]

/-! Num.5.15 |  | Why does a dispute about the marriage contract turn on which school is followed?
In the disputed case the ritual did not take place. Beit Shammai allow the marriage payment and Beit Hillel withhold it. This comparison addresses the financial claim. -/
theorem contract (shammai : Bool) :
    BeitShammaiAndTheDocumentToBeCollected.takesKetubah shammai false = true ↔ shammai = true := by
  cases shammai
  · rw [(BeitShammaiAndTheDocumentToBeCollected.textualCase false).2.2]
  · rw [(BeitShammaiAndTheDocumentToBeCollected.textualCase false).2.1]

/-! Num.5.15 Num.5.24 Num.5.25 Num.5.26 |  | Why does the offering matter to the reading of two repeated clauses?
The discussion treats the offering as a necessary condition. The equivalence records both premises of the historical interpretation without making an empirical claim about the ordeal. -/
theorem offering (gift event : Bool) :
    MealOfferingBeforeTheWaters.tests gift event = true ↔ gift = true ∧ event = true := by
  cases gift
  · rw [(MealOfferingBeforeTheWaters.textualCase event).2]
    simp
  · rw [(MealOfferingBeforeTheWaters.consequence event).2]
    simp

/-! Num.5.15 |  | Where do the two scholars on the road enter the account?
Numbers names the husband as the person bringing the case. The two escorts in the later discussion depend on an additional decree of the Sages. -/
theorem escort (decree : Bool) :
    TwoScholarsOnTheRoadToTheTemple.escorts decree true = 2 ↔ decree = true := by
  cases decree
  · rw [(TwoScholarsOnTheRoadToTheTemple.textualCase true).2]
    decide
  · rw [TwoScholarsOnTheRoadToTheTemple.consequence.2.1]
    decide

/-! Num.5.28 |  | Does the promise of children limit the scope of the passage?
Rabbi Shimon ben Elazar uses the closing promise to exclude the category called aylonit. The other teaching includes that category. Fixing the case isolates the difference between the readings. -/
theorem promise (restrictive : Bool) :
    BarrenWomanAndTheSotaWaters.drinks true restrictive = true ↔ restrictive = false := by
  cases restrictive
  · rw [(BarrenWomanAndTheSotaWaters.textualCase false).2.1]
    decide
  · rw [(BarrenWomanAndTheSotaWaters.consequence true).2]
    decide

/-! Num.5.28 |  | Which proposed delays does the discussion attribute to named teachers?
The discussion of merit reports three, nine and twelve months. These are alternative opinions. Numbers itself supplies none of these intervals. -/
theorem delays (n : Nat) :
    (MeritSuspendsThreeNineTwelve.months Catalog.«abba-yosei-b-hanan» = some n ∨
     MeritSuspendsThreeNineTwelve.months Catalog.«rabbi-elazar-b-yitzhak-of-kefar-darom» = some n ∨
     MeritSuspendsThreeNineTwelve.months Catalog.«rabbi-yishmael-b-elisha» = some n) ↔
    (n = 3 ∨ n = 9 ∨ n = 12) := by
  rw [MeritSuspendsThreeNineTwelve.textualCase.2.1, MeritSuspendsThreeNineTwelve.textualCase.2.2.1, MeritSuspendsThreeNineTwelve.textualCase.2.2.2]
  simp [eq_comm]

/-! Num.5.13 Num.5.31 |  | Do two discussions agree on the husband’s own conduct?
For a married couple with suspicion already assumed, both readings make the husband’s freedom from wrongdoing necessary. This common condition says nothing about the truth of the suspicion. -/
theorem conduct (clean : Bool) :
    WaterTestsOnlyACleanHusband.drinks false clean = true ↔ ConcealedImpliesHeOnceKnew.watersTest clean true = true := by
  cases clean
  · rw [WaterTestsOnlyACleanHusband.consequence.2.1, (ConcealedImpliesHeOnceKnew.consequence true false).2.2.1]
  · rw [WaterTestsOnlyACleanHusband.consequence.2.2, (ConcealedImpliesHeOnceKnew.consequence true true).2.1]


end Bible.CampAgreements

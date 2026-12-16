import VerifiedTalmud.FatherBeforeMother
import VerifiedTalmud.HonorFearAndCurseLikeHeavens
import VerifiedTalmud.ParentalRequestsAndDuty
import VerifiedTalmud.MetalMirrorAndImages
import VerifiedTalmud.FourSinsFourPunishments
import VerifiedTalmud.BanForBlowAndFigs
import VerifiedTalmud.GentileWhoAlreadyOwnsAnAnimal
import VerifiedTalmud.NoLashesForAPositiveWarning
import VerifiedTalmud.ScribeAmongTheUsuryViolators
import VerifiedTalmud.VersesForMarkingGraves
import VerifiedTalmud.WhiteMulesAtTheDoor
import VerifiedTalmud.SecretAfterTwentyTwoYears
import VerifiedTalmud.TheGreatestJudgeAnnouncesTheMajority
import VerifiedTalmud.VerdictWording
import VerifiedTalmud.TwoBirdsForTheChatterer
import VerifiedTalmud.BeautifulDeathAndTheSword
import VerifiedTalmud.BloodlettingForAFather
import VerifiedTalmud.ChooseAGoodDeath
import VerifiedTalmud.ChooseOneDeath
import VerifiedTalmud.MoltenLeadAndKindDeath
import VerifiedTalmud.NailsAndDaytime
import VerifiedTalmud.StoningPlaceHeight
import VerifiedTalmud.StoningPlaceThreeHeights
import VerifiedTalmud.MaintainingDiverseKinds
import VerifiedTalmud.SustainingDiverseKinds
import VerifiedTalmud.WitnessesToCrossbreeding
import VerifiedTalmud.DocumentNotMoneyFreesTheMaidservant
import VerifiedTalmud.ThreeJudgesAtTheFlogging
import VerifiedTalmud.GuardOfTheFruit
import VerifiedTalmud.OrlaDyeIsVisibleBenefit
import VerifiedTalmud.JudgesWhoExecutedTasteNothing
import VerifiedTalmud.KnownMarriagesAbroad
import VerifiedTalmud.UncertainMamzerAsDefinite
import VerifiedTalmud.BoundaryEruvLashes
import VerifiedTalmud.IngatheringThenJudgmentThenHeretics
import VerifiedTalmud.MeasuresOfLandAndWeight
import VerifiedTalmud.MesuraOneThirtySixthOfALog

namespace Bible.HolinessAgreements
open Talmud

/-! Lev.19.3 |  | Whose duty is counted in the two priority comparisons?
The discussion counts the obligations of two people toward one recipient and only one toward the other. It repeats the argument for a parent and a teacher. In each example the same count supports a strict priority. The figures belong to the particular family situations assumed. -/
theorem priority (first second : Nat) (counts : first = 2 ∧ second = 1) :
    second < first ↔ first = second + 1 := by
  have pref := (FatherBeforeMother.textualCase first second).2 counts.1 counts.2
  exact ⟨fun _ => by omega, fun _ => pref⟩

/-! Exo.20.12 Lev.19.3 Lev.24.15 |  | Where does the comparison between divine and parental honour stop?
The argument pairs commands using a common term. The model distinguishes honour from a fourth action outside the comparison. Even if the same term is proposed for both actions, only the honour comparison can succeed. -/
theorem sharedTerm (sameWord : Bool) :
    HonorFearAndCurseLikeHeavens.equatedWithGod 0 sameWord ≠
    HonorFearAndCurseLikeHeavens.equatedWithGod 3 sameWord ↔ sameWord = true := by
  rw [(HonorFearAndCurseLikeHeavens.textualCase sameWord).2,
    (HonorFearAndCurseLikeHeavens.consequence sameWord).2]
  cases sameWord <;> decide

/-! Lev.19.3 Deu.22.1 |  | Can an instruction from a parent override a duty shared by both generations?
The examples concern ritual impurity and a request to keep a lost item. In both cases the discussion identifies an existing obligation. Compare compliance in either example with the general rule when a shared obligation conflicts with the request. -/
theorem request (r : ParentalRequestsAndDuty.Request) (parent conflict : Bool) :
    ParentalRequestsAndDuty.follow parent conflict =
      ParentalRequestsAndDuty.follow true (ParentalRequestsAndDuty.conflicts r) ↔
    (parent = false ∨ conflict = true) := by
  rw [(ParentalRequestsAndDuty.examples r).2]
  cases conflict
  · cases parent <;> decide
  · rw [(ParentalRequestsAndDuty.shared parent).2]
    simp

/-! Lev.19.4 |  | Does the restriction on looking at images depend on the Sabbath?
The discussion moves from a question about mirrors to one about images. For the images under discussion the day does not change the answer. Holding the day fixed, the image condition determines whether the model permits looking. -/
theorem images (sabbath image : Bool) :
    MetalMirrorAndImages.mayLook sabbath image = false ↔ image = true := by
  cases image
  · cases sabbath <;> decide
  · rw [(MetalMirrorAndImages.consequence sabbath).2]
    decide

/-! Lev.19.12 Exo.31.14 Jer.33.25 Lev.22.32 Lev.26.23 Lev.26.25 Lev.26.26 Lev.26.43 |  | Does the numerical comparison establish a separate consequence for each offence?
The exposition groups citations about oaths, holy days and the covenant. Its first count compares four offences with four calamities. Those totals permit pairing without leftovers. They leave the particular assignment undetermined. -/
theorem count (offences calamities remaining : Nat) (a : offences = 4) (b : calamities = 4) :
    offences = calamities + remaining ↔ remaining = 0 := by
  have eq := (FourSinsFourPunishments.textualCase offences calamities).2 a b
  rw [eq]
  omega

/-! Lev.19.14 |  | Why does the household example depend on the age of the son?
The stumbling block is interpreted as exposing another person to wrongdoing. The case singles out striking a grown son. The objection in this account requires both the act and the age condition. Absence of either defeats that argument without deciding any other objection. -/
theorem stumbling (act grown : Bool) :
    ¬ BanForBlowAndFigs.stumbling act grown = true ↔ (act = false ∨ grown = false) := by
  rw [(BanForBlowAndFigs.textualCase act grown).2]
  cases act <;> cases grown <;> decide

/-! Lev.19.14 |  | When do the profit and stumbling-block explanations give different answers?
The proposed sale supplies an animal. If the buyer already has one, the argument about supplying an otherwise unavailable means drops out. The profit explanation remains. The two grounds agree exactly when the buyer lacks an animal. -/
theorem sale (hasAnimal : Bool) :
    GentileWhoAlreadyOwnsAnAnimal.barredForProfit hasAnimal =
      GentileWhoAlreadyOwnsAnAnimal.barredForStumbling hasAnimal ↔ hasAnimal = false := by
  have test := (GentileWhoAlreadyOwnsAnAnimal.textualCase hasAnimal).2
  exact ⟨fun eq => Bool.eq_false_iff.mpr (fun h => test.mpr h eq),
    fun h => Classical.byContradiction (fun ne => Bool.eq_false_iff.mp h (test.mp ne))⟩

/-! Lev.19.14 |  | Does a positive duty alone supply the warning required in this argument?
The verse explicitly prohibits cursing a deaf person. Compare that form with an instruction phrased only as a positive duty. In the two exclusive cases used here the consequence depends on the explicit prohibition. -/
theorem warning (negative : Bool) :
    NoLashesForAPositiveWarning.flogged negative (!negative) = true ↔ negative = true := by
  cases negative
  · rw [show (!false) = true from rfl, (NoLashesForAPositiveWarning.consequence false).2]
  · rw [show (!true) = false from rfl, (NoLashesForAPositiveWarning.textualCase true).2]

/-! Lev.19.14 Deu.23.19 Exo.22.25 Lev.25.36 |  | How does adding the scribe change the account of interest?
The discussion compares prohibitions concerning interest with the warning about a stumbling block. Its four categories are lender, borrower, guarantor and witnesses. Treating the scribe as an additional participant increases the category count by one, regardless of the number of witnesses. -/
theorem scribe (included : Bool) :
    ScribeAmongTheUsuryViolators.violators included =
      ScribeAmongTheUsuryViolators.violators false + 1 ↔ included = true := by
  obtain ⟨four,five⟩ := ScribeAmongTheUsuryViolators.textualCase.2
  cases included
  · rw [four]
    decide
  · rw [four,five]
    decide

/-! Lev.19.14 Exo.18.20 Isa.57.14 Lev.15.31 Lev.18.30 |  | Does the absence of a direct command settle the question of marking graves?
The discussion assembles several possible scriptural grounds for giving notice. In its two-source model a protective rule can still require a marker when no direct Torah obligation has been established. -/
theorem markers (direct protective : Bool) :
    VersesForMarkingGraves.fenceRequired direct protective = true ↔
    (direct = true ∨ protective = true) := by
  cases direct
  · rw [(VersesForMarkingGraves.consequence protective).2]
    simp
  · cases protective <;> decide

/-! Lev.19.14 |  | Why might the invitation at the door fail?
In the story a guest objects to the presence of white mules. An invitation alone does not settle whether he enters to eat. In the two-condition account, removing the objection matters only if the invitation has been made. -/
theorem doorway (invited : Bool) :
    WhiteMulesAtTheDoor.eatsThere false invited ≠
    WhiteMulesAtTheDoor.eatsThere true invited ↔ invited = true := by
  rw [(WhiteMulesAtTheDoor.textualCase invited).2]
  cases invited <;> decide

/-! Lev.19.16 Pro.11.13 |  | Can the court report the outcome while withholding the individual votes?
In a three-person court, compare one and two votes for liability. A majority settles the outcome. The separate restriction on revealing votes still applies. Both an affirmative verdict and a permissible report require two votes and a report that preserves confidentiality. -/
theorem report (votes : Nat) (reveals : Bool) (casesOfInterest : votes = 1 ∨ votes = 2) :
    (TheGreatestJudgeAnnouncesTheMajority.liableVerdict votes = true ∧
     SecretAfterTwentyTwoYears.maySay reveals = true) ↔
    (votes = 2 ∧ reveals = false) := by
  rw [(SecretAfterTwentyTwoYears.textualCase reveals).2]
  obtain ⟨two,one⟩ := TheGreatestJudgeAnnouncesTheMajority.textualCase.2
  rcases casesOfInterest with rfl | rfl
  · rw [one]
    simp
  · rw [two]
    simp

/-! Lev.19.16 Pro.11.13 |  | Which written verdict omits the judges’ names?
Rabbi Yoḥanan records the decision alone. Reish Lakish identifies the judges on each side. In the model of these two positions the choice of the second wording can be recovered from whether the names appear. The dispute concerns the written record. -/
theorem record (lakish : Bool) :
    (if lakish then VerdictWording.namesJudges Catalog.«rabbi-shimon-b-lakish»
     else VerdictWording.namesJudges Catalog.«rabbi-yochanan-b-napacha») = true ↔
    lakish = true := by
  obtain ⟨one,two⟩ := VerdictWording.textualCase.2
  rw [one,two]
  cases lakish <;> decide

/-! Lev.19.17 |  | When does the doubled expression for correction call for another attempt?
One reading of the repeated verb asks whether the first appeal was accepted. In the case of a witnessed wrong, a further appeal belongs to the case where the first went unheeded. The model holds the observation of the act fixed. -/
theorem correction (accepted : Bool) :
    TwoBirdsForTheChatterer.rebukeAgain true accepted = true ↔ accepted = false := by
  rw [(TwoBirdsForTheChatterer.consequence true accepted).2]
  simp

/-! Lev.19.18 |  | Can a verbal analogy alone carry the ethical conclusion?
Three discussions of the duty of care use a second premise in addition to an analogy or comparison. Each has its own application. With the other premises granted, all three arguments succeed together exactly when all three additional premises hold. The flags record acceptance of the respective premises, without equating their historical meanings. -/
theorem additionalGrounds (ranking care preference : Bool) :
    (BeautifulDeathAndTheSword.freemanBySword true ranking = true ∧
     MoltenLeadAndKindDeath.moltenLead true care = true ∧
     StoningPlaceThreeHeights.extraHeight true preference = true) ↔
    ¬ (ranking = false ∨ care = false ∨ preference = false) := by
  rw [(BeautifulDeathAndTheSword.consequence ranking).2,
      (MoltenLeadAndKindDeath.textualCase true care).2,
      (StoningPlaceThreeHeights.consequence preference).2]
  cases ranking <;> cases care <;> cases preference <;> decide

/-! Lev.19.18 |  | How does the stated purpose affect the case involving a parent?
Two explanations of the exemption appeal respectively to care for a neighbour and comparison with another law. In the case described, the healing purpose makes the difference to liability. This formulation reports the legal distinction in the discussion. -/
theorem purpose (healing : Bool) :
    BloodlettingForAFather.liable true healing = false ↔ healing = true := by
  obtain ⟨yes,no⟩ := BloodlettingForAFather.consequence.2
  cases healing
  · rw [no] <;> decide
  · rw [yes] <;> decide

/-! Lev.19.18 Deu.21.9 |  | How does the duty of care limit an inference by analogy?
The discussion draws a comparison from Deuteronomy and then challenges an extension of it. Even granting the comparison, its further inference is blocked when the duty to choose the more humane alternative is applied. This isolates a limit on the analogy. -/
theorem limit (care : Bool) :
    ChooseAGoodDeath.atNape true care = false ↔ care = true := by
  obtain ⟨initial,limited⟩ := (ChooseAGoodDeath.consequence true).2
  cases care
  · rw [initial] <;> decide
  · rw [limited] <;> decide

/-! Lev.19.18 |  | Does the duty toward a neighbour support combining the two judgments?
The discussion rejects a proposal to accumulate two penalties and appeals to the duty to love one’s neighbour. In the two proposals considered, acceptance and accumulation exclude one another. -/
theorem alternative (combine : Bool) :
    ChooseOneDeath.accepted combine = true ↔ combine = false := by
  cases combine
  · rw [ChooseOneDeath.consequence.2]
    decide
  · rw [(ChooseOneDeath.textualCase true).2.mpr rfl]
    decide

/-! Lev.19.18 |  | How narrow is the time distinction drawn from consideration for a spouse?
The Niddah discussion appeals to love of one’s neighbour in a question about marital privacy. Its two-period model singles out daytime. Reversing the negative criterion shows exactly which time falls within this particular restriction. -/
theorem privacy (day : Bool) :
    NailsAndDaytime.forbiddenTime day = true ↔ day = true := by
  have h := (NailsAndDaytime.consequence day).2
  cases day <;> simp_all

/-! Lev.19.18 Deu.17.7 |  | Does the ethical principle replace the separate scriptural grounds?
The discussion invokes care for one’s neighbour and then asks two distinct questions of textual authority. Count one source for each question as the imported argument does. A single citation for the pair would leave one of those two requirements unaccounted for. -/
theorem authorities (supplied : Nat) :
    supplied = 1 + 1 ↔ supplied = 2 := by
  have two := (StoningPlaceHeight.consequence 1 1).2 rfl rfl
  exact ⟨fun h => h.trans two, fun h => h.trans two.symm⟩

/-! Lev.19.19 |  | Can two accounts of mixed planting be reconciled without deciding who sowed?
One account states Rabbi Akiva’s rule directly. The other lets the interpreter select an opinion. Fix the case of someone who maintains existing growth. The two results coincide if the person sowed it or if the broader opinion governs. -/
theorem planting (sowed akiva : Bool) :
    MaintainingDiverseKinds.flogged sowed true akiva =
      SustainingDiverseKinds.flogged sowed true ↔
    (sowed = true ∨ akiva = true) := by
  rw [(SustainingDiverseKinds.textualCase sowed).2]
  cases sowed
  · rw [(MaintainingDiverseKinds.textualCase akiva).2]
    simp
  · rw [(MaintainingDiverseKinds.consequence true akiva).2]
    simp

/-! Lev.19.19 |  | Can the same witness description establish both cases in the comparison?
The discussion distinguishes observing characteristic behaviour from witnessing the act itself in a case involving animals. Compare the two evidentiary tests on the same report. They agree precisely when the two observations have the same truth value. -/
theorem testimony (appearance direct : Bool) :
    WitnessesToCrossbreeding.liable false appearance direct =
      WitnessesToCrossbreeding.liable true appearance direct ↔ appearance = direct := by
  obtain ⟨one,two⟩ := (WitnessesToCrossbreeding.textualCase appearance direct).2
  rw [one,two]

/-! Lev.19.20 |  | Does a payment change the result once the document question is settled?
Rabbi Shimon reports an interpretation in Rabbi Akiva’s name that turns on the document of release. Compare the case of payment with the case of no payment, holding the document fixed. Both secure release exactly when the document is present. -/
theorem release (document : Bool) :
    (DocumentNotMoneyFreesTheMaidservant.completes document true = true ∧
     DocumentNotMoneyFreesTheMaidservant.completes document false = true) ↔
    document = true := by
  rw [(DocumentNotMoneyFreesTheMaidservant.consequence document true).2,
    (DocumentNotMoneyFreesTheMaidservant.consequence document false).2]
  simp

/-! Lev.19.20 Lev.19.21 |  | Which judicial finding does Rava connect to the offering?
The verse about an offering follows the clause about a judicial consequence for the woman. Rava reads the two together. Holding the underlying act fixed, the absence of the first consequence removes the second obligation in that account. -/
theorem subsequentOffering (first : Bool) :
    ¬ ThreeJudgesAtTheFlogging.manBringsOffering first true = true ↔ first = false := by
  rw [(ThreeJudgesAtTheFlogging.consequence first).2]
  cases first <;> decide

/-! Lev.19.23 |  | When does a covering count as a guard of the fruit?
The discussion asks whether a part protects the fruit both on the plant and after removal. Test the two stages independently. Losing either condition excludes it from the category in this reading of the first three years. -/
theorem covering (attached detached : Bool) :
    ¬ GuardOfTheFruit.guardsFruit attached detached = true ↔
    (attached = false ∨ detached = false) := by
  rw [(GuardOfTheFruit.consequence attached detached).2.1]
  cases attached <;> cases detached <;> decide

/-! Lev.19.23 |  | Does the ruling on dyed wool prove that the dye remains a substance?
The argument considers two grounds for the same result. One is the continuing presence of the dye and the other is the prohibition of visible benefit. The latter can account for the ruling even without the former. -/
theorem dye (substance visible : Bool) :
    OrlaDyeIsVisibleBenefit.mustBurn substance visible = true ↔
    (substance = true ∨ visible = true) := by
  cases substance
  · cases visible
    · decide
    · rw [(OrlaDyeIsVisibleBenefit.consequence false).2]
      decide
  · rw [(OrlaDyeIsVisibleBenefit.textualCase visible).2]
    simp

/-! Lev.19.26 |  | Does every judicial meeting entail the fast?
Rabbi Akiva reads the words about eating over blood as applying to the court on a particular day of judgment. The institution and the day are both conditions. A meeting only to examine a case would leave the second condition unmet. -/
theorem fast (sentenceCarriedOut court : Bool) :
    ¬ JudgesWhoExecutedTasteNothing.fastsThatDay sentenceCarriedOut court = true ↔
    (sentenceCarriedOut = false ∨ court = false) := by
  rw [(JudgesWhoExecutedTasteNothing.consequence sentenceCarriedOut court).2]
  cases sentenceCarriedOut <;> cases court <;> decide

/-! Lev.19.29 |  | What does public knowledge change in the example of distant households?
The concern is that descendants in different places might fail to recognise a family relationship. The reply appeals to the public knowledge of the marriages. Within this argument that publicity removes the particular risk under discussion. -/
theorem known (publicKnowledge : Bool) :
    KnownMarriagesAbroad.risk publicKnowledge = true ↔ publicKnowledge = false := by
  have h := (KnownMarriagesAbroad.textualCase publicKnowledge).2
  cases publicKnowledge <;> simp_all

/-! Lev.19.29 |  | Is uncertainty itself enough for a definite classification?
Abaye and Rava differ about what follows from uncertain parentage. With the underlying uncertainty fixed, the model assigns a definite legal status only on Abaye’s reading. The distinction describes the two interpretations and makes no finding about any person. -/
theorem uncertain (abaye : Bool) :
    UncertainMamzerAsDefinite.treatedAsMamzer true abaye = false ↔ abaye = false := by
  rw [(UncertainMamzerAsDefinite.textualCase abaye).2]

/-! Lev.19.31 |  | What premise does the example of the Hebrew word al challenge?
A proposed grammatical rule links the negative particle to an exemption. Leviticus supplies a counterexample in the ensuing objection. The equivalence records the proposal so that a counterexample can be recognised without endorsing the premise. -/
theorem grammar (particle : Bool) :
    BoundaryEruvLashes.lashes particle = true ↔ particle = false := by
  have h := (BoundaryEruvLashes.consequence particle).2
  cases particle <;> simp_all

/-! Lev.19.32 Lev.19.33 Ezk.36.8 Isa.1.25 Psa.74.11 |  | What follows from placing two blessings in succession?
The exposition uses the prophetic passages to order the gathering and judgment. It later uses the adjacency of the elder and the stranger in Leviticus to discuss the place of converts in the blessing for the righteous. Keep the order claim and the inclusion claim distinct. -/
theorem sequence (position : Nat) (converts : Bool) :
    (IngatheringThenJudgmentThenHeretics.order 10 = position ∧
     IngatheringThenJudgmentThenHeretics.includes true converts = true) ↔
    (position = 11 ∧ converts = true) := by
  rw [(IngatheringThenJudgmentThenHeretics.textualCase 10).2 rfl,
      (IngatheringThenJudgmentThenHeretics.consequence converts).2,eq_comm (a := 11)]

/-! Lev.19.35 Lev.19.36 |  | When do the two accounts of fair weights give the same result?
The discussions distinguish the treatment of the weights from the state of the liquid. Fix the adverse treatment in both models. With that condition removed from both, only the separate liquid objection can make the two tests disagree. -/
theorem measures (altered liquid : Bool) :
    MeasuresOfLandAndWeight.fairWeight altered liquid =
      MesuraOneThirtySixthOfALog.fair altered true ↔
    (altered = true ∨ liquid = false) := by
  cases altered
  · rw [(MesuraOneThirtySixthOfALog.textualCase true).2.2]
    cases liquid
    · rw [(MeasuresOfLandAndWeight.consequence false).2.2]
      decide
    · decide
  · rw [(MeasuresOfLandAndWeight.consequence liquid).2.1,
      (MesuraOneThirtySixthOfALog.textualCase true).2.1]
    simp

end Bible.HolinessAgreements

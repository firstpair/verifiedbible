import VerifiedTalmud.HunaAndRelativeRighteousness
import VerifiedTalmud.HoniAsksForTheRightRain
import VerifiedTalmud.ProudManNotAcceptedAtHome
import VerifiedTalmud.WhoTestifiesAgainstAPerson
import VerifiedTalmud.DayAndNightStatus
import VerifiedTalmud.SunMoonAscent
import VerifiedTalmud.AmosAndIsaiahFrameTheRepeatedSequence
import VerifiedTalmud.FirstRainInNisanForJoel
import VerifiedTalmud.LaborOnThePublicFast
import VerifiedTalmud.SongInTheHouse
import VerifiedTalmud.StepsInChoosing
import VerifiedTalmud.PrisonerAndThePaschalLamb
import VerifiedTalmud.WheatFieldSownWithBarley
import VerifiedTalmud.LatePrayerAndTheWordNugei

namespace Bible.CoastAgreements
open Talmud

/-! Hab.1.13 | habakkuk | When does a relative comparison leave exactly one intermediate level?
The prophet asks why a wicked person swallows someone more righteous. Rav Huna distinguishes relative and complete righteousness. On the imported illustrative integer scale the two endpoints must be exactly two steps apart to leave just one intermediate rank. -/
theorem relative (lower ceiling : Nat) :
    (∃ b, HunaAndRelativeRighteousness.intermediate lower b ceiling ∧ ∀ d, HunaAndRelativeRighteousness.intermediate lower d ceiling → d = b) ↔
      ceiling = lower + 2 := by
  exact (HunaAndRelativeRighteousness.consequence lower ceiling).2

/-! Hab.2.1 | habakkuk | When does Honi take his stand like the waiting prophet?
The discussion compares Honi’s stance to Habakkuk’s watch. Fix an initial prayer. Under the account’s rule the circle follows precisely when the rain has yet to fall. -/
theorem watch (rained : Bool) :
    HoniAsksForTheRightRain.drewCircle true rained = true ↔ rained = false := by
  exact (HoniAsksForTheRightRain.textualCase rained).2

/-! Hab.2.1 | habakkuk | Why can the first rain still leave Honi waiting?
Once rain has begun, the discussion distinguishes a trickle, a furious downpour and the rain requested. The final test excludes both extremes. -/
theorem rain (trickle furious : Bool) :
    HoniAsksForTheRightRain.asAsked trickle furious = true ↔ trickle = false ∧ furious = false := by
  exact (HoniAsksForTheRightRain.consequence trickle furious).2

/-! Hab.2.5 | habakkuk | Can a welcome from strangers overcome pride in this reading?
The saying about the proud man at home is modeled with two inputs. Even when strangers would welcome him, pride bars acceptance in this model. -/
theorem welcome (proud strangers : Bool) :
    ProudManNotAcceptedAtHome.accepted proud strangers = true ↔ proud = false ∧ strangers = true := by
  obtain ⟨no, yes⟩ := (ProudManNotAcceptedAtHome.textualCase strangers).2
  cases proud
  · rw [yes]
    simp
  · rw [no]
    simp

/-! Hab.2.11 | habakkuk | Why do the stone and beam count twice in one list and once in another?
Count the stone and beam separately in the exchange. The discussion groups them as one house when listing the house, angels, soul and limbs as four alternative answers. A count of answers twice the size of this exchange follows under those conventions. -/
theorem house (stone beam house angels soul limbs : Nat)
    (s : stone = 1) (b : beam = 1) (h : house = 1) (a : angels = 1)
    (r : soul = 1) (l : limbs = 1) :
    ∀ n, n = house + angels + soul + limbs ↔ n = 2 * (stone + beam) := by
  rw [(WhoTestifiesAgainstAPerson.textualCase stone beam).2 s b, (WhoTestifiesAgainstAPerson.consequence house angels soul limbs).2 h a r l]
  intro n
  rfl

/-! Hab.3.6 | habakkuk | How does the reading about daily study account for every day?
The wordplay reads the everlasting ways as laws studied daily. Count distinct days of study within the span. The bound rules out a count inflated by studying twice on one day. -/
theorem daily (studied days : Nat) (within : studied ≤ days) :
    days - studied = 0 ↔ studied = days := by
  exact ⟨fun h => by omega, (DayAndNightStatus.consequence studied days).2⟩

/-! Hab.3.11 | habakkuk | How many word positions separate the last sun from the request?
In the Nedarim discussion the citation leads to the ascent of sun and moon and a request about the son of Amram. Use the last sun position and the request at word 39, counting from zero in that paragraph. -/
theorem sun (gap : Nat) :
    SunMoonAscent.afterSun.getLast?.map (fun i => 39 - i) = some gap ↔ gap = 13 := by
  rw [SunMoonAscent.consequence.2.1]
  simp [eq_comm]

/-! Jol.1.4 | joel-h3100t | Where does the repeated verb fall in the three clauses?
The quotation in Shabbat describes what each successive eater consumes. The Hebrew verb appears at equal four-word intervals. The positions here count from zero in the Talmud paragraph. -/
theorem chain (position : Nat) :
    position ∈ AmosAndIsaiahFrameTheRepeatedSequence.hits ↔ position = 24 ∨ position = 28 ∨ position = 32 := by
  have positions : AmosAndIsaiahFrameTheRepeatedSequence.hits = [24,28,32] := AmosAndIsaiahFrameTheRepeatedSequence.textualCase.2.1
  rw [positions]
  simp

/-! Jol.1.4 Jol.2.23 | joel-h3100t | Why does first rain in the first month need a special explanation?
The discussion sets Joel’s exceptional year of crop loss beside the usual season. In its calendar the first month is Nisan and the eighth is the usual month for first rain. -/
theorem season (exceptional : Bool) :
    FirstRainInNisanForJoel.firstRainMonth exceptional = 1 ↔ exceptional = true := by
  obtain ⟨first, eighth⟩ := FirstRainInNisanForJoel.consequence.2
  cases exceptional
  · rw [eighth]
    decide
  · rw [first]
    simp

/-! Jol.1.14 | joel-h3100t | What changes when a fast is compared to a solemn assembly?
An explanation based on pleasure leaves some work outside the rule. Including work changes the test exactly for activity classed as work without pleasure. -/
theorem assembly (pleasure work : Bool) :
    LaborOnThePublicFast.covered pleasure work ≠ pleasure ↔ work = true ∧ pleasure = false := by
  exact (LaborOnThePublicFast.textualCase pleasure work).2

/-! Zep.2.14 | zephaniah-h6846h nineveh | Which detail of the deserted house does the saying reuse?
The discussion pairs singing in a house with ruin at its threshold. The flag describes the association in that saying. It supplies no general prediction about houses where people sing. -/
theorem song (sings : Bool) :
    SongInTheHouse.ruin sings = true ↔ sings = true := by
  exact (SongInTheHouse.textualCase sings).2

/-! Zep.3.6 Zep.3.7 | zephaniah-h6846h | Who is meant to learn from the fate of the nations?
Yevamot reads the sequence as a warning addressed to Israel. The model records the purpose assigned to the calamity. Whether that audience actually takes instruction is a different question. -/
theorem warning (forIsrael : Bool) :
    StepsInChoosing.onAccount forIsrael = true ↔ forIsrael = true := by
  exact (StepsInChoosing.consequence forIsrael).2

/-! Zep.3.13 | zephaniah-h6846h | Which two conditions matter for relying on a promised release?
The remnant’s truthful speech enters a discussion about a prisoner’s Passover offering. The model allows relying on the promise in a Jewish prison or on access within the wall of Beit Pagei. The negative case requires both grounds to fail. -/
theorem release (prison inside : Bool) :
    PrisonerAndThePaschalLamb.aloneForHim prison inside = false ↔ prison = false ∧ inside = false := by
  exact (PrisonerAndThePaschalLamb.textualCase prison inside).2

/-! Zep.3.13 | zephaniah-h6846h | Does a gentler crop justify changing the agreement?
A tenant agrees to sow wheat. The suggested switch to barley burdens the field less. Rabban Shimon ben Gamliel still requires keeping the agreed crop. The other view permits this change. -/
theorem barley (lighter strictView : Bool) :
    WheatFieldSownWithBarley.maySwitchCrop lighter strictView = true ↔ lighter = true ∧ strictView = false := by
  exact (WheatFieldSownWithBarley.textualCase lighter strictView).2

/-! Zep.3.18 | zephaniah-h6846h | How can the same hour be late for one prayer and timely for another?
Berakhot relates the difficult word nugei to lateness. At hour seven the morning deadline has passed and the additional prayer is at its boundary. The hour limits belong to the discussion. -/
theorem seventh (additional : Bool) :
    LatePrayerAndTheWordNugei.late (if additional then 1 else 0) 7 = true ↔ additional = false := by
  obtain ⟨_, timely, late⟩ := LatePrayerAndTheWordNugei.textualCase.2
  cases additional
  · change LatePrayerAndTheWordNugei.late 0 7 = true ↔ false = false
    rw [late]
    simp
  · change LatePrayerAndTheWordNugei.late 1 7 = true ↔ true = false
    rw [timely]
    simp

end Bible.CoastAgreements

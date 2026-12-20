import Bible.Catalog
import VerifiedTalmud.FiveIntermediateDaysInTheArgument
import VerifiedTalmud.MatzaOptionalExceptTheFirstNight
import VerifiedTalmud.SeasonOfTevetAndTheFullMoon
import VerifiedTalmud.TwoLoavesLeftOvernight

namespace Bible.FeastOfUnleavenedBread

/-! Exo.12.15 Exo.12.17 Exo.12.18 Exo.12.20 Exo.13.6 Exo.13.7 Lev.23.6 Num.28.17 Ezk.45.21 | azymes | How can the fourteenth and twenty-first at evening delimit a seven-day feast beginning on the fifteenth?
The endpoints in Exodus are evening boundaries. Taking day labels after the first boundary up to and including the last gives fifteen through twenty-one, the seven days counted from the fifteenth in Leviticus and Numbers. -/
theorem evenings (first last : Catalog.Entry → Nat)
    (openAt : first Catalog.azymes = 14)
    (closeAt : last Catalog.azymes = 21) :
    last Catalog.azymes - first Catalog.azymes = 7 ∧
      ∀ d, first Catalog.azymes < d ∧ d ≤ last Catalog.azymes ↔ ∃ i : Nat, i < 7 ∧ d = 15 + i := by
  refine ⟨by omega,fun d => ?_⟩
  constructor
  · intro bounds
    exact ⟨d-15,by omega,by omega⟩
  · rintro ⟨i,hi,hd⟩
    omega

/-! Exo.23.15 Exo.34.18 Deu.16.8 | abib | Which dates are the intermediate days once the feast is numbered from the fifteenth?
Exodus gives seven days in the month of new corn. Deuteronomy distinguishes the final assembly. In the view that sets aside the two endpoints, the five intermediate dates run from the sixteenth to the twentieth. The lower bound prevents subtraction on natural numbers from erasing an earlier date. -/
theorem inside (day : Catalog.Entry → Nat) :
    15 ≤ day Catalog.abib ∧ Talmud.FiveIntermediateDaysInTheArgument.innerDay (day Catalog.abib - 14) ↔
      16 ≤ day Catalog.abib ∧ day Catalog.abib ≤ 20 := by
  rw [(Talmud.FiveIntermediateDaysInTheArgument.textualCase _).2]
  omega

/-! Exo.12.15 Exo.13.6 Deu.16.8 | azymes | Does separating the last assembly shorten the seven days of Azymes?
The discussion of the obligation to eat compares six days and the seventh. Counting the first six as one block and the assembly as a single day leaves exactly seven calendar days. -/
theorem sixAndOne (block finalDay : Catalog.Entry → Nat)
    (assembly : finalDay Catalog.azymes = 1) :
    Talmud.MatzaOptionalExceptTheFirstNight.festivalDays (block Catalog.azymes) (finalDay Catalog.azymes) = 7 ↔
      block Catalog.azymes = 6 := by
  constructor
  · unfold Talmud.MatzaOptionalExceptTheFirstNight.festivalDays
    omega
  · exact fun six => (Talmud.MatzaOptionalExceptTheFirstNight.textualCase _ _).2 six assembly

/-! Deu.16.1 Est.3.7 Est.11.2 | abib | What is the boundary between two calendar decisions in the month called Nisan in Esther?
The law speaks of the month of new corn. Esther calls the first month Nisan and dates the dream to its first day. The imported seasonal calculation asks how far into that month the season of Tevet lasts. It distinguishes the fifteenth and sixteenth. It does not assign the dream to either day. -/
theorem season (ending : Catalog.Entry → Nat)
    (near : ending Catalog.abib = 15 ∨ ending Catalog.abib = 16) :
    Talmud.SeasonOfTevetAndTheFullMoon.intercalate (ending Catalog.abib) = true ↔ ending Catalog.abib = 16 := by
  obtain ⟨yes,no⟩ := Talmud.SeasonOfTevetAndTheFullMoon.textualCase.2
  rcases near with h | h
  · rw [h,no]
    decide
  · rw [h,yes]
    decide

/-! 2Ch.30.13 2Ch.30.21 2Ch.30.23 2Ch.35.17 Ezr.6.22 | azymes | How much longer is the assembly that agrees to a second seven days?
The first assembly in the second month keeps the seven days, then agrees to seven more. The accounts under Josias and in Ezra give the seven-day measure. The additional week doubles the first period without changing the length assigned to the feast. -/
theorem extraWeek (ordinary extra : Catalog.Entry → Nat)
    (week : ordinary Catalog.azymes = 7) :
    extra Catalog.azymes = 7 ↔ ordinary Catalog.azymes + extra Catalog.azymes = 2 * ordinary Catalog.azymes := by
  omega

/-! Exo.34.22 Num.28.26 Deu.16.9 Deu.16.10 | weeks | What does the seven-week count imply for the day of the new offering?
The firstfruits of wheat are associated with Weeks. Deuteronomy counts seven weeks from the first use of the sickle. Taking the festival as the day after seven complete weeks, it is forty-nine days later, or day fifty with that first day numbered one. -/
theorem weeks (start festival : Catalog.Entry → Nat) :
    festival Catalog.weeks = start Catalog.weeks + 7 * 7 ↔
      start Catalog.weeks ≤ festival Catalog.weeks ∧ festival Catalog.weeks - start Catalog.weeks + 1 = 50 := by
  omega

/-! Num.28.26 Lev.23.16 Lev.23.17 | weeks | How does festival status affect the two sanctified loaves left overnight in the discussion?
The new offering of firstfruits is connected with two loaves. In the case where they are holy, the imported rule bars immediate burning on the festival and allows it on a nonfestival day. -/
theorem loaves (festival : Catalog.Entry → Bool) :
    Talmud.TwoLoavesLeftOvernight.burnNow (festival Catalog.weeks) true = true ↔ festival Catalog.weeks = false := by
  obtain ⟨onDay,later⟩ := (Talmud.TwoLoavesLeftOvernight.textualCase true).2
  cases festival Catalog.weeks
  · rw [later]
    decide
  · rw [onDay]
    decide

/-! Deu.16.16 2Ch.8.13 | azymes weeks booths-festival sabbath new-moon | Are the sabbaths and new moons counted among the three annual appearances?
The appearances are listed at Unleavened Bread, Weeks and Tabernacles. The schedule in Chronicles mentions sabbaths and new moons before the three annual feasts. Counting all five as annual appearances would conflate frequencies. -/
theorem three :
    let annual := [Catalog.azymes,Catalog.weeks,Catalog.«booths-festival»]
    let schedule := [Catalog.sabbath,Catalog.«new-moon»] ++ annual
    annual.length = 3 ∧ schedule.length = 5 ∧ schedule.Nodup ∧
      schedule.drop 2 = annual ∧ Catalog.weeks ∈ annual ∧ Catalog.sabbath ∉ annual ∧ Catalog.«new-moon» ∉ annual := by
  decide

/-! 2Ma.12.31 2Ma.12.32 | weeks pentecost-ma | How does the march against Gorgias fall in relation to the return to Jerusalem?
Weeks is near at the return. The march takes place after Pentecost. Reading the two names as marking the same feast orders the two movements without supplying a duration for their separation. -/
theorem pentecost (whenAt : Catalog.Entry → Nat)
    (returnAt march : Nat)
    (near : returnAt < whenAt Catalog.weeks)
    (same : whenAt Catalog.weeks = whenAt Catalog.«pentecost-ma»)
    (after : whenAt Catalog.«pentecost-ma» < march) : returnAt + 2 ≤ march := by
  omega

def title (k : Catalog.Entry) := if k = Catalog.azymes then "המצות" else if k = Catalog.passover then "הפסח" else ""

/-! Exo.23.15 Exo.34.18 Ezk.45.21 | azymes passover | What terms distinguish the two festival names in the Hebrew passages?
Both Exodus commands open with the same eight words about keeping the feast and eating for seven days. The prophet names the pasch and then mentions the bread in the same verse. In both contexts the food can appear without the article of the festival title. -/
theorem names :
    let first := ["את","חג","המצות","תשמר","שבעת","ימים","תאכל","מצות","כאשר","צויתך"]
    let later := ["את","חג","המצות","תשמר","שבעת","ימים","תאכל","מצות","אשר","צויתך"]
    let prophet := ["יהיה","לכם","הפסח","חג","שבעות","ימים","מצות","יאכל"]
    first.take 8 = later.take 8 ∧ first[2]? = some (title Catalog.azymes) ∧
      prophet[2]? = some (title Catalog.passover) ∧ prophet[6]? = first[7]? ∧
      first[7]? ≠ first[2]? := by
  decide

end Bible.FeastOfUnleavenedBread

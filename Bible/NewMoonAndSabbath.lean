import Bible.Catalog
import VerifiedTalmud.JoyfulFestivalsOfBabylonia
import VerifiedTalmud.IntercalationPlaceAndTime

namespace Bible.NewMoonAndSabbath

/-! 1Sa.20.5 1Sa.20.18 1Sa.20.24 1Sa.20.25 1Sa.20.27 1Sa.20.34 | new-moon david jonathan | Does the repeated empty place at the new moon mean that no one else was missing a meal?
David and Jonathan speak beforehand of the coming meal. The place of David is empty twice. Jonathan then also refrains from eating. Counting the two occasions for David and the later refusal by Jonathan gives three missed meals across two people. -/
theorem seat :
    let first := [(Catalog.«new-moon»,Catalog.david)]
    let later := [(Catalog.«new-moon»,Catalog.david),(Catalog.«new-moon»,Catalog.jonathan)]
    let missed := (first ++ later).map Prod.snd
    missed.length = 3 ∧ missed.count Catalog.david = 2 ∧ missed.eraseDups = [Catalog.david,Catalog.jonathan] := by
  decide

/-! 2Ki.4.23 | new-moon sabbath | Does the question about the woman’s journey forbid a visit on an ordinary day?
The husband points out that it is neither new moon nor sabbath. The woman nevertheless intends to go. Her intended visit is a counterexample to making either observance necessary for an intention to visit. -/
theorem visit (today : Catalog.Entry → Prop)
    (visit : Prop)
    (ordinary : ¬ today Catalog.«new-moon» ∧ ¬ today Catalog.sabbath)
    (intent : visit) : ¬ (visit → today Catalog.«new-moon» ∨ today Catalog.sabbath) := by
  exact fun h => (h intent).elim ordinary.1 ordinary.2

/-! 1Ch.23.31 2Ch.2.4 2Ch.8.13 2Ch.31.3 Ezr.3.5 Neh.10.33 Ezk.45.17 | new-moon | Do the regular offerings and the monthly offering describe exclusive schedules?
The Levitical service, Solomon’s provision, the king’s contribution and the postexilic lists give recurring duties. In Ezechiel the prince supplies the offerings. Ezra mentions the continual offering and also the new moons. Under both requirements a day of new moon has both duties, regardless of whether it is a sabbath. -/
theorem offerings (continual : Nat → Prop)
    (appointed offered : Catalog.Entry → Nat → Prop)
    (regular : ∀ d, continual d)
    (monthly : ∀ d, appointed Catalog.«new-moon» d → offered Catalog.«new-moon» d) :
    ∀ d, appointed Catalog.«new-moon» d → continual d ∧ offered Catalog.«new-moon» d := by
  exact fun d h => ⟨regular d,monthly d h⟩

/-! Jdt.8.6 1Ma.10.34 Col.2.16 | sabbath new-moon | What survives a change in the order and purpose of these three lists of observances?
Judith’s exceptions concern fasting. The letter grants immunity for feasts, sabbaths and new moons. Colossians concerns judgment over an observance. Restricting the lists to their two recurring time names preserves the same pair, in reverse order in the letter to Colossae. -/
theorem threeLists :
    let fast := [Catalog.sabbath,Catalog.«new-moon»]
    let immunity := [Catalog.sabbath,Catalog.«new-moon»]
    let judgment := [Catalog.«new-moon»,Catalog.sabbath]
    fast = immunity ∧ judgment = fast.reverse ∧ judgment ≠ fast ∧
      Catalog.sabbath ∈ judgment ∧ Catalog.«new-moon» ∈ fast := by
  decide

/-! 1Ma.10.34 | new-moon | How long is a protected interval with three days on either side of a solemn day?
The promise includes the day and the three days before and after it. For any such date at least three days after the calendar origin the closed interval contains seven dates. Distinct solemnities may have overlapping intervals. -/
theorem interval (day : Catalog.Entry → Nat)
    (late : 3 ≤ day Catalog.«new-moon») :
    day Catalog.«new-moon» + 3 + 1 - (day Catalog.«new-moon» - 3) = 7 ∧
      ∀ t, (day Catalog.«new-moon» - 3 ≤ t ∧ t ≤ day Catalog.«new-moon» + 3) ↔
        (t ≤ day Catalog.«new-moon» ∧ day Catalog.«new-moon» - t ≤ 3) ∨
        (day Catalog.«new-moon» < t ∧ t - day Catalog.«new-moon» ≤ 3) := by
  constructor
  · omega
  · intro t
    omega

/-! Psa.80.4 | new-moon | Which part of the calendar ruling survives both views about place?
The Psalm pairs the trumpet at the new moon with the day of solemnity. The discussion uses the verse in a ruling about the calendar. On the stricter view the act must take place in Judea as well as by day. Under either view an act at night fails. -/
theorem trumpet (inJudea daylight : Catalog.Entry → Bool) :
    (∀ strict, Talmud.IntercalationPlaceAndTime.stands strict (inJudea Catalog.«new-moon») (daylight Catalog.«new-moon») = true) ↔
      inJudea Catalog.«new-moon» = true ∧ daylight Catalog.«new-moon» = true := by
  obtain ⟨lenient,strict⟩ := (Talmud.IntercalationPlaceAndTime.textualCase (inJudea Catalog.«new-moon»)).2
  cases daylight Catalog.«new-moon»
  · constructor
    · intro h
      have x := h true
      rw [(Talmud.IntercalationPlaceAndTime.consequence _ _).2] at x
      contradiction
    · simp
  · simp only [and_true]
    exact ⟨fun h => strict.mp (h true),fun h s => by cases s <;> first | exact lenient | exact strict.mpr h⟩

/-! Isa.1.13 Isa.1.14 Hos.2.11 | new-moon | Can a notice about the end of mirth be applied to every celebration everywhere?
The prophets speak of new moons, sabbaths and other solemnities. The discussion distinguishes a land included in the sentence from one outside it. For any occasion treated as a festival the presence of joy under that rule is equivalent to exclusion from the sentence. -/
theorem joy (cursed feast : Catalog.Entry → Bool)
    (counts : feast Catalog.«new-moon» = true) :
    Talmud.JoyfulFestivalsOfBabylonia.joyful (cursed Catalog.«new-moon») (feast Catalog.«new-moon») = true ↔
      cursed Catalog.«new-moon» = false := by
  rw [counts]
  obtain ⟨yes,no⟩ := (Talmud.JoyfulFestivalsOfBabylonia.textualCase true).2
  cases cursed Catalog.«new-moon»
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Ezk.46.1 Ezk.46.3 Ezk.46.4 Ezk.46.6 | new-moon sabbath | Must an open east gate identify the sabbath in this schedule?
The gate opens on the sabbath and on the new moon. Both offerings have six lambs. The new moon list also names a calf. If a monthly opening falls on an ordinary weekday, an open gate and six lambs still cannot identify the sabbath. -/
theorem eastGate (today : Catalog.Entry → Prop)
    (lambs : Catalog.Entry → Nat)
    (monthly : today Catalog.«new-moon»)
    (weekday : ¬ today Catalog.sabbath)
    (count : lambs Catalog.«new-moon» = 6)
    (opened : Prop)
    (rule : today Catalog.sabbath ∨ today Catalog.«new-moon» → opened) :
    opened ∧ lambs Catalog.«new-moon» = 6 ∧ ¬ (opened → today Catalog.sabbath) := by
  have openGate := rule (.inr monthly)
  exact ⟨openGate,count,fun h => weekday (h openGate)⟩

end Bible.NewMoonAndSabbath

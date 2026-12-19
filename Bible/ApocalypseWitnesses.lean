import Bible.Catalog
import Bible.Patmos

namespace Bible.ApocalypseWitnesses

/-! Rev.11.1 Rev.11.2 | gentile | Why is the time given for treading the city distinct from the list of things to be measured?
The temple, altar and worshippers are named for measurement. The outer court is excluded and given to the Gentiles. The period of forty-two months belongs to the city's occupation. Recording the recipient and the time leaves the court outside the three measurements. -/
theorem court (courtGivenTo : Catalog.Entry)
    (months : Catalog.Entry → Nat)
    (grant : courtGivenTo = Catalog.gentile)
    (term : months Catalog.gentile = 42) :
    months courtGivenTo = 42 ∧ "outer court" ∉ ["temple","altar","worshippers"] := by
  exact ⟨grant.symm ▸ term,by decide⟩

/-! Rev.11.2 Rev.11.3 Rev.11.4 | gentile two-witnesses | Under what assumption about a month would the two durations have equal length?
Forty-two months are given for the city. The two witnesses have 1,260 days for their testimony. If every month in the calculation has a fixed number of days, equality requires thirty days to the month. No identification of start dates follows. -/
theorem duration (months days : Catalog.Entry → Nat)
    (length : Nat)
    (city : months Catalog.gentile = 42)
    (testimony : days Catalog.«two-witnesses» = 1260) :
    months Catalog.gentile * length = days Catalog.«two-witnesses» ↔ length = 30 := by
  rw [city,testimony]
  omega

/-! Rev.11.3 Rev.11.4 Rev.11.5 Rev.11.6 | two-witnesses | Does having power over water establish that it was exercised at every opportunity?
The two witnesses have the power to stop rain, change water to blood and strike with plagues. These statements concern ability and choice. A model where the ability is always present but the choice occurs only on one day prevents the inference of continuous use. -/
theorem power :
    ¬ ∀ (able chooses acts : Catalog.Entry → Nat → Prop), (∀ d, able Catalog.«two-witnesses» d) → (∀ d, acts Catalog.«two-witnesses» d ↔ able Catalog.«two-witnesses» d ∧ chooses Catalog.«two-witnesses» d) → ∀ d, acts Catalog.«two-witnesses» d := by
  intro rule
  have h := rule (fun _ _ => True) (fun _ d => d = 0) (fun _ d => d = 0) (fun _ => trivial) (fun d => by simp) 1
  contradiction

/-! Rev.11.5 Rev.11.6 Rev.11.7 | two-witnesses | When can the beast's attack occur in relation to the witnesses' power to defend themselves?
The threats to an aggressor are given during the testimony. The attack by the beast comes when that testimony is finished. Reusing the earlier lower bound places the attack outside the first 1,260 days counted from the beginning. The two speakers share one period. -/
theorem conflict (starts ends : Catalog.Entry → Nat)
    (attack : Nat)
    (period : ends Catalog.«two-witnesses» = starts Catalog.«two-witnesses» + 1260)
    (after : ends Catalog.«two-witnesses» ≤ attack) :
    1260 ≤ attack - starts Catalog.«two-witnesses» ∧ ¬ (starts Catalog.«two-witnesses» ≤ attack ∧ attack < ends Catalog.«two-witnesses») := by
  have h := Patmos.witnesses _ _ _ period after
  exact ⟨h.1,fun a => Nat.not_lt_of_ge after a.2⟩

/-! Rev.11.7 Rev.11.8 Rev.11.9 Rev.11.10 | two-witnesses sodom egypt | Do the two spiritual names require the witnesses' bodies to lie in two cities?
The account speaks of one great city under two spiritual designations. Applying both to the location of the witnesses gives a single subject with two names. The directory keeps Sodom and Egypt distinct and the deduction gives no geographical equivalence between them. -/
theorem city (site : Catalog.Entry → Nat)
    (called : Nat → Catalog.Entry → Prop)
    (one : called (site Catalog.«two-witnesses») Catalog.sodom)
    (other : called (site Catalog.«two-witnesses») Catalog.egypt) :
    (∃ c, called c Catalog.sodom ∧ called c Catalog.egypt) ∧ Catalog.sodom ≠ Catalog.egypt := by
  exact ⟨⟨_,one,other⟩,by decide⟩

/-! Rev.11.9 Rev.11.10 Rev.11.11 Rev.11.12 | two-witnesses | How many half-days separate the display of the witnesses from their standing up?
Viewing their bodies lasts three and a half days. Their standing precedes the ascent in the cloud, seen by their enemies. Using half-days as the unit gives seven to the standing and at least seven to the ascent, allowing the latter two events in the same half-day. -/
theorem ascent (display rise ascend : Catalog.Entry → Nat)
    (waited : rise Catalog.«two-witnesses» = display Catalog.«two-witnesses» + 3 * 2 + 1)
    (after : rise Catalog.«two-witnesses» ≤ ascend Catalog.«two-witnesses») :
    rise Catalog.«two-witnesses» - display Catalog.«two-witnesses» = 7 ∧ 7 ≤ ascend Catalog.«two-witnesses» - display Catalog.«two-witnesses» := by
  omega

/-! Rev.11.13 Rev.11.14 |  | Can the number of people killed be used as the tenth of the city that fell?
The tenth describes the part of the city that fell. Seven thousand counts people killed. Without a population model the two statements do not determine the number who remained. Two different populations can both satisfy the reported losses. -/
theorem tenth :
    let compatible := fun (size fallen population dead : Nat) => size = 10 * fallen ∧ dead = 7000 ∧ dead < population
  ∃ a b, compatible 10 1 a 7000 ∧ compatible 10 1 b 7000 ∧ a - 7000 ≠ b - 7000 := by
  exact ⟨8000,9000,by decide⟩

/-! Rev.11.15 Rev.11.16 Rev.11.17 Rev.11.18 | jesus elders-throne | What response follows the seventh trumpet's declaration of rule?
The seventh trumpet is followed by a declaration about the Lord and his Christ. The twenty-four elders fall down and give thanks. The two statements make a sequence with Christ as the subject of the declaration and the elders as the speakers of the thanks. -/
theorem kingdom (sounding : Nat)
    (announced : Talmud.Person → Nat)
    (bow thanks : Catalog.Entry → Nat)
    (voice : sounding < announced Catalog.jesus)
    (gesture : announced Catalog.jesus < bow Catalog.«elders-throne»)
    (words : bow Catalog.«elders-throne» ≤ thanks Catalog.«elders-throne») :
    sounding + 2 ≤ thanks Catalog.«elders-throne» ∧ announced Catalog.jesus < thanks Catalog.«elders-throne» := by
  omega

/-! Rev.11.18 Rev.11.19 Rev.8.5 |  | Which signs recur at the opening of the heavenly temple after the judgment speech?
The ark seen in the temple belongs to the testament. The earlier censer scene has lightning, voices, thunder and an earthquake. The list at the temple repeats three of these and adds great hail in the English text. Only the named signs are counted here. -/
theorem ark :
    let earlier := ["thunder","voices","lightning","earthquake"]
  let temple := ["lightning","voices","earthquake","hail"]
  temple.filter earlier.contains = ["lightning","voices","earthquake"] ∧ temple.filter (fun x => !earlier.contains x) = ["hail"] := by
  decide

end Bible.ApocalypseWitnesses

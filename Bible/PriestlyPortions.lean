import Bible.Catalog
import VerifiedTalmud.TheMealOfferingBroughtToAaronsSons

namespace Bible.PriestlyPortions

open Talmud

/-! Lev.1.1 Lev.1.2 Lev.1.3 Lev.1.4 Lev.1.5 Lev.1.6 Lev.1.7 Lev.1.8 Lev.1.9 Lev.1.10 Lev.1.11 Lev.1.12 Lev.3.1 Lev.3.2 Lev.3.5 Lev.3.7 Lev.3.8 Lev.3.12 Lev.3.13 | moses israel aaron | Which task is common to the offerings of cattle, sheep and goats?
Moses addresses Israel. In these instructions the sons of Aaron deal with the blood at the altar in all three cases. A difference in the animal does not by itself alter who performs this task. -/
theorem atTheAltar (speaks : Talmud.Person → Talmud.Person → Prop)
    (call : speaks Catalog.moses Catalog.israel)
    (service : Talmud.Person → String → Prop)
    (law : speaks Catalog.moses Catalog.israel → ∀ x ∈ ["cattle","sheep","goat"], service Catalog.aaron x) :
    service Catalog.aaron "cattle" ∧ service Catalog.aaron "sheep" ∧ service Catalog.aaron "goat" := by
  have h := law call
  simp at h
  exact h

/-! Lev.2.1 Lev.2.2 Lev.2.3 Lev.2.9 Lev.2.10 Lev.6.14 Lev.6.15 Lev.6.16 | aaron | Which part of the sequence precedes the handover to Aaron’s sons?
In the four-step reading, oil and frankincense precede the handover, and bringing the offering near the altar closes the sequence. Deduct the two earlier steps to count the stages beginning with the handover. -/
theorem steps (n : Nat) :
    TheMealOfferingBroughtToAaronsSons.inPassage Catalog.aaron = true ∧
    TheMealOfferingBroughtToAaronsSons.steps.take 2 = ["oil","frankincense"] ∧
    TheMealOfferingBroughtToAaronsSons.steps.length = 2 + n ↔ n = 2 := by
  obtain ⟨a,b⟩ := TheMealOfferingBroughtToAaronsSons.textualCase
  unfold Catalog.aaron
  rw [a.1,b,TheMealOfferingBroughtToAaronsSons.consequence.2.2]
  simp [eq_comm]
  omega

/-! Lev.2.2 Lev.2.3 Lev.2.10 Lev.6.14 Lev.6.15 Lev.6.16 Lev.6.17 Lev.6.18 Lev.7.9 Lev.7.10 | aaron | Can an equal distribution change the size of the memorial portion?
Separate the amount burnt from the remainder before dividing the latter among Aaron’s sons. Two equal divisions of that remainder with the same positive number of recipients must agree, including for a dry offering. -/
theorem shares (sons : Talmud.Person → Nat)
    (positive : 0 < sons Catalog.aaron)
    (total burnt x y : Nat)
    (a : total = burnt + sons Catalog.aaron * x)
    (b : total = burnt + sons Catalog.aaron * y) : x = y := by
  exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel (a.symm.trans b))

/-! Lev.4.1 Lev.4.2 Lev.4.13 Lev.4.14 Lev.4.15 | moses israel | Is collective ignorance enough to settle what happens after discovery?
Moses conveys a rule for Israel. The case of the whole assembly distinguishes the original mistake from its discovery. Under that rule an unrecognized mistake cannot already count as a completed response to discovery. -/
theorem assembly (tell : Talmud.Person → Talmud.Person → Prop)
    (word : tell Catalog.moses Catalog.israel)
    (mistake known responds : Talmud.Person → Prop)
    (case : tell Catalog.moses Catalog.israel → (responds Catalog.israel ↔ mistake Catalog.israel ∧ known Catalog.israel))
    (error : mistake Catalog.israel) : responds Catalog.israel ↔ known Catalog.israel := by
  simp [case word,error]

/-! Lev.5.14 Lev.5.15 Lev.5.16 Lev.6.1 Lev.6.2 Lev.6.3 Lev.6.4 Lev.6.5 | moses | What common surcharge does Moses report on the two kinds of restitution?
One instruction concerns holy things, the other a neighbour’s property. Where the stated fifth can be paid exactly in the unit used, both require six units for every five owed, apart from the sacrifice. -/
theorem fifth (owed fifth : Talmud.Person → Nat → Nat)
    (rule : ∀ i, 5 * fifth Catalog.moses i = owed Catalog.moses i)
    (i j : Nat)
    (same : owed Catalog.moses i = owed Catalog.moses j) :
    owed Catalog.moses i + fifth Catalog.moses i = owed Catalog.moses j + fifth Catalog.moses j ∧
    5 * (owed Catalog.moses i + fifth Catalog.moses i) = 6 * owed Catalog.moses i := by
  have a := rule i
  have b := rule j
  omega

/-! Lev.6.8 Lev.6.9 Lev.6.10 Lev.6.11 Lev.6.12 Lev.6.13 Lev.6.19 Lev.6.20 Lev.6.21 Lev.6.22 Lev.6.23 | moses aaron | How much of Aaron’s daily offering falls at each end of the day?
Moses addresses Aaron and his sons. The rule for keeping the altar fire burning continues through the night. The separate daily flour offering is split into equal parts. In twentieths of an ephi the stated tenth therefore contributes one in the morning and one in the evening. -/
theorem morning (instruction : Talmud.Person → Talmud.Person → Prop)
    (fire : instruction Catalog.moses Catalog.aaron)
    (morning evening : Talmud.Person → Nat)
    (portion : morning Catalog.aaron + evening Catalog.aaron = 2)
    (equal : morning Catalog.aaron = evening Catalog.aaron) :
    instruction Catalog.moses Catalog.aaron ∧ morning Catalog.aaron = 1 ∧ evening Catalog.aaron = 1 := by
  exact ⟨fire,by omega,by omega⟩

/-! Lev.6.24 Lev.6.25 Lev.6.26 Lev.6.27 Lev.6.28 Lev.6.29 Lev.6.30 | moses aaron holy-place | Does the rule allowing the priest to eat apply when the blood enters the sanctuary?
Moses addresses Aaron’s household. In the stated exception the blood enters the sanctuary for atonement. The instruction to burn the victim then excludes applying the ordinary permission to this case. -/
theorem carriedInside (speaks : Talmud.Person → Talmud.Person → Prop)
    (word : speaks Catalog.moses Catalog.aaron)
    (entered : Catalog.Entry → Prop)
    (burn eat : Prop)
    (rule : speaks Catalog.moses Catalog.aaron → entered Catalog.«holy-place» → burn ∧ ¬ eat) :
    eat → ¬ entered Catalog.«holy-place» := by
  exact fun h p => (rule word p).2 h

/-! Lev.7.22 Lev.7.23 Lev.7.24 Lev.7.25 Lev.7.26 Lev.7.27 | moses israel | Can a permissible use of fat be taken as permission to eat it?
Moses tells Israel that fat from an animal that died or was torn may have other uses. The prohibition on eating remains. This gives a counterexample to an unrestricted inference from use to food. -/
theorem fatAndBlood (tells : Talmud.Person → Talmud.Person → Prop)
    (word : tells Catalog.moses Catalog.israel)
    (use eat : Talmud.Person → Prop)
    (law : tells Catalog.moses Catalog.israel → use Catalog.israel ∧ ¬ eat Catalog.israel) :
    ¬ (use Catalog.israel → eat Catalog.israel) := by
  exact fun h => (law word).2 (h (law word).1)

/-! Lev.7.28 Lev.7.29 Lev.7.30 Lev.7.31 Lev.7.32 Lev.7.33 Lev.7.34 Lev.7.35 Lev.7.36 | moses aaron israel | Does a right to the breast suffice to identify who receives the right shoulder?
The breast goes to Aaron’s household. Within that household the right shoulder goes to the priest offering blood and fat. Given the household entitlement, the additional condition still identifies the recipient. -/
theorem breast (appoint : Talmud.Person → Talmud.Person → Prop)
    (call : appoint Catalog.moses Catalog.aaron)
    (gift : Talmud.Person → Talmud.Person → Prop)
    (grant : gift Catalog.israel Catalog.aaron)
    (serves breast shoulder : Talmud.Person → Prop)
    (member : Talmud.Person)
    (share : gift Catalog.israel Catalog.aaron → breast member)
    (rule : appoint Catalog.moses Catalog.aaron → (shoulder member ↔ serves member)) :
    breast member ∧ shoulder member ↔ serves member := by
  simp [share grant,rule call]

/-! Lev.7.37 Lev.7.38 Lev.25.1 Lev.25.2 Lev.27.34 | moses sinai israel sinai-wilderness | Do the closing formulas use Sinai in the same way throughout?
The close of chapter seven distinguishes the mountain where Moses receives the command from the wilderness where Israel is to offer. The closing formula of the book returns to the mountain. Preserve the two directory entries. -/
theorem mountAndDesert (receives : Talmud.Person → Nat → Catalog.Entry)
    (offers : Talmud.Person → Catalog.Entry)
    (first : receives Catalog.moses 7 = Catalog.sinai)
    (last : receives Catalog.moses 27 = Catalog.sinai)
    (camp : offers Catalog.israel = Catalog.«sinai-wilderness») :
    receives Catalog.moses 7 = receives Catalog.moses 27 ∧ offers Catalog.israel ≠ receives Catalog.moses 27 := by
  rw [first,last,camp]
  decide

end Bible.PriestlyPortions

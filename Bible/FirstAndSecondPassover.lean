import Bible.Catalog
import VerifiedTalmud.PaschalNameInAndOutOfTime
import VerifiedTalmud.NotSlaughteringOverLeaven
import VerifiedTalmud.MosesAtTheFirstPesachWarnsOfTheSecond
import VerifiedTalmud.ImpureOnTheSeventhDayBeforePassover
import VerifiedTalmud.SecondPesachRepairsTheFirst
import VerifiedTalmud.FirstOfNisanNewYear
import VerifiedTalmud.OmerFromGrainBelowAThird

namespace Bible.FirstAndSecondPassover

/-! Exo.12.3 Exo.12.6 Exo.12.21 Exo.12.27 Lev.23.5 Num.28.16 Num.28.17 Num.33.3 Deu.16.1 | passover azymes rameses | How many days separate taking the lamb from the departure from Ramesses?
The instruction to take a lamb on the tenth precedes the fourteenth at evening. The imported count gives four days between these numbers. The departure on the fifteenth adds one day, placing it on the first day of the seven-day feast. The proof compares calendar numbers. -/
theorem departure (day : Catalog.Entry → Nat)
    (taken : Nat)
    (first : taken = 10)
    (offering : day Catalog.passover = 14)
    (feast : day Catalog.azymes = 15) :
    day Catalog.rameses = day Catalog.passover + 1 ↔
      day Catalog.rameses = day Catalog.azymes ∧ day Catalog.rameses - taken = 5 := by
  have span := (Talmud.FirstOfNisanNewYear.consequence taken (day Catalog.passover)).2 first offering
  omega

/-! Exo.12.21 Exo.12.27 Heb.11.28 | passover | When would the name used at slaughter affect this offering in the discussion?
Moses directs the families to take the victim and explains its name by the passing over of the houses. Hebrews also recalls the blood and the firstborn. The imported model distinguishes slaughter at its proper time from another time. Naming it otherwise disqualifies it precisely in the former case. -/
theorem name (proper other : Catalog.Entry → Bool) :
    Talmud.PaschalNameInAndOutOfTime.fit (proper Catalog.passover) (other Catalog.passover) = false ↔
      proper Catalog.passover = true ∧ other Catalog.passover = true := by
  obtain ⟨atTime,away⟩ := (Talmud.PaschalNameInAndOutOfTime.consequence (other Catalog.passover)).2
  cases h : proper Catalog.passover
  · rw [away]
    simp
  · cases other Catalog.passover
    · decide
    · rw [atTime]
      decide

/-! Exo.34.25 Num.9.12 | passover | Is removing leaven sufficient to cover the two restrictions of Exodus 34?
The prohibition on slaughter over leaven and the prohibition on leaving the offering till morning concern different times. When slaughter takes place, compliance with both conditions requires the absence of both leaven and overnight remains. Numbers repeats the overnight rule for the second occasion. -/
theorem noLeaven (leaven left : Catalog.Entry → Bool) :
    (Talmud.NotSlaughteringOverLeaven.slaughterForbidden (leaven Catalog.passover) true = false ∧
       left Catalog.passover = false) ↔ leaven Catalog.passover = false ∧ left Catalog.passover = false := by
  rw [(Talmud.NotSlaughteringOverLeaven.textualCase _).2]

/-! Num.9.2 Num.9.4 Num.9.5 Num.9.6 Num.9.10 Num.9.11 | passover | How much time is available for the second observance under the stated calendar?
The command and its performance put the first observance in Sinai on the fourteenth. A group unable to participate brings its question. The ruling for impurity or a journey gives a second fourteenth. With the thirty-day first month used by the discussion, counting from either of those dates fixes the other. -/
theorem interval (first again : Catalog.Entry → Nat) :
    again Catalog.passover = first Catalog.passover + Talmud.MosesAtTheFirstPesachWarnsOfTheSecond.daysUntil 30 14 14 ↔
      first Catalog.passover ≤ again Catalog.passover ∧ again Catalog.passover - first Catalog.passover = 30 := by
  rw [Talmud.MosesAtTheFirstPesachWarnsOfTheSecond.textualCase.2]
  omega

/-! Num.9.6 Num.9.10 Num.9.11 | passover | Does the seventh day of impurity already lie outside the delay rule?
The rule for a person unclean on account of a death is applied at the time of the offering. The boundary cases supplied by the discussion give opposite answers on the seventh and eighth days. Exactly one of the two dates therefore leads to deferral. -/
theorem atSeven (impurityDay : Catalog.Entry → Nat)
    (near : impurityDay Catalog.passover = 7 ∨ impurityDay Catalog.passover = 8) :
    Talmud.ImpureOnTheSeventhDayBeforePassover.deferred (impurityDay Catalog.passover) = true ↔
      impurityDay Catalog.passover = 7 := by
  obtain ⟨seven,eight⟩ := Talmud.ImpureOnTheSeventhDayBeforePassover.textualCase.2
  rcases near with h | h
  · rw [h,seven]
    decide
  · rw [h,eight]
    decide

/-! Num.9.10 Num.9.11 Num.9.12 Num.9.13 | passover | When do the two views on failing to keep the offering give different results?
The law speaks of one who is clean and near yet fails to offer. One interpretation treats the second as repairing omission of the first. The other treats the obligations separately. The two rules therefore disagree exactly when one and only one observance has been missed. The calculation assumes the cases to which both rules apply. -/
theorem repair (missFirst missSecond : Catalog.Entry → Bool) :
    Talmud.SecondPesachRepairsTheFirst.karet true (missFirst Catalog.passover) (missSecond Catalog.passover) ≠
      Talmud.SecondPesachRepairsTheFirst.karet false (missFirst Catalog.passover) (missSecond Catalog.passover) ↔
      missFirst Catalog.passover ≠ missSecond Catalog.passover := by
  have first := (Talmud.SecondPesachRepairsTheFirst.consequence false).2
  have second := (Talmud.SecondPesachRepairsTheFirst.textualCase true).2
  cases missFirst Catalog.passover <;> cases missSecond Catalog.passover
  · decide
  · decide
  · rw [first,second]
  · decide

/-! Num.9.12 Num.9.14 Exo.12.48 Exo.12.49 | passover | Does giving the sojourner the same rite exempt him from its restrictions?
The sojourner is to keep the same ceremonies. Reading this as equality of the applicable rules carries both the requirement against breaking a bone and the prohibition on leaving anything overnight to either participant. -/
theorem sameLaw (required : Catalog.Entry → Bool → String → Prop)
    (same : ∀ r, required Catalog.passover true r ↔ required Catalog.passover false r) :
    ((required Catalog.passover true "no broken bone" ∧ required Catalog.passover true "no remainder") ↔
      (required Catalog.passover false "no broken bone" ∧ required Catalog.passover false "no remainder")) := by
  exact and_congr (same _) (same _)

/-! Deu.16.2 Deu.16.5 Deu.16.6 | passover | Why does the choice of an evening fail to authorize any city as the site?
Deuteronomy restricts both place and time. A sacrifice at sunset away from the chosen place fails the place condition. The argument works for any proposed city other than the selected one. -/
theorem place (chosen : Catalog.Entry → Catalog.Entry)
    (offered : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (rule : ∀ p t, offered Catalog.passover p t → p = chosen Catalog.passover)
    (city : Catalog.Entry)
    (elsewhere : city ≠ chosen Catalog.passover) :
    ∀ sunset, ¬ offered Catalog.passover city sunset := by
  exact fun t h => elsewhere (rule city t h)

/-! Jos.5.10 Jos.5.11 Num.33.3 | passover gilgal | Which date for the morrow agrees with the grain argument at Galgal?
Numbers dates the departure to the fifteenth. Josue mentions the fourteenth at evening before reporting the eating of the grain. The discussion counts from the feast day on the fifteenth to the sixteenth for eating after the omer. Applying its two boundary cases distinguishes that reckoning from adding one to fourteen. -/
theorem morrow (day : Catalog.Entry → Nat)
    (offering : day Catalog.passover = 14)
    (candidate : day Catalog.gilgal = day Catalog.passover + 1 ∨ day Catalog.gilgal = day Catalog.passover + 2) :
    Talmud.OmerFromGrainBelowAThird.ateAfterOmer (day Catalog.gilgal) = true ↔
      day Catalog.gilgal = day Catalog.passover + 2 := by
  obtain ⟨sixteen,fifteen⟩ := Talmud.OmerFromGrainBelowAThird.textualCase.2
  rw [offering] at candidate ⊢
  rcases candidate with h | h
  · rw [h,fifteen]
    decide
  · rw [h,sixteen]
    decide

/-! 2Ki.23.21 2Ki.23.22 2Ki.23.23 2Ch.30.13 2Ch.35.17 | hezekiah passover josiah | Does the comparison in the reign of Josias rule out every earlier observance?
The comparison concerns the kind of celebration held at Jerusalem in his eighteenth year. It is consistent with a previous observance unlike that one. This is relevant to the earlier celebration under Ezechias in the second month. The years compared here are on one timeline. -/
theorem unlike (year : Talmud.Person → Catalog.Entry → Nat)
    (earlier : year Catalog.hezekiah Catalog.passover < year Catalog.josiah Catalog.passover) :
    ∃ comparable : Nat → Prop, comparable (year Catalog.josiah Catalog.passover) ∧
      (∀ t, t < year Catalog.josiah Catalog.passover → ¬ comparable t) ∧ ¬ comparable (year Catalog.hezekiah Catalog.passover) := by
  refine ⟨fun t => year Catalog.josiah Catalog.passover ≤ t,Nat.le_refl _,?_,Nat.not_le_of_lt earlier⟩
  exact fun _ lt => Nat.not_le_of_lt lt

end Bible.FirstAndSecondPassover

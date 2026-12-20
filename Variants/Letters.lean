import Bible.Catalog

/-! Wording in the letters and the opening address of Revelation.
The key for Jesus includes references under the title Christ. -/
namespace Bible.Variants.Letters
open Catalog

-- el.Rom.1.16 ru.Rom.1.16 | The promise about the gospel of Christ extends to the believing Greek.
theorem gospel (Person : Type) (believes : Person → Prop)
    (people : Person → Catalog.Entry → Prop)
    (saving : Talmud.Person → Person → Prop)
    (promise : ∀ p, believes p → saving jesus p) :
    ¬ ∃ p, people p «greeks-nt» ∧ believes p ∧ ¬ saving jesus p := by
  rintro ⟨p,_,faith,excluded⟩
  exact excluded (promise p faith)

-- el.1Co.9.18 ru.1Co.9.18 | Proclaiming Christ without charge leaves a right unused.
theorem freeOfCharge (hasRight exercises preaches : Talmud.Person → Prop)
    (fee : Talmud.Person → Nat)
    (right : hasRight paul)
    (choice : preaches jesus ∧ fee paul = 0)
    (use : exercises paul → 0 < fee paul) :
    preaches jesus ∧ ∃ p, hasRight p ∧ ¬ exercises p := by
  refine ⟨choice.1,paul,right,fun h => ?_⟩
  have positive := use h
  rw [choice.2] at positive
  exact Nat.lt_irrefl _ positive

-- it.2Co.3.16 | Martini identifies the one who turns as Israel.
theorem veil (turns veiled : Talmud.Person → Prop)
    (promise : turns israel → ¬ veiled israel) :
    veiled israel → ¬ turns israel :=
  fun covered turned => promise turned covered

-- el.Php.4.13 ru.Php.4.13 | The speaker attributes his strength in every circumstance to Christ.
theorem strength (Circumstance : Type)
    (strengthens : Talmud.Person → Circumstance → Prop)
    (canEndure : Circumstance → Prop)
    (source : ∀ x, strengthens jesus x)
    (effect : ∀ x, strengthens jesus x → canEndure x) :
    ¬ ∃ x, ¬ canEndure x := by
  rintro ⟨x,fails⟩
  exact fails (effect x (source x))

-- el.2Ti.2.19 | The instruction to turn from injustice addresses everyone invoking Christ’s name.
theorem inscription (invokes : Talmud.Person → Talmud.Person → Prop)
    (mustTurn : Talmud.Person → Prop)
    (charge : ∀ p, invokes p jesus → mustTurn p) :
    ∀ p, ¬ mustTurn p → ¬ invokes p jesus :=
  fun p exempt calls => exempt (charge p calls)

-- ru.Heb.10.5 | The Synodal text identifies Christ as the speaker for whom a body is prepared.
theorem speaker (enters preparedFor : Talmud.Person → Prop)
    (says : Talmud.Person → Prop → Prop)
    (coming : enters jesus)
    (speech : says jesus (preparedFor jesus)) :
    ∃ p, enters p ∧ says p (preparedFor p) :=
  ⟨jesus,coming,speech⟩

-- el.Rev.1.11 ru.Rev.1.10 | The voice heard on Patmos gives two titles to the same speaker.
theorem twoTitles (speaker : Catalog.Entry → Talmud.Person)
    (voice : Talmud.Person)
    (first : speaker alpha = voice) (last : speaker omega = voice) :
    alpha ≠ omega ∧ speaker alpha = speaker omega ∧ ¬ Function.Injective speaker := by
  have different : alpha ≠ omega := by decide
  have same := first.trans last.symm
  exact ⟨different,same,fun inj => different (inj same)⟩

end Bible.Variants.Letters

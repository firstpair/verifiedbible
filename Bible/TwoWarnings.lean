import Bible.Catalog
import Bible.Jonah
import Bible.Nahum

namespace Bible.TwoWarnings

/-! Jon.1.2 Jon.1.3 Jon.3.1 Jon.3.2 Jon.3.3 Jon.4.1 Jon.4.2 | jonah nineveh tarshish | Did the second commission name a new destination?
Both commissions direct Jonah to Nineveh. The prophet recalls his own flight toward Tharsis. Compare the intended journeys without assuming that the first ship reached its destination. -/
theorem turn (sent heads : Talmud.Person → Nat → Catalog.Entry)
    (first : sent Catalog.jonah 1 = Catalog.nineveh)
    (second : sent Catalog.jonah 2 = Catalog.nineveh)
    (flight : heads Catalog.jonah 1 = Catalog.tarshish)
    (visit : heads Catalog.jonah 2 = Catalog.nineveh) :
    sent Catalog.jonah 1 = sent Catalog.jonah 2 ∧ heads Catalog.jonah 1 ≠ sent Catalog.jonah 1 ∧
    heads Catalog.jonah 2 = sent Catalog.jonah 2 ∧ heads Catalog.jonah 1 ≠ heads Catalog.jonah 2 := by
  rw [first,second]
  exact ⟨rfl,Jonah.direction _ _ _ _ (by decide) flight visit⟩

/-! Jon.3.6 Jon.3.7 Jon.3.8 Jon.3.9 Jon.3.10 Jon.4.11 | nineveh | Does the decree about drinking water apply only to people who could turn from violence?
The king’s proclamation covers the animals too. Take one of the many beasts mentioned in the closing appeal. Even with no premise about a change of conduct for that animal, the water prohibition reaches it. -/
theorem thirst (beast human thirsty barred : Catalog.Entry → Nat → Prop)
    (many : ∃ x, beast Catalog.nineveh x)
    (apart : ∀ x, beast Catalog.nineveh x → ¬ human Catalog.nineveh x)
    (decree : ∀ x, human Catalog.nineveh x ∨ beast Catalog.nineveh x → barred Catalog.nineveh x) :
    ∃ x, beast Catalog.nineveh x ∧ ¬ human Catalog.nineveh x ∧ barred Catalog.nineveh x ∧
    (thirsty Catalog.nineveh x → barred Catalog.nineveh x) := by
  obtain ⟨x,h⟩ := many
  have d := decree x (.inr h)
  exact ⟨x,h,apart x h,d,fun _ => d⟩

/-! Jon.4.5 Jon.4.6 Jon.4.7 Jon.4.8 Jon.4.9 Jon.4.10 Jon.4.11 | jonah nineveh | Which comparison carries Jonah’s sorrow over the plant into the appeal for Nineveh?
The booth can remain after the shade of the plant is gone. The argument for sparing the city requires a further comparison of the plant with the inhabitants and their animals. More than 120,000 are described as unable to tell right from left. -/
theorem shelter (booth shade : Talmud.Person → Nat → Prop)
    (growth heat grief : Nat)
    (people worth : Catalog.Entry → Nat)
    (beasts : Catalog.Entry → Prop)
    (limit : Talmud.Person → Nat)
    (stays : booth Catalog.jonah growth ∧ booth Catalog.jonah heat)
    (ivy : shade Catalog.jonah growth)
    (loss : ¬ shade Catalog.jonah heat)
    (anger : limit Catalog.jonah ≤ grief)
    (many : 120000 < people Catalog.nineveh)
    (animals : beasts Catalog.nineveh)
    (scale : ∀ c, 120000 < people c → beasts c → grief ≤ worth c) :
    growth ≠ heat ∧ ¬ (∀ t, booth Catalog.jonah t → shade Catalog.jonah t) ∧ limit Catalog.jonah ≤ worth Catalog.nineveh := by
  obtain ⟨d,h⟩ := Jonah.shade _ _ _ _ stays ivy loss
  exact ⟨d,h,(Jonah.ivy _ _ _ _ _ anger many animals (scale _)).1⟩

/-! Jon.3.10 Nam.1.1 Nam.2.8 Nam.3.7 Nam.3.18 | nahum-h5151 elkosh nineveh assyria | Does the reprieve in Jonah promise that no one will ever flee Nineveh?
Nahum is identified by Elkosh and his oracle by Nineveh. In it people flee and the king of Assyria lacks a gatherer. Juxtaposing the events leaves their calendar dates open. -/
theorem reprieve (fromTown against : Talmud.Person → Catalog.Entry → Prop)
    (flee ruin scattered : Catalog.Entry → Nat → Prop)
    (t u : Nat)
    (seer : fromTown Catalog.«nahum-h5151» Catalog.elkosh ∧ against Catalog.«nahum-h5151» Catalog.nineveh)
    (mercy : ¬ ruin Catalog.nineveh t)
    (fall : ruin Catalog.nineveh u)
    (pool : flee Catalog.nineveh u)
    (king : scattered Catalog.assyria u) :
    ∃ p, fromTown p Catalog.elkosh ∧ against p Catalog.nineveh ∧ t ≠ u ∧ scattered Catalog.assyria u ∧
    ¬ (¬ ruin Catalog.nineveh t → ∀ d, ¬ flee Catalog.nineveh d) := by
  exact ⟨_,seer.1,seer.2,(Nahum.nineveh _ _ _ mercy fall).1,king,fun safe => safe mercy u pool⟩

end Bible.TwoWarnings

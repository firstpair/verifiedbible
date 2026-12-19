import Bible.Catalog

namespace Bible.PatriarchWaters

/-! Gen.10.4 Gen.10.5 | javan | Can a shared ancestor identify the language of an island?
The list follows the sons of Javan with a division by language and family. Consider two branches with different languages. Any assignment depending on the ancestor alone would force those languages to coincide. -/
theorem islands {Branch Ancestor Tongue : Type} (root : Branch → Ancestor)
    (language : Branch → Tongue) (a b : Branch) (kin : root a = root b)
    (different : language a ≠ language b) :
    ¬ ∃ f : Ancestor → Tongue, ∀ x, language x = f (root x) := by
  rintro ⟨f,h⟩
  exact different ((h a).trans ((congrArg f kin).trans (h b).symm))

/-! Gen.14.3 Gen.14.8 | sodom salt-sea | Does calling the valley the Salt Sea place the kings on water?
The narrator supplies a later name for the valley. Place identity carries a location across names. The water condition is indexed to a time. If the valley was dry at the meeting and submerged later, those times must differ. -/
theorem valley {Place Time : Type} (vale sea : Place) (thenTime nowTime : Time)
    (met : Place → Prop) (water : Place → Time → Prop)
    (name : vale = sea) (assembly : met vale)
    (dry : ¬ water vale thenTime) (later : water sea nowTime) :
    met sea ∧ thenTime ≠ nowTime := by
  subst sea
  exact ⟨assembly, fun same => dry (same.symm ▸ later)⟩

/-! Gen.14.7 | misphat kadesh | How many stops do Misphat and Cades represent?
The verse explicitly identifies the fountain with Cades. Merging repeated places therefore leaves a single stop even though the itinerary gives two descriptions. -/
theorem fountain {Place : Type} [DecidableEq Place] (spring cades : Place)
    (same : spring = cades) : [spring,cades].eraseDups = [cades] := by
  subst spring
  simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-! Gen.30.38 Gen.30.41 Gen.30.42 Gen.30.43 | israel laban | Can the troughs isolate the effect of the rods?
Jacob chooses when the rods are present and the two groups go to different owners. In a model where the early group alone sees rods, an explanation using timing and one using exposure agree on every observed case. They diverge on an early group without rods. -/
theorem troughs :
    let timing := fun early (_ : Bool) => early
    let exposure := fun (_ : Bool) rods => rods
    (∀ b : Bool, timing b b = exposure b b) ∧ timing true false ≠ exposure true false := by
  exact ⟨fun _ => rfl, by decide⟩

/-! Gen.36.20 Gen.36.24 Gen.36.25 1Ch.1.38 1Ch.1.40 | ana-seir seir-h8165b anah zibeon ana sebeon | Which Ana found hot waters in the wilderness?
The finder tends his father Sebeon’s asses. Both lists put another Ana alongside Sebeon among Seir’s sons. A single father function would give one father two different values if the two entries were merged. The conclusion depends on reading each list as immediate descent. -/
theorem ana (father : Talmud.Person → Talmud.Person)
    (discovered : Talmud.Person → Prop)
    (earlier : father Catalog.«ana-seir» = Catalog.«seir-h8165b»)
    (later : father Catalog.anah = Catalog.zibeon)
    (found : discovered Catalog.anah) :
    ∃ p, discovered p ∧ father p = Catalog.zibeon ∧ p ≠ Catalog.«ana-seir» := by
  refine ⟨_,found,later,?_⟩
  intro eq
  have same : Catalog.zibeon = Catalog.«seir-h8165b» := later.symm.trans ((congrArg father eq).trans earlier)
  exact (by decide : Catalog.zibeon ≠ Catalog.«seir-h8165b») same

/-! Gen.41.48 Gen.41.49 Gen.41.56 | joseph | Does losing count of grain make distribution impossible?
Joseph stores grain locally before the comparison to sea sand. If two stores exceed a counting threshold in total and a sale draws only from the first store within its stock, the sale and the remaining stores still balance. -/
theorem stores (a b limit sold : Nat) (large : limit < a + b) (available : sold ≤ a) :
    sold + (a - sold + b) = a + b ∧ limit < sold + (a - sold + b) := by omega

/-! Gen.46.1 Gen.46.2 Gen.46.5 | israel beersheba | Who leaves the well of the oath?
The traveler arrives as Israel, hears the name Jacob in the vision, and departs as Jacob. Given the identification and the order of the events, we can trace a single traveler through all three stages. -/
theorem well {Person : Type} (israel jacob : Person) (arrive called leave : Person → Nat)
    (one : israel = jacob) (before : arrive israel < called jacob)
    (after : called jacob < leave jacob) : arrive jacob < leave israel := by
  subst israel
  exact Nat.lt_trans before after

/-! Gen.49.3 Gen.49.4 | israel reuben | Does the firstborn’s rank settle Jacob’s judgment?
Jacob names Ruben firstborn before using the image of spilled water and withholding advancement. Under the stated disqualification, the eldest son is a counterexample to an unconditional rule of advancement. -/
theorem firstborn {Child : Type} (eldest advance disqualified : Child → Prop)
    (son : Child) (rank : eldest son) (act : disqualified son)
    (rule : ∀ x, disqualified x → ¬ advance x) :
    ¬ (∀ x, eldest x → advance x) := fun infer => rule son act (infer son rank)

end Bible.PatriarchWaters

import Bible.Catalog
import Bible.Nahum

namespace Bible.NahumWaters

/-! Nam.1.4 Nam.1.5 Nam.1.6 | bashan carmel-mount lebanon | Which three regions illustrate the effect of the rebuke of the waters?
Alongside the dried sea and rivers, Basan and Carmel languish and the flower of Lebanon fades. If loss of bloom suffices for damage, the same conclusion covers all three, even though the last is described differently. -/
theorem dry (languish fades harmed : Catalog.Entry → Prop)
    (pair : languish Catalog.bashan ∧ languish Catalog.«carmel-mount»)
    (flower : fades Catalog.lebanon)
    (rule : ∀ x, languish x ∨ fades x → harmed x) :
    ∀ x ∈ [Catalog.bashan,Catalog.«carmel-mount»,Catalog.lebanon], harmed x := by
  intro x h
  simp at h
  apply rule
  grind

/-! Nam.1.15 Nam.2.2 | judah israel | Does an appeal to resume the feasts imply that the vines have never been damaged?
The messenger addresses Judah and calls for vows to be paid. The next chapter recalls spoiling under two forms of Israel’s name. A renewed celebration is compatible with earlier loss. -/
theorem vines (keep pay spoiled : Talmud.Person → Prop)
    (feasts : keep Catalog.judah)
    (vows : pay Catalog.judah)
    (branches : spoiled Catalog.israel) :
    let titles := [("Jacob",Catalog.israel),("Israel",Catalog.israel)]
    keep Catalog.judah ∧ pay Catalog.judah ∧ ∀ title ∈ titles, ¬ (keep Catalog.judah → ¬ spoiled title.2) := by
  refine ⟨feasts,vows,?_⟩
  intro t h claim
  simp at h
  rcases h with rfl | rfl <;> exact claim feasts branches

/-! Nam.3.7 Nam.3.8 Nam.3.9 Nam.3.10 Nam.3.11 | alexandria thebes nineveh nile | Does the comparison city have the same name in every version of the question?
The English, Italian and Latin versions have Alexandria. Russian and Hebrew give No-ammon, indexed as Thebes. Count the two readings while holding fixed Nineveh as the city addressed and the Egyptian rivers as the setting. -/
theorem cities :
    let other := [("Alexandria",Catalog.alexandria),("Alessandria",Catalog.alexandria),("Alexandria",Catalog.alexandria),("Но-Аммона",Catalog.thebes),("מִנֹּ֣א אָמ֔וֹן",Catalog.thebes)]
    let questions := other.map fun x => (Catalog.nineveh,x.2,Catalog.nile)
    (questions.filter (fun q => q.2.1 == Catalog.alexandria)).length = 3 ∧
    (questions.filter (fun q => q.2.1 == Catalog.thebes)).length = 2 ∧
    (questions.map (fun q => (q.1,q.2.2))).eraseDups = [(Catalog.nineveh,Catalog.nile)] := by
  decide

/-! Nam.3.7 Nam.3.8 Nam.3.9 Nam.3.10 Nam.3.11 | alexandria thebes nile cush egypt libya nineveh | Does the comparison with Nineveh require a decision between the two city names?
Use the argument of Nahum under either local reading. Even with water as walls and support from Ethiopia, Egypt and the Libyans, the other city went into captivity. This defeats a general claim of safety. A further premise transfers vulnerability to Nineveh. -/
theorem defences (city : Catalog.Entry)
    (reading : city = Catalog.alexandria ∨ city = Catalog.thebes)
    (byWater : Catalog.Entry → Catalog.Entry → Prop)
    (helps : Catalog.Entry → Catalog.Entry → Prop)
    (fell vulnerable : Catalog.Entry → Prop)
    (rivers : byWater Catalog.nile city)
    (allies : helps Catalog.cush city ∧ helps Catalog.egypt city ∧ helps Catalog.libya city)
    (loss : fell city)
    (comparison : fell city → vulnerable Catalog.nineveh) :
    city ≠ Catalog.nineveh ∧ ¬ (∀ c, byWater Catalog.nile c → (helps Catalog.cush c ∧ helps Catalog.egypt c ∧ helps Catalog.libya c) → ¬ fell c) ∧ vulnerable Catalog.nineveh := by
  refine ⟨?_,Nahum.waters _ (fun c => helps Catalog.cush c ∧ helps Catalog.egypt c ∧ helps Catalog.libya c) _ _ _ _ rivers allies loss comparison⟩
  rcases reading with rfl | rfl <;> decide

end Bible.NahumWaters

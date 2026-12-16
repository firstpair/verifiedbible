import Bible.Catalog

namespace Bible.JobHousehold

def friends := [Catalog.«eliphaz-h0464h», Catalog.bildad, Catalog.zophar]
def daughters := [Catalog.jemimah, Catalog.keziah, Catalog.«keren-happuch»]

/-! Job.1.1 Job.2.11 Job.32.2 Job.32.3 Job.32.4 Job.32.5 Job.42.7 Job.42.9 | job eliphaz-h0464h bildad zophar elihu barachel uz | Is Elihu one of the three visitors?
Check the opening list of friends against the closing list. The later speaker, son of Barachel, waits for the three and has his own directory key. -/
theorem visitors : friends.length = 3 ∧ friends.Nodup ∧ Catalog.elihu ∉ friends ∧
    friends = [Catalog.«eliphaz-h0464h», Catalog.bildad, Catalog.zophar] := by decide

/-! Job.2.11 Job.2.12 Job.2.13 Job.32.4 Job.32.5 | elihu job bildad zophar eliphaz-h0464h | Does delayed speech identify a member of the visiting party?
Both the visitors and Elihu wait. Elihu provides a counterexample to inferring membership from waiting. -/
theorem waits (delays : Talmud.Person → Prop) (later : delays Catalog.elihu) :
    ¬ ∀ p, delays p → p ∈ friends :=
  fun identify => visitors.2.2.1 (identify _ later)

/-! Job.42.7 Job.42.8 Job.42.9 Job.42.10 | job eliphaz-h0464h bildad zophar | Is the offering counted once or once for each visitor?
The address is to the group. Treat seven oxen and seven rams as one joint offering. Multiplying the two quantities by the number of addressees makes a different prediction. -/
theorem offering : 7 + 7 = 14 ∧ friends.length * (7 + 7) = 42 ∧
    friends.length * (7 + 7) ≠ 14 := by decide

def initial : List Nat := [7000, 3000, 500, 500]
def finalStock : List Nat := [14000, 6000, 1000, 1000]

/-! Job.1.3 Job.42.10 Job.42.12 | job | Which counts are doubled?
Compare sheep, camels, yokes of oxen and female donkeys in the order of the inventories. Keep yokes as yokes. A single multiplier fits every entry and is uniquely determined. -/
theorem doubled (factor : Nat) :
    initial.map (fun n => n * factor) = finalStock ↔ factor = 2 := by
  constructor
  · intro h
    have first : 7000 * factor = 14000 := (List.cons.inj h).1
    omega
  · rintro rfl
    rfl

/-! Job.1.2 Job.1.3 Job.42.10 Job.42.12 Job.42.13 | job | Does the multiplier for the livestock apply to the stated numbers of children?
Both passages list seven sons and three daughters. The numeric comparison concerns the lists and makes no assumption about the identity of the children. -/
theorem children : ¬ ∃ factor : Nat, initial.map (fun n => n * factor) = finalStock ∧
    (7 + 3) * factor = 7 + 3 := by
  rintro ⟨factor, animals, family⟩
  have twice := (doubled factor).mp animals
  omega

/-! Job.42.13 Job.42.14 Job.42.15 | job jemimah keziah keren-happuch | Do the names in verse 14 account for all three daughters?
Use the ordered directory keys to count distinct people. Different printed forms in other languages do not enlarge the list. -/
theorem named : daughters.length = 3 ∧ daughters.Nodup ∧
    daughters[0]? = some Catalog.jemimah ∧ daughters[1]? = some Catalog.keziah ∧
    daughters[2]? = some Catalog.«keren-happuch» := by decide

/-! Job.42.14 Job.42.15 | job jemimah keziah keren-happuch | Does inclusion in the inheritance determine equal shares?
Model three positive shares in an illustrative estate of six units. The same total permits both an equal and an unequal division. The passage specifies no amounts. -/
theorem shares : ∃ a b c : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a + b + c = 2 + 2 + 2 ∧ a ≠ c :=
  ⟨1,2,3,by decide,by decide,by decide,rfl,by decide⟩

/-! Job.42.16 | job | Do the final 140 years determine Job’s age?
The text counts the years after the events. Total age also depends on the time already lived. Distinct starting ages yield distinct totals. -/
theorem years (a b : Nat) : a + 140 = b + 140 ↔ a = b := by omega

end Bible.JobHousehold

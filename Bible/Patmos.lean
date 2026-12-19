import Bible.Catalog

namespace Bible.Patmos

def churches := [Catalog.«ephesus», Catalog.«smyrna», Catalog.«pergamum»,
  Catalog.«thyatira», Catalog.«sardis», Catalog.«philadelphia», Catalog.«laodicea»]

/-! Rev.1.9 Rev.1.10 Rev.1.11 Rev.2.1 Rev.2.8 Rev.2.12 Rev.2.18 Rev.3.1 Rev.3.7 Rev.3.14 | john-patmos patmos ephesus smyrna pergamum thyatira sardis philadelphia laodicea | How many destinations are there besides Patmos?
John names his island before hearing the list of addressees. The seven distinct city keys exclude the island, and the fifth identifies Sardis. -/
theorem addresses : churches.length = 7 ∧ (churches.map (·.slug)).Nodup ∧
    Catalog.«patmos» ∉ churches ∧
    churches[4]? = some Catalog.«sardis» := by
  decide

/-! Rev.1.10 Rev.1.15 Rev.14.2 Rev.19.6 | john-patmos | Must two voices compared to waters be the same voice?
The comparisons use a shared property of sound. Two distinct voices can both have that property, so the comparison alone cannot establish identity. -/
theorem voices : ¬ ∀ (roars : Bool → Prop) (a b : Bool), roars a → roars b → a = b := by
  intro h
  exact Bool.false_ne_true (h (fun _ => True) false true trivial trivial)

/-! Rev.4.6 Rev.15.2 Rev.15.3 Rev.15.4 | moses the-lamb | What changes between the visions of the glassy sea?
The second description adds fire. Model descriptions by the traits mentioned. Comparing the lists cannot establish whether the first scene contained unmentioned fire. -/
theorem glass (trait : String) : trait ∈ ["glass", "fire"] ∧ trait ∉ ["glass"] ↔ trait = "fire" := by
  simp
  constructor
  · rintro ⟨h | h,n⟩
    · contradiction
    · exact h
  · rintro rfl
    decide

/-! Rev.5.13 | the-lamb | Can a creature of the sea be excluded from the chorus?
The universal description includes everything in the sea. Specializing it leaves no sea creature outside the chorus. -/
theorem creatures {Creature : Type} (heaven earth below sea sings : Creature → Prop)
    (heard : ∀ x, heaven x ∨ earth x ∨ below x ∨ sea x → sings x) :
    ¬ ∃ x, sea x ∧ ¬ sings x := by
  rintro ⟨x,h,n⟩
  exact n (heard x (.inr (.inr (.inr h))))

/-! Rev.6.13 Rev.6.14 Rev.16.20 |  | Does a displaced island have to disappear?
The two scenes speak of displacement and disappearance. Two different locations, both occupied in succession, witness why the first description alone cannot entail the second. -/
theorem islands : ∃ before after : Option Nat, before ≠ after ∧ before ≠ none ∧ after ≠ none := by
  exact ⟨some 0, some 1, by decide⟩

/-! Rev.7.1 Rev.7.2 Rev.7.3 |  | How long must the four winds be held?
Treat the seal as a prerequisite for ending the restraint on harm to earth, sea or trees. Its absence excludes all three under the instruction. -/
theorem winds (marked earth sea trees : Prop)
    (order : earth ∨ sea ∨ trees → marked) (waiting : ¬ marked) :
    ¬ earth ∧ ¬ sea ∧ ¬ trees := by
  exact ⟨fun h => waiting (order (.inl h)), fun h => waiting (order (.inr (.inl h))),
    fun h => waiting (order (.inr (.inr h)))⟩

def tribes := [Catalog.«tribe-judah», Catalog.«tribe-reuben», Catalog.«tribe-gad»,
  Catalog.«tribe-asher», Catalog.«tribe-naphtali», Catalog.«tribe-manasseh»,
  Catalog.«tribe-simeon», Catalog.«tribe-levi», Catalog.«tribe-issachar»,
  Catalog.«tribe-zebulun», Catalog.«tribe-joseph», Catalog.«tribe-benjamin»]

/-! Rev.7.3 Rev.7.4 Rev.7.5 Rev.7.6 Rev.7.7 Rev.7.8 | tribe-judah tribe-reuben tribe-gad tribe-asher tribe-naphtali tribe-manasseh tribe-simeon tribe-levi tribe-issachar tribe-zebulun tribe-joseph tribe-benjamin | Do the four groups of three give the announced total?
The labels use the tribal directory keys. Each occurs once. Given equal shares the announced total determines twelve thousand per group. -/
theorem sealed (each : Nat) : tribes.Nodup ∧ (tribes.length * each = 144000 ↔ each = 12000) := by
  constructor
  · decide
  · change 12 * each = 144000 ↔ _
    omega

/-! Rev.7.16 Rev.7.17 | the-lamb | What does the promise about thirst cover?
Take the vision’s promise for the people led to the springs. Its scope includes each member of that company and leaves others unspecified. -/
theorem springs {Person : Type} (company led thirst : Person → Prop)
    (guide : ∀ p, company p → led p) (relief : ∀ p, led p → ¬ thirst p) :
    ¬ ∃ p, company p ∧ thirst p := by
  rintro ⟨p,h,t⟩
  exact relief p (guide p h) t

/-! Rev.8.8 Rev.8.9 Rev.8.10 Rev.8.11 | wormwood | Can the thirds of the sea and the rivers be added as two thirds?
Use equal units in two disjoint populations. A third of each makes a third of the combined population. The text gives no common unit for ships, sea creatures and rivers. -/
theorem thirds (sea rivers struckSea struckRivers : Nat)
    (second : sea = 3 * struckSea) (third : rivers = 3 * struckRivers) :
    sea + rivers = 3 * (struckSea + struckRivers) := by
  omega

/-! Rev.8.10 Rev.8.11 | wormwood | Does the name Wormwood make all the water bitter?
In a positive population divided into exact thirds the affected share is strictly smaller than the whole. The number of people who drink is a different quantity. -/
theorem bitter (waters bitter : Nat) (positive : 0 < waters) (share : 3 * bitter = waters) :
    0 < bitter ∧ bitter < waters ∧ waters - bitter = 2 * bitter := by
  omega

/-! Rev.9.14 Rev.9.15 Rev.16.12 | euphrates | What distinguishes the two scenes at the Euphrates?
The trumpet names four bound angels and the vial describes a dried channel. Although each comes sixth in its sequence, the event pairs have different first coordinates. -/
theorem release : (("trumpet",6) : String × Nat) ≠ ("vial",6) ∧
    (("trumpet",6) : String × Nat).2 = ("vial",6).2 := by
  decide

/-! Rev.10.1 Rev.10.2 Rev.10.5 Rev.10.6 Rev.10.7 Rev.10.8 | john-patmos | Can the angel with one foot on sea and one on land stand on a single surface?
If sea and land designate distinct surfaces, the specified placements rule out identical footing. The voice uses the two surfaces to identify the bearer of the book. -/
theorem stance {Surface : Type} (sea land right left : Surface) (apart : sea ≠ land)
    (r : right = sea) (l : left = land) : right ≠ left := by
  exact fun h => apart (r.symm.trans (h.trans l))

/-! Rev.1.11 Rev.10.3 Rev.10.4 | john-patmos | How does the instruction to seal the thunders qualify the instruction to write?
Apply the writing instruction to material without a sealing order. No sealed utterance can meet both conditions for inclusion. -/
theorem thunders {Message : Type} (seen sealed : Message → Prop) (x : Message) (heard : seen x) :
    (seen x ∧ ¬ sealed x) ↔ ¬ sealed x := by
  exact ⟨And.right, fun h => ⟨heard,h⟩⟩

/-! Rev.10.8 Rev.10.9 Rev.10.10 | john-patmos | Can the book be sweet and bitter without a contradiction?
Different sensations belong to different stages of eating the book. A single-valued taste function with distinct outputs forces the two stages to differ. -/
theorem book {Stage : Type} (taste : Stage → String) (mouth belly : Stage)
    (a : taste mouth = "sweet") (b : taste belly = "bitter") : mouth ≠ belly := by
  intro h
  have impossible := a.symm.trans ((congrArg taste h).trans b)
  contradiction

/-! Rev.11.3 Rev.11.4 Rev.11.5 Rev.11.6 Rev.11.7 |  | When does the encounter after the testimony fall?
The two witnesses are given the same 1,260-day period, in which they can withhold rain. Their parallel testimony does not double its elapsed duration. -/
theorem witnesses (start finish encounter : Nat) (period : finish = start + 1260)
    (after : finish ≤ encounter) : encounter - start ≥ 1260 ∧ finish - start ≠ 2520 := by
  omega

end Bible.Patmos

namespace Bible.Leviticus

inductive Habitat where | sea | river | pool deriving DecidableEq
def allowed (_ : Habitat) (fins scales : Bool) := fins && scales
def barred (fins scales : Bool) := !fins || !scales

/-! Lev.11.9 Lev.11.10 Lev.11.11 Lev.11.12 Deu.14.9 Deu.14.10 |  | Do the positive and negative readings of the aquatic rule agree?
Read the positive clause as requiring both signs. Read the negative clause as lacking at least one required sign. For every habitat named in the Douay list, the two readings partition all four combinations of signs. The argument compares clauses without asserting which combinations occur in nature. -/
theorem signs (water : Habitat) (fins scales : Bool) :
    allowed water fins scales = true ↔ barred fins scales = false := by
  cases water <;> cases fins <;> cases scales <;> decide

/-! Lev.11.9 Lev.11.10 Lev.11.12 Deu.14.9 Deu.14.10 |  | Would requiring both signs to be absent give the same result?
Compare the negative reading with the stricter test that neither sign is present. They disagree exactly on the two cases in which one sign alone is present. -/
theorem neither (fins scales : Bool) :
    barred fins scales ≠ ((!fins) && (!scales)) ↔ fins ≠ scales := by
  cases fins <;> cases scales <;> decide

/-! Lev.11.9 Lev.11.46 Deu.14.9 |  | Does moving from sea to river change the textual test?
Leviticus includes aquatic creatures in its summary. Its earlier list of waters supplies a single pair of signs. Fix the signs and vary only the habitat. -/
theorem habitat (a b : Habitat) (fins scales : Bool) :
    allowed a fins scales = allowed b fins scales := rfl

def washingClauses : List (Nat × Nat × String × String) :=
  [(1,9,"entrails","feet"), (1,13,"entrails","feet"),
   (8,21,"entrails","feet"), (9,14,"entrails","feet")]

/-! Lev.1.9 Lev.1.13 Lev.8.21 Lev.9.14 | aaron | Which pair of parts recurs across these four accounts?
Compare the objects named in each washing clause. The same two terms recur in the instructions and in the later reports, even though the surrounding offerings differ. -/
theorem offerings :
    (washingClauses.map fun clause => (clause.1, clause.2.1)).Nodup ∧
    (washingClauses.map fun clause => clause.2.2) = List.replicate 4 ("entrails","feet") := by decide

inductive Vessel where | clay | brass | wood deriving DecidableEq
inductive Outcome where | broken | scouredAndWashed | washed deriving DecidableEq

def offering : Vessel → Option Outcome
  | .clay => some .broken
  | .brass => some .scouredAndWashed
  | .wood => none

def contact : Vessel → Option Outcome
  | .clay => some .broken
  | .wood => some .washed
  | .brass => none

/-! Lev.6.28 Lev.15.12 |  | Which vessel receives the same explicit ruling in both contexts?
The first description mentions earthenware and brass. The second mentions earthenware and wood. An omitted material receives no ruling in that column. Only earthenware has an explicit outcome in both. -/
theorem vessels (v : Vessel) :
    (∃ result, offering v = some result ∧ contact v = some result) ↔ v = .clay := by
  cases v
  · exact iff_of_true ⟨.broken,rfl,rfl⟩ rfl
  · simp [contact]
  · simp [offering]

/-! Lev.6.27 Lev.14.47 |  | Can a common requirement for clothing identify the occasion?
One text describes a garment in the sanctuary and another describes a person in a house. The same conclusion follows from either premise. The shared conclusion alone cannot distinguish the two cases. -/
theorem clothing (garment stay wash : Prop) :
    ((garment → wash) ∧ (stay → wash)) ↔ (garment ∨ stay → wash) :=
  ⟨fun h choice => choice.elim h.1 h.2, fun h => ⟨fun g => h (.inl g), fun s => h (.inr s)⟩⟩

/-! Lev.11.25 Lev.11.28 Lev.11.40 |  | What changes when the text adds eating to carrying?
The first two examples mention carrying. The later clause adds eating as a separate ground for the same conclusion about clothing and evening. Extending the premise changes the trigger exactly when eating occurs without carrying. -/
theorem carrying (carry eat : Bool) : (eat || carry) ≠ carry ↔ eat = true ∧ carry = false := by
  cases carry <;> cases eat <;> decide

/-! Lev.11.32 Lev.11.34 Lev.11.36 |  | Does one statement about a vessel apply to every gathering of water?
The passage separates the standing of a vessel and its contents from that of a spring or cistern. Accepting the first case and the explicit exception rules out applying the vessel’s status to every source. -/
theorem sources {Source : Type} (unclean : Source → Prop) (vessel spring : Source)
    (contents : unclean vessel) (exception : ¬ unclean spring) :
    vessel ≠ spring ∧ ¬ (∀ x, unclean x) :=
  ⟨fun same => exception (same ▸ contents), fun all => exception (all spring)⟩

/-! Lev.11.37 Lev.11.38 |  | Which difference between the two seed cases matters?
Hold the reported contact fixed. Compare the dry seed with the seed described as previously watered. The pair of outcomes determines the entire two-case table. -/
theorem seed (status : Bool → Bool) (dry : status false = false) (wet : status true = true) :
    ∀ priorWater, status priorWater = true ↔ priorWater = true := by
  intro prior
  cases prior
  · rw [dry]
  · rw [wet]

/-! Lev.13.6 Lev.13.34 Lev.13.54 Lev.13.56 Lev.13.58 |  | Can a reference to washing date the end of the review?
Two descriptions concern people and others concern a garment. In the garment passage an earlier washing precedes another interval and the text later names a second washing. That earlier occurrence rules out treating every mention as the conclusion of the review. -/
theorem review (first last : Nat) (interval : first + 7 ≤ last) :
    first ≠ last ∧ 7 ≤ last - first := by omega

/-! Lev.14.5 Lev.14.50 Lev.14.51 Lev.14.52 |  | Does the phrase living water identify which account is being read?
Both the person passage and the house passage use the phrase. It can identify a shared theme without distinguishing the two subjects. -/
theorem living (mentions : Bool → Prop) (person : mentions false) (house : mentions true) :
    ¬ (∀ a b, mentions a → mentions b → a = b) :=
  fun identify => Bool.false_ne_true (identify false true person house)

/-! Lev.14.8 Lev.14.9 |  | Is return to the camp identical with return to the tent?
The text permits entry to the camp while it still describes a seven-day interval outside the tent. That interval supplies a counterexample to the implication from one permission to the other. -/
theorem camp (inside home : Prop) (entered : inside) (waiting : ¬ home) :
    ¬ (inside → home) := fun same => waiting (same entered)

/-! Lev.15.5 Lev.15.6 Lev.15.7 Lev.15.8 Lev.15.10 Lev.15.11 Lev.15.22 Lev.15.23 Lev.15.27 |  | Can the repeated washing clauses be read as one common consequence?
Group the stated occasions by verse, using the carrying clause in verse 10. Universal application of the same three conclusions is equivalent to asserting each conclusion across all nine references. -/
theorem refrain (clothes body evening : Nat → Prop) :
    (∀ n ∈ [5,6,7,8,10,11,22,23,27], clothes n ∧ body n ∧ evening n) ↔
    ((∀ n ∈ [5,6,7,8,10,11,22,23,27], clothes n) ∧
     (∀ n ∈ [5,6,7,8,10,11,22,23,27], body n) ∧
     (∀ n ∈ [5,6,7,8,10,11,22,23,27], evening n)) :=
  ⟨fun h => ⟨fun n hn => (h n hn).1, fun n hn => (h n hn).2.1, fun n hn => (h n hn).2.2⟩,
   fun h n hn => ⟨h.1 n hn,h.2.1 n hn,h.2.2 n hn⟩⟩

/-! Lev.15.16 Lev.15.17 Lev.15.18 |  | Does the common endpoint erase the distinction between a person and a garment?
The clauses concern different subjects. If each interval ends at evening, their endpoints agree even though their subjects differ. -/
theorem evening (person fabric other sunset : Nat) (a : person = sunset)
    (b : fabric = sunset) (c : other = sunset) :
    person = fabric ∧ fabric = other := ⟨a.trans b.symm,b.trans c.symm⟩

/-! Lev.8.6 Lev.16.4 Lev.16.24 | aaron | Which event separates the two changes of clothing?
The earlier account introduces Aaron and his sons with a washing. The festival account places one washing before the linen vestments and another before a later change. Under this ordering the two references cannot describe one moment. -/
theorem vestments (early linen later change : Nat)
    (before : early < linen) (between : linen < later) (after : later < change) :
    early ≠ later ∧ linen < change := by omega

/-! Lev.16.26 Lev.16.28 |  | Can the shared return clause distinguish the two duties?
The dispatcher and the other participant are each described as returning to camp after a washing. With both sequences given, a single statement can be made about either role without identifying the roles. -/
theorem returnToCamp (wash enter : Bool → Nat) (dispatcher : wash false < enter false)
    (other : wash true < enter true) : ∀ role, wash role < enter role := by
  intro role
  cases role <;> assumption

/-! Lev.17.15 Lev.17.16 |  | Does the distinction between a native and a stranger change the conditional?
The same obligation extends to both classes. Given the consequence assigned to omission in each case, the absence of that consequence implies the condition was met in either class. -/
theorem resident (met liable : Bool → Prop) (rule : ∀ r, ¬ met r → liable r) :
    ∀ r, ¬ liable r → met r := by
  intro r no
  exact Classical.byContradiction fun h => no (rule r h)

/-! Lev.23.40 |  | How many different descriptions accompany the willow of the brook?
Count the four named plant groups in the English list. The brook qualifies the willows and is not a fifth plant. -/
theorem willow :
    let plants := ["fruit","palm branches","thick boughs","willows of the brook"]
    plants.length = 4 ∧ plants.getLast? = some "willows of the brook" ∧ "brook" ∉ plants := by decide

/-! Lev.26.3 Lev.26.4 Lev.26.5 Lev.26.6 |  | Does the sequence of promises license an inference from rain alone to peace?
Read rain, harvest and peace as consequences of a shared premise. The conditional ensures all three when that premise holds. Without the premise, rain by itself does not logically entail peace. -/
theorem rain :
    ¬ (∀ kept showers crop peace : Prop,
      (kept → showers ∧ crop ∧ peace) → showers → peace) :=
  fun rule => rule False True False False (fun h => h.elim) trivial

end Bible.Leviticus

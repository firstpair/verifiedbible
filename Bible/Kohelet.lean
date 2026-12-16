namespace Bible.Kohelet

/-! Ecc.7.1 Ecc.8.6 Ecc.8.7 |  | Can knowing that an occasion exists identify which occasion it is?
The opening question asks who can report the future. Chapter 8 grants a time for every matter while denying knowledge of what will happen. In two possible accounts a suitable time exists in each, yet no single choice fits both. -/
theorem times :
    (∀ world : Bool, ∃ time : Bool, time = world) ∧
    ¬(∃ time : Bool, ∀ world : Bool, time = world) := by
  refine ⟨fun w => ⟨w,rfl⟩, ?_⟩
  rintro ⟨t,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/-! Ecc.7.2 Ecc.7.3 Ecc.7.5 |  | What does a visit to mourners offer the living?
The comparison begins with the end of a life. The reason given for going to mourners is that the visit recalls the common end and that this reminder can lead the living to reflect. The second step is an explicit premise. -/
theorem reflection (visit reminder reflection : Prop)
    (remind : visit → reminder) (consider : reminder → reflection) :
    visit → reflection := by
  exact fun v => consider (remind v)

/-! Ecc.7.4 Ecc.7.9 Ecc.7.10 |  | Can praise for correction coexist with a warning against quick anger?
Verse 4 commends an occasion that corrects someone. Verses 9 and 10 commend patience and warn against haste. If a correction occurs without hasty anger, the first judgment does not entail approval of haste. -/
theorem patience (corrects hasty : Bool) :
    (corrects = true ∧ hasty = false) ↔
    (corrects = true ∧ ¬(corrects = true → hasty = true)) := by
  cases corrects <;> cases hasty <;> decide

/-! Ecc.7.6 Ecc.7.7 Ecc.7.8 |  | Does preferring wise correction imply that a wise speaker is immune to pressure?
The proverb prefers correction to flattery and compares foolish laughter with a brief crackling. The next observation describes wisdom troubled by oppression. Even one wise person affected by oppression rules out immunity for every wise person. -/
theorem pressure (Person : Type) (wise troubled : Person → Prop)
    (p : Person) (w : wise p) (t : troubled p) : ¬∀ x, wise x → ¬troubled x := by
  exact fun all => all p w t

/-! Ecc.7.11 |  | What assumption is hidden in asking why former days were better?
An explanation of an improvement presupposes that the improvement occurred. If the comparison is false, no answer that entails it can stand. The verse challenges the question without requiring the opposite ranking. -/
theorem nostalgia (better explanation : Prop) (presupposes : explanation → better) :
    ¬better → ¬explanation := by
  exact mt presupposes

/-! Ecc.7.12 Ecc.7.13 Ecc.7.20 |  | Does a shared benefit make wealth and wisdom interchangeable?
Both offer protection. The writer singles out a further benefit of wisdom and later compares its strength with ten rulers. Even when both protect, the claim of a further benefit requires an additional premise. -/
theorem protection (money wisdom life : Prop) (m : money) (w : wisdom) :
    (money ∧ wisdom ∧ life) ↔ life := by
  exact ⟨fun h => h.2.2, fun l => ⟨m,w,l⟩⟩

/-! Ecc.7.14 Ecc.7.15 |  | Does the counsel for a difficult day cancel the counsel for a good day?
The speaker asks the reader to consider what cannot be changed and distinguishes two kinds of day. In a model with exactly these two cases, applying both instructions conditionally gives the instruction for the present day. -/
theorem days (good enjoy consider : Bool) :
    ((good = true → enjoy = true) ∧ (good = false → consider = true)) ↔
    (if good then enjoy else consider) = true := by
  cases good <;> simp

/-! Ecc.7.16 Ecc.8.12 Ecc.8.13 Ecc.8.14 |  | Can an outward outcome reveal someone’s character?
The speaker observes just people suffering and wrongdoers prospering while maintaining a judgment about what is good. A single mismatch refutes a universal equivalence between justice and outward success. -/
theorem reversal (just prospers : Bool) :
    ((just = true ∧ prospers = false) ∨ (just = false ∧ prospers = true)) ↔
    just ≠ prospers := by
  cases just <;> cases prospers <;> decide

/-! Ecc.7.17 Ecc.7.18 Ecc.7.19 |  | Can avoiding one extreme excuse the other?
The reader receives two warnings followed by counsel to hold on. Observing both warnings excludes either excess. Merely avoiding one leaves the other open. -/
theorem extremes (presumption folly : Prop) :
    (¬presumption ∧ ¬folly) ↔ ¬(presumption ∨ folly) := by
  exact not_or.symm

/-! Ecc.7.21 Ecc.7.22 Ecc.7.23 |  | Why recall one’s own words after hearing criticism?
The listener remembers having spoken ill of others. A listener who is also a speaker of hurtful words is a counterexample to dividing everyone into mutually exclusive speakers and targets. -/
theorem conscience (Person : Type) (speaks hears : Person → Prop)
    (p : Person) (own : speaks p) (heard : hears p) : ¬∀ x, hears x → ¬speaks x := by
  exact fun divide => divide p heard own

/-! Ecc.7.24 Ecc.7.25 Ecc.7.26 Ecc.8.16 Ecc.8.17 |  | Does diligent inquiry guarantee complete understanding?
The speaker reports sustained inquiry and a limit to what he can find. These two premises refute the claim that inquiry alone guarantees comprehensive knowledge. -/
theorem limit (search complete : Prop) (effort : search) (depth : ¬complete) :
    ¬(search → complete) := by
  exact fun promise => depth (promise effort)

/-! Ecc.7.27 Ecc.7.28 Ecc.7.29 |  | What can the narrator’s unsuccessful search establish?
The narrator moves from a particular encounter to counting those examined. Finding no example among those examined can coexist with an example outside that group. The two-person counterexample separates a report about the search from a universal claim about women. -/
theorem sample :
    ∃ examined qualifies : Bool → Prop,
      (∃ p, examined p) ∧ (∀ p, examined p → ¬qualifies p) ∧ (∃ p, qualifies p) := by
  refine ⟨fun p => p = false, fun p => p = true, ⟨false,rfl⟩, ?_, ⟨true,rfl⟩⟩
  rintro p rfl
  decide

/-! Ecc.7.30 Ecc.8.1 |  | Does an upright beginning rule out later complications?
The writer distinguishes how humanity was made from the many schemes people later pursue. If uprightness at the outset and later entanglement are both granted, the first cannot guarantee immunity to the second. -/
theorem schemes (upright entangled : Prop) (origin : upright) (later : entangled) :
    ¬(upright → ¬entangled) := by
  exact fun immunity => immunity origin later

/-! Ecc.8.1 Ecc.8.2 Ecc.8.3 Ecc.8.4 Ecc.8.5 |  | Can authority alone settle when to answer?
The king’s word has force, yet the wise heart still discerns a time and an answer. Knowing the time alone meets the pair of requirements only if the answer is also known. -/
theorem reply (time answer : Prop) (timely : time) :
    time ∧ answer ↔ answer := by
  exact ⟨And.right, fun a => ⟨timely,a⟩⟩

/-! Ecc.8.8 Ecc.8.9 |  | Does governing another person imply mastery over one’s own fate?
The passage lists limits on human control before describing rule that brings harm. A ruler who lacks power over the day of death contradicts a general inference from political power to complete control. -/
theorem ruler (rules controls : Prop) (power : rules) (limit : ¬controls) :
    ¬(rules → controls) := by
  exact fun claim => limit (claim power)

/-! Ecc.8.10 Ecc.8.11 Ecc.8.12 |  | Does a delayed sentence imply that no judgment will come?
The speaker describes public praise and delay encouraging wrongdoing. A judgment scheduled for later is compatible with the absence of a judgment so far. -/
theorem delay (today : Nat) :
    ∃ day, ¬(day ≤ today) ∧ day > today := by
  exact ⟨today+1,by omega,by omega⟩

/-! Ecc.8.14 Ecc.8.15 Ecc.8.16 Ecc.8.17 |  | Must a worker explain every outcome before enjoying the fruits of labour?
The writer commends a present good while admitting limits to his search for reasons. His combined position rules out treating complete understanding as a prerequisite for that enjoyment. -/
theorem mirth (enjoy understand : Prop) (good : enjoy) (limit : ¬understand) :
    ¬(enjoy → understand) := by
  exact fun prerequisite => limit (prerequisite good)

end Bible.Kohelet

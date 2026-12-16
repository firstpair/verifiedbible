
namespace Bible.Bel

structure Scene where
  sealIntact : Bool
  visitors : Bool
  idolAte : Bool

def missing (s : Scene) := s.visitors || s.idolAte
def traces (s : Scene) := s.visitors
def claimed : Scene := ⟨true, false, true⟩
def reported : Scene := ⟨true, true, false⟩

/-! Dan.13.65 Dan.14.1 | astyages-king cyrus daniel | Who is the king in the opening transition?
The text names Astyages and the successor Cyrus before describing Daniel at court. Under consecutive succession the court scene after transfer belongs to the new reign. This checks the ordering premise, not an external chronology. -/
theorem succession (old transfer audience : Nat) (a : old < transfer) (b : transfer ≤ audience) : old < audience := by
  omega

/-! Dan.14.2 Dan.14.3 Dan.14.4 Dan.14.5 | bel daniel | What quantity of provisions does the daily report imply over a week?
Repeat the stated daily quantities seven times and keep the measures of flour, sheep and vessels of wine separate. The totals measure what was supplied. They do not identify a consumer. -/
theorem provision (days : Nat) (h : days = 7) : 12 * days = 84 ∧ 40 * days = 280 ∧ 60 * days = 420 := by
  omega

/-! Dan.14.5 Dan.14.6 Dan.14.7 Dan.14.8 Dan.14.9 Dan.14.10 Dan.14.11 Dan.14.12 Dan.14.13 Dan.14.14 Dan.14.15 Dan.14.16 Dan.14.17 | bel daniel | Can an intact seal and an empty table identify the consumer?
Compare the proposed explanation with the account of the visitors. Both scenes leave the seal intact and the food gone. They differ on whether Bel ate it, so those two observations do not determine the answer. -/
theorem sealedDoor  : claimed.sealIntact = reported.sealIntact ∧ missing claimed = missing reported ∧
    claimed.idolAte ≠ reported.idolAte := by
  decide

/-! Dan.14.13 Dan.14.14 Dan.14.15 Dan.14.16 Dan.14.17 Dan.14.18 Dan.14.19 Dan.14.20 | bel daniel | Which observation distinguishes the two proposed explanations?
Assume visitors leave traces on the prepared floor. Of the two explanations the one with visitors alone fits the reported footprints. The restriction to these two explanations is explicit. -/
theorem footprints (s : Scene) (possibilities : s = claimed ∨ s = reported) : traces s = true ↔ s = reported := by
  rcases possibilities with rfl | rfl
  · simp [traces, claimed, reported]
  · simp [traces, reported]

/-! Dan.14.18 Dan.14.19 Dan.14.20 Dan.14.21 | bel daniel | Do footprints alone tell how much each visitor ate?
Even assuming two visitors consume the entire supply, two different individual allocations fit the same total. The narrative supplies the further account of what the visitors did. -/
theorem limits (total : Nat) (h : 2 < total) : ∃ a b c d : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a + b = total ∧ c + d = total ∧ a ≠ c := by
  exact ⟨1,total-1,2,total-2,by omega⟩

/-! Dan.14.9 Dan.14.14 Dan.14.19 Dan.14.20 | bel | Is seventy a count of everyone described in the temple account?
The count is of priests. Once any family members are counted separately the combined count exceeds seventy, even though their number is unspecified. -/
theorem number (family : Nat) : 70 < 70 + family ↔ 0 < family := by
  omega

/-! Dan.14.22 Dan.14.23 Dan.14.24 Dan.14.25 Dan.14.26 | daniel | How does Daniel answer the change from an idol to a living creature?
The king now points to life as a reason for worship. Daniel distinguishes being alive from being divine. Under the distinction a living creature can fail the proposed criterion for worship. -/
theorem living (alive divine : Prop) (life : alive) (denial : ¬ divine) : ¬ (alive → divine) := by
  exact fun criterion => denial (criterion life)

/-! Dan.14.27 Dan.14.28 Dan.14.29 Dan.14.30 | daniel babylon | Does the king’s decision establish agreement with the crowd?
The account gives pressure as the reason for yielding. A decision made under pressure can occur even when persuasion is absent. In that case the decision alone cannot establish agreement. -/
theorem pressure (pressure yields agrees : Prop) (p : pressure) (forced : pressure → yields) (a : ¬ agrees) :
    ¬ (yields → agrees) := by
  exact fun h => a (h (forced p))

/-! Dan.14.30 Dan.14.31 Dan.14.39 | daniel | How can six days in the den precede a visit on the seventh?
The count of completed days and the ordinal of the next day differ by one. Keep the seven lions as a separate count. -/
theorem days (elapsed visit : Nat) (e : elapsed = 6) : visit = elapsed + 1 ↔ visit = 7 := by
  omega

/-! Dan.14.32 Dan.14.33 Dan.14.34 Dan.14.35 Dan.14.36 Dan.14.37 Dan.14.38 | daniel habakkuk judea babylon | Does Habacuc have to know the destination to arrive there?
He says he has never seen Babylon and does not know the den. The account attributes his arrival to being carried. That supplies a route independent of his own prior knowledge. -/
theorem meal (knows carried arrives : Prop) (unknown : ¬ knows) (c : carried) (transport : carried → arrives) :
    arrives ∧ ¬ (arrives → knows) := by
  exact ⟨transport c, fun rule => unknown (rule (transport c))⟩

/-! Dan.14.39 Dan.14.40 Dan.14.41 Dan.14.42 | daniel | What does the king learn by looking into the den?
He comes expecting to mourn. Seeing Daniel alive rules out the expected death. The final proclamation gives the king’s explanation, a further interpretive step. -/
theorem unexpected (alive dead : Prop) (seen : alive) (exclusive : ¬ (alive ∧ dead)) : ¬ dead := by
  exact fun d => exclusive ⟨seen,d⟩

end Bible.Bel

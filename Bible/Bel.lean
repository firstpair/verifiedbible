import Bible.Catalog


namespace Bible.Bel

structure Scene where
  sealIntact : Bool
  visitors : Bool
  idolAte : Bool

def missing (s : Scene) := s.visitors || s.idolAte
def traces (s : Scene) := s.visitors
def claimed : Scene := ⟨true, false, true⟩
def reported : Scene := ⟨true, true, false⟩

/-! Dan.13.65 Dan.14.1 | cyrus persia astyages-king daniel | Who is the king in the opening transition?
The narrative places Daniel’s audiences at court after Cyrus the Persian succeeds Astyages. Consecutive succession and the order of those events suffice to place the audience after the earlier reign. -/
theorem succession (dies begins : Talmud.Person → Nat)
    (guest : Talmud.Person → Talmud.Person → Nat)
    (realm : Talmud.Person → Catalog.Entry)
    (land : realm Catalog.cyrus = Catalog.persia)
    (a : dies Catalog.«astyages-king» < begins Catalog.cyrus)
    (b : begins Catalog.cyrus ≤ guest Catalog.daniel Catalog.cyrus) :
    ∃ k, realm k = Catalog.persia ∧ dies Catalog.«astyages-king» < guest Catalog.daniel k := by
  exact ⟨Catalog.cyrus,land,by omega⟩

/-! Dan.14.2 Dan.14.3 Dan.14.4 Dan.14.5 | babylon bel daniel | What quantity of provisions does the daily report imply over a week?
Repeat the stated daily quantities seven times and keep the measures of flour, sheep and vessels of wine separate. The totals measure what was supplied. They do not identify a consumer. -/
theorem provision (supply : Catalog.Entry → Catalog.Entry → Nat × Nat × Nat)
    (worships : Talmud.Person → Catalog.Entry → Prop)
    (amount : supply Catalog.babylon Catalog.bel = (12,40,60))
    (refusal : ¬ worships Catalog.daniel Catalog.bel) :
    let daily := supply Catalog.babylon Catalog.bel
    (daily.1 * 7,daily.2.1 * 7,daily.2.2 * 7) = (84,280,420) ∧ ¬ worships Catalog.daniel Catalog.bel := by
  rw [amount]
  exact ⟨rfl,refusal⟩

/-! Dan.14.5 Dan.14.6 Dan.14.7 Dan.14.8 Dan.14.9 Dan.14.10 Dan.14.11 Dan.14.12 Dan.14.13 Dan.14.14 Dan.14.15 Dan.14.16 Dan.14.17 | daniel bel | Can an intact seal and an empty table identify the consumer?
Compare the proposed explanation with the account of the visitors. Both scenes leave the seal intact and the food gone. They differ on whether Bel ate it, so those two observations do not determine the answer. -/
theorem sealedDoor (observes : Talmud.Person → Catalog.Entry → Scene)
    (test : observes Catalog.daniel Catalog.bel = reported) :
    let scene := observes Catalog.daniel Catalog.bel
    claimed.sealIntact = scene.sealIntact ∧ missing claimed = missing scene ∧ claimed.idolAte ≠ scene.idolAte := by
  rw [test]
  decide

/-! Dan.14.13 Dan.14.14 Dan.14.15 Dan.14.16 Dan.14.17 Dan.14.18 Dan.14.19 Dan.14.20 | daniel bel | Which observation distinguishes the two proposed explanations?
Assume visitors leave traces on the prepared floor. Of the two explanations the one with visitors alone fits the reported footprints. The restriction to these two explanations is explicit. -/
theorem footprints (observes : Talmud.Person → Catalog.Entry → Scene)
    (possibilities : observes Catalog.daniel Catalog.bel = claimed ∨ observes Catalog.daniel Catalog.bel = reported) :
    traces (observes Catalog.daniel Catalog.bel) = true ↔ observes Catalog.daniel Catalog.bel = reported := by
  rcases possibilities with h | h <;> rw [h]
  · simp [traces,claimed,reported]
  · simp [traces,reported]

/-! Dan.14.18 Dan.14.19 Dan.14.20 Dan.14.21 | bel daniel | Do footprints alone tell how much each visitor ate?
Even assuming two visitors consume the entire supply, two different individual allocations fit the same total. The narrative supplies the further account of what the visitors did. -/
theorem limits (flour : Catalog.Entry → Nat)
    (h : 2 < flour Catalog.bel)
    (handedTo : Catalog.Entry → Talmud.Person)
    (decision : handedTo Catalog.bel = Catalog.daniel) :
    handedTo Catalog.bel = Catalog.daniel ∧ ∃ a b c d : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a + b = flour Catalog.bel ∧ c + d = flour Catalog.bel ∧ a ≠ c := by
  refine ⟨decision,1,flour Catalog.bel - 1,2,flour Catalog.bel - 2,?_⟩
  omega

/-! Dan.14.9 Dan.14.14 Dan.14.19 Dan.14.20 | bel | Is seventy a count of everyone described in the temple account?
The count is of priests. Once any family members are counted separately the combined count exceeds seventy, even though their number is unspecified. -/
theorem number (family : Nat) : 70 < 70 + family ↔ 0 < family := by
  omega

/-! Dan.14.22 Dan.14.23 Dan.14.24 Dan.14.25 Dan.14.26 | babylon daniel | How does Daniel answer the change from an idol to a living creature?
The king now points to life as a reason for worship. Daniel distinguishes being alive from being divine. Under the distinction a living creature can fail the proposed criterion for worship. -/
theorem living (alive divine : Nat → Prop)
    (worshipped : Catalog.Entry → Nat → Prop)
    (rejects : Talmud.Person → Nat → Prop)
    (dragon : Nat)
    (life : alive dragon)
    (city : worshipped Catalog.babylon dragon)
    (answer : rejects Catalog.daniel dragon)
    (denial : ¬ divine dragon) :
    (∃ x, alive x ∧ worshipped Catalog.babylon x ∧ rejects Catalog.daniel x) ∧ ¬ ∀ x, alive x → divine x := by
  exact ⟨⟨_,life,city,answer⟩,fun rule => denial (rule _ life)⟩

/-! Dan.14.27 Dan.14.28 Dan.14.29 Dan.14.30 | babylon judah daniel | Does the king’s decision establish agreement with the crowd?
The account gives pressure as the reason for yielding. A decision made under pressure can occur even when persuasion is absent. In that case the decision alone cannot establish agreement. -/
theorem pressure (alleges : Catalog.Entry → Talmud.Person → Prop)
    (presses : Catalog.Entry → Talmud.Person → Prop)
    (handsOver consentsToDemandFor : Talmud.Person → Prop)
    (accusation : alleges Catalog.babylon Catalog.judah)
    (crowd : presses Catalog.babylon Catalog.daniel)
    (forced : ∀ p, presses Catalog.babylon p → handsOver p)
    (a : ¬ consentsToDemandFor Catalog.daniel) :
    alleges Catalog.babylon Catalog.judah ∧ ¬ (∀ p, handsOver p → consentsToDemandFor p) := by
  exact ⟨accusation,fun h => a (h _ (forced _ crowd))⟩

/-! Dan.14.30 Dan.14.31 Dan.14.39 | daniel | How can six days in the den precede a visit on the seventh?
The count of completed days and the ordinal of the next day differ by one. Keep the seven lions as a separate count. -/
theorem days (elapsed visit lions : Talmud.Person → Nat)
    (e : elapsed Catalog.daniel = 6)
    (n : lions Catalog.daniel = 7) :
    elapsed Catalog.daniel + 1 = lions Catalog.daniel ∧ (visit Catalog.daniel = elapsed Catalog.daniel + 1 ↔ visit Catalog.daniel = 7) := by
  omega

/-! Dan.14.32 Dan.14.33 Dan.14.34 Dan.14.35 Dan.14.36 Dan.14.37 Dan.14.38 | habakkuk babylon judea daniel | Does Habacuc have to know the destination to arrive there?
He says he has never seen Babylon and does not know the den. The account attributes his arrival to being carried. That supplies a route independent of his own prior knowledge. -/
theorem meal (knows : Talmud.Person → Catalog.Entry → Prop)
    (carried : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (delivers : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (unknown : ¬ knows Catalog.habakkuk Catalog.babylon)
    (route : carried Catalog.habakkuk Catalog.judea Catalog.babylon)
    (transport : ∀ p, carried p Catalog.judea Catalog.babylon → delivers p Catalog.daniel Catalog.babylon) :
    (∃ p, delivers p Catalog.daniel Catalog.babylon ∧ ¬ knows p Catalog.babylon) ∧
    ¬ ∀ p, delivers p Catalog.daniel Catalog.babylon → knows p Catalog.babylon := by
  exact ⟨⟨_,transport _ route,unknown⟩,fun rule => unknown (rule _ (transport _ route))⟩

/-! Dan.14.39 Dan.14.40 Dan.14.41 Dan.14.42 | daniel | What does the king learn by looking into the den?
He comes expecting to mourn. Seeing Daniel alive rules out the expected death. The final proclamation gives the king’s explanation, a further interpretive step. -/
theorem unexpected (alive dead expectedDead : Talmud.Person → Prop)
    (expected : expectedDead Catalog.daniel)
    (seen : alive Catalog.daniel)
    (exclusive : ∀ p, ¬ (alive p ∧ dead p)) :
    ¬ dead Catalog.daniel ∧ ¬ ∀ p, expectedDead p → dead p := by
  have no := fun h => exclusive _ ⟨seen,h⟩
  exact ⟨no,fun rule => no (rule _ expected)⟩

end Bible.Bel

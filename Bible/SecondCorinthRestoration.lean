import Bible.Catalog
import Bible.Conditions

namespace Bible.SecondCorinthRestoration

/-! 2Co.2.1 2Co.2.2 2Co.2.3 |  | Why is the prospect of another sorrowful visit a problem for the writer's own joy?
He resolves against such a visit and asks who else could make him glad. Using the earlier proof about those he grieved and his confidence that his joy is shared, one person can be the object of grief, a source of joy and a sharer in it. Different roles do not require separate parties. -/
theorem returnVisit (grieved consoles sharesJoy : Nat → Prop)
    (only : ∀ x, consoles x → grieved x)
    (hope : ∃ x, consoles x)
    (confidence : ∀ x, grieved x → sharesJoy x) : ∃ x, grieved x ∧ consoles x ∧ sharesJoy x := by
  obtain ⟨x,g,c⟩ := Conditions.joy grieved consoles only hope
  exact ⟨x,g,c,confidence x g⟩

/-! 2Co.2.3 2Co.2.4 2Co.2.9 |  | Must a painful letter have been written to cause pain?
The writer reports anguish and tears, denies that making the readers grieve was the aim, and speaks both of making his love known and of testing obedience. His own sorrow is compatible with those aims. It supplies a counterexample to attributing a wish to cause sorrow on the basis of tears alone. -/
theorem tears (tears purposePain showLove testObedience : Prop)
    (report : tears)
    (denial : ¬ purposePain)
    (aims : showLove ∧ testObedience) : showLove ∧ testObedience ∧ ¬ (tears → purposePain) := by
  grind

/-! 2Co.2.5 2Co.2.6 | rebuked-corinth | Can a rebuke given by many be sufficient without being unanimous?
Paul avoids laying a burden on everyone and describes the rebuke by many as enough for the person in question. Model a threshold reached by a group strictly smaller than the entire community. This tests whether sufficiency requires unanimity, without giving an actual head count or a voting procedure. -/
theorem extent (number : Talmud.Person → Nat)
    (threshold whole : Nat)
    (room : threshold < whole)
    (enough : threshold ≤ number Catalog.«rebuked-corinth»)
    (subset : number Catalog.«rebuked-corinth» < whole) :
    threshold ≤ number Catalog.«rebuked-corinth» ∧ 0 < whole - number Catalog.«rebuked-corinth» ∧ threshold < whole := by
  exact ⟨enough,by omega,room⟩

/-! 2Co.2.6 2Co.2.7 2Co.2.8 | rebuked-corinth | What change in the response to the person rebuked does Paul request?
After describing the rebuke as sufficient, he calls for forgiveness and comfort in view of the risk of overwhelming sorrow, then for a renewed expression of love. Applying the appeal to the same person links all three responses without supplying a personal name. -/
theorem response (rebukeEnough atRisk forgive comfort confirmLove : Talmud.Person → Prop)
    (report : rebukeEnough Catalog.«rebuked-corinth» ∧ atRisk Catalog.«rebuked-corinth»)
    (appeal : ∀ p, rebukeEnough p → atRisk p → forgive p ∧ comfort p)
    (follow : ∀ p, forgive p → comfort p → confirmLove p) :
    forgive Catalog.«rebuked-corinth» ∧ comfort Catalog.«rebuked-corinth» ∧ confirmLove Catalog.«rebuked-corinth» := by
  obtain ⟨f,c⟩ := appeal _ report.1 report.2
  exact ⟨f,c,follow _ f c⟩

/-! 2Co.2.9 2Co.2.10 2Co.2.11 | jesus satan | How far does the promise to join in forgiveness extend?
Paul promises to join the readers' pardon and locates his own action in Christ for their sake. He connects the appeal to avoiding Satan's advantage. On these terms the readers cannot point to a pardon of theirs that is excluded by his general assurance. The implication still starts with their action. -/
theorem pardon (readersPardon : Nat → Prop)
    (writerPardonsIn : Nat → Talmud.Person → Prop)
    (guardsAgainst : Catalog.Entry → Prop)
    (assurance : ∀ x, readersPardon x → writerPardonsIn x Catalog.jesus)
    (aim : guardsAgainst Catalog.satan) :
    guardsAgainst Catalog.satan ∧ ¬ ∃ x, readersPardon x ∧ ¬ writerPardonsIn x Catalog.jesus := by
  refine ⟨aim,?_⟩
  rintro ⟨x,r,w⟩
  exact w (assurance _ r)

/-! 2Co.2.12 2Co.2.13 | jesus troas titus macedonia | Does an open door at Troas imply that Paul stayed there at ease?
Paul reports an opening for the gospel of Christ at Troas and unrest because he failed to find Titus. He took leave and went to Macedonia. This single stop separates opportunity from rest and distinguishes the place of opportunity from the next destination. No mode of transport is given. -/
theorem troas (opportunity foundAt : Talmud.Person → Catalog.Entry → Prop)
    (rest nextStop : Catalog.Entry → Prop)
    (opening : opportunity Catalog.jesus Catalog.troas)
    (absence : ¬ foundAt Catalog.titus Catalog.troas)
    (reason : ¬ foundAt Catalog.titus Catalog.troas → ¬ rest Catalog.troas)
    (departure : nextStop Catalog.macedonia) :
    nextStop Catalog.macedonia ∧ Catalog.troas ≠ Catalog.macedonia ∧ ¬ (∀ p, opportunity Catalog.jesus p → rest p) := by
  exact ⟨departure,by decide,fun h => reason absence (h _ opening)⟩

/-! 2Co.2.14 2Co.2.15 2Co.2.16 | jesus | Does a common fragrance imply a uniform outcome for its hearers?
The writers describe themselves as the good odor of Christ before God among both those being saved and those perishing. The consequences are expressed as life and death. A single source appearing in two groups with distinct outcomes prevents the outcome from being determined by that source alone. -/
theorem fragrance (fragrance : Nat → Talmud.Person)
    (life : Nat → Prop)
    (a b : Nat)
    (common : fragrance a = Catalog.jesus ∧ fragrance b = Catalog.jesus)
    (different : life a ∧ ¬ life b) :
    ¬ ∀ x y, fragrance x = fragrance y → (life x ↔ life y) := by
  exact fun h => different.2 ((h a b (common.1.trans common.2.symm)).mp different.1)

/-! 2Co.2.16 2Co.2.17 | jesus | What does the writer offer in reply to the question of sufficiency?
The final contrast opposes adulterating the word to speaking sincerely before God in Christ. His self-description makes the second compatible with denying the first. It does not settle sufficiency by counting how many other speakers there are. -/
theorem sincerity (speaksIn : Talmud.Person → Prop)
    (sincere adulterates : Prop)
    (report : speaksIn Catalog.jesus ∧ sincere)
    (denial : ¬ adulterates) : sincere ∧ ¬ (speaksIn Catalog.jesus → adulterates) := by
  grind

end Bible.SecondCorinthRestoration

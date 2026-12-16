namespace Bible.OpenHand

/-! Deu.15.1 Deu.15.2 Deu.15.3 |  | Can the exception cancel the rule for a neighbor?
During remission, a debt owed by a neighbor cannot be demanded. If a creditor invokes the exception for a foreigner, a permitted demand in that year cannot also be a demand covered by the neighbor rule. -/
theorem remission {D : Type} (neighbor permitted : D → Prop) (year : Prop)
    (release : year → ∀ d, neighbor d → ¬ permitted d) (now : year) :
    ∀ d, permitted d → ¬ neighbor d :=
  fun d allow localDebt => release now d localDebt allow

/-! Deu.15.4 Deu.15.5 Deu.15.7 Deu.15.11 |  | Does the promise remove the need for a rule about poverty?
Read the promise of a community without poverty as conditional on hearing and keeping the commandments. A present case of need then excludes the joint condition in that community at that time. It says nothing about the conduct of the individual in need. -/
theorem conditionalPromise {P : Type} (poor : P → Prop) (hear keep : Prop)
    (promise : hear → keep → ∀ p, ¬ poor p) (need : ∃ p, poor p) :
    ¬ (hear ∧ keep) := by
  obtain ⟨p,h⟩ := need
  exact fun both => promise both.1 both.2 p h

/-! Deu.15.7 Deu.15.8 Deu.15.9 Deu.15.10 Deu.15.11 |  | May the approaching seventh year cut the loan short?
The command measures help by the neighbor’s need. Suppose a lending policy limits every advance just before remission. Any eligible need above the limit gives a counterexample to the policy. -/
theorem lendingLimit (need limit : Nat) (short : limit < need) :
    ¬ ∃ advance : Nat, need ≤ advance ∧ advance ≤ limit := by
  rintro ⟨advance,enough,capped⟩
  exact Nat.not_le_of_gt short (Nat.le_trans enough capped)

/-! Deu.15.12 Deu.15.13 Deu.15.14 Deu.15.15 |  | What must accompany freedom after six years?
The appeal to memory grounds a duty to provide for the journey. In a model counting gifts from the three named sources, sending someone away with zero from every source violates that duty even if release is timely. -/
theorem provision (remember due : Prop) (flock grain wine : Nat)
    (memory : remember) (term : due)
    (duty : remember → due → 0 < flock + grain + wine) :
    ¬ (flock = 0 ∧ grain = 0 ∧ wine = 0) := by
  have positive := duty memory term
  rintro ⟨rfl,rfl,rfl⟩
  exact Nat.lt_irrefl 0 positive

/-! Deu.16.18 Deu.16.19 Deu.16.20 |  | Why refuse a gift even when the judge is wise?
Take a case where the gift changes the words of the verdict. Impartial judgment requires the same decision on unchanged evidence. The two requirements cannot both hold for that case. -/
theorem gift {Case Verdict : Type} (before after : Case → Verdict)
    (changed : ∃ c, before c ≠ after c) : ¬ (∀ c, before c = after c) := by
  obtain ⟨c,difference⟩ := changed
  exact fun impartial => difference (impartial c)

/-! Deu.17.6 |  | Why can a repeated statement fail the witness requirement?
The rule counts distinct witnesses. If every witness is one and the same person, no two witnesses can satisfy it, regardless of how often that person speaks. -/
theorem singleWitness {P : Type} (testifies : P → Prop) (only : P)
    (alone : ∀ w, testifies w → w = only) :
    ¬ ∃ a b, testifies a ∧ testifies b ∧ a ≠ b := by
  rintro ⟨a,b,ha,hb,different⟩
  exact different ((alone a ha).trans (alone b hb).symm)

/-! Deu.17.18 Deu.17.19 Deu.17.20 |  | What is the point of the king’s daily reading?
The passage presents an aim. If reading leads to reverence and observance, and those habits restrain pride, the practice serves that restraint. Both links are explicit assumptions about the intended effect. -/
theorem royalReading (reading reverence observance pride : Prop)
    (learn : reading → reverence ∧ observance)
    (restraint : reverence → observance → ¬ pride) :
    reading → ¬ pride := by
  intro daily
  exact restraint (learn daily).1 (learn daily).2

/-! Deu.18.6 Deu.18.7 Deu.18.8 |  | Does a Levite arriving from another town receive a smaller portion?
The Levite who comes to serve shares the food of those already serving. Comparing each with the common portion shows why origin alone cannot reduce the allotment. The separate proceeds of family property are outside this comparison. -/
theorem portions (arrival resident common : Nat)
    (newShare : arrival = common) (usualShare : resident = common) :
    arrival = resident ∧ ¬ arrival < resident := by
  have equal := newShare.trans usualShare.symm
  exact ⟨equal, by rw [equal]; exact Nat.lt_irrefl _⟩

/-! Deu.18.20 Deu.18.21 Deu.18.22 |  | What follows when the announced event fails to happen?
For a prediction made in the Lord’s name, the passage takes failure as grounds for rejecting the claim and releasing the hearer from fear of that speaker. -/
theorem failedPrediction (claimed occurs authorized fearRequired : Prop)
    (test : claimed → ¬ occurs → ¬ authorized)
    (release : claimed → ¬ authorized → ¬ fearRequired)
    (spoken : claimed) (failure : ¬ occurs) : ¬ authorized ∧ ¬ fearRequired := by
  have rejected := test spoken failure
  exact ⟨rejected, release spoken rejected⟩

/-! Deu.13.1 Deu.13.2 Deu.13.3 Deu.18.21 Deu.18.22 |  | Does a fulfilled prediction settle whether to follow the speaker?
The earlier warning supplies a counterexample to the converse. A sign can come true while the speaker urges worship of other gods. Given that case, fulfillment alone cannot require obedience. -/
theorem fulfilledSign {S : Type} (fulfilled diverts obey : S → Prop)
    (warning : ∀ s, diverts s → ¬ obey s)
    (caseGiven : ∃ s, fulfilled s ∧ diverts s) :
    ¬ (∀ s, fulfilled s → obey s) := by
  obtain ⟨s,sign,turn⟩ := caseGiven
  exact fun rule => warning s turn (rule s sign)

end Bible.OpenHand

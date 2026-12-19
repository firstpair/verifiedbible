import Bible.Catalog

namespace Bible.FirstCorinthMarriage

/-! 1Co.7.1 1Co.7.2 1Co.7.3 1Co.7.4 |  | How do the paired directions limit a one-sided reading?
The reply to the letter moves from the good of abstinence to life with one's own spouse. The two directions of the marital obligation are stated in turn, then repeated for authority over the body. Reversing the order of spouses preserves the conjunction of duties. The text supplies no unilateral exception here. -/
theorem reciprocity (owes : Nat → Nat → Prop)
    (wife husband : Nat)
    (pair : owes husband wife ∧ owes wife husband) :
    (owes wife husband ∧ owes husband wife) ∧ ¬ (owes husband wife ∧ ¬ owes wife husband) := by
  grind

/-! 1Co.7.5 1Co.7.6 | satan | What limits the concession of a time apart for prayer?
Consent and a limited time for prayer go together. The direction to return is tied to the danger of temptation by Satan. A concession requiring both consent and an end cannot justify an indefinite or unilateral interval, and Paul distinguishes concession from command. -/
theorem interval (agreed pray allowed commanded : Prop)
    (start finish : Nat)
    (warnsAgainst : Catalog.Entry → Prop)
    (limit : allowed → agreed ∧ pray ∧ start < finish)
    (danger : warnsAgainst Catalog.satan)
    (kind : ¬ commanded) :
    warnsAgainst Catalog.satan ∧ ¬ commanded ∧ ((¬ agreed ∨ finish ≤ start) → ¬ allowed) := by
  grind

/-! 1Co.7.6 1Co.7.7 1Co.7.8 1Co.7.9 |  | How can the wish that others remain as Paul is coexist with permission to marry?
Paul distinguishes his wish from a command, points to different gifts, and addresses unmarried people and widows. The recommendation to remain has an explicit alternative for those lacking self-control. If one hearer meets that condition, no blanket prohibition on marriage can be inferred. -/
theorem gift (lacksControl mayMarry : Nat → Prop)
    (exception : ∀ n, lacksControl n → mayMarry n)
    (possible : ∃ n, lacksControl n) : ¬ ∀ n, ¬ mayMarry n := by
  obtain ⟨n,h⟩ := possible
  exact fun all => all n (exception _ h)

/-! 1Co.7.10 1Co.7.11 |  | What follows if a departure has nevertheless taken place?
The instruction to the married first opposes separation. Its contingency clause then gives remaining unmarried or reconciliation, alongside a direction to the husband against putting away his wife. With departure given and reconciliation excluded, the remaining branch of that clause follows. -/
theorem departure (departed unmarried reconciled : Prop)
    (instruction : departed → unmarried ∨ reconciled)
    (event : departed)
    (condition : ¬ reconciled) : unmarried := by
  exact (instruction event).resolve_right condition

/-! 1Co.7.12 1Co.7.13 1Co.7.14 |  | Is the direction to the believer asymmetric in the two mixed marriages?
Paul next addresses cases he distinguishes from the preceding command. He gives the same direction against dismissal when the unbelieving partner consents to dwell together, whichever spouse believes. The accompanying language about sanctification is also reciprocal. The condition of consent remains explicit. -/
theorem consent (husbandStays wifeStays dismissHim dismissHer : Prop)
    (first : wifeStays → ¬ dismissHer)
    (second : husbandStays → ¬ dismissHim) :
    (wifeStays ∧ husbandStays) → ¬ (dismissHim ∨ dismissHer) := by
  grind

/-! 1Co.7.14 1Co.7.15 1Co.7.16 |  | Does the language about sanctification settle the outcome for the departing spouse?
Paul speaks of holiness in the household. He then treats departure by an unbeliever separately, speaks of peace, and asks how either spouse knows the other will be saved. On the reading that the question withholds certainty, present holiness and release do not provide that knowledge. -/
theorem peace (holy leaves bound knowsOutcome : Prop)
    (house : holy)
    (event : leaves)
    (release : leaves → ¬ bound)
    (question : ¬ knowsOutcome) : ¬ bound ∧ ¬ (holy ∧ ¬ bound → knowsOutcome) := by
  grind

end Bible.FirstCorinthMarriage

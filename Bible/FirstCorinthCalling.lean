import Bible.Catalog

namespace Bible.FirstCorinthCalling

/-! 1Co.7.17 1Co.7.18 1Co.7.19 1Co.7.20 |  | Does either starting condition require a change of circumcision status?
Paul sets out both cases for the churches. The circumcised person is not to undo the condition, and the other is not to seek it. On this rule, a proposed reversal fails in either state. The remaining criterion in the passage is keeping the commandments. -/
theorem calling (circumcised seekReversal : Prop)
    (first : circumcised → ¬ seekReversal)
    (second : ¬ circumcised → ¬ seekReversal) : ¬ seekReversal := by
  by_cases h : circumcised
  · exact first h
  · exact second h

/-! 1Co.7.20 1Co.7.21 1Co.7.22 1Co.7.23 1Co.7.24 | jesus | What makes the two descriptions of freedom compatible?
Paul speaks of a person called in bondage as the Lord's freed person and of a free person as Christ's servant. Earthly freedom and service to Jesus are therefore compatible. The price paid also grounds the separate warning against becoming servants of men. This does not decide the object of “use it” in verse 21. -/
theorem freedom (free called freedInLord : Nat → Prop)
    (serves : Nat → Talmud.Person → Prop)
    (a b : Nat)
    (casesGiven : (called a ∧ ¬ free a) ∧ (called b ∧ free b))
    (first : ∀ n, called n → ¬ free n → freedInLord n)
    (second : ∀ n, called n → free n → serves n Catalog.jesus) :
    a ≠ b ∧ freedInLord a ∧ ¬ (∀ n, serves n Catalog.jesus → ¬ free n) := by
  grind

/-! 1Co.7.25 1Co.7.26 1Co.7.27 1Co.7.28 |  | Can counsel against seeking marriage in the present difficulty make marriage a sin?
Paul introduces counsel about virgins under present necessity and distinguishes it from a command. He anticipates trouble for those who marry and explicitly denies that marriage in these cases is sin. In a case meeting both descriptions, predicted trouble is insufficient to establish sin. -/
theorem necessity (marries trouble sin : Prop)
    (choice : marries)
    (cost : marries → trouble)
    (permission : marries → ¬ sin) : trouble ∧ ¬ (trouble → sin) := by
  grind

/-! 1Co.7.29 1Co.7.30 1Co.7.31 |  | Why does the instruction to buyers still presuppose buying?
The shortness of the time frames five comparisons, covering spouses, mourning, joy, purchase and use of the world. In the buying example Paul addresses people who do buy and asks them to live as though they did not possess. That manner of holding things cannot simply mean absence of any transaction. -/
theorem passing (buys livesAsWithout : Nat → Prop)
    (buyer : ∃ n, buys n)
    (appeal : ∀ n, buys n → livesAsWithout n) : ¬ ∀ n, livesAsWithout n → ¬ buys n := by
  obtain ⟨n,h⟩ := buyer
  exact fun rule => rule n (appeal _ h) h

/-! 1Co.7.32 1Co.7.33 1Co.7.34 1Co.7.35 |  | How does the distinction between concerns serve the stated aim of the counsel?
In his comparison Paul names pleasing the Lord and pleasing a spouse as different objects of concern. He gives undistracted service as his aim and disclaims setting a snare. A model with both concerns explains division without turning the advice into a prohibition on marriage. -/
theorem concerns (concern : Nat → Prop)
    (lord spouse : Nat)
    (divided forbids : Prop)
    (objects : lord ≠ spouse)
    (both : concern lord ∧ concern spouse)
    (split : ∀ a b, concern a → concern b → a ≠ b → divided)
    (limit : ¬ forbids) : divided ∧ ¬ (divided → forbids) := by
  have d := split _ _ both.1 both.2 objects
  exact ⟨d,fun h => limit (h d)⟩

/-! 1Co.7.36 1Co.7.37 1Co.7.38 |  | Does calling one choice better imply that the alternative is bad?
The two cases differ over necessity and the firmness of the decision. Paul calls giving in marriage good and withholding better. If good is measured by a threshold, a strict ordering can preserve the favorable assessment of both. The comparison does not settle who “his virgin” denotes. -/
theorem better (marry refrain good : Nat)
    (first : good ≤ marry)
    (second : marry < refrain) : good ≤ refrain ∧ ¬ (marry < refrain → marry < good) := by
  omega

/-! 1Co.7.39 1Co.7.40 |  | How does a widow’s freedom relate to the advice to remain?
The bond is stated for the husband's lifetime. At death Paul speaks of liberty to marry in the Lord, followed by his judgment about greater happiness in remaining. For a proposed marriage satisfying the stated condition, advice to remain is compatible with permission to marry. -/
theorem widow (deceased inLord mayMarry counseledToStay : Prop)
    (death : deceased)
    (condition : inLord)
    (rule : deceased → inLord → mayMarry)
    (advice : counseledToStay) : mayMarry ∧ ¬ (counseledToStay → ¬ mayMarry) := by
  grind

end Bible.FirstCorinthCalling

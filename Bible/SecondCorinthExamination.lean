import Bible.Catalog

namespace Bible.SecondCorinthExamination

/-! 2Co.13.1 2Co.13.2 Deu.19.15 | paul timothy | Does a third visit by one person supply three distinct witnesses?
Paul announces a third coming and cites the rule of two or three witnesses. Counting appearances and counting people are different operations. In the example one visitor appears three times. Removing repeated identities leaves fewer than two witnesses even though the count of visits is three. -/
theorem witnesses :
    let visits := [Catalog.paul,Catalog.paul,Catalog.paul]
  visits.length = 3 ∧ visits.eraseDups.length < 2 ∧ [Catalog.paul,Catalog.timothy].eraseDups.length = 2 := by
  decide

/-! 2Co.13.2 2Co.13.3 2Co.13.4 | jesus paul | How does a warning given during absence bear on what will happen during presence?
The writer repeats that if he comes again he will not spare. He asks whether the readers seek proof of Christ speaking through him and contrasts weakness at crucifixion with present power. Holding the warning fixed, sparing on a proposed occasion would exclude the conjunction of that occasion with the promised return. -/
theorem warning (speaksThrough : Talmud.Person → Talmud.Person → Prop)
    (comes spares : Prop)
    (voice : speaksThrough Catalog.jesus Catalog.paul)
    (warning : comes → ¬ spares) :
    speaksThrough Catalog.jesus Catalog.paul ∧ (spares → ¬ comes) := by
  exact ⟨voice,fun s c => warning c s⟩

/-! 2Co.13.3 2Co.13.4 2Co.13.5 2Co.13.6 | jesus | How is the demand for proof turned back on the hearer?
The request for proof concerning the speaker is followed by an instruction to test oneself. Paul speaks of Jesus in the readers, allowing an exception. For any reader who does not meet the exception the positive statement follows. Denying that statement would force the exception, without deciding anyone's actual condition. -/
theorem proof (inReader : Talmud.Person → Nat → Prop)
    (fails : Nat → Prop)
    (test : ∀ n, ¬ fails n → inReader Catalog.jesus n) :
    ∀ n, ¬ inReader Catalog.jesus n → fails n := by
  intro n h
  exact Classical.byContradiction (fun pass => h (test n pass))

/-! 2Co.13.6 2Co.13.7 2Co.13.8 2Co.13.9 |  | Does the desired outcome require that the writers appear approved?
They hope to be recognized but describe their prayer as directed to the readers doing good. They can rejoice in their own weakness when the readers are strong. Even if the appearance of failure were granted, the reader's good remains compatible with that appearance under the stated preference. -/
theorem priority (good strong appearApproved weak rejoice : Prop)
    (desired : good ∧ strong)
    (concession : weak ∧ ¬ appearApproved)
    (response : weak → strong → rejoice) : rejoice ∧ ¬ (good → appearApproved) := by
  grind

/-! 2Co.13.8 2Co.13.9 2Co.13.10 |  | Why does writing before arrival serve the stated purpose of authority?
The power given is directed to building up, with destruction excluded. Paul writes during absence so that severity on arrival may be unnecessary. If the letter attains this immediate aim while contributing to building up, the example shows why the use of authority need not take the form of severity. -/
theorem power (writing succeeds severe builds : Prop)
    (letter : writing)
    (effect : writing → succeeds)
    (aim : succeeds → builds ∧ ¬ severe) : builds ∧ ¬ (builds → severe) := by
  have h := aim (effect letter)
  exact ⟨h.1,fun f => h.2 (f h.1)⟩

/-! 2Co.13.11 2Co.13.12 |  | How do the last instruction and the greeting from the saints differ in direction?
The appeal for concord and peace is followed by an instruction to greet one another and a report that the saints send greetings. For two readers, reciprocity within the community can hold alongside a greeting from a distinct sender. That incoming greeting alone would not establish reciprocity. -/
theorem greetings (greets : Nat → Nat → Prop)
    (a b saints : Nat)
    (mutualGreeting : greets a b ∧ greets b a)
    (incoming : greets saints a)
    (outside : saints ≠ b) : ∃ x y, x ≠ y ∧ greets x a ∧ greets y a ∧ greets a y := by
  exact ⟨saints,b,outside,incoming,mutualGreeting.2,mutualGreeting.1⟩

/-! 2Co.13.12 2Co.13.13 | jesus | Does “with you all” distribute the three parts of the closing blessing among separate recipients?
The closing wish names the grace of Jesus Christ, the charity of God and the communication of the Holy Ghost. Taking its scope to be the whole list for each reader is equivalent to wishing each of the three for all. This formalizes the scope of the wish without asserting its fulfillment. -/
theorem blessing (graceOf : Nat → Talmud.Person → Prop)
    (love communion : Nat → Prop) :
    (∀ x, graceOf x Catalog.jesus ∧ love x ∧ communion x) ↔ ((∀ x, graceOf x Catalog.jesus) ∧ (∀ x, love x) ∧ (∀ x, communion x)) := by
  constructor
  · intro h
    exact ⟨fun n => (h n).1,fun n => (h n).2.1,fun n => (h n).2.2⟩
  · rintro ⟨g,l,c⟩ n
    exact ⟨g n,l n,c n⟩

end Bible.SecondCorinthExamination

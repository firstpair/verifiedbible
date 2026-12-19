import Bible.Catalog

namespace Bible.FirstCorinthAssembly

/-! 1Co.11.1 1Co.11.2 1Co.11.3 | paul jesus | Does Paul's appeal terminate in imitation of himself?
The request to imitate Paul is qualified by his imitation of Christ. The following acknowledgment concerns traditions as delivered. With an explicit rule for following a transmitted practice back through a model, a reader who imitates Paul in that respect also follows Jesus. The transfer is restricted to that practice. -/
theorem pattern (imitates : Nat → Talmud.Person → Prop)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (model : follows Catalog.paul Catalog.jesus)
    (practice : ∀ n a b, imitates n a → follows a b → imitates n b) :
    ∀ n, imitates n Catalog.paul → imitates n Catalog.jesus := by
  exact fun n h => practice _ _ _ h model

/-! 1Co.11.3 1Co.11.4 1Co.11.5 1Co.11.6 |  | Do the two directions on covering apply to different activities?
Alongside the description of headship, Paul discusses both praying and prophesying. The directions concerning covering differ while the activities in the two clauses coincide. Replacing the two clauses by one condition on activity alone would miss that distinction. -/
theorem occasions (prays prophesies covered : Prop)
    (first second : Prop)
    (man : first ↔ (prays ∨ prophesies) ∧ covered)
    (woman : second ↔ (prays ∨ prophesies) ∧ ¬ covered) :
    ((first ∨ second) ↔ (prays ∨ prophesies)) ∧ ¬ (first ∧ second) := by
  grind

/-! 1Co.11.5 1Co.11.6 1Co.11.7 |  | How does the comparison with shearing function in the argument?
Paul compares the uncovered condition with being shorn. Supposing the prescribed choice must avoid what the hearers deem shameful, and taking the alternative in the comparison to carry that verdict, his direction to cover follows. The premise about shame is stated as a condition in the passage. -/
theorem comparison (cover shear shame : Prop)
    (alternative : ¬ cover → shear)
    (judgment : shear → shame)
    (avoid : ¬ shame) : cover := by
  grind

/-! 1Co.11.7 1Co.11.8 1Co.11.9 1Co.11.10 1Co.11.11 1Co.11.12 Gen.2.21 Gen.2.22 Gen.2.23 | adam | Does the appeal to origin rule out the converse dependence in birth?
Paul appeals to the making of woman from man, illustrated in Genesis by the account of Adam. He also says that man is through woman, placing both within a more general dependence on God. Distinguish the relation of first formation from the relation of subsequent birth. The former can hold together with the latter. -/
theorem origin (formedFrom : Talmud.Person → Prop)
    (bornThroughWoman independent : Prop)
    (creation : formedFrom Catalog.adam)
    (birth : bornThroughWoman)
    (limit : bornThroughWoman → ¬ independent) :
    formedFrom Catalog.adam ∧ ¬ (formedFrom Catalog.adam → independent) := by
  grind

/-! 1Co.11.13 1Co.11.14 1Co.11.15 1Co.11.16 |  | What prevents a single evaluation of long hair from representing both examples?
Paul asks the hearers to judge the question and gives contrasting assessments of hair, then appeals to custom. In a model assigning shame to one example and glory to the other, disjoint assessments prevent the two outputs from being the same. This represents the contrast voiced in the passage. -/
theorem custom (assessment : Bool → Nat)
    (shame glory : Nat)
    (different : shame ≠ glory)
    (first : assessment true = shame)
    (second : assessment false = glory) : ¬ ∃ value, ∀ b, assessment b = value := by
  rintro ⟨v,h⟩
  exact different (first.symm.trans ((h true).trans ((h false).symm.trans second)))

/-! 1Co.11.2 1Co.11.17 1Co.11.18 1Co.11.19 |  | Can the earlier praise be applied to every aspect of the meeting?
Paul praises the readers for remembering what was handed on. He withholds praise for assemblies described as doing harm and reports divisions there, qualifying his acceptance of the report. Distinguishing the two objects of evaluation accounts for the different verdicts without treating the entire report as certified. -/
theorem praise (praises : Nat → Prop)
    (memory meeting : Nat)
    (earlier : praises memory)
    (later : ¬ praises meeting) : memory ≠ meeting ∧ ¬ (∀ x, praises x) := by
  exact ⟨fun h => later (h ▸ earlier),fun h => later (h _)⟩

/-! 1Co.11.20 1Co.11.21 1Co.11.22 1Co.11.33 1Co.11.34 |  | Why is assembling in one place insufficient to make the meal common?
Some take their private suppers first, leaving one hungry while another drinks to excess. The remedy includes waiting for one another and eating at home if hungry. Model a failure to wait as one person starting before another arrives. Even in the same place that pair defeats the universal waiting condition. -/
theorem waiting (place start arrive : Nat → Nat)
    (a b : Nat)
    (room : place a = place b)
    (early : start a < arrive b) : ¬ (∀ i j, place i = place j → arrive j ≤ start i) := by
  exact fun h => Nat.not_le_of_lt early (h _ _ room)

/-! 1Co.11.23 1Co.11.24 1Co.11.25 | jesus | How does the account link what the readers received to the night Jesus took bread?
Paul claims continuity between what he received and what he delivered. The report identifies Jesus on the night of betrayal and places the cup after supper. Equality of the two reports carries both the identification and the relative order, without dating the night. -/
theorem received (received delivered : Nat)
    (actor : Nat → Talmud.Person)
    (supper cup : Nat → Nat)
    (same : delivered = received)
    (bread : actor received = Catalog.jesus)
    (afterMeal : supper received < cup received) :
    actor delivered = Catalog.jesus ∧ supper delivered < cup delivered := by
  rw [same]
  exact ⟨bread,afterMeal⟩

/-! 1Co.11.24 1Co.11.25 1Co.11.26 |  | What does the repeated “as often” allow one to conclude about two occasions?
Both bread and cup are linked to remembrance. Verse 26 gives the proclamation of the Lord’s death for each such observance until he comes. Two occasions within that interval therefore yield two instances of proclamation. No frequency of observance is inferred. -/
theorem remembrance (meal declares : Nat → Prop)
    (a b coming : Nat)
    (times : a < b ∧ b < coming)
    (events : meal a ∧ meal b)
    (rule : ∀ t, meal t → t < coming → declares t) : a ≠ b ∧ declares a ∧ declares b := by
  exact ⟨Nat.ne_of_lt times.1,rule _ events.1 (Nat.lt_trans times.1 times.2),rule _ events.2 times.2⟩

/-! 1Co.11.27 1Co.11.28 1Co.11.29 1Co.11.30 |  | Does the warning require both acts to be done unworthily?
The warning uses “or” in speaking of the bread and cup and then names body and blood together in the consequence. The following appeal calls for examination and discernment and points to illness and death. Under the stated disjunction, one qualifying act is enough for the double consequence. -/
theorem either (bread cup guiltyBody guiltyBlood : Prop)
    (rule : bread ∨ cup → guiltyBody ∧ guiltyBlood) :
    ((bread ∧ ¬ cup) ∨ (¬ bread ∧ cup)) → guiltyBody ∧ guiltyBlood := by
  grind

/-! 1Co.11.28 1Co.11.29 1Co.11.30 1Co.11.31 1Co.11.32 |  | Does being judged here mean being condemned with the world?
The appeal to self-examination is followed by claims about judgment and chastisement. Paul gives the purpose of correction as escaping condemnation with the world. If that purpose is realized in a particular case, the person's corrective judgment is an instance inconsistent with equating the two outcomes. -/
theorem judgment (judged corrected condemned : Prop)
    (event : judged)
    (discipline : judged → corrected)
    (purposeMet : corrected → ¬ condemned) : corrected ∧ ¬ (judged → condemned) := by
  grind

end Bible.FirstCorinthAssembly

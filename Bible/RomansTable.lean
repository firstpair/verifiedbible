import Bible.Catalog

namespace Bible.RomansTable

/-! Rom.14.1 Rom.14.2 Rom.14.3 Rom.14.4 |  | Which obligations run in opposite directions at the table?
The person who eats is told to avoid contempt for the abstainer. The abstainer is told to refrain from judging the eater. The appeal to the servant’s own lord limits another person’s verdict. The two instructions apply simultaneously to the same pair of people. -/
theorem welcome (eats : Nat → Prop)
    (mayDespise mayJudge : Nat → Nat → Prop)
    (first : ∀ a b, eats a → ¬ eats b → ¬ mayDespise a b)
    (second : ∀ b a, ¬ eats b → eats a → ¬ mayJudge b a) :
    ∀ a b, eats a ∧ ¬ eats b → ¬ (mayDespise a b ∨ mayJudge b a) := by
  intro a b h
  exact fun bad => bad.elim (first a b h.1 h.2) (second b a h.2 h.1)

/-! Rom.14.5 Rom.14.6 |  | Can gratitude determine which practice a person follows?
Paul describes differing judgments about days and places eating and abstention alike in relation to the Lord. Both people in the second example give thanks. Gratitude therefore fails as a test that would identify either practice uniquely. -/
theorem thanks (eats thanks : Nat → Prop)
    (a b : Nat)
    (one : eats a ∧ thanks a)
    (other : ¬ eats b ∧ thanks b) :
    ¬ (∀ n, thanks n → eats n) ∧ ¬ (∀ n, thanks n → ¬ eats n) := by
  exact ⟨fun h => other.1 (h b other.2),fun h => h a one.2 one.1⟩

/-! Rom.14.7 Rom.14.8 Rom.14.9 | jesus | Which case falls outside the claim about belonging to the Lord?
Paul exhausts the alternatives of living and dying. The explanation appeals to the death and resurrection of Jesus and his lordship over both groups. Case analysis gives the same relation under either alternative without requiring that the hearer know which one will come next. -/
theorem lordship (lives : Nat → Prop)
    (belongs : Nat → Talmud.Person → Prop)
    (life : ∀ n, lives n → belongs n Catalog.jesus)
    (death : ∀ n, ¬ lives n → belongs n Catalog.jesus) : ∀ n, belongs n Catalog.jesus := by
  intro n
  exact (Classical.em (lives n)).elim (life n) (death n)

/-! Rom.14.10 Rom.14.11 Rom.14.12 Rom.14.13 Isa.45.23 Isa.45.24 | jesus | Who has to give an account when one brother sits in judgment on another?
The English reading places all before the judgment seat of Christ. Isaiah’s universal image of bending knees is followed here by each person’s own account. The person judging and the person judged are both included. Paul redirects their deliberation to avoiding a stumbling block. -/
theorem account (beforeSeat : Nat → Talmud.Person → Prop)
    (answers : Nat → Prop)
    (judges : Nat → Nat → Prop)
    (all : ∀ n, beforeSeat n Catalog.jesus)
    (account : ∀ n, beforeSeat n Catalog.jesus → answers n) :
    ∀ a b, judges a b → answers a ∧ answers b := by
  exact fun a b _ => ⟨account a (all a),account b (all b)⟩

/-! Rom.14.13 Rom.14.14 Rom.14.15 | jesus | How can something clean in itself be unclean for a particular eater?
Paul states his confidence in Jesus and distinguishes the condition of the food itself from a person’s judgment about it. The two predicates have different arguments. A scruple about one food can make it unclean for that eater without contradicting a general statement about the food itself. -/
theorem unclean (confidenceIn : Talmud.Person → Prop)
    (intrinsic : Nat → Prop)
    (regards uncleanFor : Nat → Nat → Prop)
    (n food : Nat)
    (claim : confidenceIn Catalog.jesus ∧ ∀ f, ¬ intrinsic f)
    (rule : ∀ p f, regards p f → uncleanFor p f)
    (caseAtTable : regards n food) :
    confidenceIn Catalog.jesus ∧ ¬ (∀ p f, uncleanFor p f → intrinsic f) := by
  exact ⟨claim.1,fun h => claim.2 food (h n food (rule _ _ caseAtTable))⟩

/-! Rom.14.15 Rom.14.16 Rom.14.17 Rom.14.18 Rom.14.19 | jesus | Why can insistence on food conflict with service?
Paul names one for whom Jesus died and says that grieving this person over food conflicts with charity. He describes the kingdom in terms of justice, peace and joy and commends service in these things. A permission to eat alone cannot entail charity when its exercise causes the specified grief. -/
theorem grief (diedFor : Talmud.Person → Nat → Prop)
    (serves : Talmud.Person → Prop)
    (n : Nat)
    (permitted grieves charitable pleases : Prop)
    (person : diedFor Catalog.jesus n)
    (warning : diedFor Catalog.jesus n → grieves → ¬ charitable)
    (service : serves Catalog.jesus → pleases) :
    (permitted ∧ grieves → ¬ (permitted → charitable)) ∧ (serves Catalog.jesus → pleases) := by
  exact ⟨fun h enough => warning person h.2 (enough h.1),service⟩

/-! Rom.14.19 Rom.14.20 Rom.14.21 |  | What further test applies after the food is pronounced clean?
The call for peace and mutual edification leads to a warning against destruction for food. Paul recommends forgoing meat, wine or anything else that injures a brother. If one clean item causes the offence in view, cleanliness cannot be a sufficient test for dispensing with restraint. -/
theorem offence (clean harms refrain : Nat → Prop)
    (all : ∀ item, clean item)
    (danger : ∃ item, harms item)
    (care : ∀ item, harms item → refrain item) : ¬ (∀ item, clean item → ¬ refrain item) := by
  obtain ⟨item,h⟩ := danger
  exact fun allow => allow item (all item) (care item h)

/-! Rom.14.22 Rom.14.23 |  | Why is another person’s confidence insufficient in the doubtful case?
Paul addresses the person with faith and then the person who eats amid doubt. The final rule is applied to the second person’s act. Another person’s confidence supplies no missing premise of faith for that act. -/
theorem doubt (confident doubts eats fromFaith sin : Nat → Prop)
    (a b : Nat)
    (first : confident a)
    (second : doubts b ∧ eats b)
    (limit : ∀ n, doubts n → eats n → ¬ fromFaith n)
    (rule : ∀ n, eats n → ¬ fromFaith n → sin n) : sin b ∧ ¬ (confident a → fromFaith b) := by
  have no := limit b second.1 second.2
  exact ⟨rule b second.2 no,fun h => no (h first)⟩

end Bible.RomansTable

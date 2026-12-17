namespace Bible.FieldAndHousehold

/-! Lev.17.1 Lev.17.2 Lev.17.3 Lev.17.4 |  | Does moving the slaughter across the camp boundary remove the charge?
The address reaches Aaron, his sons and Israel. For a listed animal slaughtered without presentation at the tent, the rule covers both locations. A change of location alone cannot avoid the stated charge. -/
theorem camp (inside presented charge : Prop)
    (rule : (inside ∨ ¬ inside) → ¬ presented → charge)
    (omitted : ¬ presented) : charge :=
  rule (Classical.em inside) omitted

/-! Lev.17.5 Lev.17.6 Lev.17.7 |  | How does the instruction redirect a sacrifice from the field?
The people bring the victim to the priest at the entrance. The priest has two distinct tasks at the altar. Once delivery and pouring are established, completion of this sequence turns on burning the fat. -/
theorem altar (brought poured burned : Prop)
    (delivery : brought) (blood : poured) :
    (brought ∧ poured ∧ burned) ↔ burned :=
  ⟨fun all => all.2.2, fun fat => ⟨delivery, blood, fat⟩⟩

/-! Lev.17.8 Lev.17.9 Lev.17.10 Lev.17.12 |  | Does the resident foreigner fall under both warnings?
The text names the resident foreigner twice. One warning concerns an offering that bypasses the entrance, the other eating blood. Either act can trigger the stated consequence without the other. -/
theorem resident (native guest outside eats penalty : Prop)
    (offering : native ∨ guest → outside → penalty)
    (blood : native ∨ guest → eats → penalty) (resident : guest) :
    outside ∨ eats → penalty :=
  fun act => Or.elim act (offering (.inr resident)) (blood (.inr resident))

/-! Lev.17.10 Lev.17.11 Lev.17.12 Lev.17.13 Lev.17.14 |  | Can permission to eat the game extend to its blood?
The hunter may take an edible animal or bird. The text orders its blood poured out and covered, and grounds the ban on consuming blood in the life it carries. This case defeats any inference from permission for the meat to permission for every part. -/
theorem game (edible life eatBlood cover : Prop)
    (allowed : edible) (living : life) (ban : life → ¬ eatBlood)
    (hunting : edible → cover) : cover ∧ ¬ (edible → eatBlood) :=
  ⟨hunting allowed, fun unrestricted => ban living (unrestricted allowed)⟩

/-! Lev.17.15 Lev.17.16 |  | Is washing the body enough if the clothes go unwashed?
The instruction names clothing and body separately. Model completion as both washings together. Once the body has been washed, the clothing determines whether washing is complete. The text separately retains the wait until evening. -/
theorem washing (clothes body evening : Prop) (washed : body) :
    (clothes ∧ body ∧ evening) ↔ (clothes ∧ evening) :=
  ⟨fun all => ⟨all.1, all.2.2⟩, fun done => ⟨done.1, washed, done.2⟩⟩

/-! Lev.18.1 Lev.18.2 Lev.18.3 Lev.18.4 Lev.18.5 |  | Does a change of country change which rule to follow?
The address names both the country left behind and the destination. It rejects the customs of each as a guide and directs the people to the judgments given to them. The promise of life is attached to keeping those judgments. -/
theorem customs (egypt canaan keep live : Prop)
    (depart : keep → ¬ egypt) (arrive : keep → ¬ canaan)
    (promise : keep → live) (obey : keep) : ¬ (egypt ∨ canaan) ∧ live :=
  ⟨fun choice => choice.elim (depart obey) (arrive obey), promise obey⟩

/-! Lev.18.6 Lev.18.7 Lev.18.8 Lev.18.14 Lev.18.15 Lev.18.16 |  | Is a list of blood relatives sufficient for the chapter?
The father’s wife, an uncle’s wife, a daughter-in-law and a brother’s wife exemplify ties through marriage. A daughter-in-law outside the blood line is a counterexample to restricting the whole list to blood relatives. -/
theorem affinity {Person : Type} (blood listed sonsWife : Person → Prop)
    (rule : ∀ p, sonsWife p → listed p)
    (exampleCase : ∃ p, sonsWife p ∧ ¬ blood p) :
    ¬ ∀ p, listed p → blood p := by
  obtain ⟨p, wife, unrelated⟩ := exampleCase
  exact fun only => unrelated (only p (rule p wife))

/-! Lev.18.9 Lev.18.11 Lev.18.12 Lev.18.13 |  | Does living in another household erase a sibling tie?
The sister rule includes either parental line and either place of birth. A paternal sister born elsewhere still qualifies. The subsequent pair of aunts again names the two sides of the family. -/
theorem sister (father mother home : Prop) (paternal : father) (away : ¬ home) :
    ((father ∨ mother) ∧ (home ∨ ¬ home)) ∧ ¬ ((father ∨ mother) → home) :=
  ⟨⟨.inl paternal, .inr away⟩, fun rule => away (rule (.inl paternal))⟩

/-! Lev.18.10 Lev.18.17 |  | Why are both grandchildren through a son and through a daughter mentioned?
The text follows either child to a daughter in the next generation. Apply the same two-step test to a woman’s descendants. A child who connects both lines to the same granddaughter supplies a witness for each relation. -/
theorem descendant {Person : Type} (child daughter : Person → Person → Prop)
    (father mother middle girl : Person)
    (p : child father middle) (m : child mother middle) (g : daughter middle girl) :
    (∃ x, child father x ∧ daughter x girl) ∧ (∃ x, child mother x ∧ daughter x girl) :=
  ⟨⟨middle, p, g⟩, ⟨middle, m, g⟩⟩

/-! Lev.18.18 |  | What does the lifetime clause establish?
Given the tie to the wife’s sister and a living wife, the stated restriction applies. If the same tie remains but this particular restriction does not apply, the lifetime condition must have failed. This inference gives no general permission. -/
theorem lifetime (sister living restricted : Prop)
    (rule : sister → living → restricted) (tie : sister) :
    ¬ restricted → ¬ living :=
  fun absent alive => absent (rule tie alive)

/-! Lev.18.19 Lev.18.20 Lev.18.21 Lev.18.22 Lev.18.23 Lev.18.24 Lev.18.29 |  | Does the closing warning require the entire list of acts?
After the separate prohibitions the text addresses anyone committing any of them. A single listed act supplies the witness needed to apply that warning. -/
theorem anyAct {Act : Type} (listed done : Act → Prop) (penalty : Prop)
    (warning : (∃ a, listed a ∧ done a) → penalty) :
    ∀ a, listed a → done a → penalty :=
  fun a named performed => warning ⟨a, named, performed⟩

/-! Lev.18.24 Lev.18.25 Lev.18.26 Lev.18.27 Lev.18.28 Lev.18.30 |  | Can the new inhabitants rely on a different outcome for the same conduct?
The fate of the earlier inhabitants supplies the warning to the newcomers. If repeating the conduct brings the same expulsion, remaining in the land rules out that repetition under the stated conditional. The converse is left open. -/
theorem land (repeatActs defiled expelled : Prop)
    (precedent : repeatActs → defiled) (warning : defiled → expelled) :
    ¬ expelled → ¬ repeatActs :=
  fun remain repeatCase => remain (warning (precedent repeatCase))

end Bible.FieldAndHousehold

namespace Bible.OfferingDays

/-! Lev.22.1 Lev.22.2 Lev.22.17 Lev.22.18 | moses aaron | Whom does the second address add?
Both messages pass through Moses. The first names Aaron and his sons. The second expressly includes all Israel. If a listener belongs to Israel outside Aaron’s immediate household, that listener witnesses a genuine widening of the address. -/
theorem audience (Person : Type) (family israel : Person → Prop)
    (outside : ∃ p, israel p ∧ ¬ family p) :
    (∀ p, family p → family p ∨ israel p) ∧
    ¬ (∀ p, family p ∨ israel p → family p) := by
  obtain ⟨p,member,other⟩ := outside
  exact ⟨fun _ => Or.inl,fun all => other (all p (.inr member))⟩

/-! Lev.21.22 Lev.22.4 Lev.22.5 Lev.22.6 Lev.22.7 | aaron | How can permission to eat coexist with a temporary restriction?
Chapter 21 allows the priest described there to eat sacred food. Chapter 22 introduces a separate condition following contact that brings impurity. Assume the standing permission and a case where washing and sunset are both required. A delay persists whenever either milestone is missing. -/
theorem washing (entitled washed sunset : Prop) (standing : entitled) :
    ¬ (entitled ∧ washed ∧ sunset) ↔ (¬ washed ∨ ¬ sunset) := by
  constructor
  · intro h
    by_cases w : washed
    · exact .inr (fun s => h ⟨standing,w,s⟩)
    · exact .inl w
  · exact fun h ready => h.elim (fun w => w ready.2.1) (fun s => s ready.2.2)

/-! Lev.22.10 Lev.22.11 |  | Does living with the priest settle the food question?
The text distinguishes a hired worker from a household member born into the status described in verse eleven. If both reside in the household while only one has permission, residence alone cannot classify everyone correctly. This is a comparison within the social categories of the text. -/
theorem residence (Person : Type) (resident eats : Person → Prop) (worker member : Person)
    (hired : resident worker ∧ ¬ eats worker) (born : resident member ∧ eats member) :
    (∃ p, resident p ∧ eats p) ∧ ¬ (∀ p, resident p → eats p) :=
  ⟨⟨member,born⟩,fun all => hired.2 (all worker hired.1)⟩

/-! Lev.22.12 Lev.22.13 |  | Does widowhood alone establish the return described here?
The two possible changes of marital status share the conditions concerning children and the father’s house. Distributing those conditions across both alternatives shows that neither alternative dispenses with either condition. -/
theorem returning (widowed divorced childless home : Prop) :
    ((widowed ∨ divorced) ∧ childless ∧ home) ↔
      ((widowed ∧ childless ∧ home) ∨ (divorced ∧ childless ∧ home)) := by
  constructor
  · exact fun h => h.1.elim (fun w => .inl ⟨w,h.2⟩) (fun d => .inr ⟨d,h.2⟩)
  · exact fun h => h.elim (fun w => ⟨.inl w.1,w.2⟩) (fun d => ⟨.inr d.1,d.2⟩)

/-! Lev.22.14 |  | Why must a calculation say what the fifth is taken from?
Compare two arithmetic conventions. If the extra amount is a fifth of the original sum, the whole is six times the extra. If it is a fifth of the eventual total, the whole is five times the extra. For positive extra amounts those two conventions cannot describe the same transaction. The calculation does not choose an interpretation. -/
theorem supplement (principal extra : Nat) (positive : 0 < extra) :
    ¬ (principal = 5 * extra ∧ principal + extra = 5 * extra) := by omega

/-! Lev.22.18 Lev.22.19 Lev.22.20 Lev.22.21 Lev.22.23 | aaron | Can the exception for a gift also discharge a vow?
The passage gives a general requirement for acceptance and then distinguishes the particular animal in verse 23. Take the two purposes stated there. Permission in the voluntary case together with refusal for a vow refutes any general inference from the former permission to the latter. -/
theorem purposes (Animal : Type) (gift vow : Animal → Prop)
    (exampleAnimal : Animal) (allow : gift exampleAnimal) (deny : ¬ vow exampleAnimal) :
    ¬ (∀ a, gift a → vow a) :=
  fun general => deny (general exampleAnimal allow)

/-! Lev.22.26 Lev.22.27 | moses | When is the eighth day if birth is counted as day one?
The animal spends seven days with its mother. Number calendar dates consecutively and count the birth date as the first day. The eighth day begins seven date changes later. This is only the age condition for the offering. -/
theorem age (birth proposed : Nat) (order : birth ≤ proposed) :
    8 ≤ (proposed - birth) + 1 ↔ birth + 7 ≤ proposed := by omega

/-! Lev.22.27 Lev.22.28 |  | Does reaching the eighth day remove the separate same-day restriction?
Take the young animal to have reached the required age. The proposed date must still differ from the date for its mother. Either side of that date is possible under the comparison alone. -/
theorem distinctDays (birth mother young : Nat) (oldEnough : birth + 7 ≤ young) :
    (birth + 7 ≤ young ∧ mother ≠ young) ↔ (young < mother ∨ mother < young) := by omega

/-! Lev.7.11 Lev.7.12 Lev.7.15 Lev.7.16 Lev.19.6 Lev.22.29 Lev.22.30 |  | Which day distinguishes the thanksgiving meal from the longer allowance?
The thanksgiving case in chapters seven and twenty-two requires consumption on the day of offering. Other peace offerings have an allowance extending to the next day. Among dates in the latter window exactly one falls outside the thanksgiving rule. -/
theorem meal (offered eaten : Nat) :
    ((eaten = offered ∨ eaten = offered + 1) ∧ eaten ≠ offered) ↔
    eaten = offered + 1 := by omega

/-! Lev.22.31 Lev.22.32 Lev.22.33 Lev.25.55 | egypt | Who is speaking in the two closing declarations?
The charge to keep the commandments identifies the speaker as the one who sanctifies the people and brought them out of Egypt. The later declaration repeats the departure from Egypt. If the descriptions have a common speaker, one witness bears both descriptions. Their conjunction by itself does not establish uniqueness. -/
theorem speaker (Agent : Type) (sanctifies broughtOut : Agent → Prop)
    (voice : Agent) (holy : sanctifies voice) (departure : broughtOut voice) :
    ∃ a, sanctifies a ∧ broughtOut a :=
  ⟨voice,holy,departure⟩

end Bible.OfferingDays

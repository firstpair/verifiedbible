import Bible.Catalog

namespace Bible.RomansService

/-! Rom.12.1 Rom.12.2 Rom.12.3 |  | What does renewal of judgment have to do with measured self-assessment?
Paul asks for living service and renewal of mind in order to discern what is good. He then directs each reader to assess soberly according to the measure given. Under that limit an assessment above the given measure conflicts with the instruction even where one professes discernment. -/
theorem discernment (renewed discerns sober : Prop)
    (estimate given : Nat)
    (aim : renewed → discerns)
    (limit : sober → estimate ≤ given) : renewed ∧ given < estimate → discerns ∧ ¬ sober := by
  intro h
  exact ⟨aim h.1,fun s => Nat.not_le_of_lt h.2 (limit s)⟩

/-! Rom.12.3 Rom.12.4 Rom.12.5 | jesus | Does belonging to one body imply identical offices?
Paul compares many members with different functions to people who are one body in Jesus. Taking two such members witnesses a failure of uniformity even within the same body. It also proves that the two members are distinct. -/
theorem members (inBody : Nat → Talmud.Person → Prop)
    (office : Nat → Nat)
    (a b : Nat)
    (unity : inBody a Catalog.jesus ∧ inBody b Catalog.jesus)
    (different : office a ≠ office b) :
    a ≠ b ∧ ¬ (∀ m n, inBody m Catalog.jesus → inBody n Catalog.jesus → office m = office n) := by
  exact ⟨fun eq => different (congrArg office eq),fun h => different (h _ _ unity.1 unity.2)⟩

/-! Rom.12.6 Rom.12.7 Rom.12.8 |  | How many gifts are distinguished when the qualifications are kept with their actions?
The list begins with prophecy. Ministry and teaching follow. Exhorting, giving, ruling and showing mercy close the list. Simplicity, carefulness and cheerfulness qualify the last three actions. Counting each qualification as an additional gift would change the total. -/
theorem gifts (prophecy ministryTeaching finalGroup : Nat)
    (parts : prophecy = 1 ∧ ministryTeaching = 2 ∧ finalGroup = 4) :
    prophecy + ministryTeaching + finalGroup = 7 ∧ prophecy + ministryTeaching + finalGroup + 3 ≠ 7 := by
  omega

/-! Rom.12.9 Rom.12.10 Rom.12.11 Rom.12.12 Rom.12.13 |  | Can the duties toward people in need be discharged by inward zeal alone?
The instructions connect unfeigned love and mutual honour with fervour, hope, patience and prayer. They also require sharing in needs and pursuing hospitality. Failure in either practical duty therefore prevents fulfilment of the whole list even when fervour is present. -/
theorem hospitality (complete fervent shares hospitable : Prop)
    (duties : complete → fervent ∧ shares ∧ hospitable) :
    fervent → (¬ shares ∨ ¬ hospitable) → ¬ complete := by
  grind

/-! Rom.12.14 Rom.12.15 Rom.12.16 |  | How does the call to one mind allow different responses to different neighbours?
Paul asks for blessing in response to persecution, joy with one who rejoices and tears with one who weeps. The appeal to humility and one mind can preserve this sensitivity to circumstance. A person who both persecutes and grieves meets two conditions at once. -/
theorem responses (persecutes weeps rejoices bless mourn shareJoy curse : Nat → Prop)
    (first : ∀ n, persecutes n → bless n ∧ ¬ curse n)
    (second : ∀ n, weeps n → mourn n)
    (third : ∀ n, rejoices n → shareJoy n) :
    ∀ n, persecutes n → (bless n ∧ ¬ curse n) ∧ (weeps n → mourn n) ∧ (rejoices n → shareJoy n) := by
  exact fun n h => ⟨first n h,second n,third n⟩

/-! Rom.12.17 Rom.12.18 Rom.12.19 Deu.32.35 |  | Which instruction has the qualification about possibility?
The call to peace explicitly concerns what lies within the hearer’s power. The prohibition on returning evil and seeking personal revenge stands beside the saying about repayment. Even if peace is out of reach, the two restrictions on retaliation remain in force. -/
theorem peace (possible peaceDue repayEvil permittedRevenge : Prop)
    (peace : possible → peaceDue)
    (restrictions : ¬ repayEvil ∧ ¬ permittedRevenge) :
    (possible → peaceDue ∧ ¬ repayEvil) ∧ (¬ possible → ¬ repayEvil ∧ ¬ permittedRevenge) := by
  exact ⟨fun h => ⟨peace h,restrictions.1⟩,fun _ => restrictions⟩

/-! Rom.12.19 Rom.12.20 Rom.12.21 Pro.25.21 Pro.25.22 |  | What is owed if the same enemy is both hungry and thirsty?
Romans and Proverbs each give separate conditions for feeding and giving drink. Proverbs specifies water. Romans joins these acts to the prohibition on personal revenge and the call to overcome evil by good. If both conditions hold, satisfying one duty leaves the other in force. -/
theorem enemy (enemy hungry thirsty foodDue drinkDue revengeAllowed : Nat → Prop)
    (food : ∀ n, enemy n → hungry n → foodDue n)
    (drink : ∀ n, enemy n → thirsty n → drinkDue n)
    (limit : ∀ n, ¬ revengeAllowed n) :
    ∀ n, enemy n → hungry n ∧ thirsty n → foodDue n ∧ drinkDue n ∧ ¬ revengeAllowed n := by
  exact fun n e h => ⟨food n e h.1,drink n e h.2,limit n⟩

end Bible.RomansService

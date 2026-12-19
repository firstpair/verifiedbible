import Bible.Catalog

namespace Bible.FirstCorinthWitnesses

/-! 1Co.15.1 1Co.15.2 1Co.15.3 1Co.15.4 | jesus | Which content passes through reception, delivery and proclamation?
Paul recalls the gospel received by the readers and the condition of holding it fast. He also says he handed on what he received, beginning with Christ’s death, burial and rising on the third day. Equality of the message at the three stages carries that subject and day to the readers. -/
theorem transmission (received delivered heard : Nat)
    (subject : Nat → Talmud.Person)
    (day : Nat → Nat)
    (sent : delivered = received)
    (accepted : heard = delivered)
    (first : subject received = Catalog.jesus ∧ day received = 3) :
    subject heard = Catalog.jesus ∧ day heard = 3 := by
  rw [accepted,sent]
  exact first

/-! 1Co.15.3 1Co.15.4 1Co.15.5 1Co.15.6 1Co.15.7 1Co.15.8 | peter witnesses-after-cephas five-hundred-brethren james-g2385i paul | Where do the two groups fall in the sequence of appearances?
The reported sequence begins with Cephas, proceeds to the group following him, then the more than five hundred together, James, all the apostles, and finally Paul. The time of a reported appearance to a group is kept distinct from a member's first encounter. An ordering of events does not require disjoint membership. -/
theorem order (personTime : Talmud.Person → Nat)
    (groupTime : Catalog.Entry → Nat)
    (apostles : Nat)
    (first : personTime Catalog.peter < groupTime Catalog.«witnesses-after-cephas»)
    (second : groupTime Catalog.«witnesses-after-cephas» < groupTime Catalog.«five-hundred-brethren»)
    (third : groupTime Catalog.«five-hundred-brethren» < personTime Catalog.«james-g2385i»)
    (fourth : personTime Catalog.«james-g2385i» < apostles)
    (last : apostles < personTime Catalog.paul) :
    personTime Catalog.peter < groupTime Catalog.«five-hundred-brethren» ∧ groupTime Catalog.«witnesses-after-cephas» < personTime Catalog.«james-g2385i» ∧ personTime Catalog.peter + 5 ≤ personTime Catalog.paul := by
  omega

/-! 1Co.15.5 1Co.15.6 1Co.15.7 | witnesses-after-cephas five-hundred-brethren | What bound remains even if the first group was present again in the larger one?
Verse 6 says more than five hundred at once. Use the larger of the two edition counts for the preceding group as an upper bound on overlap. Even if all twelve are included again, at least 489 in the larger company lie outside that overlap. No totals are added across appearances. -/
theorem crowd (size : Catalog.Entry → Nat)
    (overlap : Nat)
    (early : size Catalog.«witnesses-after-cephas» ≤ 12)
    (later : 500 < size Catalog.«five-hundred-brethren»)
    (bound : overlap ≤ size Catalog.«witnesses-after-cephas») :
    489 ≤ size Catalog.«five-hundred-brethren» - overlap := by
  omega

/-! 1Co.15.6 |  | What can be deduced about survivors without turning “many” into a percentage?
The report distinguishes those still living from some who have died. Take both groups as nonempty parts of the company. Even with the numerical lower bound on witnesses and those two conditions, a majority among the living requires further information. These examples test only the numerical conditions. -/
theorem survival (n : Nat)
    (large : 500 < n) : ∃ a b : Nat, 0 < a ∧ a < n ∧ a + a < n ∧ b < n ∧ n < b + b := by
  exact ⟨150,n-1,by decide,by omega,by omega,by omega,by omega⟩

/-! 1Co.15.8 1Co.15.9 1Co.15.10 1Co.15.11 | peter paul | Does coming last imply a different proclamation?
Paul describes his late appearance and earlier persecution, calls himself least, and attributes his labor to grace. He concludes that whether he or the others preach, the message believed is the same. Last place in the sequence gives no reason to infer divergent content. -/
theorem last (time message : Talmud.Person → Nat)
    (believed : Nat)
    (order : time Catalog.peter < time Catalog.paul)
    (first : message Catalog.peter = believed)
    (last : message Catalog.paul = believed) :
    time Catalog.peter ≠ time Catalog.paul ∧ message Catalog.peter = message Catalog.paul := by
  exact ⟨Nat.ne_of_lt order,first.trans last.symm⟩

/-! 1Co.15.12 1Co.15.13 1Co.15.14 1Co.15.15 1Co.15.16 | jesus | How does the denial about the dead reach the particular proclamation about Christ?
Paul repeats the conditional that if the dead do not rise, Christ has not been raised. Given the proclamation of his rising, that denial would therefore make its content false. The proof separates the fact of preaching from the truth of what is preached. -/
theorem denial (resurrection : Prop)
    (preachedRisen risen : Talmud.Person → Prop)
    (claim : preachedRisen Catalog.jesus)
    (bridge : ¬ resurrection → ¬ risen Catalog.jesus) :
    ¬ resurrection → ∃ p, preachedRisen p ∧ ¬ risen p := by
  exact fun h => ⟨Catalog.jesus,claim,bridge h⟩

/-! 1Co.15.13 1Co.15.14 1Co.15.15 1Co.15.16 1Co.15.17 1Co.15.18 | jesus | How many parts of the argument depend on the same negative hypothesis?
Paul traces failure of the resurrection through empty preaching and faith, false testimony, sins remaining and loss of the dead in Christ. With the intermediate steps stated separately, a single denial entails all five. Conversely, excluding any one of the consequences blocks the initial denial. -/
theorem consequences (resurrection emptyPreaching emptyFaith falseWitness sinsRemain lost : Prop)
    (risen : Talmud.Person → Prop)
    (step : ¬ resurrection → ¬ risen Catalog.jesus)
    (message : ¬ risen Catalog.jesus → emptyPreaching ∧ emptyFaith)
    (testimony : ¬ risen Catalog.jesus → falseWitness)
    (state : ¬ risen Catalog.jesus → sinsRemain)
    (dead : ¬ risen Catalog.jesus → lost) :
    (¬ resurrection → emptyPreaching ∧ emptyFaith ∧ falseWitness ∧ sinsRemain ∧ lost) ∧ ((¬ emptyPreaching ∨ ¬ emptyFaith ∨ ¬ falseWitness ∨ ¬ sinsRemain ∨ ¬ lost) → resurrection) := by
  grind

/-! 1Co.15.18 1Co.15.19 1Co.15.20 | jesus | What changes when the argument turns to the positive claim?
The passage describes the consequence of hope in Christ limited to this life. Paul then asserts the resurrection of Christ as firstfruits. With the earlier implication from general denial to particular denial, that assertion rules out the general denial. The conditional about misery alone would not do so. -/
theorem hope (resurrection miserable : Prop)
    (risen hopeOnlyHere : Talmud.Person → Prop)
    (warning : hopeOnlyHere Catalog.jesus → miserable)
    (bridge : ¬ resurrection → ¬ risen Catalog.jesus)
    (assertion : risen Catalog.jesus) :
    resurrection ∧ (¬ miserable → ¬ hopeOnlyHere Catalog.jesus) := by
  grind

end Bible.FirstCorinthWitnesses

import Bible.Catalog

namespace Bible.FirstCorinthRights

/-! 1Co.9.1 1Co.9.2 1Co.9.3 | jesus corinth | Whose recognition does the argument from a seal establish?
Paul appeals to seeing Jesus and to the readers as his work in the Lord. He calls them the seal of his apostleship even if others reject it. A local witness can therefore answer a local challenge without requiring agreement from every other community. -/
theorem localWitness (seen : Talmud.Person → Prop)
    (work tokenOfOffice recognized : Catalog.Entry → Prop)
    (sight : seen Catalog.jesus)
    (fruit : work Catalog.corinth)
    (test : ∀ c, seen Catalog.jesus → work c → tokenOfOffice c)
    (defense : ∀ c, tokenOfOffice c → recognized c) :
    recognized Catalog.corinth ∧ (¬ (∀ c, recognized c) → ∃ c, c ≠ Catalog.corinth ∧ ¬ recognized c) := by
  have h := defense _ (test _ sight fruit)
  refine ⟨h,fun denied => ?_⟩
  apply Classical.byContradiction
  intro none
  apply denied
  intro c
  by_cases eq : c = Catalog.corinth
  · exact eq.symm ▸ h
  · exact Classical.byContradiction (fun n => none ⟨c,eq,n⟩)

/-! 1Co.9.4 1Co.9.5 1Co.9.6 | a-wife-of-peter peter paul barnabas | What would be needed to make Paul and Barnabas exceptions to the right of accompaniment?
The questions about food and travel name Cephas among the examples. On the catalog's reading of the accompanying sister as a wife, use the household link for Peter. Equality of the right across the three men is sufficient to defeat the proposed exception. This does not assert that either Paul or Barnabas traveled with a spouse. -/
theorem travel (accompanies : Talmud.Person → Talmud.Person → Prop)
    (right : Talmud.Person → Prop)
    (reading : accompanies Catalog.«a-wife-of-peter» Catalog.peter)
    (exampleRight : ∀ p q, accompanies p q → right q)
    (parity : right Catalog.peter → right Catalog.paul ∧ right Catalog.barnabas) :
    right Catalog.peter ∧ ¬ (¬ right Catalog.paul ∨ ¬ right Catalog.barnabas) := by
  have h := exampleRight _ _ reading
  exact ⟨h,fun deny => deny.elim (fun d => d (parity h).1) (fun d => d (parity h).2)⟩

/-! 1Co.9.7 1Co.9.8 1Co.9.9 1Co.9.10 Deu.25.4 | moses | Which premise carries the threshing rule beyond the animal?
A soldier, a planter and a shepherd introduce the issue of support. Paul then cites the law of Moses against muzzling an ox at work. He supplies the application to people who plough and thresh in hope of a share. The transfer is an explicit interpretive premise here. -/
theorem ox (lawOf : Talmud.Person → Prop)
    (unmuzzled ploughInHope threshInHope : Prop)
    (text : lawOf Catalog.moses)
    (rule : lawOf Catalog.moses → unmuzzled)
    (reading : unmuzzled → ploughInHope ∧ threshInHope) : ploughInHope ∧ threshInHope := by
  exact reading (rule text)

/-! 1Co.9.10 1Co.9.11 1Co.9.12 | jesus | Why does the refusal to collect support leave the right intact?
On the sowing analogy, spiritual labor establishes a claim to material support. Paul says he has declined to exercise the right for the sake of the gospel of Christ. That case defeats a rule that the existence of the right must be demonstrated by collection. -/
theorem harvest (sowed entitled collected : Prop)
    (avoidsHindranceTo : Talmud.Person → Prop)
    (work : sowed)
    (share : sowed → entitled)
    (choice : ¬ collected ∧ avoidsHindranceTo Catalog.jesus) :
    avoidsHindranceTo Catalog.jesus ∧ ¬ (entitled → collected) := by
  grind

/-! 1Co.9.13 1Co.9.14 1Co.9.15 |  | How does the comparison with the altar apply to a preacher who takes nothing?
Those serving the sanctuary share in the offerings. Paul cites a corresponding ordinance for those announcing the gospel and denies using the resulting provisions. If the ordinance grants support to all preachers, Paul is a counterexample to turning the grant into universal uptake. -/
theorem altar (preaches entitled uses : Nat → Prop)
    (ordinance : ∀ p, preaches p → entitled p)
    (writer : ∃ p, preaches p ∧ ¬ uses p) : ∃ p, entitled p ∧ ¬ uses p := by
  obtain ⟨p,h,n⟩ := writer
  exact ⟨p,ordinance p h,n⟩

/-! 1Co.9.15 1Co.9.16 1Co.9.17 1Co.9.18 |  | What choice remains once proclamation is a necessity?
Necessity to preach removes preaching alone as a ground for glory. Paul distinguishes willing service from a task entrusted and identifies his reward with making the message available without charge. If preaching is fixed, variation in charging still leaves two cases, only one meeting that description. -/
theorem reward (preaches : Prop)
    (task : preaches) :
    ∃ freeDelivery : Bool → Prop, (∀ charged, freeDelivery charged ↔ preaches ∧ charged = false) ∧ freeDelivery false ∧ ¬ freeDelivery true := by
  exact ⟨fun charged => preaches ∧ charged = false,fun _ => Iff.rfl,⟨task,rfl⟩,fun h => Bool.noConfusion h.2⟩

/-! 1Co.9.19 1Co.9.20 1Co.9.21 | judah jesus | Does adopting another group’s manner erase the speaker's own commitments?
Paul becomes as a Jew to the Jews and as one without the law to those without it. His parenthesis keeps him within the law of Christ. Joining an audience in the described way cannot be equated with leaving that commitment. -/
theorem accommodation (adaptsToPeopleOf boundTo : Talmud.Person → Prop)
    (asWithout : Prop)
    (both : adaptsToPeopleOf Catalog.judah ∧ asWithout)
    (qualification : boundTo Catalog.jesus) :
    adaptsToPeopleOf Catalog.judah ∧ ¬ (asWithout → ¬ boundTo Catalog.jesus) := by
  grind

/-! 1Co.9.19 1Co.9.20 1Co.9.21 1Co.9.22 1Co.9.23 |  | Does the stated aim of gaining all report that all have been gained?
The free speaker makes himself a servant, including to the weak. He gives the aim of saving all and participating in the gospel. A purpose can range over everyone without reporting each outcome. A model with two hearers exhibits the missing inference. -/
theorem purpose (aims : Bool → Prop)
    (scope : ∀ x, aims x) :
    ∃ reached : Bool → Prop, (∀ x, aims x) ∧ (∃ x, reached x) ∧ ¬ (∀ x, reached x) := by
  exact ⟨fun x => x = true,scope,⟨true,rfl⟩,fun h => Bool.noConfusion (h false)⟩

/-! 1Co.9.24 1Co.9.25 |  | What does one prize imply about the runners?
All run in the race but the picture assigns one prize. With two distinct entrants and at most one recipient, at least one runner goes without. This is a fact about the athletic example. The comparison with an incorruptible crown does not give a count of those who receive it. -/
theorem race (runs wins : Nat → Prop)
    (a b : Nat)
    (field : runs a ∧ runs b)
    (two : a ≠ b)
    (one : ∀ i j, wins i → wins j → i = j) : ∃ n, runs n ∧ ¬ wins n := by
  by_cases h : wins a
  · exact ⟨b,field.2,fun w => two (one _ _ h w)⟩
  · exact ⟨a,field.1,h⟩

/-! 1Co.9.25 1Co.9.26 1Co.9.27 | paul | Who comes under the training described at the end?
Paul applies the discipline of the competitors to his own running, fighting and bodily restraint. A preacher can be the object of that training. The expressed concern about disqualification supplies a reason for discipline without reporting actual rejection. -/
theorem discipline (preaches disciplines concerned : Talmud.Person → Prop)
    (work : preaches Catalog.paul)
    (risk : concerned Catalog.paul)
    (response : ∀ p, concerned p → disciplines p) : ¬ (∀ p, preaches p → ¬ disciplines p) := by
  exact fun h => h _ work (response _ risk)

end Bible.FirstCorinthRights

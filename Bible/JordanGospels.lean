
namespace Bible.JordanGospels

/-! Mat.3.5 Mat.3.6 Mrk.1.4 Mrk.1.5 | jordan john | Is confession compatible with receiving this baptism?
Both accounts describe people confessing as they are baptized. A single such participant rules out mutual exclusion without imposing a universal rule on other baptisms. -/
theorem confession {Person : Type} (confess baptized : Person → Prop) (crowd : ∃ p, confess p ∧ baptized p) : ¬ ∀ p, baptized p → ¬ confess p := by
  obtain ⟨p, c, b⟩ := crowd
  exact fun rule => rule p b c

/-! Luk.3.2 Luk.3.3 Luk.3.4 | jordan john isaiah | How does Luke connect the desert call to the prophetic voice?
Luke supplies the interpretive link. If the commissioned preacher bringing this message around Jordan fills the role of the voice, John fits it. The location alone would be insufficient. -/
theorem voice {Person : Type} (called preach voice : Person → Prop) (john : Person) (word : called john) (message : preach john) (reading : ∀ p, called p → preach p → voice p) : ∃ p, called p ∧ voice p :=
  ⟨john, word, reading john word message⟩

/-! Mrk.1.6 Mrk.1.7 Mrk.1.8 Jhn.1.26 Jhn.1.27 Jhn.1.28 Jhn.1.29 Jhn.1.30 | jordan john jesus | Does appearing first entail higher rank?
John distinguishes his own work with water from the greater one who follows. Given the identification the next day, the pair is a counterexample to ranking by order of appearance. -/
theorem order {Person : Type} (arrival rank : Person → Nat) (john jesus : Person) (earlier : arrival john < arrival jesus) (greater : rank john < rank jesus) : ¬ ∀ a b, arrival a < arrival b → rank b ≤ rank a :=
  fun rule => Nat.not_le_of_lt greater (rule john jesus earlier)

/-! Mat.3.16 Mat.3.17 Mrk.1.9 Mrk.1.10 Mrk.1.11 Luk.3.21 Luk.3.22 | jordan jesus john | Can “this” and “thou” identify the same beloved Son?
Matthew reports a designation while Mark and Luke report direct address. Under the reading that both refer to the baptized Jesus, the two forms attribute the same predicate to the same person. -/
theorem address {Person : Type} (beloved : Person → Prop) (thisOne hearer jesus : Person) (pointed : thisOne = jesus) (addressed : hearer = jesus) : beloved thisOne ↔ beloved hearer := by
  rw [pointed, addressed]

/-! Luk.3.22 Luk.4.1 | jordan jesus | Does the desert journey end the role of the Spirit in the narrative?
Taking the recipient at baptism and the traveler to be Jesus, the two episodes supply a single witness to reception and guidance. -/
theorem returnFromJordan {Person : Type} (received led : Person → Prop) (jesus : Person) (river : received jesus) (desert : led jesus) : ¬ ∀ p, received p → ¬ led p :=
  fun rule => rule jesus river desert

/-! Isa.9.1 Mat.4.14 Mat.4.15 Mat.4.16 | jordan isaiah jesus | What is needed to connect the way beyond Jordan to Matthew’s reading?
Treat Matthew’s application of Isaiah as an explicit premise. Matching geography supplies one condition, and the account of light supplies the other. -/
theorem prophecy (region light fulfillment : Prop) (application : region ∧ light → fulfillment) (place : region) : ¬ fulfillment → ¬ light :=
  fun denial seen => denial (application ⟨place, seen⟩)

/-! Mat.4.25 Mrk.3.8 Mat.19.1 Mrk.10.1 | jordan jesus | Is the region beyond Jordan always the point of departure?
People come from the region and Jesus later goes there. Given a journey starting outside it, the region is a destination without being the origin of that journey. -/
theorem travel {Journey : Type} (source destination : Journey → Prop) (a b : Journey) (crowd : source a) (visit : destination b) (outside : ¬ source b) : (∃ j, source j) ∧ ¬ ∀ j, destination j → source j :=
  ⟨⟨a, crowd⟩, fun rule => outside (rule b visit)⟩

/-! Jhn.1.29 Jhn.1.30 Jhn.1.31 Jhn.1.32 Jhn.1.33 Jhn.1.34 | jordan john jesus | What does the sign given to John establish?
The instruction specifies both descent and remaining. The rule identifies the one who baptizes with the Spirit. John’s testimony about sonship is recorded separately and is not inferred from that rule alone. -/
theorem testimony {Person : Type} (descend remain baptize son : Person → Prop) (jesus : Person) (instruction : ∀ p, descend p ∧ remain p → baptize p) (seen : descend jesus) (stayed : remain jesus) (witness : son jesus) : ∃ p, baptize p ∧ son p :=
  ⟨jesus, instruction jesus ⟨seen, stayed⟩, witness⟩

/-! Jhn.3.26 Jhn.3.27 Jhn.3.28 Jhn.3.29 Jhn.3.30 | jordan john jesus | Why can John welcome the news that people are going to Jesus?
Model John’s comparison with the bridegroom’s friend. Once he recognizes the arrival as the occasion for joy, the report need not count as a personal loss. -/
theorem report (report arrival joy : Prop) (reading : report → arrival) (friend : arrival → joy) (news : report) : ¬ (report → ¬ joy) :=
  fun loss => loss news (friend (reading news))

/-! Jhn.10.40 Jhn.10.41 Jhn.10.42 | jordan john jesus | Must a truthful witness have performed a sign?
Back at John’s former place of baptism the visitors affirm his words despite the absence of a sign. Their assessment refutes that necessity for testimony about Jesus. -/
theorem signs {Person : Type} (truthful sign : Person → Prop) (john : Person) (words : truthful john) (none : ¬ sign john) : ¬ ∀ p, truthful p → sign p :=
  fun rule => none (rule john words)

end Bible.JordanGospels

import Bible.Catalog

namespace Bible.PaulJourneys

/-! Act.13.5 Act.13.13 | paul mark salamis perga | Did assisting at Salamina entail continuing beyond Perge?
Identify the assistant with John Mark and take his departure to end that leg of service. He then supplies a counterexample to a claim about the whole company. -/
theorem assistant (served continued : Talmud.Person → Prop) (helper : served Catalog.mark) (left : ¬ continued Catalog.mark) : ¬ ∀ p, served p → continued p :=
  fun rule => left (rule Catalog.mark helper)

/-! Act.14.24 Act.14.25 | paul perga attalia antioch | How does the return complete the circuit from Antioch?
Treat Perge to Attalia and Attalia to Antioch as successive legs. Transitivity applies to reachability, allowing changes of transport along the way. -/
theorem commission (reach : Catalog.Entry → Catalog.Entry → Prop) (join : ∀ a b c, reach a b → reach b c → reach a c) (land : reach Catalog.perga Catalog.attalia) (sea : reach Catalog.attalia Catalog.antioch) : reach Catalog.perga Catalog.antioch :=
  join _ _ _ land sea

/-! Act.15.40 Act.15.41 Act.16.4 | paul silas | Does delivery of the decrees establish compliance?
Assume even one possible city receives an instruction without observing it. This defeats the inference from delivery alone and makes no claim that a named city actually failed. -/
theorem decrees {City : Type} (delivered kept : City → Prop) (possible : ∃ c, delivered c ∧ ¬ kept c) : ¬ ∀ c, delivered c → kept c := by
  obtain ⟨c, message, failure⟩ := possible
  exact fun rule => failure (rule c message)

/-! Act.16.12 Act.16.13 | paul philippi | Must every meeting during the stay in Philippi be inside the gate?
Count the visit to the riverside as part of the stay. That meeting lies outside the gate, so the city heading does not confine every event to its interior. -/
theorem outside {Event : Type} (stay inside : Event → Prop) (river : Event) (visit : stay river) (outside : ¬ inside river) : ¬ ∀ e, stay e → inside e :=
  fun rule => outside (rule river visit)

/-! Act.18.19 Act.18.20 Act.18.21 Act.18.22 Act.19.1 | paul ephesus caesarea | Did declining a longer stay preclude a later visit to Ephesus?
Acts distinguishes the request to stay from a conditional undertaking to return. The later arrival is independent evidence for the return, without inferring divine approval from the consequent. -/
theorem returnVisit (stay willing revisit : Prop) (declined : ¬ stay) (promise : willing → revisit) (arrival : revisit) : (willing → ¬ stay ∧ revisit) ∧ ¬ (revisit → stay) :=
  ⟨fun w => ⟨declined, promise w⟩, fun rule => declined (rule arrival)⟩

/-! Act.20.4 Act.20.5 | paul aristarchus timothy troas | Who is included in the party waiting at Troas?
Read “these” as referring to the preceding list. Two distinct names on it then establish at least two people waiting. -/
theorem ahead (listed waiting : Talmud.Person → Prop) (group : ∀ p, listed p → waiting p) (a : listed Catalog.aristarchus) (t : listed Catalog.timothy) : ∃ p q, p ≠ q ∧ waiting p ∧ waiting q :=
  ⟨Catalog.aristarchus, Catalog.timothy, by decide, group _ a, group _ t⟩

/-! Act.20.36 Act.20.37 Act.20.38 | paul | Which part of the farewell accounts for the grief?
Read the expectation of separation as the stated reason for sorrow. In that reading prayer together and sorrow coexist. Neither implies the absence of the other. -/
theorem farewell (prayer separation grief : Prop) (knelt : prayer) (words : separation) (response : separation → grief) : ¬ (prayer → ¬ grief) :=
  fun rule => rule knelt (response words)

/-! Act.21.8 Act.21.9 | paul philip philip-g5376g caesarea | Which Philip is identified as the host at Caesarea?
The passage calls the host the evangelist, one of the seven. Using the catalog identification, the household description transfers to the evangelist, whose entry is distinct from Philip the apostle. -/
theorem host (host : Talmud.Person) (identity : host = Catalog.philip) (daughters : Talmud.Person → Nat) (family : daughters host = 4) : daughters Catalog.philip = 4 ∧ host ≠ Catalog.«philip-g5376g» := by
  subst host
  exact ⟨family, by decide⟩

/-! Act.28.3 Act.28.4 Act.28.5 Act.28.6 | paul | Which inference does Paul’s survival overturn?
The observers predict harm from the viper. Paul’s survival refutes the universal prediction. To infer innocence would require a further premise linking guilt to harm. -/
theorem viper (bitten harmed guilty : Talmud.Person → Prop) (bite : bitten Catalog.paul) (safe : ¬ harmed Catalog.paul) : (¬ ∀ p, bitten p → harmed p) ∧ ((guilty Catalog.paul → harmed Catalog.paul) → ¬ guilty Catalog.paul) :=
  ⟨fun rule => safe (rule _ bite), fun premise guilt => safe (premise guilt)⟩

/-! Act.28.4 Act.28.5 Act.28.6 | paul | Does the failure of the prediction establish divinity?
The second verdict needs its own justification. A logical case with neither harm nor divinity disproves the proposed entailment. This constructs a counterexample to the rule without assigning a verdict to Paul. -/
theorem reversal : ¬ ∀ harm divine : Prop, ¬ harm → divine :=
  fun rule => rule False False id

/-! Act.28.7 Act.28.8 Act.28.9 | paul publius | Was care on the island confined to the host’s family?
Read the later report as including at least one sick islander outside the household. The universal statement about those who came then yields a recipient beyond the household. -/
theorem island (came healed family : Talmud.Person → Prop) (report : ∀ p, came p → healed p) (other : ∃ p, came p ∧ ¬ family p) : ¬ ∀ p, healed p → family p := by
  obtain ⟨p, visit, outside⟩ := other
  exact fun rule => outside (rule p (report p visit))

/-! Act.28.15 Act.28.16 | paul rome | Did private lodging in Rome mean the end of custody?
The relieved traveler can live separately while still under guard. Paul’s circumstances disprove an inference from private lodging alone to release. -/
theorem rome (privateHome guarded : Talmud.Person → Prop) (lodging : privateHome Catalog.paul) (custody : guarded Catalog.paul) : ¬ ∀ p, privateHome p → ¬ guarded p :=
  fun rule => rule _ lodging custody

/-! 2Co.11.25 2Co.11.26 | paul | Can the dangers of the journeys be reduced to shipwrecks?
Paul lists dangers in cities as well as at sea. Assuming a city danger distinct from a shipwreck, counting wrecks alone leaves at least one danger unaccounted for. -/
theorem perils {Event : Type} (danger wreck : Event → Prop) (city : Event) (listed : danger city) (distinct : ¬ wreck city) : ¬ ∀ e, danger e ↔ wreck e :=
  fun rule => distinct ((rule city).mp listed)

end Bible.PaulJourneys

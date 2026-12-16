import Bible.Catalog

namespace Bible.BeyondTheRiver

/-! Ezr.4.10 Ezr.4.11 Ezr.4.16 Ezr.4.17 Ezr.4.19 Ezr.4.20 Ezr.4.21 | euphrates artaxerxes rehum-h7348b shimshai jerusalem | What inference do the letter writers invite the king to make?
The letter predicts loss of authority in the province if the city and walls are completed. Holding that prediction fixed, preserving authority would exclude completion of both. The archive about past kings motivates the concern without proving the prediction. -/
theorem objection (city walls authority : Prop) (warning : city ∧ walls → ¬ authority) :
    authority → city → ¬ walls :=
  fun retained built repaired => warning ⟨built, repaired⟩ retained

/-! Ezr.5.3 Ezr.5.6 Ezr.5.17 Ezr.6.1 Ezr.6.2 | euphrates tattenai darius jerusalem babylon | Does asking for a search at Babylon settle where the record will be found?
Tattenai’s inquiry requests a search. The record is then located at Ecbatana. Distinguish the proposed search location from the reported discovery. This does not exclude a second copy elsewhere. -/
theorem archive {Place : Type} (proposed found babylon ecbatana : Place)
    (request : proposed = babylon) (recordFound : found = ecbatana)
    (different : babylon ≠ ecbatana) : proposed ≠ found :=
  fun same => different (request.symm.trans (same.trans recordFound))

/-! Ezr.4.21 Ezr.6.6 Ezr.6.7 Ezr.6.8 Ezr.6.13 | euphrates artaxerxes darius tattenai | Is an instruction to stop until further orders permanent?
The earlier letter refers to the city. The later order concerns the temple. Even if one treats the projects as overlapping, an instruction limited to the time before a new order cannot apply at or after that order. -/
theorem decrees (newOrder : Nat) (halt proceed : Nat → Prop)
    (temporary : ∀ t, halt t → t < newOrder) (later : ∀ t, proceed t → newOrder ≤ t) :
    ∀ t, proceed t → ¬ halt t :=
  fun t work stop => Nat.not_lt_of_ge (later t work) (temporary t stop)

/-! Ezr.7.21 Ezr.7.22 | euphrates artaxerxes ezra | What does “without measure” change in the order to the treasurers?
Model only the stated quantity ceilings. Silver, wheat, wine and oil each have their own unit and maximum of one hundred. Whatever ceiling is proposed for salt, the other four can remain within bounds while the salt amount exceeds it. This does not guarantee supply. -/
theorem limits (silver wheat wine oil : Nat) (a : silver ≤ 100) (b : wheat ≤ 100)
    (c : wine ≤ 100) (d : oil ≤ 100) :
    ¬ ∃ cap : Nat, ∀ salt : Nat, silver ≤ 100 ∧ wheat ≤ 100 ∧ wine ≤ 100 ∧ oil ≤ 100 → salt ≤ cap := by
  rintro ⟨cap, rule⟩
  exact Nat.not_succ_le_self cap (rule (cap + 1) ⟨a,b,c,d⟩)

/-! Ezr.7.25 | euphrates artaxerxes ezra | Does everyone in the district already have to know the law?
The instruction distinguishes judgment for those who know the law from teaching for those who do not. Applying both clauses to a resident gives at least one applicable duty whichever case obtains. -/
theorem judges {Resident : Type} (knows judged taught : Resident → Prop)
    (court : ∀ p, knows p → judged p) (instruction : ∀ p, ¬ knows p → taught p) :
    ∀ p, judged p ∨ taught p := by
  intro p
  by_cases h : knows p
  · exact .inl (court p h)
  · exact .inr (instruction p h)

/-! Ezr.8.15 Ezr.8.16 Ezr.8.17 Ezr.8.18 | ahava ezra | Why do the two reports about Levites at Ahava differ?
The initial search finds none among the assembled travelers. Messengers are sent and a descendant of Levi joins them. The two reports force a change in membership if they refer to the same group of travelers over time. -/
theorem assembly {Person : Type} (levite early late : Person → Prop)
    (none : ∀ p, early p → ¬ levite p) (arrival : ∃ p, late p ∧ levite p) :
    ∃ p, late p ∧ ¬ early p := by
  obtain ⟨p, joined, family⟩ := arrival
  exact ⟨p, joined, fun here => none p here family⟩

/-! Ezr.8.21 Ezr.8.22 Ezr.8.23 Ezr.8.31 | ahava ezra jerusalem | How does Ezra’s earlier testimony bear on the decision at Ahava?
Ezra explains his reluctance to ask the king for help by recalling what he had said about seeking God. Treating the fast as an act of seeking includes the travelers in the claim he reported. The later narrative of arrival is a separate observation. -/
theorem fast (fast seek care : Prop) (testimony : seek → care) (petition : fast → seek)
    (observed : fast) : seek ∧ care :=
  ⟨petition observed, testimony (petition observed)⟩

/-! Ezr.8.36 Neh.2.7 Neh.2.9 Neh.3.7 | euphrates nehemiah ezra | What common role links the documents and the building report?
Ezra and Nehemiah both describe delivery to governors beyond the river. A governor is mentioned again in the building account. A common office can link the reports even if the individuals holding that office differ. -/
theorem letters {Person Office : Type} (office : Person → Office) (a b c : Person) (governor : Office)
    (edict : office a = governor) (letter : office b = governor)
    (building : office c = governor) : office a = office b ∧ office b = office c :=
  ⟨edict.trans letter.symm, letter.trans building.symm⟩

/-! 1Ma.3.32 1Ma.3.33 1Ma.3.37 1Ma.6.17 Act.23.26 | euphrates lysias-regent lysias antiochus-eupator | Which Lysias was responsible for the king’s son?
The appointment before the Euphrates crossing and the subsequent accession identify a guardian of Antiochus. Acts names Claudius Lysias. Using the two catalog identifications, the shared spelling cannot force identity of the guardian and the letter writer. -/
theorem regent (guardian : Talmud.Person → Talmud.Person → Prop) (writer : Talmud.Person)
    (appointment : guardian Catalog.«lysias-regent» Catalog.«antiochus-eupator»)
    (letter : writer = Catalog.lysias) :
    ∃ p, guardian p Catalog.«antiochus-eupator» ∧ p ≠ writer := by
  subst writer
  exact ⟨Catalog.«lysias-regent», appointment, by decide⟩

end Bible.BeyondTheRiver

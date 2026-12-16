
namespace Bible.JordanCrossing

/-! Jos.1.10 Jos.1.11 Jos.3.1 Jos.3.2 Jos.3.5 | jordan joshua | Does the reference to three days require two successive waits?
Joshua orders provisions and the heralds later address the camp. If the preparation and the stay by the river cover the same three days, their union lasts three days. Adding six would count the overlap twice. The identification of the intervals is an assumption. -/
theorem preparation (preparation camp overlap : Nat) (p : preparation = 3)
    (c : camp = 3) (shared : overlap = camp) :
    preparation + camp - overlap = 3 ∧ preparation + camp - overlap ≠ 6 := by
  omega

/-! Jos.2.7 Jos.2.23 Jos.2.24 | jordan joshua | Why does the earlier journey toward the fords fail to settle who crossed?
The earlier report concerns the pursuers. The later one explicitly describes the spies crossing and reporting to Joshua. Consider a possible case in which the pursuers never cross. This is an assumption, since the text only specifies their direction. -/
theorem returnReport {Party : Type} (toward crossed : Party → Prop) (p s : Party)
    (first : toward p) (later : crossed s) (separate : ¬ crossed p) :
    p ≠ s ∧ ¬ ∀ x, toward x → crossed x :=
  ⟨fun e => separate (e.symm ▸ later), fun rule => separate (rule p first)⟩

/-! Jos.3.3 Jos.3.4 Jos.3.6 | jordan joshua | How can the people follow the ark without coming too close?
The people have not traveled this way before. The ark marks their route, and the text sets a separation of two thousand cubits. On a single line of travel, shifting both positions by the same amount preserves that separation. -/
theorem distance (front rear advance : Nat) (gap : front = rear + 2000) :
    front + advance - (rear + advance) = 2000 ∧ rear + advance < front + advance := by
  omega

/-! Jos.3.7 Jos.3.9 Jos.3.10 Jos.3.13 Jos.4.14 | jordan joshua moses | What does the crossing signify about Joshua and the community?
The two announcements attach different conclusions to the event. One concerns Joshua’s standing in the succession from Moses, the other the presence of the living God among the people. Both interpretations are explicit premises. -/
theorem sign (cross leader presence : Prop) (event : cross)
    (succession : cross → leader) (assurance : cross → presence) : leader ∧ presence :=
  ⟨succession event, assurance event⟩

/-! Jos.3.8 Jos.3.14 Jos.3.15 Jos.3.17 Jos.4.10 Jos.4.11 | jordan joshua | When can the priests leave their position in the river?
The narrative holds the priests in place until the people have passed. If even one traveler has yet to cross, the condition for their exit remains unmet. -/
theorem priests {Traveler : Type} (across : Traveler → Prop) (exitAllowed : Prop)
    (waitFor : exitAllowed → ∀ p, across p) (last : ∃ p, ¬ across p) : ¬ exitAllowed := by
  obtain ⟨p, waiting⟩ := last
  exact fun leave => waiting (waitFor leave p)

/-! Jos.3.12 Jos.4.1 Jos.4.4 Jos.4.5 Jos.4.8 Jos.4.9 Jos.4.20 | jordan joshua | How many stones are described across both placements?
Twelve representatives take one stone each to the camp. The Douay text calls the stones in the channel another twelve. Counting the sets separately gives twenty-four, with only twelve carried to Galgal. -/
theorem twoMemorials (representatives carried channel : Nat) (tribes : representatives = 12)
    (oneEach : carried = representatives) (other : channel = 12) :
    carried + channel = 24 ∧ carried = 12 ∧ channel = carried := by
  omega

/-! Jos.4.6 Jos.4.7 Jos.4.20 Jos.4.21 Jos.4.22 | jordan joshua | How are later children supposed to learn what happened?
The stones prompt a question and the answer recounts the passage on dry ground. Where each question receives that explanation, the memorial can communicate the event to someone absent at the crossing. -/
theorem questions {Child : Type} (asks told present : Child → Prop)
    (answer : ∀ c, asks c → told c) (later : ∃ c, asks c ∧ ¬ present c) :
    ∃ c, told c ∧ ¬ present c := by
  obtain ⟨c, interest, absent⟩ := later
  exact ⟨c, answer c interest, absent⟩

/-! Num.32.29 Jos.4.12 Jos.4.13 Jos.22.2 Jos.22.4 | jordan moses joshua reuben gad | Did crossing the river by itself complete the undertaking?
Joshua reports that the eastern tribes crossed and later releases them. Moses had also required completion of the common task. Both conditions together support the grant, while the crossing alone leaves the second condition open. -/
theorem pledge (cross finished grant : Prop) (passage : cross)
    (completed : finished) (terms : cross ∧ finished → grant) : finished ∧ grant :=
  ⟨completed, terms ⟨passage, completed⟩⟩

/-! Jos.4.15 Jos.4.16 Jos.4.17 Jos.4.18 | jordan joshua | What orders the return of the water relative to the exit of the priests?
The order passes from the Lord to Joshua and then to the priests. The river returns as their feet reach dry ground. Reading the final two events as simultaneous still places the command first. -/
theorem water (order relay bank flow : Nat) (commission : order ≤ relay)
    (obey : relay < bank) (atBank : flow = bank) : order < flow ∧ relay < flow := by
  omega

/-! Jos.5.1 Jos.9.1 Jos.9.9 Jos.9.10 Jos.24.8 Jos.24.11 | jordan joshua | Do all reports about the Jordan describe the same event?
Joshua distinguishes earlier events east of the river from the subsequent crossing. The two reports can each be true while referring to different times. -/
theorem news (east passage hearing : Nat) (prior : east < passage)
    (after : passage ≤ hearing) : east ≠ passage ∧ east < hearing := by
  omega

/-! Jos.7.7 | jordan joshua | What does Joshua’s wish to have stayed across the river establish?
He expresses regret about crossing. The speech alone does not tell us how staying would have turned out. Two possible accounts can agree on his regret and differ on the alternative outcome. -/
theorem regret {World : Type} (regret safer : World → Prop) (a b : World)
    (possible : regret a ∧ safer a) (other : regret b ∧ ¬ safer b) :
    (¬ ∀ w, regret w → safer w) ∧ ¬ ∀ w, regret w → ¬ safer w :=
  ⟨fun all => other.2 (all b other.1), fun none => none a possible.1 possible.2⟩

/-! Jos.13.23 Jos.13.27 Jos.15.5 Jos.16.1 Jos.16.7 Jos.18.12 Jos.18.19 Jos.18.20 Jos.19.22 Jos.19.33 Jos.19.34 | jordan reuben gad | Does touching the Jordan uniquely identify a tribal allotment?
The boundary lists mention the river at several points, sometimes as a starting point and sometimes as an endpoint. The two distinct allotments of Ruben and Gad already show why the river alone cannot identify the territory. -/
theorem boundary {Tribe : Type} (touches : Tribe → Prop) (r g : Tribe)
    (distinct : r ≠ g) (both : touches r ∧ touches g) :
    ¬ ∃ unique, ∀ t, touches t → t = unique := by
  rintro ⟨u, one⟩
  exact distinct ((one r both.1).trans (one g both.2).symm)

/-! Jos.14.3 Jos.17.5 Jos.22.7 | jordan joshua moses | Should the ten portions for Manasses be counted as the entire inheritance?
Joshua explicitly sets the ten portions beside the lands across the river. The divided tribe receives territory on both sides, so the western list omits any genuinely eastern holding. -/
theorem halves {Plot : Type} (west east inherited : Plot → Prop)
    (other : ∃ p, east p ∧ inherited p) (separate : ∀ p, east p → ¬ west p) :
    ¬ ∀ p, inherited p → west p := by
  obtain ⟨p, bank, share⟩ := other
  exact fun all => separate p bank (all p share)

/-! Jos.22.10 Jos.22.11 Jos.22.24 Jos.22.25 Jos.22.26 Jos.22.27 Jos.22.28 Jos.22.29 | jordan reuben gad | Why build an altar while denying an intention to offer sacrifices there?
The builders fear that later generations will use the river as a reason to exclude their children. They give the altar a role as a witness and deny a sacrificial purpose. Their account supplies a counterexample to inferring use from appearance alone. -/
theorem altar {Structure : Type} (altar witness sacrifice : Structure → Prop) (site : Structure)
    (report : altar site) (reply : witness site ∧ ¬ sacrifice site) :
    (∃ s, altar s ∧ witness s) ∧ ¬ ∀ s, altar s → sacrifice s :=
  ⟨⟨site, report, reply.1⟩, fun infer => reply.2 (infer site report)⟩

/-! Jos.23.4 Jos.23.5 | jordan joshua | Does a division by lot imply immediate occupation?
Joshua includes places still to be occupied in the territory allotted. Any such place shows that assignment and possession need separate dates. -/
theorem lot {Place : Type} (assigned occupied : Place → Prop)
    (remaining : ∃ x, assigned x ∧ ¬ occupied x) : ¬ ∀ x, assigned x → occupied x := by
  obtain ⟨p, portion, later⟩ := remaining
  exact fun rule => later (rule p portion)

end Bible.JordanCrossing

import Bible.Catalog

namespace Bible.JordanHistory

/-! Jdg.3.28 Jdg.3.29 Jdg.12.5 Jdg.12.6 | jordan | Can two accounts about the fords be read as one population count?
Judges gives separate figures for two episodes. The numbers differ, so they cannot both be exact counts of one unchanged group. This comparison does not assume that the two episodes took place at the same ford. -/
theorem fords (first second : Nat) (earlier : first = 10000)
    (later : second = 42000) : first ≠ second ∧ second - first = 32000 := by
  omega

/-! Jdg.6.33 Jdg.7.24 Jdg.7.25 Jdg.8.4 | jordan gideon oreb zeeb | Is Gideon’s crossing the only approach to the Jordan in this narrative?
The earlier passage names the people coming to the valley, and the later account names Gideon and his companions. Distinct parties can appear in successive scenes involving the same river. -/
theorem banks {Party : Type} (cross : Party → Prop) (first later : Party)
    (apart : first ≠ later) (valley : cross first) (gideon : cross later) :
    cross later ∧ ¬ ∀ p, cross p → p = later :=
  ⟨gideon, fun rule => apart (rule first valley)⟩

/-! Jdg.10.8 Jdg.10.9 Jdg.11.13 Jdg.11.22 Jdg.11.26 | jordan jephthah | Does agreement on the rivers settle the dispute over title?
Both accounts describe the same boundaries. The dispute concerns the earlier possessor and the history of the claim. The model distinguishes identification of a territory from agreement on its owner. -/
theorem dispute {Land Owner : Type} (first second : Land → Owner)
    (region : Land) (dispute : first region ≠ second region) : first ≠ second :=
  fun agree => dispute (congrFun agree region)

/-! 1Sa.13.7 1Sa.31.7 | jordan saul | Is the Jordan a permanent line between people who leave and people who stay?
The first report describes people crossing to the other side. The second mentions people already living beyond the river leaving their cities. The latter is enough to refute a guarantee of permanent residence there. -/
theorem residence {Resident : Type} (beyond leaves : Resident → Prop)
    (report : ∃ p, beyond p ∧ leaves p) : ¬ ∀ p, beyond p → ¬ leaves p := by
  obtain ⟨p, home, move⟩ := report
  exact fun all => all p home move

/-! 2Sa.2.29 2Sa.10.17 1Ch.19.17 | jordan abner david | How many named travelers do the parallel river accounts establish?
Samuel distinguishes Abner’s crossing from David’s. Chronicles also names David. The parallel mention adds an attestation for David without requiring a third person or a decision about the number of journeys. -/
theorem travelers (samuel chronicles : Talmud.Person → Prop)
    (abner : samuel Catalog.abner) (david : samuel Catalog.david)
    (parallel : chronicles Catalog.david) :
    ∃ p q, p ≠ q ∧ samuel p ∧ samuel q ∧ chronicles q :=
  ⟨Catalog.abner, Catalog.david, by decide, abner, david, parallel⟩

/-! 2Sa.17.22 2Sa.17.24 | jordan absalom david | Who is included when nobody remains behind?
The first sentence quantifies over those with David. The next names Absalom’s crossing separately. Applying the universal statement to a person requires membership in the first company. -/
theorem everyone (company acrossByDawn : Talmud.Person → Prop)
    (all : ∀ p, company p → acrossByDawn p) (later : ¬ acrossByDawn Catalog.absalom) :
    ¬ company Catalog.absalom :=
  fun member => later (all Catalog.absalom member)

/-! 2Sa.19.15 2Sa.19.16 2Sa.19.17 2Sa.19.18 2Sa.19.23 1Ki.2.8 | jordan david shimei | Does David’s oath erase the memory of Shimei’s earlier conduct?
The later speech recalls both the curse and the oath given when Shimei came down to the river. David’s recollection defeats the inference that promising restraint entails forgetting the grievance. -/
theorem oath (oath remembers : Talmud.Person → Talmud.Person → Prop)
    (meeting : oath Catalog.david Catalog.shimei)
    (speech : remembers Catalog.david Catalog.shimei) :
    ¬ ∀ a b, oath a b → ¬ remembers a b :=
  fun rule => rule Catalog.david Catalog.shimei meeting speech

/-! 2Sa.19.31 2Sa.19.36 2Sa.19.37 2Sa.19.38 2Sa.19.39 2Sa.19.40 | jordan barzillai chimham david | Did everyone who escorted David continue to Galgal?
Berzellai accompanies David to the crossing and then goes home. Chamaam goes on with David. The different endpoints distinguish the two companions and show the limit of the escort. -/
theorem escort (escorts continues : Talmud.Person → Prop)
    (help : escorts Catalog.barzillai) (home : ¬ continues Catalog.barzillai)
    (onward : continues Catalog.chimham) :
    Catalog.barzillai ≠ Catalog.chimham ∧ ¬ ∀ p, escorts p → continues p :=
  ⟨fun e => home (e.symm ▸ onward), fun rule => home (rule _ help)⟩

/-! 2Sa.19.40 2Sa.19.41 2Sa.20.2 | jordan david | Does partial participation amount to absence?
The narrator contrasts all of Juda with half of Israel, followed by a complaint about exclusion and a later division of loyalty. With a positive, evenly divided delegation, half is both more than none and less than all. -/
theorem participation (present total : Nat) (people : total > 0) (half : total = 2 * present) :
    0 < present ∧ present < total := by
  omega

/-! 2Sa.24.5 2Sa.24.8 | jordan david | Is the camp after crossing equivalent to completion of the census journey?
The account names a camp after the Jordan crossing and gives a later return after travel through the land. Under that chronology the first camp precedes completion. -/
theorem census (cross camp returnDay : Nat) (first : cross ≤ camp)
    (after : camp < returnDay) : cross < returnDay ∧ camp ≠ returnDay := by
  omega

/-! 1Ki.7.46 2Ch.4.17 | jordan solomon | What do the accounts of casting in the Jordan plain agree on?
Both locate the work near the Jordan in clay soil. Comparing this pair of attributes leaves open the spelling and identification of the two end points in each description. -/
theorem clay {Site : Type} (river clay : Site → Prop) (a b : Site)
    (kings : river a ∧ clay a) (chronicles : river b ∧ clay b) :
    (river a ↔ river b) ∧ (clay a ↔ clay b) :=
  ⟨⟨fun _ => chronicles.1, fun _ => kings.1⟩,
    ⟨fun _ => chronicles.2, fun _ => kings.2⟩⟩

/-! 1Ki.17.3 1Ki.17.5 | jordan elijah | How can the reader test Elijah’s reported obedience?
Both the order and the journey specify the same brook opposite the Jordan. Identifying each destination with that brook suffices to show that the journey matches the instruction. -/
theorem brook {Place : Type} (ordered reached brook : Place)
    (command : ordered = brook) (report : reached = brook) : reached = ordered :=
  report.trans command.symm

/-! 2Ki.2.6 2Ki.2.7 2Ki.2.11 2Ki.2.12 2Ki.2.13 2Ki.2.14 2Ki.2.15 | jordan elijah elisha | What connects the witnesses’ conclusion with Elisha’s return?
Elijah and Elisha go to the river together. After the separation, Elisha returns with the mantle and crosses. The witnesses take this as a sign of succession. Their interpretive rule is needed to move from the event to that conclusion. -/
theorem mantle (crossed carries successor : Talmud.Person → Prop)
    (returnTrip : crossed Catalog.elisha) (mantle : carries Catalog.elisha)
    (reading : ∀ p, carries p → crossed p → successor p) : successor Catalog.elisha :=
  reading Catalog.elisha mantle returnTrip

/-! 2Ki.5.9 2Ki.5.10 2Ki.5.11 2Ki.5.12 2Ki.5.13 2Ki.5.14 | jordan naaman elisha | Would washing in any river satisfy the instruction to Naaman?
Naaman prefers the rivers at Damascus. The instruction specifies both place and number. Even seven washings in a different river fail the literal test, which makes no claim about the water’s properties. -/
theorem seven {River : Type} (j other : River) (different : other ≠ j)
    (follows : River → Nat → Prop) (terms : ∀ r n, follows r n ↔ r = j ∧ n = 7) :
    follows j 7 ∧ ¬ follows other 7 ∧ ¬ follows j 6 :=
  ⟨(terms j 7).mpr ⟨rfl, rfl⟩, fun h => different ((terms other 7).mp h).1,
    fun h => (by decide : (6 : Nat) ≠ 7) ((terms j 6).mp h).2⟩

/-! 2Ki.6.1 2Ki.6.2 2Ki.6.3 2Ki.6.4 | jordan elisha | What does the second request add to the proposal to move?
Permission to go and the teacher’s agreement to come are distinct requests. The account gives both and describes the shared trip to the Jordan. -/
theorem building (permitted joins leaves : Prop) (first : permitted) (second : joins)
    (trip : permitted → joins → leaves) : joins ∧ leaves :=
  ⟨second, trip first second⟩

/-! 2Ki.7.12 2Ki.7.13 2Ki.7.14 2Ki.7.15 2Ki.7.16 | jordan | How do the discarded belongings affect the report at Samaria?
The king suspects a deception. The messengers cite belongings left all the way to the Jordan. If departure accounts for the evidence and the competing explanation excludes it, the report rules out that alternative. The exclusion is an interpretive premise. -/
theorem evidence (departure deception belongings : Prop)
    (possibilities : departure ∨ deception) (observed : belongings)
    (test : deception → ¬ belongings) : departure :=
  possibilities.resolve_right (fun h => test h observed)

/-! 2Ki.10.33 1Ch.6.78 1Ch.26.30 Ezk.47.18 | jordan | Can eastern and western descriptions both use the river as a reference?
Kings and the list of cities describe land east of the river. The administrative list explicitly specifies west. Using a single river as reference, points on opposite sides must have distinct positions. -/
theorem directions (east river west : Int) (a : west < river) (b : river < east) :
    west ≠ east ∧ 0 < east - west := by
  omega

/-! 1Ch.12.15 Jos.3.15 | jordan | Does seasonal overflow exclude every crossing?
Joshua mentions harvest overflow. Chronicles reports a crossing during the month of overflow. Under that description, one completed crossing rules out an absolute impossibility. -/
theorem season {Day : Type} (full crossed : Day → Prop) (d : Day)
    (overflow : full d) (report : crossed d) : ¬ ∀ t, full t → ¬ crossed t :=
  fun rule => rule d overflow report

/-! 1Ch.12.37 Jos.4.12 Jos.4.13 | jordan reuben gad | Can two lists mentioning the same eastern tribes be merged as a single count?
Joshua gives forty thousand in the crossing account. Chronicles gives 120,000 for a later gathering. The later figure is three times the first. The shared tribal names do not identify the same individuals. -/
theorem groups (crossing gathering : Nat) (first : crossing = 40000)
    (later : gathering = 120000) : gathering = 3 * crossing ∧ gathering ≠ crossing := by
  omega

/-! Neh.3.22 Jdt.1.9 | jordan jerusalem | What distinguishes a person’s origin from the location of the work?
Nehemias identifies workers from the Jordan plain at Jerusalem. Judith’s regional list also distinguishes the country beyond the river from the city. A worker can be associated with both places in different roles. -/
theorem origin {Person Place : Type} (origin work : Person → Place) (p : Person)
    (plain city : Place) (distinct : plain ≠ city)
    (fromPlain : origin p = plain) (atWall : work p = city) : origin p ≠ work p :=
  fun same => distinct (fromPlain.symm.trans (same.trans atWall))

end Bible.JordanHistory

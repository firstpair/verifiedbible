namespace Bible.SeaJourneys

/-! Mat.3.13 Mat.3.14 Mat.3.15 | john jesus jordan | What resolves John’s objection at the Jordan?
Distinguish John’s own need from permission for the present action. The objection treats them as incompatible. Jesus gives a reason to permit the action now. -/
theorem permission (need allow fitting : Prop) (john : need)
    (reply : fitting → allow) (now : fitting) : ¬(need → ¬allow) :=
  fun objection => objection john (reply now)

/-! Mat.14.29 Mat.14.30 Mat.14.31 Mat.14.32 | peter jesus | Must the wind have stopped before the rescue?
Use the order of the narrative, with a strict interval between taking Peter’s hand and boarding. The wind ceases on boarding. -/
theorem rescue (hand board calm : Nat) (first : hand < board)
    (wind : calm = board) : hand < calm ∧ ¬calm ≤ hand := by omega

/-! Mrk.1.16 Mrk.1.18 Mrk.1.19 Mrk.1.20 | jesus peter andrew james john-g2491h | Does the departure of the two brothers empty the second boat?
Count Zebedee, his two sons and the hired workers. Only the two sons leave in this episode. -/
theorem hired_hands (workers before after : Nat) (count : before = 1 + 2 + workers)
    (depart : after + 2 = before) : after = 1 + workers ∧ after > 0 := by omega

/-! Mrk.4.37 Mrk.4.38 Mrk.4.39 Mrk.4.40 | jesus | Does the calm end all fear aboard the boat?
After the wind ceases, the account still records fear. That event is a counterexample to a rule linking every instance of fear to an ongoing storm. -/
theorem calm (storm fear : Nat → Prop) (after : Nat)
    (quiet : ¬storm after) (awed : fear after) : ¬∀ t, fear t → storm t :=
  fun rule => quiet (rule after awed)

/-! Mrk.6.47 Mrk.6.48 Mrk.6.49 Mrk.6.50 | jesus | Does seeing the figure on the sea imply recognition?
The first identification is mistaken. Model the change in judgement after the speaker identifies himself, with the same figure present at both times. -/
theorem recognition (saw correct : Nat → Prop) (before after : Nat)
    (seen : saw before) (mistake : ¬correct before) (recognized : correct after) :
    (¬∀ t, saw t → correct t) ∧ before ≠ after :=
  ⟨fun all => mistake (all before seen), fun e => mistake (e.symm ▸ recognized)⟩

/-! Jhn.2.6 Jhn.2.7 | jesus | How much could the six jars hold together?
Each jar holds either two or three measures. Count how many hold three without assuming identical capacities or a modern unit. -/
theorem jars (large small volume : Nat) (jars : large + small = 6)
    (fill : volume = 3 * large + 2 * small) :
    12 ≤ volume ∧ volume ≤ 18 ∧ large = volume - 12 := by omega

/-! Jhn.4.11 Jhn.4.12 Jhn.4.13 Jhn.4.14 | jesus israel | What does the absence of a vessel rule out at the well?
The woman’s objection applies to ordinary drawing from a deep well. The contrast between renewed thirst and lasting relief is a separate distinction. -/
theorem draw (draws vessel well gift thirsty : Prop) (requires : draws → vessel)
    (none : ¬vessel) (again : well → thirsty) (lasting : gift → ¬thirsty) :
    ¬draws ∧ ¬(well ∧ gift) :=
  ⟨fun h => none (requires h), fun h => lasting h.2 (again h.1)⟩

/-! Jhn.9.6 Jhn.9.7 Jhn.9.11 | jesus | In what order does the testimony place the events at the pool?
Index events in the teller’s account. Use the order of going, washing and returning with sight. Temporal precedence alone leaves causation open. -/
theorem sent (go wash back : Nat) (a : go < wash) (b : wash < back) :
    go + 2 ≤ back ∧ ¬back ≤ wash := by omega

/-! Act.8.36 Act.8.37 Act.8.38 | philip jesus | What answers the traveller’s question about baptism?
Use the exchange in the Douay text, including verse 37. Treat the profession as evidence of the belief Philip asks about, and distinguish permission from water being available. -/
theorem traveller (water profession belief permitted : Prop)
    (here : water) (said : profession) (accepts : profession → belief)
    (reply : belief → permitted) : water ∧ permitted :=
  ⟨here,reply (accepts said)⟩

/-! Act.16.13 Act.16.14 Act.16.15 | lydia philippi paul | Can Lydia’s visitors decline while accepting her appeal and its premise?
Read Lydia’s invitation as a conditional commitment for visitors who accept the appeal. The conclusion concerns that commitment, without making hospitality a test of belief. -/
theorem host (trust stay : Prop) : (trust → stay) ↔ ¬(trust ∧ ¬stay) := by
  constructor
  · exact fun appeal both => both.2 (appeal both.1)
  · exact fun h t => Classical.byContradiction (fun no => h ⟨t,no⟩)

/-! Act.20.13 Act.20.14 Act.20.16 | paul assos | Which arrival controls the earliest departure from Assos?
Paul travels overland while his companions sail. Both must be present before the ship can take him on. Ignore loading time. -/
theorem rendezvous (land sea t : Nat) :
    (land ≤ t ∧ sea ≤ t) ↔ max land sea ≤ t := by omega

/-! Act.21.1 Act.21.2 Act.21.3 Act.21.4 Act.21.7 | paul patara tyre | How much time do the two stated stays add?
Count the seven days in Tyre and one day at Ptolemais separately from days spent travelling. The passage does not fix the length of every sea leg. -/
theorem ports (journey total : Nat) (sum : total = journey + 7 + 1) :
    total - journey = 8 ∧ 8 ≤ total := by omega

/-! Act.28.1 Act.28.2 Act.28.5 Act.28.6 | paul malta | What does Paul’s survival settle for the islanders?
Treat the observed lack of harm as ruling out the predicted immediate collapse. The further claim about divinity would require another premise. -/
theorem malta (prediction harm : Prop) (expect : prediction → harm) (safe : ¬harm) :
    ¬prediction ∧ ¬(∀ conclusion : Prop, ¬harm → conclusion) :=
  ⟨fun p => safe (expect p), fun all => all False safe⟩

/-! Act.28.11 Act.28.12 Act.28.13 Act.28.14 | paul malta syracuse | What minimum can be stated without converting the winter months to days?
Include the three days at Syracuse and seven at Puteoli. Keep the time spent in transit distinct from the earlier three-month stay. -/
theorem winter (transit elapsed : Nat) (days : elapsed = 3 + transit + 7) :
    10 ≤ elapsed ∧ (elapsed = 10 ↔ transit = 0) := by omega

/-! Heb.6.17 Heb.6.18 Heb.6.19 |  | How do the two assurances support the anchor image?
Model either failure as sufficient to undermine this joint assurance. Exclude each failure under the two immutability premises. -/
theorem anchor (promiseFails oathFails : Prop) :
    (¬promiseFails ∧ ¬oathFails) ↔ ¬(promiseFails ∨ oathFails) :=
  ⟨fun h e => e.elim h.1 h.2, fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩⟩

/-! Jas.3.4 Jas.3.5 |  | How does the rudder challenge an inference from size?
The example gives a controller smaller than the thing controlled. It therefore refutes a universal size requirement for control. -/
theorem rudder {Part : Type} (size : Part → Nat) (turns : Part → Part → Prop)
    (helm ship : Part) (small : size helm < size ship) (steers : turns helm ship) :
    ¬∀ a b, turns a b → size b ≤ size a :=
  fun rule => Nat.not_le_of_lt small (rule helm ship steers)

/-! Rev.22.1 Rev.22.2 |  | Does a monthly yield require a different fruit each month?
Distinguish a schedule from an assignment of fruit varieties. A constant assignment shows why a yield every month alone cannot force distinct varieties. -/
theorem fruit : ∃ yieldAt : Fin 12 → Fin 12, (∀ m, ∃ f, yieldAt m = f) ∧
    ∃ i j, i ≠ j ∧ yieldAt i = yieldAt j :=
  ⟨fun _ => 0, fun _ => ⟨0,rfl⟩, 0,1,by decide,rfl⟩

end Bible.SeaJourneys

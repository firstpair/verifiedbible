import Bible.Catalog

namespace Bible.MarkOlivet

/-! Mrk.13.1 Mrk.13.2 Mrk.13.3 Mrk.13.4 | jesus olives-mount peter james john-g2491h andrew | Who follows up the observation about the temple, and what do they ask?
One disciple draws attention to the buildings. Jesus predicts their fall. On the mount of Olives four disciples ask privately both when the events will be and what will signal them. The two pairs first encountered fishing are together here. No name is assigned to the first speaker. -/
theorem question (teaches : Talmud.Person → Catalog.Entry → Prop)
    (asksWhen asksSign : Talmud.Person → Prop)
    (setting : teaches Catalog.jesus Catalog.«olives-mount»)
    (four : ∀ p ∈ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.andrew], asksWhen p ∧ asksSign p) :
    let group := [Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.andrew]
  teaches Catalog.jesus Catalog.«olives-mount» ∧ group.Nodup ∧ group.length = 4 ∧ ∀ p ∈ group, asksSign p ∧ asksWhen p := by
  exact ⟨setting,by decide,rfl,fun p h => (four p h).symm⟩

/-! Mrk.13.5 Mrk.13.6 Mrk.13.7 Mrk.13.8 | jesus | Why do wars and rumours fail as a sufficient sign of the end?
Jesus warns against claimants using his name. The wars are assigned to a time when the end is still to come. Earthquakes and famines are called a beginning. The warning itself supplies a case where a report can be true and the proposed conclusion premature. -/
theorem beginnings (warns : Talmud.Person → Prop)
    (war finalDay : Nat)
    (rumours : Nat → Prop)
    (speaker : warns Catalog.jesus)
    (hear : rumours war)
    (later : war < finalDay) :
    warns Catalog.jesus ∧ ¬ (∀ day, rumours day → finalDay ≤ day) := by
  grind

/-! Mrk.13.9 Mrk.13.10 Mrk.13.11 |  | Does speech given at the time of delivery require earlier preparation of the words?
The address distinguishes witness before rulers, the wider preaching to the nations and words given at the hour of hearing. In a case where the speaker relies on what is then given, the delivery can result in testimony without an earlier script. -/
theorem testimony (handed given speaks prepared : Prop)
    (hour : handed → given)
    (spirit : given → speaks) : handed ∧ ¬ prepared → speaks ∧ ¬ (speaks → prepared) := by
  grind

/-! Mrk.13.12 Mrk.13.13 |  | Is family betrayal an exception to the promise about endurance?
Betrayal between siblings, parents and children is followed by a promise to whoever endures to the end. Applying that promise to someone betrayed requires endurance. Betrayal on its own cannot replace that condition. -/
theorem endurance (betrayed endures saved : Nat → Prop)
    (promise : ∀ p, endures p → saved p) : ∀ p, betrayed p → ¬ saved p → ¬ endures p := by
  grind

/-! Mrk.13.14 Mrk.13.15 Mrk.13.16 Mrk.13.17 Mrk.13.18 | judea | Which two detours are ruled out in the instruction about Judea?
Flight to the mountains is urged when the signal appears. Returning inside from the roof for things or turning back from a field for a garment would delay the flight. The concern for mothers and the prayer about winter give reasons for urgency without adding a season to the signal. -/
theorem flight (sees roof field fetches turns : Prop)
    (go : Catalog.Entry → Prop)
    (flight : sees → go Catalog.judea)
    (atHouse : sees → roof → ¬ fetches)
    (away : sees → field → ¬ turns) :
    sees → go Catalog.judea ∧ ((roof ∧ fetches) ∨ (field ∧ turns) → False) := by
  grind

/-! Mrk.13.19 Mrk.13.20 |  | What follows from the counterfactual about the length of the tribulation?
The description compares the tribulation with all that preceded it. The next verse says survival would be excluded without shortening. Consequently survival implies shortening. To infer survival simply from shorter days would reverse that conditional. -/
theorem days (shortened survives : Prop)
    (unlessShorter : ¬ shortened → ¬ survives) :
    (survives → shortened) ∧ ∃ s live : Prop, s ∧ (¬ s → ¬ live) ∧ ¬ live := by
  exact ⟨fun h => Classical.byContradiction (fun n => unlessShorter n h),True,False,True.intro,fun _ => id,id⟩

/-! Mrk.13.21 Mrk.13.22 Mrk.13.23 | jesus | Can a report of a location acquire conclusive force just by being accompanied by a sign?
Jesus warns against believing the reports and speaks of false claimants showing signs. Even one such claimant suffices to invalidate a rule that takes the sign as conclusive. The warning anticipates the possibility of deception. -/
theorem signs (warns : Talmud.Person → Prop)
    (shows genuine : Nat → Prop)
    (prior : warns Catalog.jesus)
    (falseClaim : ∃ p, shows p ∧ ¬ genuine p) :
    warns Catalog.jesus ∧ ¬ (∀ p, shows p → genuine p) := by
  grind

/-! Mrk.13.24 Mrk.13.25 Mrk.13.26 Mrk.13.27 |  | In what order does the account place the disturbance in the heavens and the gathering?
The sun and moon are described after the tribulation. Then comes the sight of the Son of man in the clouds and the gathering from the four winds. Even if the sending and gathering begin at the same time, the gathering is placed after the tribulation. -/
theorem gathering (trouble dark seen sent gathered : Nat)
    (sky : trouble < dark ∧ dark ≤ seen)
    (angels : seen ≤ sent ∧ sent ≤ gathered) : trouble < gathered ∧ dark ≤ gathered := by
  omega

/-! Mrk.13.28 Mrk.13.29 Mrk.13.30 Mrk.13.31 Mrk.13.32 |  | Does learning nearness from the fig tree determine a day?
The tender branch and leaves signal that summer is near. Read the saying about this generation as an upper bound for the events under discussion. A bound and nearness can both be known while two possible days remain. The model assumes a window at least two days wide and proposes no date. -/
theorem summer (today bound : Nat)
    (room : today + 2 ≤ bound) : ∃ d e, today < d ∧ d < e ∧ e ≤ bound ∧ e - today ≤ 2 := by
  exact ⟨today+1,today+2,by omega,by omega,room,by omega⟩

/-! Mrk.13.32 Mrk.13.33 Mrk.13.34 Mrk.13.35 Mrk.13.36 Mrk.13.37 |  | How many possible watches does the charge to the porter cover?
The unknown return may occur in the evening, at midnight, at cockcrow or in the morning. If each remains possible, guaranteeing alertness on arrival requires the porter to cover each one. The final address extends the charge to all. -/
theorem porter (awake : String → Prop) :
    let watches := ["evening","midnight","cockcrow","morning"]
  (∀ t ∈ watches, awake t) ↔ awake "evening" ∧ awake "midnight" ∧ awake "cockcrow" ∧ awake "morning" := by
  simp

end Bible.MarkOlivet

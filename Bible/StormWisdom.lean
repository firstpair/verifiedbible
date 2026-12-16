import Bible.Catalog

namespace Bible.StormWisdom

/-! Gen.10.1 Gen.10.32 Sir.40.10 Sir.44.17 Sir.44.18 Sir.44.19 | noah shem ham japheth | How does the genealogy bear on the claim that a remnant survived?
Sirach connects the flood with wrongdoing and the remnant with Noah. Genesis speaks of children born to his sons afterward. If having children afterward requires a surviving parent, the genealogy rules out the loss of every family. -/
theorem remnant {Parent : Type} (childAfter survived : Parent → Prop)
    (line : ∃ p, childAfter p) (requiresLife : ∀ p, childAfter p → survived p) :
    ¬ ∀ p, ¬ survived p := by
  obtain ⟨p, h⟩ := line
  exact fun none => none p (requiresLife p h)

/-! Sir.44.18 Sir.44.19 Gen.9.11 | noah | Does the promise exclude every future flood?
Represent a possible later local flood with at least one survivor. Such an event satisfies the exclusion of total destruction while contradicting the stronger assertion that there can be no flood. -/
theorem covenant {Event : Type} (flood total : Event → Prop) (promise : ∀ e, flood e → ¬ total e)
    (localEvent : ∃ e, flood e) : ∃ e, flood e ∧ ¬ total e := by
  obtain ⟨e, h⟩ := localEvent
  exact ⟨e, h, promise e h⟩

/-! 2Ki.2.1 2Ki.2.11 Sir.48.9 Sir.48.13 | elijah elisha | Does the spirit passing to Eliseus identify him with the departing prophet?
Kings distinguishes the two travelers. Sirach associates the departure with Elias and the succession with Eliseus. The two catalog entries supply distinct witnesses to these roles. -/
theorem succession (taken receives : Talmud.Person → Prop) (whirlwind : taken Catalog.elijah)
    (spirit : receives Catalog.elisha) : ∃ a b, a ≠ b ∧ taken a ∧ receives b :=
  ⟨Catalog.elijah, Catalog.elisha, by decide, whirlwind, spirit⟩

/-! 2Ki.7.1 2Ki.7.2 2Ki.7.16 2Ki.7.18 2Ki.7.19 2Ki.7.20 | elisha | How can the forecast be fulfilled without the objector eating?
The floodgate objection concerns the possibility of a price. The forecast separately addresses what the speaker will experience. The two prices imply twice the volume of barley for the same payment, while seeing without eating defeats an inference from observation to participation. -/
theorem prices (flour barley : Nat) (saw ate : Prop) (fine : flour = 1) (grain : barley = 2)
    (witness : saw) (excluded : ¬ ate) : barley = 2 * flour ∧ ¬ (saw → ate) :=
  ⟨by omega, fun rule => excluded (rule witness)⟩

/-! Tob.3.22 |  | What makes the calm after a storm a reason for hope?
The prayer pairs a storm followed by calm with tears followed by joy. An eventual calm at a later time can coexist with a storm now. The analogy requires a further premise connecting the two sequences. -/
theorem calm (storm calm tears joy : Nat → Prop) (now : Nat) (rain : storm now) (grief : tears now)
    (after : ∀ t, storm t → ∃ u, t < u ∧ calm u)
    (parallel : ∀ t u, tears t → t < u → calm u → joy u) : ∃ u, now < u ∧ joy u := by
  obtain ⟨u, later, quiet⟩ := after now rain
  exact ⟨u, later, parallel now u grief later quiet⟩

/-! Job.1.15 Job.1.16 Job.1.17 Job.1.18 Job.1.19 | job | Can several messengers each say that he alone escaped?
Read the claim of uniqueness relative to the event reported. If two distinct messengers each survived and the first event had only one survivor, the reports must concern different events. -/
theorem messengers {Event Person : Type} (escaped : Event → Person → Prop) (a b : Event) (p q : Person)
    (apart : p ≠ q) (first : escaped a p) (second : escaped b q)
    (unique : ∀ x y, escaped a x → escaped a y → x = y) : a ≠ b :=
  fun same => apart (unique p q first (same.symm ▸ second))

/-! Job.3.6 | job | Does wishing a night removed from the calendar imply that it never occurred?
Let the night have occurred and let the speaker wish it excluded. His wish and the occurrence together refute a rule turning every such wish into a historical description. -/
theorem night (occurred wish : Prop) (past : occurred) (lament : wish) : ¬ (wish → ¬ occurred) :=
  fun rule => rule lament past

/-! Job.9.17 Job.36.13 Job.36.14 | job | Can the experience of a storm identify a cause of suffering?
Distinguish a speech associating wrongdoing with suffering from Job’s assertion of undeserved suffering. On Job’s own account there is at least one counterexample to inferring guilt from suffering. -/
theorem innocence (suffers guilty : Talmud.Person → Prop) (wounds : suffers Catalog.job)
    (claim : ¬ guilty Catalog.job) : ¬ ∀ p, suffers p → guilty p :=
  fun rule => claim (rule _ wounds)

/-! Job.14.19 | job | How can small repeated losses wear away a large amount?
Model the image of gradual erosion by a loss of at least one unit in each interval while material remains. If there are at least as many intervals as initial units, nothing remains. The poem gives no physical rate. -/
theorem erosion (remaining : Nat → Nat) (step : ∀ n, remaining (n + 1) ≤ remaining n - 1)
    (days : Nat) (enough : remaining 0 ≤ days) : remaining days = 0 := by
  have bound (n : Nat) : remaining n ≤ remaining 0 - n := by
    induction n with
    | zero => simp
    | succ n ih => have h := step n; omega
  have h := bound days
  omega

/-! Job.21.7 Job.21.17 Job.21.18 Job.22.16 Job.27.20 Job.27.21 | job | Does one account of ruin answer Job’s question about frequency?
The speeches give examples of sudden loss but Job also describes the wicked living long. A single early fall establishes possibility. A different long life prevents that example from establishing inevitability. -/
theorem frequency {Person : Type} (wicked early : Person → Prop) (a b : Person)
    (loss : wicked a ∧ early a) (longLife : wicked b ∧ ¬ early b) :
    (∃ p, wicked p ∧ early p) ∧ ¬ ∀ p, wicked p → early p :=
  ⟨⟨a, loss⟩, fun all => longLife.2 (all b longLife.1)⟩

/-! Job.28.4 Job.28.26 Job.28.27 Job.28.28 Sir.16.21 | job | Does a hidden course imply a lack of order?
A flood cuts off access, and the course of the storm escapes observation. Job nevertheless speaks of a law for rain. If a storm has an ordered course that is unseen, order need not imply visibility. -/
theorem hidden {Course : Type} (ordered seen : Course → Prop) (rain : Course)
    (law : ordered rain) (hidden : ¬ seen rain) : ¬ ∀ x, ordered x → seen x :=
  fun rule => hidden (rule rain law)

/-! Job.37.9 Job.38.1 Job.40.1 Psa.49.3 | job | Can a storm and an intelligible answer coincide?
Job moves from the origin of the tempest to two introductions of speech from the whirlwind. The psalm also pairs a tempest with a refusal to keep silence. Any one such address refutes a rule that tempest always means silence. -/
theorem voice {Time : Type} (storm speech : Time → Prop) (answer : ∃ t, storm t ∧ speech t) :
    ¬ ∀ t, storm t → ¬ speech t := by
  obtain ⟨t, wind, words⟩ := answer
  exact fun silent => silent t wind words

/-! 2Sa.22.5 Psa.31.6 Psa.54.9 Psa.68.3 Psa.68.16 Psa.80.8 | david | Is an appeal for rescue evidence that rescue has already occurred?
The songs distinguish distress, petition and later testimony of deliverance. Assume the plea comes before rescue. Reporting a later answer is compatible with remaining in danger when the plea was made. -/
theorem prayer (plea rescue report : Nat) (waiting : plea < rescue) (testimony : rescue ≤ report) :
    plea < report ∧ ¬ rescue ≤ plea := by
  omega

/-! Psa.28.10 Psa.92.3 Psa.92.4 Psa.148.8 |  | Does the voice of the floods imply that their power is supreme?
Use the psalm’s comparison of the Lord on high with the surges. Even if the waves rise above their previous level, the upper bound in the comparison excludes their being greatest. -/
theorem waters (before waves higher : Nat) (rise : before < waves) (comparison : waves < higher) :
    before < higher ∧ ¬ higher ≤ waves := by
  omega

/-! Psa.10.7 Psa.82.16 Wis.5.15 Wis.5.24 Sir.39.28 |  | What is being compared when a storm scatters dust or froth?
The poems picture both judgment and the transience of hope. Under the reading that this hope depends on what the storm disperses, its endurance would require the support to remain. -/
theorem judgment (support hope : Prop) (depends : hope → support) (scattered : ¬ support) : ¬ hope :=
  fun lasting => scattered (depends lasting)

/-! Pro.1.27 Pro.1.28 |  | What does the delayed appeal show about timing?
Take the warning as applying to appeals after the sudden calamity. An answered appeal within that model must precede the threshold. The converse would require a separate assurance. -/
theorem late (calamity : Nat) (heard : Nat → Prop) (warning : ∀ t, calamity ≤ t → ¬ heard t) :
    ∀ t, heard t → t < calamity :=
  fun t answer => Nat.lt_of_not_ge (fun late => warning t late answer)

/-! Sir.11.34 Sir.11.35 Sir.11.36 |  | How does the warning about the guest depend on the preceding description?
Read the final line with the preceding warning about a deceitful person. A host admitting such a guest is covered by the warning. Extending the claim to every guest would require removing that restriction. -/
theorem stranger {Guest : Type} (deceit admitted loss : Guest → Prop)
    (risk : ∀ g, deceit g ∧ admitted g → loss g) (g : Guest) (safe : ¬ loss g) :
    admitted g → ¬ deceit g :=
  fun received dishonest => safe (risk g ⟨dishonest, received⟩)

/-! Sir.32.14 |  | What does a sign that precedes a storm tell us?
Under the comparison, the lightning precedes the storm. If observation begins after the lightning but before the storm, the storm can still be ahead although the sign has passed. -/
theorem sign (flash watch storm : Nat) (early : flash < watch) (later : watch < storm) :
    2 ≤ storm - flash ∧ ¬ storm ≤ watch := by
  omega

/-! Sir.21.16 Sir.43.18 Sir.43.25 Sir.43.26 Sir.43.27 Sir.43.28 |  | Must every water image in Sirach signify disruption?
The northern storm shakes the earth. Elsewhere abundant counsel is compared to a flood and calm makes a voyage possible. A single beneficial image outside the disruptive class disproves a uniform reading. -/
theorem contrasts {Image : Type} (water disrupts helps : Image → Prop) (counsel calm : Image)
    (wisdom : water counsel ∧ ¬ disrupts counsel) (journey : water calm ∧ helps calm) :
    (¬ ∀ x, water x → disrupts x) ∧ ∃ x, water x ∧ helps x :=
  ⟨fun all => wisdom.2 (all counsel wisdom.1), calm, journey⟩

end Bible.StormWisdom

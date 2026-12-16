namespace Bible.Lamentations

/-! Lam.1.3 Lam.1.4 | jerusalem | Does reaching another land guarantee rest?
Judah has a dwelling among the nations yet finds no rest. This supplies a counterexample to the inference from having a place to dwell to having peace. The empty roads to the feast describe a further loss. -/
theorem exile (dwelling rest : Prop) (abroad : dwelling) (unsettled : ¬ rest) :
    ¬ (dwelling → rest) := by exact fun h => unsettled (h abroad)

/-! Lam.1.5 Lam.1.8 Lam.5.16 | jerusalem | Can different consequences be traced to the same confession?
The lament invokes wrongdoing in explaining the ascendency of enemies, instability and the fallen crown. Grant each explanation within the speaker’s account. The shared premise then yields all three losses without making any one loss the cause of another. -/
theorem confession (sin enemies unstable crownLost : Prop) (admission : sin)
    (a : sin → enemies) (b : sin → unstable) (c : sin → crownLost) :
    enemies ∧ unstable ∧ crownLost := by exact ⟨a admission,b admission,c admission⟩

/-! Lam.1.9 Lam.1.16 | jerusalem | Does the appeal for attention conflict with the absence of a comforter?
The speaker appeals for a witness while describing a comforter far away. A person can see the affliction without providing relief. If every witness gave relief, the absence of relief would rule out even a witness. -/
theorem comfort (Person : Type) (sees comforts : Person → Prop)
    (alone : ¬ ∃ p, comforts p) (witness : ∃ p, sees p) :
    ¬ ∀ p, sees p → comforts p := by
  obtain ⟨p,h⟩ := witness
  exact fun f => alone ⟨p,f p h⟩

/-! Lam.1.12 Lam.2.13 | jerusalem | Does the comparison with the sea answer the question about equal sorrow?
Distinguish forms of comparison. The listener is asked about another sorrow equal to this one. The second poem compares the scale of destruction to the sea. A resemblance in scale can coexist with the absence of an equal sorrow. -/
theorem sea (equalSorrow seaImage : Prop) (unique : ¬ equalSorrow) (image : seaImage) :
    ¬ (seaImage → equalSorrow) := by exact fun f => unique (f image)

/-! Lam.2.18 Lam.2.19 Lam.3.48 Lam.3.49 Lam.3.50 Lam.3.51 | jerusalem | What follows from weeping without a break until a given moment?
Chapter two calls for tears day and night. Chapter three describes a continuous stream until the Lord looks down. If it flows at every moment strictly before that point, a pause cannot be earlier. The premise says nothing about a pause at the endpoint itself. -/
theorem stream (flows : Nat → Prop) (untilTime pause : Nat)
    (continuous : ∀ t, t < untilTime → flows t) (stopped : ¬ flows pause) :
    untilTime ≤ pause := by exact Nat.le_of_not_gt fun h => stopped (continuous pause h)

/-! Lam.3.21 Lam.3.22 Lam.3.23 Lam.3.24 |  | What supports both hope and waiting?
The speaker recalls mercy renewed each morning and calls the Lord his portion. The first reflection grounds hope and the second grounds waiting. Keeping the two grounds explicit avoids assuming that waiting by itself proves hope. -/
theorem waiting (mercy portion hope wait : Prop) (remember : mercy ∧ portion)
    (a : mercy → hope) (b : portion → wait) : hope ∧ wait := by
  exact ⟨a remember.1,b remember.2⟩

/-! Lam.3.28 Lam.3.39 Lam.3.40 Lam.3.41 |  | Does sitting in silence exclude examining one’s ways?
The poem calls for quiet under the burden and later for self-examination and return. Even if silence excludes spoken complaint, that constraint alone allows inward examination. -/
theorem silence : ∃ quiet complaint examine : Prop,
    quiet ∧ (quiet → ¬ complaint) ∧ examine := by
  exact ⟨True,False,True,trivial,fun _ => id,trivial⟩

/-! Lam.3.31 Lam.3.32 Lam.3.42 |  | Is the present refusal of forgiveness necessarily permanent?
The community confesses wrongdoing and reports a refusal. The earlier reassurance speaks of mercy after rejection. Model the two moments separately. Mercy at any later moment rules out permanent refusal from the present onward. -/
theorem mercy (showsMercy : Nat → Prop) (now later : Nat) (order : now < later)
    (present : ¬ showsMercy now) (promise : showsMercy later) :
    ¬ showsMercy now ∧ ¬ (∀ t, now ≤ t → ¬ showsMercy t) := by
  exact ⟨present,fun h => h later (Nat.le_of_lt order) promise⟩

/-! Lam.4.14 Lam.4.15 | jerusalem | What does the command to depart accomplish?
The account moves from defilement to exclusion and wandering. Where the command is enforced, exclusion from one place supplies no guarantee of welcome in another. A second refusal suffices to defeat that inference. -/
theorem wandering (left welcomed : Prop) (departure : left) (refusal : ¬ welcomed) :
    ¬ (left → welcomed) := by exact fun f => refusal (f departure)

/-! Lam.5.4 Lam.5.9 | jerusalem | Is paying for water the only cost of subsistence?
The poem distinguishes payment for water and wood from the danger of getting bread. Even if the household can meet both prices, that fact alone cannot guarantee safe access to bread in the situation described. -/
theorem bread (water wood funds : Nat) (safe : Prop)
    (paid : water + wood ≤ funds) (danger : ¬ safe) :
    ¬ (water + wood ≤ funds → safe) := by exact fun f => danger (f paid)

/-! Lam.5.15 Lam.5.16 Lam.5.17 Lam.5.18 | jerusalem | How does the final lament connect the heart, the eyes and Zion?
The speakers name both sorrow of heart and dimness of sight, then point to the desolation of Zion. Under this reading the two effects follow together from the same loss. -/
theorem zion (ruin grief dim : Prop) :
    (ruin → grief ∧ dim) ↔ (ruin → grief) ∧ (ruin → dim) := by
  exact ⟨fun h => ⟨fun r => (h r).1,fun r => (h r).2⟩,fun h r => ⟨h.1 r,h.2 r⟩⟩

end Bible.Lamentations

import Bible.Catalog

namespace Bible.Lamentations

/-! Lam.1.3 Lam.1.4 | judah jerusalem | Does reaching another land bring rest to Juda or pilgrims back to Sion?
Juda dwells abroad without rest. The roads of Sion mourn because the people no longer come to the feast. Together the two observations exclude either kind of recovery as a necessary consequence of the move. -/
theorem exile (abroad rest : Talmud.Person → Prop)
    (pilgrims : Catalog.Entry → Prop)
    (moved : abroad Catalog.judah)
    (unsettled : ¬ rest Catalog.judah)
    (empty : ¬ pilgrims Catalog.jerusalem) :
    ¬ (abroad Catalog.judah → rest Catalog.judah ∨ pilgrims Catalog.jerusalem) := by
  exact fun sufficient => (sufficient moved).elim unsettled empty

/-! Lam.1.5 Lam.1.8 Lam.5.16 | jerusalem | Can the same confession account for the enemy’s success and the loss of the crown?
Apply the explanations of defeat and instability to Jerusalem and read the final confession in the city’s voice. With this identification of the speaker, the consequences follow together even though they appear in different poems. -/
theorem confession (sin enemies unstable crownLost : Catalog.Entry → Prop)
    (admission : sin Catalog.jerusalem)
    (defeat : sin Catalog.jerusalem → enemies Catalog.jerusalem)
    (stumble : sin Catalog.jerusalem → unstable Catalog.jerusalem)
    (loss : sin Catalog.jerusalem → crownLost Catalog.jerusalem) :
    ∃ city, enemies city ∧ unstable city ∧ crownLost city := by
  exact ⟨Catalog.jerusalem,defeat admission,stumble admission,loss admission⟩

/-! Lam.1.9 Lam.1.16 | jerusalem | Does the appeal for attention conflict with the absence of a comforter?
The speaker appeals for a witness while describing a comforter far away. A person can see the affliction without providing relief. If every witness gave relief, the absence of relief would rule out even a witness. -/
theorem comfort (Person : Type) (sees comforts : Person → Prop)
    (alone : ¬ ∃ p, comforts p) (witness : ∃ p, sees p) :
    ¬ ∀ p, sees p → comforts p := by
  obtain ⟨p,h⟩ := witness
  exact fun f => alone ⟨p,f p h⟩

/-! Lam.1.12 Lam.2.13 | jerusalem | Does likening Jerusalem’s destruction to the sea supply a fellow sufferer with equal sorrow?
One appeal asks passers by for an equal grief. The next gives a comparison of magnitude. On a reading that finds no equal grief, the sea comparison cannot entail that there is a companion with equal sorrow. -/
theorem sea (image : Catalog.Entry → Prop)
    (sorrow : Catalog.Entry → Nat)
    (unmatched : ∀ p, p ≠ Catalog.jerusalem → sorrow p ≠ sorrow Catalog.jerusalem)
    (sea : image Catalog.jerusalem) :
    ¬ (image Catalog.jerusalem → ∃ p, p ≠ Catalog.jerusalem ∧ sorrow p = sorrow Catalog.jerusalem) := by
  intro equalGrief
  obtain ⟨p,other,equal⟩ := equalGrief sea
  exact unmatched p other equal

/-! Lam.2.18 Lam.2.19 Lam.3.48 Lam.3.49 Lam.3.50 Lam.3.51 | jerusalem | Can a break in the torrent of tears precede the stated limit?
The appeal at the wall of Sion asks for tears by day and night. The later speaker continues until the Lord looks down. Suppose the two images refer to one unbroken interval of weeping for Jerusalem. Any observed pause then supplies an upper bound on the interval. -/
theorem stream (flows : Catalog.Entry → Nat → Prop)
    (limit pause : Nat)
    (continuous : ∀ t, t < limit → flows Catalog.jerusalem t)
    (stopped : ¬ flows Catalog.jerusalem pause) :
    limit ≤ pause ∧ ∀ t, t < limit → t < pause := by
  have bound := Nat.le_of_not_gt (fun h => stopped (continuous pause h))
  exact ⟨bound,fun _ h => Nat.lt_of_lt_of_le h bound⟩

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

/-! Lam.4.14 Lam.4.15 | gentile | Did obeying the command to depart secure a place to stay?
The defiled wanderers leave. The words among the nations deny continued residence. Treat the reported words as refusal of a place to remain. Departure from one place alone has failed to secure that residence. -/
theorem wandering (leaves : Nat → Prop)
    (welcomes : Catalog.Entry → Nat → Prop)
    (travellers : Nat)
    (departure : leaves travellers)
    (refusal : ¬ welcomes Catalog.gentile travellers) :
    ¬ ∀ group, leaves group → welcomes Catalog.gentile group := by
  exact fun rule => refusal (rule _ departure)

/-! Lam.5.4 Lam.5.9 | jerusalem | Is paying for water the only cost of subsistence?
The poem distinguishes payment for water and wood from the danger of getting bread. Even if the household can meet both prices, that fact alone cannot guarantee safe access to bread in the situation described. -/
theorem bread (water wood funds : Nat) (safe : Prop)
    (paid : water + wood ≤ funds) (danger : ¬ safe) :
    ¬ (water + wood ≤ funds → safe) := by exact fun f => danger (f paid)

/-! Lam.5.15 Lam.5.16 Lam.5.17 Lam.5.18 | jerusalem | What does the sight of foxes on Sion add to the lament over the fallen crown?
The closing lines connect dim eyes and sorrow to the desolation of Sion. Take the foxes on the mountain as the evidence of desolation. Under this reading that evidence supports both effects. -/
theorem zion (ruin foxes grief dim : Catalog.Entry → Prop)
    (trace : foxes Catalog.jerusalem)
    (evidence : ∀ p, foxes p → ruin p)
    (heart : ruin Catalog.jerusalem → grief Catalog.jerusalem)
    (eyes : ruin Catalog.jerusalem → dim Catalog.jerusalem) :
    ∃ p, foxes p ∧ grief p ∧ dim p := by
  have broken := evidence _ trace
  exact ⟨Catalog.jerusalem,trace,heart broken,eyes broken⟩

end Bible.Lamentations

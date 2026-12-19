import Bible.Catalog

namespace Bible.MarkSower

/-! Mrk.3.9 Mrk.4.1 Mrk.4.2 Mrk.4.35 Mrk.4.36 | jesus | Which role does the ship have before the evening crossing?
First the request for readiness, then teaching from a ship while the crowd remains on land. In the evening the disciples take Jesus as he is in the ship, with other vessels accompanying him. The timing ties the teaching platform to the departure. It does not require identifying that vessel with the small one first requested. -/
theorem aboard (aboard : Talmud.Person → Nat → Nat → Prop)
    (teaching leave ship : Nat)
    (classOnShore : aboard Catalog.jesus ship teaching)
    (stillThere : aboard Catalog.jesus ship leave)
    (evening : teaching < leave)
    (escorts : ∃ k, k ≠ ship ∧ 0 < k) :
    ∃ vessel, aboard Catalog.jesus vessel teaching ∧ aboard Catalog.jesus vessel leave ∧ teaching < leave ∧ ∃ k, k ≠ vessel ∧ 0 < k := by
  exact ⟨_,classOnShore,stillThere,evening,escorts⟩

/-! Mrk.4.3 Mrk.4.4 Mrk.4.5 Mrk.4.9 Mrk.4.10 Mrk.4.11 Mrk.4.12 Mrk.4.13 Mrk.4.14 Mrk.4.15 | satan | Can the call to hear be treated as a guarantee of understanding?
The twelve ask for a private explanation. The account of the way side distinguishes hearing from retention. A hearer from whose heart Satan takes the word suffices to break a general inference from hearing to retaining and understanding it. -/
theorem hearing (hears retains understands : Nat → Prop)
    (takes : Catalog.Entry → Nat → Prop)
    (road : ∃ i, hears i ∧ takes Catalog.satan i)
    (loss : ∀ i, takes Catalog.satan i → ¬ retains i) :
    ¬ ∀ i, hears i → retains i ∧ understands i := by
  grind

/-! Mrk.4.5 Mrk.4.6 Mrk.4.7 Mrk.4.16 Mrk.4.17 Mrk.4.18 Mrk.4.19 |  | How do the two failures after sprouting differ from loss at the way side?
The shallow soil permits immediate growth before trouble comes. The thorns grow alongside what was sown. The explanation distinguishes a short-lived joyful response from the later crowding out of the word by cares and desires. Both can begin with reception and end without fruit. -/
theorem failure (joy root trouble choked fruit : Prop)
    (lack : joy ∧ ¬ root)
    (scandal : ¬ root → trouble → ¬ fruit)
    (cares : choked → ¬ fruit) : (trouble ∨ choked) → joy ∧ ¬ fruit := by
  grind

/-! Mrk.4.8 Mrk.4.20 |  | Do the three yields represent equal increases from one to the next?
Both the sowing and the explanation list thirty, sixty and a hundred. The middle amount doubles the first. The next increase is larger by ten, yet the last amount is below twice the middle. The figures describe different yields per seed. -/
theorem yields (low mid high : Nat)
    (report : low = 30 ∧ mid = 60 ∧ high = 100) :
    mid = 2 * low ∧ high - mid = (mid - low) + 10 ∧ high < 2 * mid := by
  omega

/-! Mrk.4.21 Mrk.4.22 Mrk.4.23 |  | What would contradict the promised disclosure of a hidden thing?
Putting a light under a bushel frustrates its use. The following saying gives every hidden thing a time of disclosure. A witness to permanent concealment would violate that claim, whereas concealment at the time of speaking is allowed. -/
theorem lamp (hidden : Nat → Prop)
    (shown : Nat → Nat → Prop)
    (manifest : ∀ x, hidden x → ∃ t, shown x t) : ¬ ∃ x, hidden x ∧ ∀ t, ¬ shown x t := by
  grind

/-! Mrk.4.24 Mrk.4.25 |  | What is added to an equal measure in the warning about hearing?
The warning couples the measure used with a further gift. If the return is measured by the same amount with a positive addition, it is greater than that amount. The separate saying about losing what one has is outside this calculation. -/
theorem measure (used measured extra given : Nat)
    (same : measured = used)
    (alsoGiven : given = measured + extra)
    (increase : 0 < extra) : used < given ∧ given - used = extra := by
  omega

/-! Mrk.4.26 Mrk.4.27 Mrk.4.28 Mrk.4.29 |  | Can the farmer identify harvest time without knowing how growth works?
Sleeping and rising leave the process of growth unexplained to the sower. The ordered stages still put the full grain after the blade and ear. Even the earliest sickle consistent with the order must follow the blade by at least two stages. -/
theorem growth (blade ear grain sickle : Nat)
    (stages : blade < ear ∧ ear < grain)
    (ripe : grain ≤ sickle) : blade + 2 ≤ sickle ∧ ear < sickle := by
  omega

/-! Mrk.4.30 Mrk.4.31 Mrk.4.32 |  | Can the ordering at sowing determine the ordering of the grown plants?
In the comparison the mustard seed begins below its neighbours in size. Its branches eventually shelter birds. Even one herb smaller than the grown plant but larger at sowing defeats a rule that preserves the initial ranking. -/
theorem mustard (seed grown : Nat → Nat)
    (mustard herb : Nat)
    (small : seed mustard < seed herb)
    (large : grown herb < grown mustard) : ¬ ∀ i j, seed i ≤ seed j → grown i ≤ grown j := by
  intro h
  exact Nat.not_le_of_gt large (h _ _ (Nat.le_of_lt small))

/-! Mrk.4.33 Mrk.4.34 |  | Does an explanation given apart violate the description of the public teaching?
The audience hears parables as it is able. The disciples also hear explanations apart. If every public address in the passage uses a parable, an explanation given without one must fall outside that class of addresses. -/
theorem privateWord (publicWord parable explained : Nat → Prop)
    (practice : ∀ x, publicWord x → parable x)
    (apart : ∃ x, explained x ∧ ¬ parable x) : ∃ x, explained x ∧ ¬ publicWord x := by
  obtain ⟨x,h,k⟩ := apart
  exact ⟨x,h,fun p => k (practice x p)⟩

/-! Mrk.4.35 Mrk.4.36 Mrk.4.37 Mrk.4.38 | jesus | Can a boat be filling while someone sleeps in its stern?
The waves enter the vessel during the crossing. The disciples wake Jesus, asleep on a pillow in the stern. Overlapping intervals allow the danger and the sleep to be simultaneous up to the call. No observation of the other ships’ condition is required. -/
theorem stern (asleep awakes : Talmud.Person → Nat)
    (waves call : Nat)
    (stern : asleep Catalog.jesus ≤ waves)
    (alarm : waves < call)
    (wake : call ≤ awakes Catalog.jesus) :
    ∃ t, asleep Catalog.jesus ≤ t ∧ t < awakes Catalog.jesus ∧ waves ≤ t ∧ t < call := by
  exact ⟨waves,stern,Nat.lt_of_lt_of_le alarm wake,Nat.le_refl _,alarm⟩

/-! Mrk.4.38 Mrk.4.39 Mrk.4.40 | jesus | Which fear occurs after the calm?
The question about perishing precedes the rebuke of wind and sea. After the calm comes Jesus’ question about fear and faith, followed by the companions’ question of identity. Thus the last fear cannot be dated solely to the storm. The Douay verse contains both questions at the end. -/
theorem fear (rebuke asks : Talmud.Person → Nat)
    (alarm calm awe : Nat)
    (first : alarm < rebuke Catalog.jesus)
    (response : rebuke Catalog.jesus ≤ calm)
    (last : calm ≤ asks Catalog.jesus ∧ asks Catalog.jesus < awe) :
    alarm < calm ∧ calm < awe ∧ alarm + 2 ≤ awe := by
  grind

end Bible.MarkSower

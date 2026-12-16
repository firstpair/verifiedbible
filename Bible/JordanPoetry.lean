
namespace Bible.JordanPoetry

/-! Job.40.18 | jordan | Does confidence establish what the creature can swallow?
A river already drunk and a confident expectation about Jordan are different claims. A possible case of misplaced confidence refutes the general inference from trust to truth. -/
theorem confidence (trust : Prop → Prop) (mistaken : ∃ p, trust p ∧ ¬ p) : ¬ ∀ p, trust p → p := by
  obtain ⟨p, h, n⟩ := mistaken
  exact fun rule => n (rule p h)

/-! Psa.41.7 | jordan | Can trouble and remembrance coexist?
The speaker makes distress a reason to remember God from the Jordan. Taking the resolution as a response rules out a claim that distress always prevents this response. -/
theorem remembrance (trouble remember : Prop) (lament : trouble) (response : trouble → remember) : ¬ (trouble → ¬ remember) :=
  fun bar => bar lament (response lament)

/-! Psa.113.3 Psa.113.5 Psa.113.7 | jordan | What does the question about the two waters presuppose?
The poem has already affirmed both movements. If the presence named in the answer explains both, it supplies a common explanation for the paired question. -/
theorem question {Cause : Type} (sea river : Cause → Prop) (presence : Cause) (fled : sea presence) (turned : river presence) : ¬ ∀ c, sea c → ¬ river c :=
  fun split => split presence fled turned

/-! Sir.24.36 | jordan | What do the two river comparisons share?
Represent each comparison by a lower bound for abundance. If understanding meets both bounds, it meets the larger one, without ranking the rivers themselves. -/
theorem harvest (wisdom euphrates harvest : Nat) (a : euphrates ≤ wisdom) (b : harvest ≤ wisdom) : max euphrates harvest ≤ wisdom := by
  omega

/-! Jer.12.5 | jordan | How does weariness with footmen bear on the harder comparison?
Assume unchanged endurance and a greater demand, as in the paired challenge of peaceful land and swelling Jordan. Failure at the lower threshold excludes success at the higher one. -/
theorem horses (endurance foot horse : Nat) (weary : endurance < foot) (harder : foot < horse) : ¬ horse ≤ endurance := by
  omega

/-! Jer.49.19 Jer.50.44 | jordan | Can the lion image by itself identify the oracle?
The image recurs in distinct oracles. If both use it, there cannot be a unique oracle identifiable by that feature alone. -/
theorem lion {Oracle : Type} (image : Oracle → Prop) (a b : Oracle) (apart : a ≠ b) (ha : image a) (hb : image b) : ¬ ∃ x, ∀ y, image y ↔ y = x := by
  rintro ⟨x, rule⟩
  exact apart (((rule a).mp ha).trans ((rule b).mp hb).symm)

/-! Zec.11.3 | jordan | Why does the poem pair two cries?
Read the losses as sufficient occasions for the corresponding cries. Under that reading, silence from either group would exclude the joint description of loss. -/
theorem lament (glory pride howl roar : Prop) (shepherd : glory → howl) (lion : pride → roar) (silent : ¬ howl ∨ ¬ roar) : ¬ (glory ∧ pride) :=
  fun losses => silent.elim (fun n => n (shepherd losses.1)) (fun n => n (lion losses.2))

/-! 1Ma.5.24 1Ma.5.52 | jordan machabeus jonathan-apphus | How far apart are the two crossings in the account?
Counting elapsed journey days, place the later crossing after the three days in the desert. This gives a lower bound without assigning a duration to the intervening events. -/
theorem interval (outward desertEnd later : Nat) (journey : desertEnd = outward + 3) (order : desertEnd ≤ later) : 3 ≤ later - outward := by
  omega

/-! 1Ma.9.34 1Ma.9.42 1Ma.9.43 | jordan jonathan-apphus | Do two Sabbath notices require a single date?
The narrative separates the notices by a return to the bank. If the dates are distinct and share the same weekday, at least a week separates them. The text gives no exact interval. -/
theorem sabbath (a b : Nat) (ordered : a < b) (weekday : a % 7 = b % 7) : a + 7 ≤ b := by
  omega

/-! 1Ma.9.45 1Ma.9.48 | jordan jonathan-apphus | How can the description of the banks stand beside the later crossing?
The report about turning aside and the account of swimming concern different actions. Together they refute a reading that equates absence of a side path with impossibility of crossing. -/
theorem riverbank (sidePath crossing : Prop) (banks : ¬ sidePath) (swam : crossing) : ¬ (¬ sidePath → ¬ crossing) :=
  fun rule => rule banks swam

end Bible.JordanPoetry

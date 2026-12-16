
namespace Bible.Nile

/-! Gen.41.1 Gen.41.2 Gen.41.3 Gen.41.4 Gen.41.17 Gen.41.18 Gen.41.19 Gen.41.20 Gen.41.21 Gen.41.25 Gen.41.26 Gen.41.27 Gen.41.29 Gen.41.30 Gen.41.32 | nile pharaoh-h6547h joseph | Do the cattle and the ears of grain predict twenty-eight years?
Joseph calls the two dreams one. Both signs refer to the same seven years of abundance and seven of famine. Counting the two displays separately would double the interval. -/
theorem twoDreams (good lean : Nat) (hg : good = 7) (hl : lean = 7) :
    good + lean = 14 ∧ good + lean < 2 * (good + lean) := by
  omega

/-! Gen.41.34 Gen.41.35 Gen.41.36 Gen.41.47 Gen.41.48 Gen.41.53 Gen.41.54 Gen.41.56 | nile joseph | When would the fifth set aside each year cover the famine?
Assume a constant annual surplus-year harvest, no storage losses and the same annual draw throughout the famine. The model rounds the fifth down to whole units. It gives a threshold without assuming that the narrative specifies the actual draw. -/
theorem store (harvest draw : Nat) :
    7 * draw ≤ 7 * (harvest / 5) ↔ 5 * draw ≤ harvest := by
  omega

/-! Exo.4.8 Exo.4.9 | nile moses | Is failure of the first sign alone enough to call for water from the river?
The second sign leaves another opportunity to listen. The final instruction requires rejection of both signs and refusal to hear Moses. -/
theorem thirdSign (first second hears : Prop) (h : second ∨ hears) :
    ¬ (¬ first ∧ ¬ second ∧ ¬ hears) := by
  rintro ⟨_, hs, hh⟩
  exact h.elim hs hh

/-! Exo.7.17 Exo.7.18 Exo.7.19 Exo.7.20 Exo.7.21 Exo.7.24 | nile moses aaron | Why dig beside the river if the water is still there?
Water present in the channel and water fit for drinking are separate conditions. The account gives the failure of the latter as the reason for digging. It does not report the success of each new hole. -/
theorem drink (present drinkable : Prop) (h : ¬ drinkable) :
    ¬ (present ∧ drinkable) := by
  exact fun both => h both.2

/-! Exo.7.20 Exo.7.21 Exo.7.22 Exo.7.23 Exo.7.24 Exo.7.25 | nile pharaoh | Does repeating the sign show that the water has been restored?
The magicians perform a similar sign while the people still have to dig. This pair of observations supplies a counterexample to the proposed implication. The subsequent seven-day marker gives no separate date for successful restoration. -/
theorem imitation (repeated restored : Prop) (hr : repeated) (hd : ¬ restored) :
    ¬ (repeated → restored) := by
  exact fun reverse => hd (reverse hr)

/-! Exo.8.3 Exo.8.5 Exo.8.9 Exo.8.10 Exo.8.11 Exo.8.12 Exo.8.13 | nile moses aaron pharaoh | Does relief require the frogs to disappear from the river?
Moses promises removal from homes and people with an explicit exception for the river. The surviving river population rules out total disappearance even when the request is granted. -/
theorem frogs (houses people channel : Bool) (hh : houses = false)
    (hp : people = false) (hc : channel = true) :
    (houses || people) = false ∧ (houses || people || channel) = true := by
  simp [hh, hp, hc]

/-! Exo.7.20 Exo.17.5 Exo.17.6 | nile moses | Does reusing the rod imply the same result at the rock?
The later instruction identifies the rod by the earlier blow. Compare the effects on drinking water at the two sites. Different effects are compatible with identity of the instrument. -/
theorem staff {Rod : Type} (riverRod rockRod : Rod) (same : riverRod = rockRod)
    (river rock : Rod → Bool) (r : river riverRod = false) (k : rock rockRod = true) :
    river riverRod ≠ rock riverRod := by
  rw [r, same, k]; decide

/-! 1Ch.13.4 1Ch.13.5 1Ch.13.6 | nile david | Is the starting boundary of the assembly also the destination of the journey?
The summons gives a span from Sihor to Emath. The next verse names a third location for fetching the ark. Merely listing the endpoints does not put that third site among them. -/
theorem assembly {Place : Type} (sihor emath destination : Place)
    (a : destination ≠ sihor) (b : destination ≠ emath) :
    destination ∉ [sihor, emath] := by
  simp [a, b]

/-! Isa.19.6 Isa.19.7 Isa.19.8 | nile isaiah | What connects the losses of the planters and the fishermen?
Model a shared dependency on the channel. Each occupation needs the water. Neither needs to cause the failure of the other for both losses to follow. -/
theorem riverWork (channel crops fishing : Prop) (hc : crops → channel)
    (hf : fishing → channel) (dry : ¬ channel) : ¬ crops ∧ ¬ fishing := by
  exact ⟨fun c => dry (hc c), fun f => dry (hf f)⟩

/-! Ezk.29.3 Ezk.29.9 Ezk.30.12 | nile hophra ezekiel | What part of Pharaoh’s boast does the drying of the channels challenge?
Take the strong reading that control guarantees a flowing river. The predicted drying contradicts that guarantee. A bare claim of possession would require a different premise. -/
theorem boast (controls flows : Prop) (guarantee : controls → flows) (dry : ¬ flows) :
    ¬ controls := by
  exact fun claim => dry (guarantee claim)

/-! Amo.8.8 Amo.9.5 | nile amos | Can the two movements in the river comparison cancel each other?
Both images describe rising and sinking. In a model with equal movements the ending level returns to its origin while the intervening rise remains real. -/
theorem motion (base rise : Nat) (h : 0 < rise) :
    base < base + rise ∧ base + rise - rise = base := by
  omega

/-! Nam.3.8 Nam.3.9 Nam.3.10 | nile nahum-h5151 | Does a ring of water guarantee safety from captivity?
Nahum appeals to a city with rivers and allies that nevertheless went into captivity. That example refutes a universal guarantee even with both advantages. -/
theorem defence {City : Type} (water allies captive : City → Prop) (city : City)
    (w : water city) (a : allies city) (c : captive city) :
    ¬ (∀ x, water x → allies x → ¬ captive x) := by
  exact fun rule => rule city w a c

/-! Zec.10.10 Zec.10.11 Zec.10.12 | nile zechariah-h2148v | What does removing the sea and river obstacles establish?
The return passage names both waters. In the restricted model clearing both removes either as an obstruction. The model leaves other obstacles and the separate promise of strength open. -/
theorem passage (sea river : Prop) : (¬ sea ∧ ¬ river) ↔ ¬ (sea ∨ river) := by
  exact ⟨fun h x => x.elim h.1 h.2, fun h => ⟨fun s => h (.inl s), fun r => h (.inr r)⟩⟩

end Bible.Nile

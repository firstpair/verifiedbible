namespace Bible.WellsOfWisdom

/-! Pro.6.10 Pro.6.11 |  | What does the fountain image add to the warning about sleep?
The Douay text follows the warning with a condition about diligence. If diligence brings both a harvest and relief from want, continued want rules out the full condition. The proof does not infer diligence from prosperity. -/
theorem harvest (diligent plenty want : Prop) (promise : diligent → plenty ∧ ¬ want)
    (need : want) : ¬ diligent := fun work => (promise work).2 need

/-! Pro.8.24 Pro.8.26 Pro.8.28 Pro.8.29 |  | Where does Wisdom stand relative to the fountains and the boundaries of the sea?
Read the speaker as present before the springs, and the springs as established by the time the sea is bounded. The first precedence is strict, so the speaker also precedes the bounding of the sea. -/
theorem beginnings (wisdom springs bounds : Nat) (before : wisdom < springs)
    (established : springs ≤ bounds) : wisdom < bounds := Nat.lt_of_lt_of_le before established

/-! Pro.9.17 Pro.9.18 |  | Can the promise of sweeter water establish the guests’ safety?
Folly speaks of the attraction of stolen water and hidden bread. The narrator then describes the danger. Even granting the attraction, that combination rules out a general inference from sweetness to safety. -/
theorem stolen (sweet safe : Prop) (appeal : sweet) (danger : ¬ safe) :
    ¬ (sweet → safe) := fun h => danger (h appeal)

/-! Pro.13.14 Pro.14.27 Pro.16.22 |  | Does a shared fountain image make three sayings interchangeable?
Instruction, reverence and understanding each receive the image of a fountain of life. Only the first two of these lines end by describing escape from death. A selection by that ending is therefore narrower than a selection by the image. -/
theorem fountains :
    let lines := [("instruction",true),("reverence",true),("understanding",false)]
    (lines.filter Prod.snd).map Prod.fst = ["instruction","reverence"] ∧
    (lines.filter Prod.snd).length < lines.length := by decide

/-! Pro.18.4 Pro.20.5 |  | How can counsel be both deep and accessible?
The first proverb compares speech with deep water. The second supplies a person able to draw counsel out. If that person succeeds, depth alone cannot make the counsel inaccessible to everyone. -/
theorem counsel {Person : Type} (draw : Person → Prop) (wise : Person) (deep : Prop)
    (depth : deep) (skill : deep → draw wise) : ¬ (∀ p, ¬ draw p) :=
  fun inaccessible => inaccessible wise (skill depth)

/-! Pro.21.1 |  | What part of a divided stream carries the comparison?
The image concerns the ability to direct a flow. If each chosen destination can be reached by a setting of the channel, two distinct destinations require distinguishable settings. -/
theorem channel {Setting Place : Type} (flow : Setting → Place)
    (direct : ∀ p, ∃ s, flow s = p) (a b : Place) (apart : a ≠ b) :
    ∃ x y, flow x = a ∧ flow y = b ∧ x ≠ y := by
  obtain ⟨x,h⟩ := direct a
  obtain ⟨y,k⟩ := direct b
  exact ⟨x,y,h,k,fun same => apart (h.symm.trans ((congrArg flow same).trans k))⟩

/-! Pro.25.25 Pro.25.26 |  | Do the two neighboring water sayings have the same force?
Cold water and good news refresh. A troubled fountain and a compromised witness provide the next comparison. If one source refreshes and the other fails that test, their shared description as water does not identify them. -/
theorem sources {Source : Type} (refresh : Source → Prop) (cold troubled : Source)
    (relief : refresh cold) (failure : ¬ refresh troubled) : cold ≠ troubled :=
  fun same => failure (same ▸ relief)

/-! Pro.30.4 |  | What would a single answer to the series of questions require?
To name one person who holds the wind and binds the waters is stronger than naming a different person for each. Disjoint answers can satisfy the two separate questions without supplying a common answer. -/
theorem questions {Person : Type} (wind water : Person → Prop)
    (one : ∃ p, wind p) (other : ∃ p, water p) (apart : ∀ p, wind p → ¬ water p) :
    ((∃ p, wind p) ∧ (∃ p, water p)) ∧ ¬ (∃ p, wind p ∧ water p) := by
  refine ⟨⟨one,other⟩,?_⟩
  rintro ⟨p,w,d⟩
  exact apart p w d

/-! Pro.30.16 Pro.30.17 |  | Do the ravens of the brook supply another item in the list?
The earth unsatisfied with water occurs in a list that ends with fire. The ravens appear in the following warning. Counting the four items in the first line excludes the birds from the list. -/
theorem enough :
    let things := ["grave","womb","earth","fire"]
    things.length = 4 ∧ things[2]? = some "earth" ∧ "ravens" ∉ things := by decide

/-! Pro.31.10 Pro.31.11 Pro.31.14 |  | How does the merchant ship image relate to the opening question about worth?
The acrostic describes a household supplied from afar. In the comparison, obtaining bread at a distance and bringing it home connects two locations. The origin differs from the destination whenever their distance is positive. -/
theorem ship {Place : Type} (distance : Place → Place → Nat)
    (same : ∀ p, distance p p = 0) (port home : Place)
    (afar : 0 < distance port home) : port ≠ home := by
  rintro rfl
  rw [same] at afar
  omega

/-! Ecc.1.7 |  | Can rivers keep flowing into the sea without filling it?
The text describes return and renewed flow. Under a balance model with equal inflow and return in every period, the sea’s initial amount is preserved through any finite number of periods. This is one reading of the cycle. -/
theorem rivers (level inflow outflow : Nat → Nat)
    (balance : ∀ t, level (t+1) + outflow t = level t + inflow t)
    (returning : ∀ t, outflow t = inflow t) (n : Nat) : level n = level 0 := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have eq := balance t
    rw [returning t] at eq
    exact (Nat.add_right_cancel eq).trans ih

/-! Ecc.2.6 |  | How do the ponds serve the young trees?
The ponds are a means to the end of watering the grove. If all planted trees rely on the ponds and every dependent tree is supplied, each planted tree has a water supply. Both links in that inference are explicit assumptions. -/
theorem ponds {Tree : Type} (planted dependent supplied : Tree → Prop)
    (route : ∀ x, planted x → dependent x) (works : ∀ x, dependent x → supplied x) :
    ∀ x, planted x → supplied x := fun x h => works x (route x h)

/-! Ecc.11.1 Ecc.11.2 |  | What can giving several portions accomplish when the future is uncertain?
The image of bread on moving water is followed by a recommendation to divide portions. In a model where at most one recipient is affected, two different recipients cannot both lose their portions. The scope of that risk assumption matters. -/
theorem portions {Person : Type} (lost : Person → Prop)
    (limited : ∀ a b, lost a → lost b → a = b) (a b : Person) (two : a ≠ b) :
    ¬ (lost a ∧ lost b) := fun h => two (limited a b h.1 h.2)

/-! Ecc.12.6 |  | Why can either break interrupt drawing water?
Read the pitcher and wheel as parts of one working system. If drawing requires an intact vessel and a functioning wheel, a failure of either part prevents drawing with that system. -/
theorem wheel (draw vessel wheelWorks : Prop) (needs : draw → vessel ∧ wheelWorks)
    (failure : ¬ vessel ∨ ¬ wheelWorks) : ¬ draw :=
  fun h => failure.elim (fun broken => broken (needs h).1) (fun broken => broken (needs h).2)

/-! Sng.4.12 Sng.4.15 |  | Can an enclosed fountain still be a flowing spring?
Enclosure concerns who has access. Flow concerns the water itself. A model with a flowing spring and access reserved for one of two people satisfies both images at once. -/
theorem spring :
    ∃ flows : Prop, ∃ admitted : Bool → Prop, flows ∧ admitted true ∧ ¬ admitted false :=
  ⟨True,fun x => x = true,True.intro,rfl,by decide⟩

/-! Sng.5.12 |  | What is the difference between comparing eyes to doves and locating doves by water?
A property of the scene cannot automatically be transferred through resemblance. If the doves are by the brook but the eyes are elsewhere, resemblance alone is insufficient for that inference. -/
theorem doves {Object : Type} (near : Object → Prop) (like : Object → Object → Prop)
    (eyes birds : Object) (image : like eyes birds) (brook : near birds) (away : ¬ near eyes) :
    ¬ (∀ a b, like a b → near b → near a) := fun h => away (h eyes birds image brook)

end Bible.WellsOfWisdom

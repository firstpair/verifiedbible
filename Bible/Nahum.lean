namespace Bible.Nahum

/-! Nam.1.1 Nam.1.2 Nam.1.3 | nahum-h5151 nineveh | Does patience rule out a later reckoning?
The opening of the oracle against Nineveh joins slowness to anger with a refusal to leave guilt unaddressed. A later reckoning is compatible with restraint now, provided the two occasions differ. -/
theorem delay (reckoning : Nat → Prop) (now later : Nat)
    (wait : ¬ reckoning now) (answer : reckoning later) :
    now ≠ later ∧ ¬ ∀ t, ¬ reckoning t :=
  ⟨fun h => wait (h.symm ▸ answer), fun never => never later answer⟩

/-! Nam.1.4 Nam.1.5 Nam.1.6 | nahum-h5151 | How do sea, rivers and mountains prepare the question about standing firm?
The description moves from dried waters to shaking mountains. To extend the picture to a hearer one needs a comparison of endurance. Assume the hearer can bear at most what the mountains can bear. A force exceeding their limit exceeds the hearer’s too. -/
theorem mountains (hearer mountain force : Nat) (comparison : hearer ≤ mountain)
    (shaken : mountain < force) : hearer < force :=
  Nat.lt_of_le_of_lt comparison shaken

/-! Nam.1.7 Nam.1.8 | nahum-h5151 nineveh | Does the flood erase the distinction between refuge and judgment?
Nahum speaks of those who trust and of enemies. If protection and destruction exclude one another on this occasion, the two descriptions cannot apply to the same person on that occasion. -/
theorem flood {Person : Type} (trust enemy safe : Person → Prop)
    (refuge : ∀ p, trust p → safe p) (endOfFoes : ∀ p, enemy p → ¬ safe p) :
    ∀ p, trust p → ¬ enemy p :=
  fun p h e => endOfFoes p e (refuge p h)

/-! Nam.1.9 Nam.1.10 Nam.1.11 | nahum-h5151 nineveh | Why does the image of dry stubble answer those making plans?
The oracle describes evil counsel and a complete end. If another attempt by the same plotters requires some capacity to remain, the announced end excludes that second attempt. -/
theorem again (capacity attempt : Prop) (needs : attempt → capacity)
    (consumed : ¬ capacity) : ¬ attempt :=
  fun h => consumed (needs h)

/-! Nam.1.12 Nam.1.13 Nam.1.14 Nam.1.15 | nahum-h5151 | How does release give the messenger good news?
The rod and bonds are broken. The message to Judah invites the resumption of festivals and the payment of vows. Treat freedom from the oppressor as enabling both acts. Their actual performance is still requested. -/
theorem festivals (free canGather canPay : Prop) (release : free)
    (gather : free → canGather) (pay : free → canPay) : canGather ∧ canPay :=
  ⟨gather release, pay release⟩

/-! Nam.2.1 Nam.2.2 Nam.2.3 Nam.2.4 Nam.2.5 | nahum-h5151 nineveh | Does summoning people guarantee an orderly response?
The warning to watch the road is followed by crowded streets and those who stumble when summoned. One such person defeats an inference from a summons alone to an unhindered arrival. -/
theorem summons {Person : Type} (called stumbled : Person → Prop) (p : Person)
    (muster : called p) (fall : stumbled p) : ¬ ∀ x, called x → ¬ stumbled x :=
  fun rule => rule p muster fall

/-! Nam.2.6 Nam.2.7 Nam.2.8 | nahum-h5151 nineveh | What does the image of a pool leave undecided about the river gates?
The narrative reports opened gates and fleeing people. Reading the pool as an image or as a physical description can leave both reports unchanged. Two such readings show why those reports alone cannot decide between them. -/
theorem pool {Reading : Type} (opened fled literal : Reading → Prop) (a b : Reading)
    (first : opened a ∧ fled a ∧ literal a) (second : opened b ∧ fled b ∧ ¬ literal b) :
    ¬ (∀ r, opened r → fled r → literal r) ∧ ¬ (∀ r, opened r → fled r → ¬ literal r) :=
  ⟨fun all => second.2.2 (all b second.1 second.2.1),
    fun none => none a first.1 first.2.1 first.2.2⟩

/-! Nam.2.9 Nam.2.10 Nam.2.11 Nam.2.12 Nam.2.13 | nahum-h5151 nineveh | How does the lion’s den reverse the call to take spoil?
The lion once filled its den with prey. The city’s silver and gold now become spoil for others. If the two images refer to Nineveh at different times, the role of plunderer gives no permanent immunity to loss. -/
theorem den (gains loses : Nat → Prop) (a b : Nat) (earlier : a < b)
    (prey : gains a) (spoiled : loses b) : ¬ ∀ x y, x < y → gains x → ¬ loses y :=
  fun rule => rule a b earlier prey spoiled

/-! Nam.3.1 Nam.3.2 Nam.3.3 Nam.3.4 Nam.3.5 Nam.3.6 Nam.3.7 | nahum-h5151 nineveh | Does seeing the disgraced city imply giving comfort?
The accusation of violence leads to a scene of public disgrace. Witnesses withdraw and the speaker asks where comforters can be found. If withdrawal excludes comfort from those witnesses, any comforter must come from outside their number. -/
theorem witnesses {Person : Type} (sees flees comforts : Person → Prop)
    (turn : ∀ p, sees p → flees p) (leave : ∀ p, flees p → ¬ comforts p) :
    ∀ p, comforts p → ¬ sees p :=
  fun p help sight => leave p (turn p sight) help

/-! Nam.3.8 Nam.3.9 Nam.3.10 Nam.3.11 | nahum-h5151 nineveh | What does the fall of the city surrounded by water establish about Nineveh?
The comparison city had water and allies yet went into captivity. That defeats a universal guarantee. To apply its fate to Nineveh the question also invites a premise that a city no better placed shares the same vulnerability. -/
theorem waters {City : Type} (water allies fell vulnerable : City → Prop) (a n : City)
    (rivers : water a) (support : allies a) (captivity : fell a)
    (comparison : fell a → vulnerable n) :
    ¬ (∀ c, water c → allies c → ¬ fell c) ∧ vulnerable n :=
  ⟨fun rule => rule a rivers support captivity, comparison captivity⟩

/-! Nam.3.12 Nam.3.13 Nam.3.14 Nam.3.15 | nahum-h5151 nineveh | Can an instruction to draw water by itself prove the city will endure?
The image of falling figs and the warning of destruction surround commands to prepare. Even assuming the work was completed, the foretold loss would contradict a guarantee of survival from completed work. -/
theorem preparation (done survives : Prop) (loss : ¬ survives) :
    (done → survives) ↔ ¬ done :=
  ⟨fun rule h => loss (rule h), fun absent h => (absent h).elim⟩

/-! Nam.3.16 Nam.3.17 Nam.3.18 Nam.3.19 | nahum-h5151 nineveh assyria | Why can the merchants’ great number coexist with an empty gathering place?
The locusts multiply and then depart. The people scatter and no one gathers them. Under the locust comparison, counting those who were present gives no positive lower bound on those remaining. -/
theorem swarm (initial departed : Nat) (all : departed = initial) :
    initial - departed = 0 := by
  omega

/-! Jon.3.10 Jon.4.11 Nam.1.1 Nam.3.7 Nam.3.19 | jonah nahum-h5151 nineveh | Does sparing Nineveh once entail permanent immunity?
Jonah records a reprieve when the city turns back. Nahum depicts its ruin. Index the reports by occasion. If both describe the same city and both outcomes hold, the occasions must differ. The logic alone gives no calendar dates or order. -/
theorem nineveh (ruin : Nat → Prop) (reprieve judgment : Nat)
    (mercy : ¬ ruin reprieve) (fall : ruin judgment) :
    reprieve ≠ judgment ∧ ¬ (¬ ruin reprieve → ∀ t, ¬ ruin t) :=
  ⟨fun h => mercy (h.symm ▸ fall), fun immunity => immunity mercy judgment fall⟩
end Bible.Nahum

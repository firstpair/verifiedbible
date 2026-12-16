namespace Bible.NightVisions

/-! Zec.1.1 Zec.1.2 Zec.1.3 Zec.1.4 Zec.1.5 Zec.1.6 | zechariah-h2148v darius | Can the warning outlast the prophets who gave it?
The fathers and prophets pass away, yet the fathers acknowledge that the words caught up with them. An enduring warning with a departed speaker defeats a rule that words bind only while their speaker remains. -/
theorem words {Message : Type} (binds speakerPresent : Message → Prop)
    (m : Message) (fulfilled : binds m) (gone : ¬ speakerPresent m) :
    ¬ ∀ x, binds x → speakerPresent x :=
  fun rule => gone (rule m fulfilled)

/-! Zec.1.1 Zec.1.7 | zechariah-h2148v darius | How far apart are the opening message and the night vision?
Both notices fall in Darius’s second year. The eighth to the eleventh month gives three steps in month numbering. Only the second notice supplies a day, so the interval in days is left open. -/
theorem months (first night : Nat) (a : first = 8) (b : night = 11) :
    night - first = 3 ∧ night - first + 1 = 4 := by
  omega

/-! Zec.1.7 Zec.1.8 Zec.1.9 Zec.1.10 Zec.1.11 Zec.1.12 | zechariah-h2148v jerusalem | Why can a report of rest prompt a plea for mercy?
The riders report quiet throughout the earth. The angel asks how long Jerusalem must wait. Calm in the surrounding world and incomplete restoration in one city can both hold. The plea exposes the missing step between quiet and restoration. -/
theorem riders (quiet restored : Prop) (report : quiet) (waiting : ¬ restored) :
    ¬ (quiet → restored) :=
  fun sufficient => waiting (sufficient report)

/-! Zec.1.13 Zec.1.14 Zec.1.15 Zec.1.16 Zec.1.17 | zechariah-h2148v jerusalem | How can an agent of displeasure itself be blamed?
The nations went beyond the harm intended. In a model with a limited allowance, subtracting that allowance leaves a positive excess exactly when the actual harm exceeded it. -/
theorem excess (harm limit : Nat) : 0 < harm - limit ↔ limit < harm := by
  omega

/-! Zec.1.18 Zec.1.19 Zec.1.20 Zec.1.21 | zechariah-h2148v jerusalem | Do four smiths and four horns specify which smith answers which horn?
The vision gives equal counts and a shared task. On four positions, both the original order and the reverse order pair all positions without repetition. The count alone cannot select a pairing. -/
theorem smiths :
    ∃ f g : Fin 4 → Fin 4, (∀ i, f (f i) = i) ∧ (∀ i, g (g i) = i) ∧ f ≠ g := by
  refine ⟨id, fun i => ⟨3-i.val, by omega⟩, fun _ => rfl, ?_, ?_⟩
  · intro i
    apply Fin.ext
    simp
    omega
  · intro h
    have bad := congrFun h 0
    revert bad
    decide

/-! Zec.2.1 Zec.2.2 Zec.2.3 Zec.2.4 Zec.2.5 | zechariah-h2148v jerusalem | What can a measuring line miss about Jerusalem?
The city is to overflow ordinary bounds and receive protection described as a wall of fire. If a proposed enclosure holds fewer inhabitants than promised, at least one inhabitant falls outside its capacity. -/
theorem line (capacity inhabitants : Nat) (growth : capacity < inhabitants) :
    ∃ outside, 0 < outside ∧ capacity + outside = inhabitants :=
  ⟨inhabitants - capacity, by omega, by omega⟩

/-! Zec.2.6 Zec.2.7 Zec.2.8 Zec.2.9 | zechariah-h2148v jerusalem | How does the reversal of plunder affect those in exile?
The call to flee addresses people scattered to the winds. Under the announced reversal the former plunderer becomes spoil for those once subject to it. If nobody plunders itself in this comparison, the two parties must be distinct. -/
theorem reversal {Nation : Type} (takes : Nation → Nation → Prop) (a b : Nation)
    (first : takes a b) (turn : takes a b → takes b a) (distinct : ¬ takes a a) :
    takes b a ∧ a ≠ b :=
  ⟨turn first, fun same => distinct (same.symm ▸ first)⟩

/-! Zec.2.10 Zec.2.11 Zec.2.12 Zec.2.13 | zechariah-h2148v jerusalem | Does choosing Jerusalem exclude the joining of other nations?
The message names a chosen city and also promises that many nations will join. At least one participant from outside the city is enough to disprove an exclusion based on residence. -/
theorem join {Person : Type} (resident joined : Person → Prop)
    (visitor : ∃ p, ¬ resident p ∧ joined p) : ¬ ∀ p, joined p → resident p := by
  obtain ⟨p,away,included⟩ := visitor
  exact fun rule => away (rule p included)

/-! Zec.3.1 Zec.3.2 Zec.3.3 Zec.3.4 Zec.3.5 | zechariah-h2148v joshua-h3091j jerusalem | Does the accusation settle Joshua’s final standing?
The high priest is accused in stained clothing, then receives clean clothing as his guilt is removed. Mark standing before and after separately. The new state rules out any inference that the accusation fixes his condition forever. -/
theorem garments (guilty : Nat → Prop) (a b : Nat) (earlier : a < b)
    (stain : guilty a) (removed : ¬ guilty b) : ¬ ∀ t u, t < u → guilty t → guilty u :=
  fun rule => removed (rule a b earlier stain)

/-! Zec.3.6 Zec.3.7 | zechariah-h2148v joshua-h3091j | If a promised office is missing, which condition failed?
The charge joins walking in the ways and keeping the trust. Under the stated promise, failure to receive either responsibility excludes fulfillment of both conditions together. It does not identify which failed. -/
theorem charge (walk keep judge guard : Prop)
    (promise : walk ∧ keep → judge ∧ guard) (gap : ¬ judge ∨ ¬ guard) :
    ¬ (walk ∧ keep) := by
  intro both
  obtain ⟨j,g⟩ := promise both
  exact gap.elim (fun h => h j) (fun h => h g)

/-! Zec.3.8 Zec.3.9 Zec.3.10 | zechariah-h2148v joshua-h3091j | Does the single day of removal imply that only one person benefits?
The sign of the stone precedes a promise for the land in one day and an invitation to neighbors. A common day can serve distinct beneficiaries. Count days separately from people. -/
theorem oneDay {Person : Type} (day : Person → Nat) (a b : Person)
    (neighbors : a ≠ b) (same : day a = day b) :
    ¬ ∀ p q, day p = day q → p = q :=
  fun rule => neighbors (rule a b same)

/-! Zec.4.1 Zec.4.2 Zec.4.3 Zec.4.4 Zec.4.5 Zec.4.6 | zechariah-h2148v zerubbabel | Does seeing the lampstand settle its meaning?
The prophet can report the lights, funnels and trees, yet asks for an explanation. The case distinguishes being able to describe the vision from already knowing its message to Zerubbabel. -/
theorem lamp (describes knows : Prop) (account : describes) (question : ¬ knows) :
    ¬ (describes → knows) :=
  fun rule => question (rule account)

/-! Zec.4.7 Zec.4.8 Zec.4.9 Zec.4.10 | zechariah-h2148v zerubbabel | What connects the foundation and the finishing stone?
The same hands are named at the beginning and the completion. If the founder and finisher are each identified as Zerubbabel, attributing the two stages to different people is inconsistent. -/
theorem stone {Person : Type} (founder finisher z : Person)
    (start : founder = z) (finish : finisher = z) : founder = finisher :=
  start.trans finish.symm

/-! Zec.4.11 Zec.4.12 Zec.4.13 Zec.4.14 | zechariah-h2148v | Can the two branches feeding oil be counted as two additional trees?
The questions move from two trees to two branches. Under the reading that the branches belong to those trees, each owner is one of the original pair. The change in what is being counted adds no third owner. -/
theorem branches {Tree Branch : Type} (owner : Branch → Tree) (a b : Branch) (x y : Tree)
    (left : owner a = x) (right : owner b = y) :
    ∀ c, c = a ∨ c = b → owner c = x ∨ owner c = y := by
  intro c h
  rcases h with rfl | rfl
  · exact .inl left
  · exact .inr right

/-! Zec.5.1 Zec.5.2 | zechariah-h2148v | What follows from the dimensions of the flying scroll?
The length is twenty cubits and the width ten. Under a rectangular reading one face measures two hundred square cubits and the length is twice the width. The area counts one face only. -/
theorem dimensions (length width : Nat) (l : length = 20) (w : width = 10) :
    length * width = 200 ∧ length = 2 * width := by
  subst length
  subst width
  decide

/-! Zec.5.3 Zec.5.4 | zechariah-h2148v | Must one person commit both offenses to fall under the warning?
The curse enters the house of a thief and the house of a false swearer. Either ground suffices for the warning as it is stated. -/
theorem offenses (theft falseOath visited : Prop) (a : theft → visited)
    (b : falseOath → visited) : theft ∨ falseOath → visited :=
  fun h => h.elim a b

/-! Zec.5.5 Zec.5.6 Zec.5.7 Zec.5.8 Zec.5.9 Zec.5.10 Zec.5.11 | zechariah-h2148v | Does the lead cover prevent the vessel from traveling?
The cover closes the vessel before the two figures carry it away. If the contents remain sealed during the journey, the object is a witness that containment is compatible with a change of place. -/
theorem vessel {Place : Type} (start finish : Place) (sealed : Prop)
    (cover : sealed) (journey : start ≠ finish) : ¬ (sealed → start = finish) :=
  fun rule => journey (rule cover)

/-! Zec.6.1 Zec.6.2 Zec.6.3 Zec.6.4 Zec.6.5 Zec.6.6 Zec.6.7 Zec.6.8 | zechariah-h2148v | Do four chariots imply four distinct destinations?
The black horses go north and the white follow them. On the reading that they share a destination, two distinguishable teams have the same destination. A pairing with four different destinations is then impossible. -/
theorem directions {Team Place : Type} (route : Team → Place) (black white : Team)
    (distinct : black ≠ white) (follow : route white = route black) :
    ¬ ∀ a b, route a = route b → a = b :=
  fun rule => distinct (rule black white follow.symm)

/-! Zec.6.9 Zec.6.10 Zec.6.11 Zec.6.12 Zec.6.13 Zec.6.14 | zechariah-h2148v joshua-h3091j | Does the memorial identify every donor as the wearer?
Silver and gold come from the exiles. Joshua wears the crown and the memorial names contributors. Even one contributor distinct from the high priest disproves an identification of all donors with the wearer. -/
theorem memorial {Person : Type} (gives : Person → Prop) (wearer : Person)
    (other : ∃ p, gives p ∧ p ≠ wearer) : ¬ ∀ p, gives p → p = wearer := by
  obtain ⟨p,h,different⟩ := other
  exact fun rule => different (rule p h)

/-! Zec.6.15 | zechariah-h2148v | What role does obedience play in the sign of distant builders?
Read attentive hearing as the condition of the promise. The arrival of distant builders is offered as a sign of the sender. With those two links, hearing leads to recognition. -/
theorem builders (hear build recognize : Prop) (promise : hear → build)
    (sign : build → recognize) : hear → recognize :=
  fun h => sign (promise h)
end Bible.NightVisions

import Bible.Catalog

namespace Bible.WisdomAtTheSea

/-! Wis.16.1 Wis.16.2 Wis.16.3 Wis.16.4 Wis.16.20 Wis.16.21 Wis.19.11 Wis.19.12 |  | What distinguishes the two uses of animals in the contrast about food?
One company sees loathsome creatures and cannot eat. The other receives quails after a short want. The reference to quails coming up from the sea completes the comparison. Opposite responses to food cannot belong to a single group at the same time in this model. -/
theorem foodAndAffliction (appetite eats : Nat → Prop)
    (afflicted supplied : Nat)
    (revulsion : appetite afflicted ∧ ¬ eats afflicted)
    (quail : eats supplied) : afflicted ≠ supplied ∧ ¬ (∀ x, appetite x → eats x) := by
  exact ⟨fun e => revulsion.2 (e.symm ▸ quail),fun h => revulsion.2 (h _ revulsion.1)⟩

/-! Wis.16.5 Wis.16.6 Wis.16.7 Wis.16.8 Wis.16.9 Wis.16.10 Wis.16.11 Wis.16.12 Num.21.8 Num.21.9 | moses | Does the sequence of looking and recovering identify the sign as the healer?
Numbers associates the sign with Moses and records recovery after looking. Wisdom calls it a reminder and attributes healing to the divine word, excluding the object itself. The healing after looking is compatible with that denial of agency. -/
theorem visibleSign (madeSign : Talmud.Person → Prop)
    (looks healed signHeals wordHeals : Prop)
    (work : madeSign Catalog.moses)
    (account : madeSign Catalog.moses → looks → healed)
    (explanation : wordHeals ∧ ¬ signHeals)
    (turn : looks) : healed ∧ wordHeals ∧ ¬ (looks ∧ healed → signHeals) := by
  grind

/-! Wis.16.9 Wis.16.10 Wis.16.11 Wis.16.12 Wis.16.13 Wis.16.14 Wis.16.15 |  | Does power to take a life entail power to restore it?
The bites and healings lead to the question of who can bring someone back. The passage contrasts a malicious human killer who cannot recall a soul with divine power over both directions. One limited agent defeats the general implication. -/
theorem twoPowers (kills returnsLife : Nat → Prop)
    (human : ∃ x, kills x ∧ ¬ returnsLife x)
    (divine : ∃ y, kills y ∧ returnsLife y) :
    ∃ x y, x ≠ y ∧ kills x ∧ kills y ∧ ¬ returnsLife x ∧ returnsLife y := by
  obtain ⟨x,k,n⟩ := human
  obtain ⟨y,j,r⟩ := divine
  exact ⟨x,y,fun e => n (e.symm ▸ r),k,j,n,r⟩

/-! Wis.16.16 Wis.16.17 Wis.16.18 Wis.16.19 Wis.16.22 Wis.16.23 Wis.16.24 Wis.19.19 Wis.19.20 |  | Why is the account explicit that the fire behaved differently at different times?
The text attributes opposite effects to fire in the presence of water. At one time it spares the animals, at another it consumes fruit, and the food survives. If intensity is modelled by a common threshold, the two observations require different conditions. -/
theorem fireAndWater (mild strong threshold : Nat)
    (spared : mild < threshold)
    (burned : threshold ≤ strong) : mild < strong ∧ mild ≠ strong := by
  omega

/-! Wis.16.20 Wis.16.21 Wis.16.22 Wis.16.23 Wis.16.24 Wis.16.25 Wis.16.26 |  | What does it mean for one food to serve the wishes of different people?
The bread is a common provision, yet it is said to adapt to what each recipient desires. If two people prefer different tastes and each receives the preferred taste, a single fixed taste for everyone is impossible. The model leaves the source of the bread common. -/
theorem eachTaste (desires receives : Nat → Nat)
    (variety : ∃ a b, desires a ≠ desires b)
    (gift : ∀ x, receives x = desires x) : ¬ ∃ fixed, ∀ x, receives x = fixed := by
  obtain ⟨a,b,n⟩ := variety
  rintro ⟨v,h⟩
  exact n ((gift a).symm.trans ((h a).trans ((h b).symm.trans (gift b))))

/-! Wis.16.22 Wis.16.23 Wis.16.24 Wis.16.25 Wis.16.26 Wis.16.27 Wis.16.28 Wis.16.29 |  | Why does the instruction place thanksgiving earlier than ordinary sunlight?
The food resists fire but melts in a sunbeam. The lesson calls for praise before the sun. With melting placed at or after the first beam, following the instruction secures time before the food disappears. The melting of hope returns to this temporal image. -/
theorem dawn (praise sun melt : Nat)
    (first : praise < sun)
    (warmth : sun ≤ melt) : praise < melt ∧ ¬ (melt ≤ praise) := by
  omega

/-! Wis.17.1 Wis.17.2 Wis.17.3 Wis.17.4 Wis.17.5 Wis.17.6 Wis.17.15 Wis.17.16 |  | How can the aspirants to dominion be held without chains?
Those expecting to dominate others are confined by darkness. A shelter does not abolish fear, and fire and stars fail to relieve the night. A person unable to leave without any irons witnesses a kind of confinement that needs no lock. -/
theorem unlockedPrison (dark afraid leaves irons : Prop)
    (night : dark ∧ ¬ irons)
    (shelter : dark → afraid)
    (immobility : afraid → ¬ leaves) : ¬ leaves ∧ ¬ (¬ leaves → irons) := by
  grind

/-! Wis.17.7 Wis.17.8 Wis.17.9 Wis.17.10 Wis.17.11 Wis.17.12 |  | What evidence undermines the magicians’ boast about driving out fear?
The very people offering relief suffer fear themselves. The author connects their fear with a conscience that expects disaster and an abandonment of reasoning. If a universal claim to relief includes the speakers, their own continuing fear refutes it. -/
theorem failedPromise (promises afraid relieved : Nat → Prop)
    (magician : ∃ x, promises x ∧ afraid x)
    (success : ∀ x, relieved x → ¬ afraid x) : ¬ ∀ x y, promises x → relieved y := by
  obtain ⟨x,p,a⟩ := magician
  exact fun rule => success x (rule x x p) a

/-! Wis.17.13 Wis.17.14 Wis.17.15 Wis.17.16 Wis.17.17 Wis.17.18 |  | Why are birdsong and falling water listed beside the roar of beasts?
The workers share one fear even when the sounds come from very different sources. The inclusion of birdsong, rushing water and an echo shows that a cry from a dangerous animal is unnecessary for the reported collapse. -/
theorem sounds (frightens beast : String → Prop)
    (birds : frightens "birdsong")
    (water : frightens "waterfall")
    (echoing : frightens "echo")
    (sound : ¬ beast "waterfall") :
    ¬ (∀ x, frightens x → beast x) ∧ ∀ x ∈ ["birdsong","waterfall","echo"], frightens x := by
  refine ⟨fun h => sound (h _ water),?_⟩
  intro x hx
  simp at hx
  grind

/-! Wis.17.19 Wis.17.20 Wis.18.1 Wis.18.2 Wis.18.3 Wis.18.4 Exo.10.22 Exo.10.23 Exo.13.21 |  | How can a clear world and a night of confinement be reported together?
The final line of chapter 17 restricts the darkness to one group. The next chapter gives light and a guide to the other. Exodus likewise distinguishes the dwellings. Treating illumination as local resolves the apparent conflict. -/
theorem oneNight (lit canWork : Bool → Prop)
    (night : ¬ lit false ∧ ¬ canWork false)
    (day : lit true ∧ canWork true) :
    ¬ (∀ x y, lit x ↔ lit y) ∧ ∃ x y, canWork x ∧ ¬ canWork y := by
  exact ⟨fun h => night.1 ((h true false).mp day.1),true,false,day.2,night.2⟩

/-! Wis.18.5 Wis.18.6 Wis.18.7 Wis.18.8 Exo.2.3 Exo.2.5 Exo.2.6 Exo.2.7 Exo.2.8 Exo.2.9 Exo.2.10 | moses | What does the rescue of the child show about the earlier plan against the infants?
The contrast begins with a plan to kill the children, singles out one rescued child and ends at the great water. Exodus identifies the surviving infant as Moses. Even one intended victim saved prevents the plan from being universally successful. -/
theorem childInWater (target saved killed : Talmud.Person → Prop)
    (infant : target Catalog.moses ∧ saved Catalog.moses)
    (outcome : ∀ x, saved x → ¬ killed x) : ¬ ∀ x, target x → killed x := by
  exact fun h => outcome _ infant.2 (h _ infant.1)

/-! Wis.18.6 Wis.18.7 Wis.18.8 Wis.18.9 Wis.18.10 Wis.18.11 Wis.18.12 Wis.18.13 Exo.12.29 Exo.12.30 |  | What distinction survives the account of equal punishment across rank?
Master and servant, commoner and king share the loss. The account distinguishes that mourning from the common song of the other people. Equality across rank within one company need not extend to everyone present that night. -/
theorem voicesAtNight (mourns sings : Nat → Prop)
    (house : mourns 0 ∧ mourns 1)
    (court : mourns 2 ∧ mourns 3)
    (praise : sings 4 ∧ ¬ mourns 4) :
    (∀ i, i < 4 → mourns i) ∧ ¬ (∀ i, mourns i) ∧ (∃ i, sings i) := by
  refine ⟨?_,fun h => praise.2 (h 4),4,praise.1⟩
  intro i n
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  grind

/-! Wis.18.13 Wis.18.14 Wis.18.15 Wis.18.16 Wis.18.17 Wis.18.18 Wis.18.19 |  | How can a sudden event be accompanied by advance knowledge of its cause?
The narrative places the descent of the word at midnight. Visions disclose the reason for what is coming so that those affected will know why. Knowledge of the reason need not include advance knowledge of the hour. -/
theorem forewarning :
    ∃ knowsCause knowsHour surprised : Prop, knowsCause ∧ ¬ knowsHour ∧ (¬ knowsHour → surprised) ∧ surprised := by
  exact ⟨True,False,True,trivial,id,fun _ => trivial,trivial⟩

/-! Wis.18.20 Wis.18.21 Wis.18.22 Wis.18.23 Wis.18.24 Wis.18.25 Num.16.46 Num.16.47 Num.16.48 | aaron | What identifies the person who intervenes between the dead and the living?
The prayer recalls incense, priestly dress and a position between two groups. Numbers names Aaron and records that the plague stopped. The identification allows the same priest to bear the incense and halt the calamity without bearing arms. -/
theorem incense (incense between armed halts : Talmud.Person → Prop)
    (priest : incense Catalog.aaron ∧ between Catalog.aaron)
    (prayer : ¬ armed Catalog.aaron)
    (relief : between Catalog.aaron → halts Catalog.aaron) :
    ∃ x, incense x ∧ halts x ∧ ¬ armed x ∧ between x := by
  exact ⟨_,priest.1,relief priest.2,prayer,priest.2⟩

/-! Wis.18.24 Exo.28.17 Exo.28.18 Exo.28.19 Exo.28.20 Exo.28.21 |  | How does the short description of the breastpiece relate to the longer inventory?
Wisdom mentions four rows and ancestral inscriptions. Exodus specifies three named stones in each row and twelve names. The four groups therefore supply one place for each name without a surplus. -/
theorem fourRows : ([3,3,3,3] : List Nat).length = 4 ∧ ([3,3,3,3] : List Nat).sum = 12 := by
  decide

/-! Wis.19.1 Wis.19.2 Wis.19.3 Wis.19.4 Wis.19.5 Wis.19.6 Wis.19.7 Wis.19.8 Exo.14.5 Exo.14.6 Exo.14.7 Exo.14.22 | red-sea | Why is the pursuit described as a reversal of policy?
The authorities urge departure and then chase the departing people as fugitives. Their pursuit precedes the passage on dry ground through the Red Sea. The report of pursuit therefore cannot by itself establish that the travellers had lacked permission. -/
theorem reversalOfPermission (leave chase crossing : Nat)
    (route : Catalog.Entry → Nat → Prop)
    (order : leave < chase)
    (flight : chase < crossing)
    (sea : route Catalog.«red-sea» crossing) :
    ∃ t, route Catalog.«red-sea» t ∧ leave < chase ∧ chase < t ∧ leave + 2 ≤ t := by
  exact ⟨_,sea,order,flight,by omega⟩

/-! Wis.19.5 Wis.19.6 Wis.19.7 Wis.19.8 Wis.19.9 Wis.19.10 Wis.19.11 Wis.19.12 Num.11.31 |  | What two benefits are associated with the sea in the recollection?
A way opens through the sea and later quails come up from the sea. The movement through the water and the movement of birds from it run in different directions. Remembering the river’s frogs helps explain why the second movement is called a new provision. -/
theorem seaAndFood (throughSea fromSea : Nat → Prop)
    (travellers birds : Nat)
    (crossing : throughSea travellers)
    (food : fromSea birds)
    (different : travellers ≠ birds) : ∃ x y, throughSea x ∧ fromSea y ∧ y ≠ x := by
  exact ⟨_,_,crossing,food,different.symm⟩

/-! Wis.19.13 Wis.19.14 Wis.19.15 Wis.19.16 Gen.19.10 Gen.19.11 | lot | Which hosts received guests before wronging them, and which door is recalled?
One group refused unknown visitors. The other welcomed guests and later enslaved them. The incident at Lot’s door supplies the comparison with blindness. The two groups therefore cannot be identified merely from the common outcome. -/
theorem guests (welcomed blinded : Bool → Prop)
    (atDoor : Talmud.Person → Prop)
    (first : ¬ welcomed false ∧ blinded false)
    (second : welcomed true ∧ blinded true)
    (door : atDoor Catalog.lot) :
    (∃ p, atDoor p) ∧ ¬ (∀ x y, blinded x → blinded y → (welcomed x ↔ welcomed y)) := by
  exact ⟨⟨_,door⟩,fun h => first.1 ((h _ _ first.2 second.2).mpr second.1)⟩

/-! Wis.19.17 Wis.19.18 Wis.19.19 Wis.19.20 |  | What remains constant when the order of the elements changes?
The musical comparison preserves the parts while their relations change. Land and water exchange their occupants and fire acts within water. A swap of two parts preserves membership while changing order. Repeating the exchange restores the original arrangement. -/
theorem instrument (a b : String)
    (different : a ≠ b) :
    ([a,b].reverse ≠ [a,b]) ∧ [a,b].reverse.reverse = [a,b] ∧ ∀ x, x ∈ [a,b].reverse ↔ x ∈ [a,b] := by
  simp [Ne.symm different]
  intro x
  exact or_comm

end Bible.WisdomAtTheSea

import Bible.Catalog

namespace Bible.IsaiahPools

/-! Isa.7.3 Isa.36.2 2Ki.18.17 | upper-pool washer-s-field ahaz hezekiah shear-jashub isaiah rabshakeh | Does the same conduit imply the same meeting?
Isaiah is sent to meet Ahaz. The later scene concerns a delegation to Hezekiah. The two accounts of that delegation agree on the location. Projecting the royal addressee distinguishes the earlier meeting despite the shared landmark. -/
theorem meeting  : let early := (Catalog.«upper-pool»,Catalog.ahaz)
    let later := (Catalog.«upper-pool»,Catalog.hezekiah)
    early.1 = later.1 ∧ early.2 ≠ later.2 ∧ early ≠ later := by
  decide

/-! Isa.22.9 Isa.22.11 | lower-pool old-pool jerusalem david | Does collecting water imply regard for its maker?
The account records the collection of water and a reservoir between two walls, then denies that the people looked to their maker. It therefore supplies a counterexample to the proposed implication. -/
theorem stores (gather store regard : Prop) (lower : gather) (old : store) (neglect : ¬ regard) :
    ¬ (gather ∧ store → regard) :=
  fun rule => neglect (rule ⟨lower,old⟩)

/-! Isa.36.16 Isa.36.17 | hezekiah rabshakeh assyria | How long does the promise about each person’s cistern run?
The next verse supplies an endpoint, the announced removal. A promise extending up to a time can hold at every earlier moment and still fail at the endpoint. -/
theorem limits (untilDay : Nat) : ∃ access : Nat → Prop,
    (∀ t, t < untilDay → access t) ∧ ¬ access untilDay :=
  ⟨fun t => t < untilDay,fun _ h => h,Nat.lt_irrefl _⟩

/-! Isa.37.24 Isa.37.25 Isa.37.26 | assyria isaiah | Who claims to have dug and drunk the water?
The oracle quotes a boast and responds with a question about earlier agency. Distinguish the reported speaker from the voice answering him. Reporting a claim need not mean endorsing it. -/
theorem boast {Voice : Type} (speaker answer : Voice) (different : speaker ≠ answer) :
    ∃ claims : Voice → Prop, claims speaker ∧ ¬ claims answer :=
  ⟨fun x => x = speaker,rfl,Ne.symm different⟩

/-! Isa.7.18 Isa.7.19 Isa.8.6 Isa.8.7 Isa.8.8 | egypt assyria shelah-h7975a | Does a shared destination imply a common origin?
The fly is associated with the rivers of Egypt and the bee with Assyria. They converge in the valleys. The next chapter contrasts gentle water with a river explicitly associated with Assyria. The two origins remain distinct. -/
theorem current (destination : Catalog.Entry) :
    (Catalog.egypt,destination) ≠ (Catalog.assyria,destination) ∧
    (Catalog.egypt,destination).2 = (Catalog.assyria,destination).2 := by
  exact ⟨fun eq => (by decide : Catalog.egypt ≠ Catalog.assyria) (congrArg Prod.fst eq),rfl⟩

/-! Isa.8.6 Isa.8.7 Isa.8.8 | assyria judah shelah-h7975a | Where does the overflow go after reaching the banks?
The passage names the king of Assyria in the river image. If the overflow goes beyond the channels and reaches Judah, an interpretation confining it to the channels contradicts the stated reach. -/
theorem overflow {Place : Type} (reaches channel : Place → Prop) (judah : Place)
    (arrival : reaches judah) (beyond : ¬ channel judah) :
    ¬ ∀ x, reaches x → channel x :=
  fun confined => beyond (confined judah arrival)

/-! Isa.15.6 Isa.15.9 | nimrim dibon moab | Do the two reports about Moab name the same waters?
The report of withered grass concerns Nimrim. The next water report names Dibon. Both entries are places and the catalogue distinguishes their keys. -/
theorem trace  : Catalog.nimrim.kind = .place ∧ Catalog.dibon.kind = .place ∧ Catalog.nimrim ≠ Catalog.dibon := by
  decide

/-! Isa.16.8 Isa.16.9 | heshbon jazer sibmah | Where does the poem turn from vine branches to tears?
The account of the vineyard reaches Jazer and the sea. The speaker then mourns the vine and addresses Heshbon and Eleale. A shared reference to Jazer links the two lines while the addressees can differ. -/
theorem tears {Place : Type} (reached mourned : Place → Prop) (jazer : Place)
    (vine : reached jazer) (tears : mourned jazer) : ¬ ∀ p, reached p → ¬ mourned p :=
  fun separate => separate jazer vine tears

/-! Isa.1.22 | isaiah | What does the added water do to the proportion of wine?
Take the amount of wine to be positive and leave it unchanged. Adding positive water increases the total. Comparing the old and new proportions by cross multiplication gives a strict decrease. -/
theorem mixture (wine water : Nat) (w : 0 < wine) (added : 0 < water) :
    wine * wine < wine * (wine + water) :=
  Nat.mul_lt_mul_of_pos_left (by omega) w

/-! Isa.3.1 Isa.30.20 Isa.33.16 | jerusalem judah | Do a short ration and no supply mean the same thing?
Bread and water recur as paired necessities. Model a short ration as a positive amount below the need. That case differs from both removal and sufficiency. -/
theorem support (ration need : Nat) (someLeft : 0 < ration) (short : ration < need) :
    ration ≠ 0 ∧ ¬ need ≤ ration ∧ 2 ≤ need := by
  omega

/-! Isa.21.14 Isa.58.7 | isaiah | When do both duties of hospitality apply?
The thirsty person is to receive water and the person in flight bread. The later appeal adds the hungry. A single traveller can meet both descriptions, in which case both responses are required. -/
theorem welcome {Person : Type} (thirst flee water bread : Person → Prop) (traveller : Person)
    (a : ∀ x, thirst x → water x) (b : ∀ x, flee x → bread x)
    (need : thirst traveller ∧ flee traveller) : water traveller ∧ bread traveller :=
  ⟨a _ need.1,b _ need.2⟩

/-! Isa.30.14 | isaiah | How complete is the break in the potter’s vessel?
The passage excludes even a fragment usable for either stated task. Excluding every usable piece is equivalent to excluding both uses for each piece. -/
theorem fragment {Piece : Type} (fire water : Piece → Prop) :
    (¬ ∃ p, fire p ∨ water p) ↔ ∀ p, ¬ fire p ∧ ¬ water p := by
  constructor
  · exact fun no p => ⟨fun f => no ⟨p,.inl f⟩,fun w => no ⟨p,.inr w⟩⟩
  · rintro all ⟨p,f|w⟩
    · exact (all p).1 f
    · exact (all p).2 w

/-! Isa.44.12 | isaiah | What limit does thirst expose in the maker?
The maker is described as working and becoming weary without water. If self-sufficiency would preclude such weariness, the description rules out self-sufficiency even for a skilled worker. -/
theorem worker (works weary sufficient : Prop) (skill : works) (faints : weary)
    (limit : sufficient → ¬ weary) : works ∧ ¬ sufficient :=
  ⟨skill,fun h => limit h faints⟩

/-! Isa.57.5 Isa.57.6 | isaiah | How does the torrent connect the two clauses?
The charge locates a practice in the valleys and associates an offering with a portion there. If a portion belongs to that valley and an offering is made on the portion, the location relation carries the offering into the valley. -/
theorem lot {Site : Type} (inside : Site → Site → Prop) (offering portion valley : Site)
    (nested : ∀ x y z, inside x y → inside y z → inside x z)
    (a : inside offering portion) (b : inside portion valley) : inside offering valley :=
  nested _ _ _ a b

/-! Isa.1.30 Isa.58.7 Isa.58.8 Isa.58.9 Isa.58.10 Isa.58.11 | isaiah | How can the same book compare a people to two opposite gardens?
The withered garden belongs to a warning. The watered garden follows an appeal to feed the hungry and relieve affliction. If those two conditions lead to opposite outcomes at the same time, they cannot both hold at that time. -/
theorem garden (refusal care watered : Prop) (warning : refusal → ¬ watered)
    (promise : care → watered) : ¬ (refusal ∧ care) :=
  fun both => warning both.1 (promise both.2)

end Bible.IsaiahPools

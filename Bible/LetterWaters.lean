import Bible.Letters

namespace Bible.LetterWaters

/-! Rom.6.1 Rom.6.2 Rom.6.3 Rom.6.4 Rom.6.5 | paul jesus | Why does the question about continuing in sin lead to baptism?
Take Paul’s prohibition and invitation as normative premises. Sharing the death grounds the prohibition and burial grounds the call to a new life. Neither describes compliance. -/
theorem newLife (baptized sharesDeath buried continuePermitted called : Prop)
    (participation : baptized → sharesDeath ∧ buried)
    (breakWithSin : sharesDeath → ¬ continuePermitted) (walk : buried → called) :
    baptized → ¬ continuePermitted ∧ called := by
  intro b
  obtain ⟨d, g⟩ := participation b
  exact ⟨breakWithSin d, walk g⟩

/-! Gal.3.26 Gal.3.27 Gal.3.28 Gal.3.29 | paul jesus abraham | Does a social distinction exclude a baptized person from the inheritance?
Make explicit the step from putting on Christ to belonging to Christ. Once this is granted, a proposed exception to the promise contradicts the chain. -/
theorem heirs {P : Type} (baptized clothed belongs heir : P → Prop)
    (robe : ∀ x, baptized x → clothed x) (bridge : ∀ x, clothed x → belongs x)
    (promise : ∀ x, belongs x → heir x) :
    ¬ ∃ x, baptized x ∧ ¬ heir x := by
  rintro ⟨x, h, except⟩
  exact except (promise x (bridge x (robe x h)))

/-! Eph.4.3 Eph.4.4 Eph.4.5 Eph.4.6 | paul jesus | How many grounds for unity does the appeal enumerate?
Group the seven uses of one by verse. Baptism joins Lord and faith in the middle group. The count concerns the grounds named, without merging their meanings. -/
theorem unity : let grounds := [["body", "Spirit", "hope"], ["Lord", "faith", "baptism"], ["Father"]]
    grounds.flatten.length = 7 ∧ grounds.flatten.count "baptism" = 1 := by decide

/-! Eph.5.25 Eph.5.26 Eph.5.27 | paul jesus | How does the washing fit into the sequence of purposes?
Model the nested intentions as a relation closed under composition. The conclusion is a purpose of the gift and makes no claim that an intention guarantees its outcome. -/
theorem laver {Act : Type} (aim : Act → Act → Prop) (gift washing holy presentation : Act)
    (composeAim : ∀ a b c, aim a b → aim b c → aim a c)
    (a : aim gift washing) (b : aim washing holy) (c : aim holy presentation) :
    aim gift presentation :=
  composeAim _ _ _ a (composeAim _ _ _ b c)

/-! Col.2.11 Col.2.12 Col.2.13 Rom.6.3 Rom.6.4 | paul jesus | What premise accompanies the move from burial to rising in Colossians?
Keep faith in God’s action in the inference. The second clause supplies a logical countermodel to dropping that premise from this rule alone. -/
theorem rising (buried faith risen : Prop) (rule : buried ∧ faith → risen) :
    (buried → faith → risen) ∧
    (∃ b f r : Prop, (b ∧ f → r) ∧ b ∧ ¬ r) := by
  exact ⟨fun b f => rule ⟨b,f⟩, True, False, False, fun h => h.2, trivial, id⟩

/-! 1Ti.5.23 | paul timothy | Does an instruction to Timothy determine what everyone must do?
In a two-reader model a direction can apply to its addressee alone. This tests the scope of a personal letter. -/
theorem address : ∃ directed : Bool → Prop, directed true ∧ ¬ ∀ reader, directed reader :=
  ⟨fun reader => reader = true, rfl, fun h => Bool.noConfusion (h false)⟩

def subjects := ["repentance", "faith", "baptisms", "hands", "resurrection", "judgment"]

/-! Heb.6.1 Heb.6.2 Heb.6.3 | jesus | Is the teaching on baptisms left out of the foundation?
The author lists six subjects and proposes moving on with permission. A decision to avoid laying the foundation again leaves baptism on that list. -/
theorem foundation (repeatLesson : String → Prop)
    (moveOn : ∀ item ∈ subjects, ¬ repeatLesson item) :
    subjects.length = 6 ∧ "baptisms" ∈ subjects ∧ ¬ repeatLesson "baptisms" :=
  ⟨rfl, by decide, moveOn _ (by decide)⟩

/-! Heb.9.18 Heb.9.19 Heb.9.20 Heb.9.21 | moses | Which recipients would a people-only account omit?
Represent the book and the sanctuary as distinct from any person. The account names both among the recipients of sprinkling, without requiring the same mixture each time. -/
theorem dedication {Obj : Type} (person sprinkled : Obj → Prop) (book tent : Obj)
    (distinct : book ≠ tent) (objects : ¬ person book ∧ ¬ person tent)
    (rites : sprinkled book ∧ sprinkled tent) :
    ∃ x y, x ≠ y ∧ sprinkled x ∧ ¬ person x ∧ sprinkled y ∧ ¬ person y :=
  ⟨book, tent, distinct, rites.1, objects.1, rites.2, objects.2⟩

/-! Heb.10.19 Heb.10.20 Heb.10.21 Heb.10.22 Heb.10.23 | jesus | Which parts of the appeal are lost if only the bodily washing is retained?
The invitation combines an inward and an outward image. Splitting the conjunction identifies the exact condition under which just one is present. -/
theorem approach (heart body : Prop) :
    body ∧ ¬ (heart ∧ body) ↔ body ∧ ¬ heart := by
  exact ⟨fun h => ⟨h.1, fun p => h.2 ⟨p,h.1⟩⟩, fun h => ⟨h.1, fun p => h.2 p.1⟩⟩

/-! Heb.11.11 Heb.11.12 Gen.22.17 | sarah abraham | Do the star and seashore comparisons describe separate populations?
Both similes refer to the same descendants. Counting the union of two descriptions with the same extension introduces no additional people. -/
theorem shore {P : Type} (stars sand descendants : P → Prop)
    (sky : ∀ p, stars p ↔ descendants p) (sea : ∀ p, sand p ↔ descendants p) :
    ∀ p, stars p ∨ sand p ↔ descendants p := by
  intro p
  rw [sky, sea, or_self]

/-! 1Pe.3.20 1Pe.3.21 Gen.7.13 | peter noah jesus | What carries over from the eight in the ark?
Reuse the household count. The correspondence invokes conscience and resurrection. A model of outward washing alone cannot supply those additional conditions. -/
theorem figure (sons wives : Nat) (s : sons = 3) (w : wives = sons) :
    let rescued := 1 + 1 + sons + wives
    rescued = 8 ∧
    ∃ washed conscience resurrection : Prop, rescued = 8 ∧ washed ∧
      ¬ (conscience ∧ resurrection) := by
  have count := Letters.household sons wives s w
  exact ⟨count, True, False, True, count, trivial, fun h => h.1⟩

/-! 2Pe.3.3 2Pe.3.4 2Pe.3.5 2Pe.3.6 2Pe.3.7 | noah peter | Why is the flood relevant to the scoffers’ claim of continuity?
The scoffers’ premise is universal. A single transition in the narrative contradicts it, without settling the date or nature of a future change. -/
theorem interruption {Time State : Type} (world : Time → State) (before after : Time)
    (flood : world before ≠ world after) :
    ¬ ∃ original, ∀ t, world t = original := by
  rintro ⟨_, same⟩
  exact flood ((same before).trans (same after).symm)

/-! 1Jn.5.6 1Jn.5.7 1Jn.5.8 | john jesus | What would a water-only account leave out?
The passage pairs water with blood and adds the Spirit as witness. The three earthly witnesses may agree while remaining three entries. -/
theorem testimony {Claim : Type} (spirit water blood : Claim)
    (a : spirit = water) (b : water = blood) :
    [spirit, water, blood].length = 3 ∧
    (∀ c ∈ [spirit, water, blood], c = water) ∧ [water, blood] ≠ [water] := by
  subst spirit
  subst blood
  simp

/-! 1Jn.5.8 1Jn.5.9 1Jn.5.10 | john jesus | How does the appeal move from human to divine testimony?
The comparison needs an acceptance rule. Assume testimony carrying at least as much weight as testimony already accepted is accepted as well. -/
theorem greater (human divine : Nat) (accept : Nat → Prop)
    (comparison : human < divine) (received : accept human)
    (rule : ∀ a b, a ≤ b → accept a → accept b) :
    accept divine := rule human divine (Nat.le_of_lt comparison) received

end Bible.LetterWaters

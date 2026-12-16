import Bible.Catalog

namespace Bible.JobSpeeches

/-! Job.3.24 Job.6.3 | job | What does the comparison with the sand add to the image of overflowing water?
One image describes Job’s cry and the other the weight of grief. On the imagined balance, if grief outweighs all the sand it also outweighs any portion of that sand. -/
theorem sand (grief sand portion : Nat) (heavier : sand < grief)
    (part : portion ≤ sand) : portion < grief := Nat.lt_of_le_of_lt part heavier

/-! Job.5.10 Job.5.11 Job.38.26 Job.38.27 | eliphaz-h0464h job | Does rain benefiting people imply that it falls only where people live?
Eliphaz places rain beside the raising of the humble. The later speech names an uninhabited wilderness where rain brings forth grass. That place is a counterexample to a human-only restriction. -/
theorem desert {Place : Type} (rains settled grass : Place → Prop) (wilderness : Place)
    (shower : rains wilderness) (empty : ¬ settled wilderness)
    (growth : rains wilderness → grass wilderness) :
    grass wilderness ∧ ¬ ∀ p, rains p → settled p :=
  ⟨growth shower, fun rule => empty (rule _ shower)⟩

/-! Job.6.14 Job.6.15 Job.6.16 Job.6.17 Job.6.18 Job.6.19 Job.6.20 Job.6.21 | job tema sheba | Why can a torrent disappoint the travelers of Thema and Saba?
A stream present in the cold can be absent when the travelers arrive in the heat. The example distinguishes having seen water from being able to rely on it at every later visit. -/
theorem torrent (flows : Nat → Prop) (cold arrival : Nat)
    (order : cold < arrival) (winter : flows cold) (summer : ¬ flows arrival) :
    ¬ ∀ t u, t ≤ u → flows t → flows u :=
  fun always => summer (always cold arrival (Nat.le_of_lt order) winter)

/-! Job.7.9 Job.14.10 Job.14.11 Job.14.12 | job | How long does the comparison with the disappearing cloud extend?
Job compares departure with a cloud and a dried river. Model the limit “till the heavens be broken” as a boundary. Exclusion before it does not imply a return at it or rule one out. -/
theorem untilBoundary (limit : Nat) :
    ∃ a b : Nat → Prop, (∀ t, t < limit → ¬ a t ∧ ¬ b t) ∧ a limit ∧ ¬ b limit := by
  refine ⟨fun t => t = limit, fun _ => False, ?_, rfl, id⟩
  exact fun t h => ⟨Nat.ne_of_lt h, id⟩

/-! Job.8.11 Job.8.12 Job.8.13 | bildad job | What is the direction of Bildad’s argument from the rush?
Moisture is necessary in the image. The analogy adds a premise that forgetting God removes the corresponding support for hope. Neither premise guarantees that every watered plant thrives. -/
theorem rush (hope support forget : Prop) (needs : hope → support)
    (analogy : forget → ¬ support) : forget → ¬ hope :=
  fun f h => analogy f (needs h)

/-! Job.8.11 Job.14.7 Job.14.8 Job.14.9 | job bildad | Do the rush and the old root make the same claim about water?
The rush needs moisture. For the old root the speaker gives water as a condition for sprouting. Test the two directions with a plant that is watered but does not sprout. -/
theorem root : ∃ wet grows : Prop, (grows → wet) ∧ ¬ (wet → grows) :=
  ⟨True, False, fun _ => trivial, fun h => h trivial⟩

/-! Job.9.8 Job.38.16 | job | Does speaking of the waves mean Job has walked the deep?
Job assigns a power to one agent alone. The later question addresses Job. With the agents distinct, an exclusive attribution cannot also hold of Job. -/
theorem waves {Agent : Type} (crosses : Agent → Prop) (maker speaker : Agent)
    (onlyMaker : ∀ a, crosses a → a = maker) (distinct : speaker ≠ maker) :
    ¬ crosses speaker := fun h => distinct (onlyMaker speaker h)

/-! Job.9.30 Job.9.31 | job | Can the washing in snow guarantee the final state?
Job grants the strongest version of the washing and then envisages a reversal. Under that sequence a spotless beginning cannot guarantee a spotless end. -/
theorem snow (washed cleanEnd : Prop) (start : washed)
    (reversal : washed → ¬ cleanEnd) : ¬ (washed → cleanEnd) :=
  fun guarantee => reversal start (guarantee start)

/-! Job.11.8 Job.11.9 | zophar job | Why do Zophar’s two comparisons resist a single earthly measure?
Treat the length of the land and breadth of the sea as separate upper bounds on a proposed measure. Exceeding either defeats the joint bound. -/
theorem dimensions (length width earth sea : Nat)
    (comparison : earth < length ∨ sea < width) : ¬ (length ≤ earth ∧ width ≤ sea) := by omega

/-! Job.11.13 Job.11.14 Job.11.15 Job.11.16 | zophar job | How can misery be forgotten and still be remembered as passing water?
Distinguish present distress from recollection. Model Zophar’s conditional promise with that distinction. The two descriptions conflict if remembering necessarily renews the distress. -/
theorem passed (turn recollect distress : Prop) (response : turn)
    (promise : turn → ¬ distress ∧ recollect) : ¬ (recollect → distress) :=
  fun renew => (promise response).1 (renew (promise response).2)

/-! Job.12.15 | job | What can be inferred from the absence of both drought and inundation?
Job gives two conditionals. Excluding both effects excludes both antecedents, without giving either converse. -/
theorem extremes (held released dry overturned : Prop)
    (a : held → dry) (b : released → overturned) (neither : ¬ (dry ∨ overturned)) :
    ¬ held ∧ ¬ released :=
  ⟨fun h => neither (.inl (a h)), fun h => neither (.inr (b h))⟩

/-! Job.20.17 Job.29.6 | zophar job | Do the brooks in Zophar’s speech contradict Job’s memory of abundance?
Zophar speaks of a person denied plenty. Job recalls a former time of plenty. Even for one person the reports can concern different times. -/
theorem abundance (plenty : Nat → Prop) (early late : Nat) (memory : plenty early)
    (denied : ¬ plenty late) : early ≠ late :=
  fun h => denied (h ▸ memory)

/-! Job.22.7 Job.22.8 Job.22.9 Job.22.10 Job.22.11 Job.42.7 | eliphaz-h0464h job | Can distress establish Eliphaz’s accusation about water and bread?
Eliphaz links alleged neglect to trouble. Even accepting his conditional, the observed trouble is consistent with both guilt and innocence. The allegation is the speaker’s. -/
theorem accusation (trouble : Prop) (seen : trouble) :
    (∃ neglect : Prop, (neglect → trouble) ∧ neglect) ∧
    (∃ neglect : Prop, (neglect → trouble) ∧ ¬ neglect) :=
  ⟨⟨True, fun _ => seen, trivial⟩, ⟨False, fun _ => seen, id⟩⟩

/-! Job.22.23 Job.22.24 | eliphaz-h0464h job | What would the promise of torrents of gold require?
In this reading Eliphaz’s promise combines return and removal of injustice. Absence of the promised result rules out the conjunction, without identifying which condition failed. -/
theorem gold (returns removes wealth : Prop)
    (promise : returns ∧ removes → wealth) (lack : ¬ wealth) :
    ¬ (returns ∧ removes) ∧ (returns → ¬ removes) :=
  ⟨fun h => lack (promise h), fun r m => lack (promise ⟨r,m⟩)⟩

/-! Job.24.8 Job.24.11 | job | Why do showers and a winepress fail to establish that needs are met?
The speech describes exposure without shelter and labor alongside thirst. Use separate witnesses so the reasoning does not assume both accounts describe one person. -/
theorem needs {P : Type} (wet covered presses thirsty : P → Prop)
    (exposed : ∃ p, wet p ∧ ¬ covered p) (worker : ∃ p, presses p ∧ thirsty p) :
    ¬ (∀ p, wet p → covered p) ∧ ¬ (∀ p, presses p → ¬ thirsty p) := by
  obtain ⟨x,w,c⟩ := exposed
  obtain ⟨y,p,t⟩ := worker
  exact ⟨fun h => c (h x w), fun h => h y p t⟩

/-! Job.24.18 Job.24.19 Job.6.16 Job.6.17 | job | Which part of the snow image recurs?
Read the transition from snow water to heat alongside the seasonal torrent. A later absence of water under heat does not exclude its earlier presence. -/
theorem thaw (cold hot : Nat) (order : cold < hot) :
    ∃ water : Nat → Prop, water cold ∧ ¬ water hot :=
  ⟨fun t => t < hot, order, Nat.lt_irrefl _⟩

/-! Job.26.5 Job.26.8 Job.26.9 Job.26.10 | job | Does being hidden by cloud imply being beyond the described rule?
The poem describes the depths and the waters held in cloud. Model one hidden region within a boundary as a counterexample to inferring absence of a boundary from concealment. -/
theorem cloud {Region : Type} (visible bounded : Region → Prop) (r : Region)
    (hidden : ¬ visible r) (limit : bounded r) : ¬ ∀ x, bounded x → visible x :=
  fun rule => hidden (rule _ limit)

/-! Job.28.10 Job.28.11 Job.28.12 Job.28.13 Job.28.14 | job | Does finding every precious thing in a search establish that wisdom is there?
Assume the search would disclose any treasure present. If wisdom has not been found, either it lies elsewhere or the search does not treat it as that kind of treasure. -/
theorem search (present treasure found : Prop)
    (complete : present ∧ treasure → found) (missing : ¬ found) :
    present → ¬ treasure := fun here item => missing (complete ⟨here,item⟩)

/-! Job.28.23 Job.28.24 Job.28.25 Job.28.26 Job.28.27 | job | What premise links measuring the waters to knowing wisdom’s place?
The poem attributes comprehensive sight and the ordering of the elements to God. A general sight premise reaches this particular place only with a premise placing it within the stated domain. -/
theorem measure {Place : Type} (within seen : Place → Prop) (wisdom waters : Place)
    (all : ∀ p, within p → seen p) (scope : within wisdom ∧ within waters) :
    seen waters ∧ seen wisdom := ⟨all _ scope.2, all _ scope.1⟩

/-! Job.29.19 Job.29.23 Job.30.6 Job.30.12 Job.31.23 | job | Do the water images give one fixed verdict about Job’s life?
The rooted tree and awaited rain belong to remembered honor. The later speeches mention dry channels and overwhelming waves. If one image indicates security and another its loss, no single verdict can describe both moments. -/
theorem memory (secure : Nat → Prop) (thenTime now : Nat)
    (former : secure thenTime) (present : ¬ secure now) :
    ¬ ∀ a b, secure a ↔ secure b :=
  fun fixed => present ((fixed thenTime now).mp former)

/-! Job.34.7 Job.34.8 Job.34.9 | elihu job | How far does Elihu’s rhetorical question about drinking scorn go?
Formalize the question as a challenge to name a different person satisfying the description. Under the exclusivity premise, the comparison class contains exactly Job if he meets the description. -/
theorem scorn (described : Talmud.Person → Prop)
    (attribution : described Catalog.job)
    (challenge : ¬ ∃ p, described p ∧ p ≠ Catalog.job) :
    ∀ p, described p ↔ p = Catalog.job := by
  intro p
  constructor
  · intro h
    by_cases e : p = Catalog.job
    · exact e
    · exact False.elim (challenge ⟨p,h,e⟩)
  · rintro rfl
    exact attribution

end Bible.JobSpeeches

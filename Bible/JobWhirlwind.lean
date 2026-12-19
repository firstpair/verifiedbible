import Bible.Catalog

namespace Bible.JobWhirlwind

/-! Job.38.1 Job.38.2 Job.38.3 Job.38.4 Job.38.5 Job.38.6 Job.38.7 | job | What is at stake in asking where Job was when the dimensions of the earth were laid out?
The questions about the measuring line and cornerstone ask whether Job was an eyewitness. If his birth is later than the founding, he cannot have been present then. The morning chorus supplies a contrast with the missing human witness. -/
theorem foundationWitness (birth : Talmud.Person → Nat)
    (foundation : Nat)
    (present : Talmud.Person → Nat → Prop)
    (later : foundation < birth Catalog.job)
    (condition : ∀ p t, present p t → birth p ≤ t) : ¬ present Catalog.job foundation := by
  exact fun h => Nat.not_le.mpr later (condition _ _ h)

/-! Job.38.8 Job.38.9 Job.38.10 Job.38.11 Job.38.12 Job.38.13 Job.38.14 Job.38.15 |  | How does setting a limit to the waves differ from appointing a place to the dawn?
The sea is given an upper bound. The dawn is assigned a particular place and time. Two waves of different reach can respect the same bound, while two different positions cannot both equal one appointed position. -/
theorem boundaryAndDawn : ∃ limit a b : Nat, a ≠ b ∧ a ≤ limit ∧ b ≤ limit ∧ ¬ (∃ place, a = place ∧ b = place) := by
  refine ⟨3,1,2,by decide,by decide,by decide,?_⟩
  rintro ⟨p,h,k⟩
  omega

/-! Job.38.16 Job.38.17 Job.38.18 Job.38.19 Job.38.20 Job.38.21 |  | Why is the question about the deepest sea enough to press a claim of complete knowledge?
The challenge extends through the gates of death to the breadth of the earth and the dwelling of light and darkness. On the assumption that a complete survey includes the deep, missing the deep already excludes a complete survey. No count of all the other places is necessary. -/
theorem wholeSurvey (surveyed : String → Prop)
    (unknown : ¬ surveyed "deep") :
    ¬ ∀ place ∈ ["deep","gates of death","earth","light","darkness"], surveyed place := by
  exact fun h => unknown (h "deep" (by simp))

/-! Job.38.22 Job.38.23 Job.38.24 Job.38.25 Job.38.26 Job.38.27 |  | What does rain falling on uninhabited land show about the purposes of weather?
Snow and hail are held for a time of conflict. Rain is also given a course to a wilderness with no human inhabitant, where grass grows. The latter case refutes a restriction of useful rain to settlements. -/
theorem desertRain (inhabited watered green : Nat → Prop)
    (desert : ∃ x, ¬ inhabited x ∧ watered x ∧ green x) :
    ¬ ∀ x, watered x → green x → inhabited x := by
  obtain ⟨x,n,w,g⟩ := desert
  exact fun h => n (h x w g)

/-! Job.38.28 Job.38.29 Job.38.30 Job.38.31 Job.38.32 Job.38.33 Job.38.34 Job.38.35 |  | Which stronger ability is asked about after knowledge of the order of heaven?
The questions pass from ice and frost to the timing of stars, then to directing clouds and sending lightning. Knowing an order does not by itself provide a capacity to issue commands. There is a consistent case of knowledge without either power. -/
theorem commandOfSky :
    ∃ knows commandsCloud sendsFlash : Prop, knows ∧ ¬ commandsCloud ∧ ¬ sendsFlash ∧ ¬ (knows → commandsCloud ∨ sendsFlash) := by
  exact ⟨True,False,False,trivial,id,id,fun h => (h trivial).elim id id⟩

/-! Job.38.33 Job.38.34 Job.38.35 Job.38.36 Job.38.37 Job.38.38 |  | How do the questions about wisdom and the clods of earth extend the challenge?
The order of the heavens, wisdom in the heart, the understanding of the cock and the binding of dust into clods cover different subjects. A claim to answer them all fails if the origin of even one of these capacities is unknown. -/
theorem twoKindsOfKnowledge (answers : String → Prop)
    (gap : ¬ answers "heart" ∨ ¬ answers "cock") :
    ¬ ∀ q ∈ ["heavens","heart","cock","earth"], answers q := by
  intro h
  exact gap.elim (fun n => n (h _ (by simp))) (fun n => n (h _ (by simp)))

/-! Job.38.39 Job.38.40 Job.38.41 |  | Why are the lioness and the raven both included in the questions about food?
The young lions wait in the den while the ravens wander and cry. A provider for all the young would have to reach both groups. Providing for those in the den while leaving the wanderers hungry falls short of that condition. -/
theorem prey (fed : String → Prop)
    (den : fed "lions")
    (wandering : ¬ fed "ravens") : ¬ (fed "lions" → ∀ x ∈ ["lions","ravens"], fed x) := by
  exact fun h => wandering (h den _ (by simp))

/-! Job.39.1 Job.39.2 Job.39.3 Job.39.4 |  | What does numbering the months require beyond observing the young after birth?
The questions distinguish conception, birth and the time the young go out to feed. Equal dates of weaning can accompany different lengths of gestation if conception differs. An example demonstrates the missing information without assigning actual durations to either species. -/
theorem monthsAndWeaning : ∃ a b birth wean : Nat, a < b ∧ b < birth ∧ birth < wean ∧ birth - a ≠ birth - b := by
  exact ⟨0,1,3,5,by decide⟩

/-! Job.39.5 Job.39.6 Job.39.7 Job.39.8 Job.39.9 Job.39.10 Job.39.11 Job.39.12 |  | What separates having strength from being available to a farmer?
The wild ass ranges beyond the driver’s voice. The strong animal of the next questions may resist the yoke and refuse to carry seed home. If dependable labour requires willingness, strength alone cannot establish that the field will be worked. -/
theorem strengthAndService (strong willing dependable : Nat → Prop)
    (need : ∀ x, dependable x → willing x)
    (wild : ∃ x, strong x ∧ ¬ willing x) : ¬ ∀ x, strong x → dependable x := by
  obtain ⟨x,s,n⟩ := wild
  exact fun h => n (need x (h x s))

/-! Job.39.13 Job.39.14 Job.39.15 Job.39.16 Job.39.17 Job.39.18 |  | Why does the bird’s advantage over the rider fail to answer the complaint about her eggs?
The bird leaves eggs exposed to trampling and is described as lacking understanding. Later she outpaces horse and rider. In this picture an advantage in speed is compatible with neglect of the nest. -/
theorem ostrich (speed : String → Nat)
    (guards : String → Prop)
    (race : speed "horse" < speed "ostrich")
    (eggs : ¬ guards "ostrich") : ¬ ∀ x, speed "horse" < speed x → guards x := by
  exact fun h => eggs (h _ race)

/-! Job.39.19 Job.39.20 Job.39.21 Job.39.22 Job.39.23 Job.39.24 Job.39.25 |  | What distinguishes the sound of battle from an order to retreat in the horse’s response?
Weapons rattle above him while he advances. The trumpet and shouts of the army mark the approach of battle. His forward movement under those signals defeats a rule that hearing the trumpet always makes him turn back. -/
theorem trumpet (hears advances retreats : Nat → Prop)
    (charge : ∃ t, hears t ∧ advances t)
    (motion : ∀ t, advances t → ¬ retreats t) : ¬ ∀ t, hears t → retreats t := by
  obtain ⟨t,h,a⟩ := charge
  exact fun rule => motion t a (rule t h)

/-! Job.39.26 Job.39.27 Job.39.28 Job.39.29 Job.39.30 |  | How does an inaccessible nest coexist with sight of prey far away?
The eagle nests out of reach on a crag but sees from there and reaches a carcass. A person’s inability to reach the nest and the bird’s ability to see its prey involve different directions and different capacities. -/
theorem eagle (canReach canSee : Nat → Nat → Prop)
    (hunter nest prey : Nat)
    (crag : ¬ canReach hunter nest)
    (view : canSee nest prey) : ¬ (canSee nest prey → canReach hunter nest) := by
  exact fun h => crag (h view)

/-! Job.39.31 Job.39.32 Job.39.33 Job.39.34 Job.39.35 Job.42.1 Job.42.2 Job.42.3 Job.42.4 | job | How can Job answer again after saying that he will add nothing?
The first response promises an end to the former contention. The later response acknowledges the limits of Job’s knowledge. A later utterance that adds no further charge fits the narrower promise, though it would break an absolute ban on speaking. -/
theorem noMore (speaks accuses : Talmud.Person → Nat → Prop)
    (first : speaks Catalog.job 1)
    (last : speaks Catalog.job 2 ∧ ¬ accuses Catalog.job 2) :
    speaks Catalog.job 1 ∧ (∃ t, 1 < t ∧ speaks Catalog.job t ∧ ¬ accuses Catalog.job t) ∧ ¬ (∀ t, speaks Catalog.job t → t = 1) := by
  exact ⟨first,⟨2,by decide,last⟩,fun h => (by decide : (2 : Nat) ≠ 1) (h 2 last.1)⟩

/-! Job.40.1 Job.40.2 Job.40.3 Job.40.4 Job.40.5 Job.40.6 Job.40.7 Job.40.8 Job.40.9 |  | What test precedes the promised admission that Job can save himself?
The challenge calls for humbling every proud person and overcoming the wicked. A single proud person left standing prevents completion of that test. Failure of the test alone cannot reverse the direction of the promised implication. -/
theorem selfRescue (proud humbled : Nat → Prop)
    (exceptionCase : ∃ x, proud x ∧ ¬ humbled x) :
    ∃ saves : Prop, ((∀ x, proud x → humbled x) → saves) ∧ ¬ (saves → ∀ x, proud x → humbled x) := by
  obtain ⟨x,p,n⟩ := exceptionCase
  exact ⟨True,fun _ => trivial,fun h => n (h trivial x p)⟩

/-! Job.40.10 Job.40.11 Job.40.12 Job.40.13 Job.40.14 Job.40.15 Job.40.16 Job.40.17 Job.40.18 Job.40.19 | jordan behemoth | Which river supplies the named example of Behemoth’s confidence?
The account moves from strength and grazing to reeds and willows beside the brook. The Jordan is then named in the claim about facing an incoming river. This is enough to refute a claim that every river in the comparison frightens Behemoth. -/
theorem riverConfidence (river : Catalog.Entry → Prop)
    (fears : Catalog.Entry → Catalog.Entry → Prop)
    (named : river Catalog.jordan)
    (bold : ¬ fears Catalog.behemoth Catalog.jordan) :
    ¬ ∀ r, river r → fears Catalog.behemoth r := by
  exact fun h => bold (h _ named)

/-! Job.40.20 Job.40.21 Job.40.22 Job.40.23 Job.40.24 Job.40.25 Job.40.26 Job.40.27 Job.40.28 Job.41.17 Job.41.18 Job.41.19 Job.41.20 Job.41.21 Job.41.22 Job.41.23 Job.41.24 Job.41.25 | leviathan | Can the shining path behind Leviathan be treated as evidence of capture?
Hooks, nets and weapons occur in challenges to the hunter’s control. The creature then churns the deep and leaves a visible track. A free creature leaving such a wake is a counterexample to treating the wake as evidence that the hunter has secured it. -/
theorem wake (wake captured free : Catalog.Entry → Prop)
    (track : wake Catalog.leviathan)
    (caseOne : free Catalog.leviathan)
    (constraint : ∀ x, free x → ¬ captured x) : ¬ ∀ x, wake x → captured x := by
  exact fun h => constraint _ caseOne (h _ track)

/-! Job.42.1 Job.42.2 Job.42.3 Job.42.4 Job.42.5 Job.42.6 Job.38.2 Job.38.3 | job | Which earlier challenge does Job take up in the final reply?
The question about obscuring counsel returns as an admission of speaking beyond knowledge. Job contrasts earlier hearing with present sight and responds in ashes. The later sight and admission do not imply that he never heard before. -/
theorem hearingAndSight (heard sees admits : Talmud.Person → Prop)
    (previous : heard Catalog.job)
    (now : sees Catalog.job ∧ admits Catalog.job) : ¬ (∀ p, sees p → admits p → ¬ heard p) := by
  exact fun h => h _ now.1 now.2 previous

/-! Job.42.7 Job.42.8 Job.42.9 Job.42.10 Job.2.11 | eliphaz-h0464h teman bildad shuhites zophar naamathites job | Are the three ordered to seek Job’s prayer the same three who came to comfort him?
The closing account repeats the Themanite, Suhite and Naamathite descriptions in the same order. Job, the recipient of their earlier visit, now prays for them. The one praying is distinct from each member of the returning group. -/
theorem returnOfFriends (clan : Talmud.Person → Talmud.Person → Prop)
    (belongs : Talmud.Person → Catalog.Entry → Prop)
    (praysFor : Talmud.Person → List Talmud.Person → Prop)
    (one : clan Catalog.«eliphaz-h0464h» Catalog.teman)
    (two : belongs Catalog.bildad Catalog.shuhites)
    (three : belongs Catalog.zophar Catalog.naamathites)
    (prayer : praysFor Catalog.job [Catalog.«eliphaz-h0464h»,Catalog.bildad,Catalog.zophar]) :
    ∃ a b c, clan a Catalog.teman ∧ belongs b Catalog.shuhites ∧ belongs c Catalog.naamathites ∧ praysFor Catalog.job [a,b,c] ∧ Catalog.job ∉ [a,b,c] := by
  exact ⟨_,_,_,one,two,three,prayer,by decide⟩

/-! Job.42.10 Job.42.11 Job.42.12 |  | Does the final count of sheep determine the number of visitors?
Job receives a ewe and a gold earring from each visitor. Even knowing the final flock of fourteen thousand does not identify the number given unless the rest of the flock is known separately. Two decompositions with positive gifts demonstrate this. -/
theorem giftsAndStock :
    ∃ visitors other visitors' other' : Nat, visitors ≠ visitors' ∧ 0 < visitors ∧ 0 < visitors' ∧ visitors + other = 14000 ∧ visitors' + other' = 14000 := by
  exact ⟨3,13997,4,13996,by decide⟩

/-! Job.42.10 Job.42.11 Job.42.12 Job.42.13 Job.42.14 Job.42.15 Job.42.16 Job.1.2 Job.1.3 | job | Which numbers double, and which remain the same in Job’s last inventory?
The flock and the camels each double, but both descriptions count seven sons and three daughters. The hundred and forty years are stated after the restoration. They therefore give a lower bound on the whole lifespan, with the earlier years still to be added. -/
theorem countsAndYears (before after total : Talmud.Person → Nat)
    (early : 0 < before Catalog.job)
    (late : after Catalog.job = 140)
    (life : total Catalog.job = before Catalog.job + after Catalog.job) :
    140 < total Catalog.job ∧ 14000 = 2 * 7000 ∧ 6000 = 2 * 3000 ∧ 7 + 3 ≠ 2 * (7 + 3) := by
  omega

/-! Job.42.13 Job.42.14 Job.42.15 | jemimah job keziah keren-happuch | Which three recipients are expressly included in the inheritance?
The names Dies, Cassia and Cornustibii are linked to the directory entries for Jemimah, Keziah and Keren-happuch. The report gives these three a share among their brothers. It establishes inclusion without specifying equal amounts. -/
theorem daughtersInherit (receivesFrom : Talmud.Person → Talmud.Person → Prop)
    (one : receivesFrom Catalog.jemimah Catalog.job)
    (two : receivesFrom Catalog.keziah Catalog.job)
    (three : receivesFrom Catalog.«keren-happuch» Catalog.job) :
    ∀ p ∈ [Catalog.jemimah,Catalog.keziah,Catalog.«keren-happuch»], receivesFrom p Catalog.job := by
  intro p hp
  simp at hp
  grind

end Bible.JobWhirlwind

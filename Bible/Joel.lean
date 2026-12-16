namespace Bible.Joel

/-! Jol.1.1 Jol.1.2 Jol.1.3 | joel-h3100t | How many handovers does Joel ask the hearers to make?
Those addressed tell their children, the children tell their own children, and these tell another generation. Count each transfer once, distinguishing three transfers from the four generations involved. -/
theorem telling (start child grand nextGen : Nat) (a : child = start + 1)
    (b : grand = child + 1) (c : nextGen = grand + 1) :
    nextGen - start = 3 ∧ nextGen - start + 1 = 4 := by
  omega

/-! Jol.1.4 Jol.1.5 Jol.1.6 Jol.1.7 | joel-h3100t | Can any stage of the repeated losses replenish the vineyard?
Each turn starts with what the previous eater left. With no new growth between turns, successive remainders cannot increase. If the last consumes all that remains, the combined losses equal the starting quantity. -/
theorem remainder (start a b c : Nat) (first : a ≤ start) (second : b ≤ a) (third : c = 0) :
    c ≤ b ∧ b ≤ start ∧ (start - a) + (a - b) + (b - c) = start := by
  omega

/-! Jol.1.8 Jol.1.9 Jol.1.10 Jol.1.11 Jol.1.12 Jol.1.13 | joel-h3100t | Why does a failed crop affect priests as well as farmers?
The lament moves between fields and altar. If the required offering needs produce from the harvest and the necessary produce is unavailable, the interruption follows even with willing ministers. -/
theorem altar (produce offering : Prop) (need : offering → produce) (loss : ¬ produce) :
    ¬ offering :=
  fun h => loss (need h)

/-! Jol.1.14 Jol.1.15 Jol.1.16 | joel-h3100t | Does naming the elders restrict the assembly to them?
The command to call a fast names elders and all inhabitants. Whenever a resident falls outside the elders, the wider invitation includes someone whom an elders-only rule would miss. -/
theorem invitation {Person : Type} (resident elder called : Person → Prop)
    (all : ∀ p, resident p → called p) (other : ∃ p, resident p ∧ ¬ elder p) :
    ∃ p, called p ∧ ¬ elder p := by
  obtain ⟨p,h,e⟩ := other
  exact ⟨p,all p h,e⟩

/-! Jol.1.17 Jol.1.18 Jol.1.19 Jol.1.20 | joel-h3100t | Would reopening a storehouse alone restore pasture and streams?
The account joins damaged stores, missing pasture and dry channels. If the herds require both grazing and water, restoring stored grain while the channels remain dry leaves a condition unmet. -/
theorem streams (grain grass water sustained : Prop)
    (requiresBoth : sustained → grass ∧ water) (dry : ¬ water) :
    ¬ (grain ∧ sustained) :=
  fun restored => dry (requiresBoth restored.2).2

/-! Jol.2.1 Jol.2.2 Jol.2.3 | joel-h3100t | How do the two landscape descriptions fit the same land?
The trumpet announces a coming day. The image compares ground ahead to a garden and ground behind to a wilderness. Given incompatible conditions at one spot, a garden before the passage and a wilderness afterward require different observations. -/
theorem garden (fertile : Nat → Prop) (before after : Nat)
    (eden : fertile before) (waste : ¬ fertile after) : before ≠ after :=
  fun h => waste (h ▸ eden)

/-! Jol.2.4 Jol.2.5 Jol.2.6 Jol.2.7 Jol.2.8 Jol.2.9 | joel-h3100t | Does a multitude moving together entail that each presses on a neighbor?
The description joins speed and noise to each one keeping a path. If a moving company has members and none crowds another, that company refutes a claim that every advancing member must crowd someone. -/
theorem paths {Member : Type} (runs crowds : Member → Prop)
    (advance : ∃ m, runs m) (order : ∀ m, ¬ crowds m) :
    ¬ ∀ m, runs m → crowds m := by
  obtain ⟨m,h⟩ := advance
  exact fun must => order m (must m h)

/-! Jol.2.10 Jol.2.11 Jol.2.12 Jol.2.13 Jol.2.14 | joel-h3100t | Can a torn garment settle the question of return?
As the day approaches, Joel turns to the heart. If inward return is required, outward mourning with no inward change cannot suffice. The following question about blessing leaves the response open. -/
theorem hearts (mourning changed returns : Prop) (need : returns → changed)
    (sign : mourning) (unchanged : ¬ changed) : ¬ (mourning → returns) :=
  fun rule => unchanged (need (rule sign))

/-! Jol.2.15 Jol.2.16 Jol.2.17 | joel-h3100t | Does the renewed summons allow everyone at a wedding to stay away?
The call explicitly includes bridegroom and bride along with elders and children. Either spouse answers a proposed universal exemption for people at a wedding. -/
theorem wedding {Person : Type} (marrying called : Person → Prop) (bride : Person)
    (weddingDay : marrying bride) (summons : called bride) :
    ¬ ∀ p, marrying p → ¬ called p :=
  fun exempt => exempt bride weddingDay summons

/-! Jol.2.18 Jol.2.19 Jol.2.20 | joel-h3100t | Does the image of two seas alone prove the distance of the retreat?
The promise joins restored food to the removal of the northern force. The east sea and the further sea give orientations. Even if the two directions are fixed, they do not set a unique distance without a rule tying a length to them. -/
theorem seas {Bearing : Type} (front rear : Bearing) (near far : Nat)
    (different : near ≠ far) :
    ¬ ∃ distance : Bearing → Bearing → Nat,
      distance front rear = near ∧ distance front rear = far := by
  rintro ⟨d,a,b⟩
  exact different (a.symm.trans b)

/-! Jol.2.21 Jol.2.22 Jol.2.23 Jol.2.24 Jol.2.25 | joel-h3100t | Does one full harvest by itself replace several lost years?
The assurance extends to the years consumed by the locusts. Suppose several years each lost the equivalent of one full harvest. One ordinary yield falls short of their total. The passage states no fixed number of equal losses. -/
theorem years (annual yearsLost : Nat) (positive : 0 < annual) (several : 2 ≤ yearsLost) :
    annual < annual * yearsLost := by
  have bound := Nat.mul_le_mul_left annual several
  omega

/-! Jol.2.26 Jol.2.27 | joel-h3100t | What leads from a restored harvest to praise?
The people eat to satisfaction and praise the giver. Read the passage as supplying both provision and recognition. If recognition of the giver is the extra premise, abundance alone leaves that step to be established. -/
theorem praise (filled recognized praises : Prop) (meal : filled)
    (thanks : filled ∧ recognized → praises) : recognized → praises :=
  fun h => thanks ⟨meal,h⟩

/-! Jol.2.28 Jol.2.29 | joel-h3100t | Who is included in the promise about the spirit?
The list passes from sons and daughters, old and young, to servants and handmaids. A servant within the promise is a direct witness against an exclusion by social status. -/
theorem servants {Person : Type} (serves receives : Person → Prop) (p : Person)
    (status : serves p) (promise : receives p) : ¬ ∀ x, serves x → ¬ receives x :=
  fun exclude => exclude p status promise

/-! Jol.2.30 Jol.2.31 Jol.2.32 | joel-h3100t | What follows for a caller among those who see the signs?
The signs precede the day and the promise extends to every caller. A witness who calls falls under the promise. Reversing that implication to make every witness a caller would need another premise. -/
theorem caller {Person : Type} (sees calls saved : Person → Prop)
    (promise : ∀ p, calls p → saved p) (witness : ∃ p, sees p ∧ calls p) :
    ∃ p, sees p ∧ saved p := by
  obtain ⟨p,s,c⟩ := witness
  exact ⟨p,s,promise p c⟩

/-! Jol.3.1 Jol.3.2 Jol.3.3 | joel-h3100t jerusalem | Does gathering all nations imply that each committed the same offense?
The scene brings nations together for judgment over scattering people and dividing land. A summons can include both a party charged with a particular act and another without that charge. Such a case blocks inference of identical charges from attendance. -/
theorem valley {Nation : Type} (called charged : Nation → Prop) (a b : Nation)
    (all : ∀ n, called n) (first : charged a) (other : ¬ charged b) :
    a ≠ b ∧ ¬ ∀ n, called n → charged n :=
  ⟨fun same => other (same ▸ first), fun rule => other (rule b (all b))⟩

/-! Jol.3.4 Jol.3.5 Jol.3.6 Jol.3.7 Jol.3.8 | joel-h3100t tyre sidon jerusalem | What changes in the reversal addressed to the coast?
Tyre, Sidon and the coast are accused of selling people far from home. The promise to raise those people from their destination contradicts an assumption that distant sale makes return impossible. -/
theorem coast {Person : Type} (soldFar returns : Person → Prop)
    (reversal : ∃ p, soldFar p ∧ returns p) : ¬ ∀ p, soldFar p → ¬ returns p := by
  obtain ⟨p,s,r⟩ := reversal
  exact fun rule => rule p s r

/-! Jol.3.9 Jol.3.10 Jol.3.11 Jol.3.12 Jol.3.13 Jol.3.14 | joel-h3100t | Why does the harvest image signal a decision?
The gathering of the nations ends in a picture of ripeness and overflowing vats. Take the full measure of wrongdoing as the stated reason for ripeness and ripeness as the condition for the summons to reap. -/
theorem ripe (full ready reap : Prop) (measure : full) (image : full → ready)
    (call : ready → reap) : reap :=
  call (image measure)

/-! Jol.3.15 Jol.3.16 Jol.3.17 | joel-h3100t jerusalem | Can the same voice shake the earth and offer refuge?
The poem sets cosmic disturbance beside security for a people. Distinguish what is shaken from those sheltered. The simultaneous descriptions defeat a rule excluding all refuge whenever the heavens shake. -/
theorem refuge (shaking shelter : Prop) (sky : shaking) (people : shelter) :
    ¬ (shaking → ¬ shelter) :=
  fun exclude => exclude sky people

/-! Jol.3.18 Jol.3.19 Jol.3.20 Jol.3.21 | joel-h3100t egypt edom jerusalem | Does the spring from the house imply that every neighboring land flourishes?
The spring and flowing channels appear beside desolation in Egypt and Edom. Even one desolate place rules out a universal inference from the existence of the spring to flourishing everywhere. -/
theorem spring {Land : Type} (flourishes : Land → Prop) (egypt : Land) (flows : Prop)
    (fountain : flows) (dry : ¬ flourishes egypt) :
    ¬ (flows → ∀ l, flourishes l) :=
  fun rule => dry (rule fountain egypt)
end Bible.Joel

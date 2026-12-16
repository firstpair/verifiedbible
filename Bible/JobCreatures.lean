import Bible.Fishing
import Bible.StormWisdom
import Bible.JobSpeeches

namespace Bible.JobCreatures

/-! Job.36.27 Job.36.28 Job.36.29 Job.36.30 Job.37.15 Job.37.16 | job elihu | Must the course of the rain be understood by an observer who sees it fall?
Elihu speaks about drops, showers and clouds and then asks about their paths. Reuse the distinction between a course being ordered and its being open to a particular observer. -/
theorem rain {Course : Type} (ordered understood : Course → Prop) (path : Course)
    (pattern : ordered path) (unknown : ¬ understood path) :
    ¬ ∀ c, ordered c → understood c :=
  StormWisdom.hidden ordered understood path pattern unknown

/-! Job.37.6 Job.37.10 Job.37.11 Job.38.28 Job.38.29 Job.38.30 | elihu job | Can frost and flowing water belong to the same sequence?
Read the two reports in order. If liquid and frozen are incompatible at a given moment, the reports have to describe different moments. -/
theorem frost (frozen flows : Nat → Prop) (a b : Nat)
    (exclusive : ∀ t, frozen t → ¬ flows t) (ice : frozen a) (pour : flows b) :
    a ≠ b := fun h => exclusive b (h ▸ ice) pour

/-! Job.38.8 Job.38.9 Job.38.10 Job.38.11 | job | Can the sea advance and still obey the limit set for it?
Take the boundary to be inclusive. A wave reaching it can advance from a lower position and still fail to cross it. -/
theorem boundary (start limit : Nat) (room : start < limit) :
    ∃ crest, start < crest ∧ crest ≤ limit ∧ ¬ limit < crest :=
  ⟨limit, room, Nat.le_refl _, Nat.lt_irrefl _⟩

/-! Job.38.16 Job.38.22 Job.38.25 Job.38.34 | job | Why do the questions about the deep and the clouds ask different things?
Separate access to the deep, knowledge of the path of rain and command of the clouds. A single negative answer defeats a claim to all three powers without deciding the other two. -/
theorem questions (access knows commands : Prop) :
    (¬ access ∨ ¬ knows ∨ ¬ commands) → ¬ (access ∧ knows ∧ commands) := by
  rintro (a | b | c) h
  · exact a h.1
  · exact b h.2.1
  · exact c h.2.2

/-! Job.38.25 Job.38.26 Job.38.27 | job | Does grass in the wilderness require a human witness to the rain?
Apply the earlier counterexample to a proposed rule that all rainy ground is inhabited. The shower, growth and absence of people occur together. -/
theorem wilderness {Place : Type} (rain settled grass : Place → Prop) (desert : Place)
    (shower : rain desert) (empty : ¬ settled desert) (growth : rain desert → grass desert) :
    (∃ p, rain p ∧ grass p ∧ ¬ settled p) ∧ ¬ ∀ p, rain p → settled p := by
  obtain ⟨g,h⟩ := JobSpeeches.desert rain settled grass desert shower empty growth
  exact ⟨⟨desert,shower,g,empty⟩,h⟩

/-! Job.39.31 Job.39.32 Job.39.33 Job.39.34 Job.39.35 Job.40.1 Job.40.2 Job.40.3 | job | Is answering the challenge the same as resolving it?
The first exchange ends with a response in which Job declines to add more. The second begins with a fresh question. This distinguishes speaking in reply from settling the dispute. -/
theorem reply (speaks resolves : Prop) (replyGiven : speaks) (stillOpen : ¬ resolves) :
    ¬ (speaks → resolves) := fun h => stillOpen (h replyGiven)

/-! Job.40.3 Job.40.4 Job.40.5 Job.40.6 Job.40.7 Job.40.8 Job.40.9 | job | Does the final conditional establish the capacity it challenges?
The speech offers an acknowledgment if the whole challenge is met. Granting that conditional does not supply its antecedent. Even with the offer in place, the acknowledgment may be absent. -/
theorem challenge : ∃ meets grants : Prop, (meets → grants) ∧ ¬ meets ∧ ¬ grants :=
  ⟨False, False, id, id, id⟩

/-! Job.40.10 Job.40.11 Job.40.12 Job.40.13 Job.40.14 Job.40.15 Job.40.16 Job.40.17 Job.40.18 | behemoth jordan job | Do the mountain and the brook give incompatible pictures of Behemoth?
The source of grass and the resting place have different roles. Functions assigning those roles can return different places for the same animal. -/
theorem habitat {Place : Type} (mountain brook : Place) (apart : mountain ≠ brook) :
    ∃ food rest : Catalog.Entry → Place,
      food Catalog.behemoth = mountain ∧ rest Catalog.behemoth = brook ∧ food ≠ rest :=
  ⟨fun _ => mountain, fun _ => brook, rfl, rfl, fun h => apart (congrFun h Catalog.behemoth)⟩

/-! Job.40.18 Job.40.19 Job.40.20 Job.40.21 Job.40.22 Job.40.23 Job.40.24 Job.40.25 Job.40.26 Job.40.27 Job.40.28 Job.41.1 | behemoth leviathan jordan job | What changes when the questions turn from the river to Leviathan?
Behemoth stands by the Jordan. The following questions concern a different creature and challenge human mastery. Reuse the comparison with the psalms to distinguish the human speaker’s powers from the maker’s. -/
theorem creatures {Agent : Type} (master : Agent → Catalog.Entry → Prop) (human maker : Agent)
    (limits : ¬ master human Catalog.leviathan) (psalm : master maker Catalog.leviathan) :
    Catalog.behemoth ≠ Catalog.leviathan ∧ human ≠ maker ∧ ¬ ∀ a, master a Catalog.leviathan :=
  ⟨by decide, Fishing.dragon master human maker limits psalm⟩

/-! Job.41.1 Job.41.2 Job.41.3 | job leviathan | Which additional premise connects ownership with the question about repayment?
The speaker claims all things under heaven. The inference needs the further rule that an original gift creating this debt must come from outside what the recipient already owns. -/
theorem repayment {Thing : Type} (owned firstGift : Thing → Prop) (all : ∀ x, owned x)
    (independent : ∀ x, firstGift x → ¬ owned x) : ¬ ∃ x, firstGift x := by
  rintro ⟨x,gift⟩
  exact independent x gift (all x)

/-! Job.41.4 Job.41.5 Job.41.6 Job.41.7 Job.41.8 | leviathan | How does the description move from adjoining scales to a claim about the whole surface?
The poem excludes a gap at every join. A proposed opening would have to occur at some join under this reading. Those two statements are inconsistent. -/
theorem joins {Join : Type} (gap : Join → Prop) (closed : ∀ j, ¬ gap j) :
    ¬ ∃ j, gap j := fun h => h.elim fun j g => closed j g

/-! Job.41.9 Job.41.10 Job.41.11 Job.41.12 Job.41.22 Job.41.23 | leviathan | Where does the image of a boiling pot recur?
The first comparison concerns the creature’s breath and the later one the sea. Counting their positions gives the distance between the images and leaves room for the intervening description. -/
theorem pot (between : Nat) : 11 + between + 1 = 22 ↔ between = 10 := by omega

/-! Job.41.13 Job.41.14 Job.41.15 Job.41.16 Job.41.17 Job.41.18 Job.41.19 Job.41.20 Job.41.21 Job.41.24 Job.41.25 | leviathan | Do the comparisons alone establish that Leviathan has no equal?
The poem builds toward an unrestricted claim. A list of particular examples can establish it only under an extra premise covering every proposed rival. -/
theorem rivals {Creature : Type} (listed equal : Creature → Prop)
    (casesGiven : ∀ x, listed x → ¬ equal x) (coverage : ∀ x, equal x → listed x) :
    ¬ ∃ x, equal x := by
  rintro ⟨x,e⟩
  exact casesGiven x (coverage x e) e

end Bible.JobCreatures

import Canon.Library
import Canon.Episodes

/-! Search the indexed episodes in reading order. A single verse can occur
in two different episodes. Keep the passage and its local address together. -/
namespace Bible.Canon

def namesIn (corpus : Corpus) (passage : List Ref) : List Key :=
  passage.flatMap fun r =>
    match lookup corpus r with
    | some line => line.names
    | none => []

def episodesFor (key : Key) : List (List Ref) :=
  episodes.filter (fun passage => decide (key ∈ namesIn library passage))

def episodesAt (r : Ref) : List (List Ref) :=
  episodes.filter (fun passage => decide (r ∈ passage))

theorem mem_namesIn (corpus : Corpus) (passage : List Ref) (key : Key) :
    key ∈ namesIn corpus passage ↔ ∃ r ∈ passage, r ∈ byName corpus key := by
  simp only [namesIn, List.mem_flatMap, mem_byName]
  apply exists_congr
  intro r
  cases lookup corpus r <;> simp

theorem mem_episodesFor (key : Key) (passage : List Ref) :
    passage ∈ episodesFor key ↔
    passage ∈ episodes ∧ ∃ r ∈ passage, r ∈ byName library key := by
  simp only [episodesFor, List.mem_filter, decide_eq_true_eq, mem_namesIn]

theorem mem_episodesAt (r : Ref) (passage : List Ref) :
    passage ∈ episodesAt r ↔ passage ∈ episodes ∧ r ∈ passage := by
  simp only [episodesAt, List.mem_filter, decide_eq_true_eq]

def storyMarked (r : Ref) : Bool :=
  match lookup library r with
  | some line => decide (Topic.«Story passages» ∈ line.waters)
  | none => false

theorem storyMarked_iff (r : Ref) :
    storyMarked r = true ↔ r ∈ byWater library .«Story passages» := by
  rw [mem_byWater, storyMarked]
  cases lookup library r <;> simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem episodes_marked :
    episodes.all (fun passage => !passage.isEmpty && passage.all storyMarked) = true := by
  decide

theorem episode_tag (passage : List Ref) (h : passage ∈ episodes) :
    passage ≠ [] ∧ ∀ r ∈ passage, r ∈ byWater library .«Story passages» := by
  have ht := List.all_eq_true.mp episodes_marked passage h
  simp only [Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, storyMarked_iff] at ht
  refine ⟨?_, ht.2⟩
  intro he
  have hne := ht.1
  rw [he] at hne
  contradiction

theorem name_in_story (key : Key) (passage : List Ref) :
    passage ∈ episodesFor key ↔
    passage ∈ episodes ∧ ∃ r ∈ passage, r ∈ atWater library key .«Story passages» := by
  rw [mem_episodesFor]
  constructor
  · rintro ⟨hp, r, hr, hn⟩
    exact ⟨hp, r, hr, (same_verse ..).mpr ⟨hn, (episode_tag passage hp).2 r hr⟩⟩
  · rintro ⟨hp, r, hr, h⟩
    exact ⟨hp, r, hr, ((same_verse ..).mp h).1⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- The two readings of the soundings and the anchors overlap at these verses. -/
theorem soundings :
    let starts := [some (⟨.Act,27,27⟩ : Ref), some ⟨.Act,27,26⟩]
    (episodesAt ⟨.Act,27,27⟩).map List.head? = starts ∧
    (episodesAt ⟨.Act,27,28⟩).map List.head? = starts := by
  decide

end Bible.Canon

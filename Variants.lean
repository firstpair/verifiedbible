import Versions
import Variants.Search
import Variants.Library

/-! A subject in a source-language or translated verse has a checked
reading that uses the subject's catalog key in the proposition.
Editorial identifications are kept distinct from proof checking. -/
namespace Bible.Variants
open Canon Register Editions Versions

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem checked (lang : Version) (b : Book) :
    (extra lang b).all (witnessed reader lang) = true := by
  cases lang <;> cases b <;> decide +kernel

theorem extra_iff (lang : Version) (s : Ref) (k : Key) :
    (s,k) ∈ extra lang s.book ↔
      s ∈ reader.names lang k ∧ k.isSubject = true ∧
        ¬ ∃ r ∈ toDouay reader.texts lang s, r ∈ byName library k := by
  rw [← correct]
  exact difference reader lang s k

/-- When the parallel index cannot supply this link, both an
occurrence in the full local text and a theorem are required. -/
theorem distinctive {lang : Version} {s : Ref} {k : Key}
    (h : (s,k) ∈ extra lang s.book) :
    (∃ l, find reader.texts lang s = some l ∧
      ∃ f ∈ l.wording.formsFor k, f.spelling = some k ∧ f.word ≠ "" ∧
        ∃ left right, l.text = left ++ f.word ++ right) ∧
      ∃ item ∈ direct reader lang k s, item.claim :=
  ⟨exact_word (List.all_eq_true.mp (printed lang s.book) _ h),
    local_proof ((extra_iff ..).mp h).1 (List.all_eq_true.mp (checked lang s.book) _ h)⟩

theorem native_subject {k : Key} (subject : k.isSubject = true) (lang : Version) (s : Ref) :
    s ∈ reader.names lang k ↔ ∃ item ∈ direct reader lang k s, item.claim := by
  constructor
  · intro named
    by_cases paired : ∃ r ∈ toDouay reader.texts lang s, r ∈ byName library k
    · obtain ⟨r,parallel,english⟩ := paired
      obtain ⟨item,hit,_,claim⟩ := shared_proof subject named parallel english
      exact ⟨item,hit,claim⟩
    · exact (distinctive ((extra_iff ..).mpr ⟨named,subject,paired⟩)).2
  · rintro ⟨item,hit,_⟩
    exact ((direct_iff ..).mp hit).1

theorem native_water {k : Key} (subject : k.isSubject = true)
    (lang : Version) (s : Ref) (topic : Topic) :
    s ∈ reader.together lang k topic ↔ ∃ item ∈ wet reader lang k topic s, item.claim := by
  rw [reader.same_line, native_subject subject]
  constructor
  · rintro ⟨⟨item,mem,claim⟩,water⟩
    exact ⟨item,(wet_iff ..).mpr ⟨mem,water⟩,claim⟩
  · rintro ⟨item,hit,claim⟩
    obtain ⟨mem,water⟩ := (wet_iff ..).mp hit
    exact ⟨⟨item,mem,claim⟩,water⟩

theorem native_episode {k : Key} (subject : k.isSubject = true)
    (lang : Version) (s anchor : Ref) :
    s ∈ reader.names lang k ∧ s ∈ reader.story lang anchor ↔
      ∃ item ∈ inStory reader lang k anchor s, item.claim := by
  rw [native_subject subject]
  constructor
  · rintro ⟨⟨item,mem,claim⟩,story⟩
    exact ⟨item,(inStory_iff ..).mpr ⟨mem,story⟩,claim⟩
  · rintro ⟨item,hit,claim⟩
    obtain ⟨mem,story⟩ := (inStory_iff ..).mp hit
    exact ⟨⟨item,mem,claim⟩,story⟩

end Bible.Variants

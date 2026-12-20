import Canon.Library

namespace Bible.Canon

/-- A word occurrence is attached to a spelling or title in the indexed verse.
The suffix still contains the rest of the line, including any repetitions. -/
def PrintedAt (key : Key) (r : Ref) : Prop :=
  ∃ v, lookup library r = some v ∧ ∃ f, f ∈ v.wording.formsFor key ∧
    ∃ left right, v.text = left ++ f.word ++ right

/-- The retained title references are recorded separately from printed names. -/
def TitleAt (key : Key) (r : Ref) : Prop :=
  key = Key.lord ∧ ∃ t ∈ titleSources r.book, t.douay = r

theorem retained_iff (r : Ref) :
    (∃ t ∈ titleSources r.book, t.douay = r) ↔
      ∃ line, lookup library r = some line ∧ line.wording.sourceTitle = true := by
  rw [← List.mem_map (f := TitleSource.douay), ← all_retained, source_rows]

/-- Both directions hold for the complete library. Every spelling is a printed
word and every lexical title is either printed or has a source entry. -/
theorem lexical_iff (key : Key) (r : Ref) :
    r ∈ byName library key ∧ key.isSubject = false ↔ PrintedAt key r ∨ TitleAt key r := by
  rw [mem_byName]
  constructor
  · rintro ⟨⟨v,hv,hk⟩, kind⟩
    have used := (indexed_key (indexed_lookup all_indexed hv) key).mpr ⟨hk, kind⟩
    rcases (wording_keys ..).mp used with ⟨f,hf⟩ | ⟨eq, retained⟩
    · exact Or.inl ⟨v, hv, f, hf, printed_word hf⟩
    · exact Or.inr ⟨eq, (retained_iff r).mpr ⟨v,hv,retained⟩⟩
  · have indexed : ∀ v, lookup library r = some v → key ∈ v.wording.keys →
        (∃ line, lookup library r = some line ∧ key ∈ line.names) ∧ key.isSubject = false := by
      intro v hv h
      obtain ⟨hk,kind⟩ := (indexed_key (indexed_lookup all_indexed hv) key).mp h
      exact ⟨⟨v,hv,hk⟩,kind⟩
    rintro (⟨v,hv,f,hf,_⟩ | ⟨eq,source⟩)
    · exact indexed v hv ((wording_keys ..).mpr (Or.inl ⟨f,hf⟩))
    · obtain ⟨v,hv,h⟩ := (retained_iff r).mp source
      exact indexed v hv ((wording_keys ..).mpr (Or.inr ⟨eq,h⟩))

end Bible.Canon

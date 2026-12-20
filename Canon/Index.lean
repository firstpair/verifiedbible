import Canon.Kinds
import Canon.Wording

namespace Bible.Canon

/-- A one-based reader address. The lookup function rejects both zero and overflow. -/
structure Ref where
  book : Book
  chapter : Nat
  verse : Nat
  deriving DecidableEq, Repr

def Ref.code (r : Ref) : String :=
  s!"{r.book.code}.{r.chapter}.{r.verse}"

structure Verse where
  wording : Wording
  names : List Key
  waters : List Topic
  deriving Repr

def Verse.text (v : Verse) := v.wording.text

/-- Each lexical key must be present in the wording and every key
attached to a word must be a lexical tag in this very verse. -/
def Verse.indexed (v : Verse) : Bool :=
  (v.names.all fun k => k.isSubject || decide (k ∈ v.wording.keys)) &&
    v.wording.keys.all fun k => !k.isSubject && decide (k ∈ v.names)

theorem indexed_key {v : Verse} (ok : v.indexed = true) (k : Key) :
    k ∈ v.wording.keys ↔ k ∈ v.names ∧ k.isSubject = false := by
  obtain ⟨necessary, sufficient⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro h
    have p := List.all_eq_true.mp sufficient k h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at p
    exact ⟨p.2,p.1⟩
  · rintro ⟨h, lexical⟩
    have p := List.all_eq_true.mp necessary k h
    simpa [lexical] using p

structure TitleSource where
  douay : Ref
  source : Ref
  language : String
  words : List String
  note : String
  deriving Repr

/-- A bracketed closing note in the Greek edition. The Douay address
    locates the corresponding final verse, whose text excludes this note. -/
structure GreekSubscription where
  greek : Ref
  douay : Ref
  text : String
  forms : List (Key × String)
  deriving Repr

/-- A name marked by STEP as an LXX addition. A source may distinguish
    parts of a single verse. The Douay address is a parallel passage. -/
structure SeptuagintForm where
  key : Key
  source : Ref
  part : String
  douay : Ref
  word : String
  deriving Repr

abbrev Chapter := Array Verse
abbrev Volume := Array Chapter
abbrev Corpus := Book → Volume

def lookup (corpus : Corpus) : Ref → Option Verse
  | ⟨b, c+1, v+1⟩ => (corpus b)[c]?.bind fun chapter => chapter[v]?
  | _ => none

def indexedVolume (vol : Volume) :=
  vol.toList.all fun ch => ch.toList.all Verse.indexed

theorem indexed_lookup {lib : Corpus} (checked : ∀ b, indexedVolume (lib b) = true)
    {r : Ref} {v : Verse} (hv : lookup lib r = some v) : v.indexed = true := by
  rcases r with ⟨b, _ | c, _ | n⟩ <;> try contradiction
  simp only [lookup, Option.bind_eq_some_iff] at hv
  obtain ⟨ch, hc, row⟩ := hv
  have page := List.all_eq_true.mp (checked b) ch (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc))
  exact List.all_eq_true.mp page v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? row))

def sourceRows (b : Book) (vol : Volume) : List Ref :=
  (List.finRange vol.size).flatMap fun c =>
    (List.finRange vol[c].size).filterMap fun v =>
      if (vol[c][v]).wording.sourceTitle then some ⟨b,c.val+1,v.val+1⟩ else none

theorem source_rows (lib : Corpus) (r : Ref) :
    r ∈ sourceRows r.book (lib r.book) ↔
      ∃ line, lookup lib r = some line ∧ line.wording.sourceTitle = true := by
  constructor
  · intro h
    obtain ⟨c, _, row⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, eq⟩ := List.mem_filterMap.mp row
    split at eq
    · rename_i used
      generalize hb : r.book = b at *
      cases Option.some.inj eq
      refine ⟨_, ?_, used⟩
      simp only [lookup, Array.getElem?_eq_getElem c.isLt, Option.bind_some]
      exact Array.getElem?_eq_getElem v.isLt
    · contradiction
  · rintro ⟨line, hv, ht⟩
    rcases r with ⟨b, _ | c, _ | n⟩ <;> try contradiction
    simp only [lookup, Option.bind_eq_some_iff, Array.getElem?_eq_some_iff] at hv
    obtain ⟨ch, ⟨hc,rfl⟩, hn, rfl⟩ := hv
    refine List.mem_flatMap.mpr ⟨⟨c,hc⟩, List.mem_finRange _,
      List.mem_filterMap.mpr ⟨⟨n,hn⟩, List.mem_finRange _, ?_⟩⟩
    exact ite_eq_left ht

/-- Only in-bounds rows enter the index. -/
def rows (corpus : Corpus) : List (Ref × Verse) :=
  Book.all.flatMap fun b =>
    (List.finRange (corpus b).size).flatMap fun c =>
      (List.finRange (corpus b)[c].size).map fun v =>
        (⟨b, c.val+1, v.val+1⟩, ((corpus b)[c.val]'c.isLt)[v.val]'v.isLt)

theorem book_complete (b : Book) : b ∈ Book.all := by
  cases b <;> decide

/-- The indexed relation is exactly the graph of one-based lookup. -/
theorem mem_rows (corpus : Corpus) (r : Ref) (line : Verse) :
    (r, line) ∈ rows corpus ↔ lookup corpus r = some line := by
  constructor
  · intro h
    obtain ⟨b, _, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨c, _, hv⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, _, eq⟩ := List.mem_map.mp hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    simp only [lookup, Array.getElem?_eq_getElem c.isLt, Option.bind_some]
    exact Array.getElem?_eq_getElem v.isLt
  · rintro h
    rcases r with ⟨b, _ | c, _ | v⟩ <;> try contradiction
    simp only [lookup, Option.bind_eq_some_iff, Array.getElem?_eq_some_iff] at h
    obtain ⟨chapter, ⟨hc, rfl⟩, hv, rfl⟩ := h
    exact List.mem_flatMap.mpr ⟨b, book_complete b,
      List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_finRange _,
        List.mem_map.mpr ⟨⟨v, hv⟩, List.mem_finRange _, rfl⟩⟩⟩

def select (corpus : Corpus) (test : Verse → Bool) : List Ref :=
  ((rows corpus).filter fun row => test row.2).map Prod.fst

theorem mem_select (corpus : Corpus) (test : Verse → Bool) (r : Ref) :
    r ∈ select corpus test ↔ ∃ line, lookup corpus r = some line ∧ test line = true := by
  constructor
  · intro h
    obtain ⟨⟨s, line⟩, row, rfl⟩ := List.mem_map.mp h
    have h' := List.mem_filter.mp row
    exact ⟨line, (mem_rows corpus s line).mp h'.1, h'.2⟩
  · rintro ⟨line, h, ht⟩
    exact List.mem_map.mpr ⟨(r, line),
      List.mem_filter.mpr ⟨(mem_rows corpus r line).mpr h, ht⟩, rfl⟩

def byName (corpus : Corpus) (key : Key) :=
  select corpus fun line => decide (key ∈ line.names)

def byWater (corpus : Corpus) (topic : Topic) :=
  select corpus fun line => decide (topic ∈ line.waters)

def atWater (corpus : Corpus) (key : Key) (topic : Topic) :=
  select corpus fun line => decide (key ∈ line.names ∧ topic ∈ line.waters)

theorem mem_byName (corpus : Corpus) (key : Key) (r : Ref) :
    r ∈ byName corpus key ↔ ∃ line, lookup corpus r = some line ∧ key ∈ line.names := by
  simp only [byName, mem_select, decide_eq_true_eq]

theorem mem_byWater (corpus : Corpus) (topic : Topic) (r : Ref) :
    r ∈ byWater corpus topic ↔ ∃ line, lookup corpus r = some line ∧ topic ∈ line.waters := by
  simp only [byWater, mem_select, decide_eq_true_eq]

/-- A combined search may never join a name at one verse to a topic at another. -/
theorem same_verse (corpus : Corpus) (key : Key) (topic : Topic) (r : Ref) :
    r ∈ atWater corpus key topic ↔ r ∈ byName corpus key ∧ r ∈ byWater corpus topic := by
  simp only [atWater, mem_select, decide_eq_true_eq, mem_byName, mem_byWater]
  constructor
  · rintro ⟨line, h, hn, hw⟩
    exact ⟨⟨line, h, hn⟩, ⟨line, h, hw⟩⟩
  · rintro ⟨⟨a, ha, hn⟩, ⟨b, hb, hw⟩⟩
    have eq := Option.some.inj (ha.symm.trans hb)
    subst b
    exact ⟨a, ha, hn, hw⟩

end Bible.Canon

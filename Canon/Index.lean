import Canon.Kinds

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
  text : String
  names : List Key
  waters : List Topic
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

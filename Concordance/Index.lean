import Canon.Index

/-!
Profiles describe editorial identifications and language forms.
A lookup may return several people or places. Following a relationship
retains its label, and does not transfer verse citations between entries.
-/
namespace Bible.Concordance
open Canon

structure Profile where
  key : Key
  english : String
  hebrew : String
  greek : String
  strong : String
  aliases : List String
  kind : String
  era : String
  summary : String
  detail : String
  relations : List (String × List Key)
  deriving Repr

/-- Shared people use the original Verified Talmud value. The Bible's
    other people have a reserved slug prefix in Bible.Catalog. -/
def Profile.shared? (p : Profile) : Option Talmud.Person :=
  match p.key with
  | .person id value => if value.slug = "bible/" ++ id then none else some value
  | .entry _ => none

def Profile.terms (p : Profile) : List String :=
  ([p.key.id, p.english, p.hebrew, p.greek, p.strong] ++ p.aliases ++
    (p.shared?.map Talmud.Person.slug).toList).filter (· != "")

def matching (profiles : List Profile) (term : String) : List Profile :=
  profiles.filter fun p => decide (term ∈ p.terms)

theorem mem_matching (profiles : List Profile) (term : String) (p : Profile) :
    p ∈ matching profiles term ↔ p ∈ profiles ∧ term ∈ p.terms := by
  simp [matching]

theorem empty_query (profiles : List Profile) : matching profiles "" = [] := by
  simp [List.eq_nil_iff_forall_not_mem, mem_matching, Profile.terms]

def byIdentity (profiles : List Profile) (value : Talmud.Person) : List Profile :=
  profiles.filter fun p => decide (p.shared? = some value)

theorem mem_byIdentity (profiles : List Profile) (value : Talmud.Person) (p : Profile) :
    p ∈ byIdentity profiles value ↔ p ∈ profiles ∧ p.shared? = some value := by
  simp [byIdentity]

theorem shared_is_person (p : Profile) (value : Talmud.Person) (h : p.shared? = some value) :
    p.key = .person p.key.id value := by
  unfold Profile.shared? at h
  cases hk : p.key with
  | entry e => simp [hk] at h
  | person id person =>
    rw [hk] at h
    simp only at h
    split at h
    · contradiction
    · rw [Option.some.inj h]
      rfl

def Profile.targets (p : Profile) (label : String) : List Key :=
  p.relations.flatMap fun (kind, keys) => if kind = label then keys else []

/-- A spelling can cover several bearers. Check every target before looking
at its individual occurrences, including targets outside geography and people. -/
def bearerSubjects (p : Profile) : Bool :=
  (p.targets "Bearers").all Key.isSubject

theorem mem_targets (p : Profile) (label : String) (key : Key) :
    key ∈ p.targets label ↔ ∃ targets, (label, targets) ∈ p.relations ∧ key ∈ targets := by
  simp only [Profile.targets, List.mem_flatMap]
  constructor
  · rintro ⟨⟨kind, keys⟩, h, member⟩
    change key ∈ (if kind = label then keys else []) at member
    split at member
    · subst kind
      exact ⟨keys, h, member⟩
    · contradiction
  · rintro ⟨keys, h, member⟩
    exact ⟨(label, keys), h, by simpa using member⟩

def pointingTo (profiles : List Profile) (label : String) (target : Key) :=
  profiles.filter fun p => decide (target ∈ p.targets label)

theorem mem_pointingTo (profiles : List Profile) (label : String) (target : Key) (p : Profile) :
    p ∈ pointingTo profiles label target ↔
    p ∈ profiles ∧ ∃ targets, (label, targets) ∈ p.relations ∧ target ∈ targets := by
  simp only [pointingTo, List.mem_filter, decide_eq_true_eq, mem_targets]

/-- Keep the matching profile with every hit. Two bearers of a spelling
    may have disjoint sets of passages. -/
def occurrences (corpus : Corpus) (profiles : List Profile) (term : String) :
    List (Profile × Ref) :=
  (matching profiles term).flatMap fun p => (byName corpus p.key).map fun r => (p, r)

theorem mem_occurrences (corpus : Corpus) (profiles : List Profile) (term : String)
    (p : Profile) (r : Ref) :
    (p, r) ∈ occurrences corpus profiles term ↔
      p ∈ profiles ∧ term ∈ p.terms ∧ ∃ line, lookup corpus r = some line ∧ p.key ∈ line.names := by
  simp only [occurrences, List.mem_flatMap, List.mem_map, mem_matching, mem_byName,
    Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq, termq⟩, s, addr, rfl, rfl⟩
    exact ⟨hq, termq, addr⟩
  · rintro ⟨hp, termp, addr⟩
    exact ⟨p, ⟨hp, termp⟩, r, addr, rfl, rfl⟩

structure Episode where
  title : String
  refs : List Ref
  deriving Repr

def atAddress (items : List Episode) (r : Ref) : List Episode :=
  items.filter fun item => decide (r ∈ item.refs)

theorem mem_atAddress (items : List Episode) (r : Ref) (item : Episode) :
    item ∈ atAddress items r ↔ item ∈ items ∧ r ∈ item.refs := by
  simp [atAddress]

end Bible.Concordance

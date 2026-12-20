import Canon.Lexical
import Canon.Maritime
import Canon.Subscriptions
import Canon.Septuagint

/-!
The complete Douay–Rheims reader and its editorial name and water indexes.
Use `lookup library ⟨.Jon, 1, 3⟩` for a verse and
`atWater library .jonah .«Ships & boats»` for a query.
-/
namespace Bible.Canon

def textAt (r : Ref) := (lookup library r).map Verse.text

/-- An insertion found in the Challoner text in Project Gutenberg 1581.
The surrounding punctuation and spelling follow the present reader. -/
structure AlternateClause where
  address : Ref
  left : String
  insertion : String
  right : String

def longerReadings : List AlternateClause := [
  ⟨⟨.Jdg, 7, 18⟩, "When the trumpet shall sound in my hand, do you also blow the trumpets on every side of the camp",
    ", and shout together to the Lord and to Gedeon", "."⟩,
  ⟨⟨.Mrk, 8, 6⟩, "", "And he commanded the people to sit down on the ground. ",
    "And taking the seven loaves, giving thanks, he broke, and gave to his disciples for to set before them; and they set them before the people."⟩,
  ⟨⟨.Eph, 1, 18⟩, "The eyes of your heart enlightened, that you may know what the hope is of ",
    "his calling and what are the riches of ", "the glory of his inheritance in the saints."⟩,
  ⟨⟨.Heb, 11, 9⟩, "By faith he abode in the land", " of promise, as in a strange country",
    ", dwelling in cottages, with Isaac and Jacob, the co-heirs of the same promise."⟩
]

set_option maxRecDepth 8192 in
theorem reader_clauses :
    ∀ v ∈ longerReadings,
      textAt v.address = some (v.left ++ v.right) ∧
      textAt v.address ≠ some (v.left ++ v.insertion ++ v.right) := by
  simp only [longerReadings, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  decide

def subscriptionsByName (key : Key) : List GreekSubscription :=
  greekSubscriptions.filter fun note => (note.forms.map Prod.fst).contains key

theorem mem_subscriptions (key : Key) (note : GreekSubscription) :
    note ∈ subscriptionsByName key ↔
    note ∈ greekSubscriptions ∧ ∃ word, (key, word) ∈ note.forms := by
  simp [subscriptionsByName, List.mem_map]

theorem phebe_subscription :
    (subscriptionsByName .phoebe).map GreekSubscription.greek = [⟨.Rom,16,27⟩] ∧
    (⟨.Rom,16,27⟩ : Ref) ∉ byName library .phoebe := by
  constructor
  · decide
  · rw [mem_byName]
    rintro ⟨line, eq, contains⟩
    have keys : (lookup library ⟨.Rom,16,27⟩).map Verse.names =
        some [.god, .jesus, .«jesus-douay», .lord] := rfl
    rw [eq] at keys
    rw [Option.some.inj keys] at contains
    revert contains
    decide

def septuagintByName (key : Key) : List SeptuagintForm :=
  septuagintForms.filter fun form => decide (form.key = key)

theorem mem_septuagint (key : Key) (form : SeptuagintForm) :
    form ∈ septuagintByName key ↔ form ∈ septuagintForms ∧ form.key = key := by
  simp [septuagintByName]

theorem asen_at_hareph :
    (septuagintByName .asen).map (fun f => (f.douay, f.word)) = [(⟨.Neh,7,24⟩, "Ἀσέν")] ∧
    (⟨.Neh,7,24⟩ : Ref) ∈ byName library .jorah ∧
    (⟨.Neh,7,24⟩ : Ref) ∉ byName library .asen := by
  have keys : (lookup library ⟨.Neh,7,24⟩).map Verse.names = some [.jorah] := rfl
  refine ⟨by decide, ?_, ?_⟩
  · rw [mem_byName]
    obtain ⟨line, eq, names⟩ := Option.map_eq_some_iff.mp keys
    exact ⟨line, eq, by rw [names]; decide⟩
  · rw [mem_byName]
    rintro ⟨line, eq, contains⟩
    rw [eq] at keys
    rw [Option.some.inj keys] at contains
    revert contains
    decide

theorem israel_source_parts :
    ((septuagintByName .israel).filter (fun f => f.douay == ⟨.«1Sa»,14,41⟩)).map
        SeptuagintForm.part = ["b", "c"] := by
  decide

theorem first_verse :
    textAt ⟨.Gen, 1, 1⟩ = some "In the beginning God created heaven, and earth." := by
  rfl

theorem final_verse :
    textAt ⟨.Rev, 22, 21⟩ = some "The grace of our Lord Jesus Christ be with you all. Amen." ∧
    textAt ⟨.Rev, 22, 22⟩ = none := by
  exact ⟨rfl, rfl⟩

theorem embarkation :
    (⟨.Jon, 1, 3⟩ : Ref) ∈ atWater library .jonah .«Ships & boats» := by
  rw [same_verse, mem_byName, mem_byWater]
  constructor
  · exact ⟨_, rfl, by decide⟩
  · exact ⟨_, rfl, by decide⟩

theorem basin_is_not_shore :
    (⟨.«1Ch», 18, 8⟩ : Ref) ∈ atWater library .«molten-sea» .«Solomon’s Sea» ∧
    (⟨.«1Ch», 18, 8⟩ : Ref) ∉ byWater library .«Seas & shores» := by
  rw [same_verse, mem_byName, mem_byWater, mem_byWater]
  constructor
  · exact ⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩⟩
  · rintro ⟨line, eq, contains⟩
    have h : (lookup library ⟨.«1Ch», 18, 8⟩).map Verse.waters =
        some [.«Solomon’s Sea», .«Kings and Chronicles»] := rfl
    rw [eq] at h
    have hw := Option.some.inj h
    rw [hw] at contains
    contradiction

section
set_option maxRecDepth 8192

/-- The Douay alphabetic Psalm has exactly 22 stanzas of eight lines.
    Both coordinates are zero-based and the reader address is one-based. -/
theorem psalm_stanzas (v : Nat) :
    (∃ line, (⟨.Psa, 118, v⟩, line) ∈ rows library) ↔
    ∃ stanza : Fin 22, ∃ offset : Fin 8, v = 8 * stanza.val + offset.val + 1 := by
  simp only [mem_rows]
  cases v with
  | zero =>
    constructor
    · rintro ⟨_, h⟩
      contradiction
    · rintro ⟨s, t, h⟩
      omega
  | succ n =>
    change (∃ line, BPsa.chapter118[n]? = some line) ↔ _
    have len : BPsa.chapter118.size = 176 := rfl
    constructor
    · rintro ⟨line, h⟩
      have hlt := (Array.getElem?_eq_some_iff.mp h).choose
      exact ⟨⟨n / 8, by omega⟩, ⟨n % 8, by omega⟩, by dsimp; omega⟩
    · rintro ⟨s, t, h⟩
      exact ⟨_, Array.getElem?_eq_getElem (by omega : n < BPsa.chapter118.size)⟩

/-- In the Douay text the ships and the dragon share a single verse. -/
theorem ships_and_dragon :
    (⟨.Psa, 103, 26⟩ : Ref) ∈ atWater library .leviathan .«Ships & boats» ∧
    (⟨.Psa, 103, 26⟩ : Ref) ∈ byWater library .«Fish & fishing» := by
  rw [same_verse, mem_byName, mem_byWater, mem_byWater]
  exact ⟨⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩⟩, ⟨_, rfl, by decide⟩⟩

/-- The two punctuation patterns of the thanksgiving in the four rescues. -/
theorem merchant_refrain :
    textAt ⟨.Psa, 106, 8⟩ = textAt ⟨.Psa, 106, 21⟩ ∧
    textAt ⟨.Psa, 106, 15⟩ = textAt ⟨.Psa, 106, 31⟩ ∧
    textAt ⟨.Psa, 106, 31⟩ = some
      "Let the mercies of the Lord give glory to him, and his wonderful works to the children of men." ∧
    textAt ⟨.Psa, 106, 8⟩ = some
      "Let the mercies of the Lord give glory to him: and his wonderful works to the children of men." := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end Bible.Canon

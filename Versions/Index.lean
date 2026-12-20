import Editions.Index
import Canon.Episodes

/-!
Verse numbers, subjects, water passages and episodes in each non-English
edition. The original-language texts are shared with Editions. Translation
tokens retain punctuation and spacing. The point of reference in all five
editions is the Douay register.
-/
namespace Bible.Versions
open Canon Editions

inductive Version where
  | he
  | el
  | la
  | it
  | ru
  deriving DecidableEq, Repr

def Version.all : List Version := [.he,.el,.la,.it,.ru]
def Version.code : Version → String
  | .he => "he"
  | .el => "el"
  | .la => "la"
  | .it => "it"
  | .ru => "ru"

theorem version_complete (lang : Version) : lang ∈ Version.all := by
  cases lang <;> decide

/-- The translation files use one space between successive words. -/
def translation (text : String) (links : List (Nat × Nat)) : Line :=
  ⟨text, text.splitOn " ", links⟩

/-- Each story is identified by its opening Douay address, in the same
book. Store explicit changes to verse numbers between every pair of
editions. An empty list in a change is an explicit gap. -/
structure Note where
  names : List Key
  waters : List Topic
  stories : List (Nat × Nat)
  changes : List (Version × List (Nat × Nat))
  deriving Repr

def blank : Note := ⟨[],[],[],[]⟩
abbrev Notes := Array (Array Note)

def annotation (index : Notes) : Ref → Note
  | ⟨_,c+1,v+1⟩ => ((index[c]?).bind fun page => page[v]?).getD blank
  | _ => blank

def points (b : Book) (coords : List (Nat × Nat)) : List Ref :=
  coords.map fun p => ⟨b,p.1,p.2⟩

def Note.anchors (note : Note) (b : Book) : List Ref := points b note.stories

def Note.project (note : Note) (lang : Version) (r : Ref) : List Ref :=
  match note.changes.lookup lang with
  | some coords => points r.book coords
  | none => [r]

def sharedStory (anchor : Ref) (refs : List Ref) : Bool :=
  episodes.any fun passage =>
    decide (passage.head? = some anchor) && refs.any fun r => decide (r ∈ passage)

def Note.valid (note : Note) (b : Book) (l : Line) : Bool :=
  (note.names.all fun k => k.isSubject || decide (k = .lord)) &&
    (decide (Topic.«Story passages» ∈ note.waters) == !note.stories.isEmpty) &&
    (note.anchors b).all fun anchor => sharedStory anchor (l.douay b)

def validNotes (b : Book) (t : Text) (index : Notes) : Bool :=
  (inVolume b t).all fun p => (annotation index p.1).valid b p.2

/-- Use the source chapter and verse to look up the passage in a
second edition. A book absent from that second edition has no passages. -/
def project (dest : Version) (t : Text) (index : Notes) (r : Ref) : List Ref :=
  if t.isEmpty then [] else (annotation index r).project dest r

/-- Every recorded target exists, stays in the book, and points back. -/
def returns (src dst : Version) (a b : Text) (ia ib : Notes) (book : Book) : Bool :=
  (inVolume book a).all fun p =>
    (project dst b ia p.1).all fun s =>
      decide (s.book = book) &&
        (find (fun (_ : Version) _ => b) dst s).isSome &&
        decide (p.1 ∈ project src a ib s)

theorem sharedStory_iff (anchor : Ref) (refs : List Ref) :
    sharedStory anchor refs = true ↔
      ∃ passage ∈ episodes, passage.head? = some anchor ∧ ∃ r ∈ refs, r ∈ passage := by
  simp [sharedStory, List.any_eq_true]

end Bible.Versions

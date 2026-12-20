import Psalter.Verses
import Bible.PausesInThePsalms
import Bible.PsalmInscriptions
import Bible.PsalmsOfRelease

namespace Bible.Psalter
open Canon
open PausesInThePsalms (cue sites)
open PsalmInscriptions (opening phrase)

set_option maxRecDepth 24576
set_option maxHeartbeats 20000000

def Line.closing (l : Line) : Ref := (l.further.getLast?.getD l.first).douay

def Line.marker (l : Line) := (l.closing.chapter, l.closing.verse)

def marked (key : Catalog.Entry) : List Line :=
  (verses book).filter fun l => l.words.contains (cue key)

/-- Scan every word, including any repeated occurrences in one line.
The Douay address is that of the closing clause. -/
theorem all_pauses :
    (marked Catalog.selah).map Line.marker = sites Catalog.selah ∧
    ((verses book).map (fun l => l.words.count (cue Catalog.selah))).sum = 71 := by
  decide

theorem middle_pauses :
    ((marked Catalog.selah).filter (fun l => l.words.getLast? != some (cue Catalog.selah))).map
      (fun l => (l.marker, (l.words.dropWhile (· != cue Catalog.selah))[1]?)) =
      [((54,20), some "אשר"), ((56,4), some "ישלח")] := by
  decide

def wordsAt (r : Ref) := ((findLine book r).map Line.words).getD []

theorem double_direction :
    (wordsAt (ps 9 17)).reverse.take 2 = [cue Catalog.selah, cue Catalog.higgaion] ∧
    (wordsAt (ps 9 21)).getLast? = some (cue Catalog.selah) ∧
    cue Catalog.higgaion ∉ wordsAt (ps 9 21) := by
  decide

def inscriptions := [Catalog.maskil, Catalog.miktam, Catalog.«al-taschith», Catalog.gittith,
  Catalog.sheminith, Catalog.shiggaion, Catalog.«shushan-eduth», Catalog.«jonath-elem-rechokim»,
  Catalog.alamoth, Catalog.«muth-labben»]

def inOrder (pattern : List String) (words : List String) : Bool :=
  (List.range words.length).any fun start =>
    decide ((words.drop start).take pattern.length = pattern)

def openingsFor (key : Catalog.Entry) :=
  (book.toList.filterMap (fun ch => ch[0]?)).filterMap fun l =>
    if inOrder (phrase key) l.words then some l.first.douay.chapter else none

theorem titles :
    inscriptions.all (fun k => decide (openingsFor k = opening k)) = true := by
  decide

theorem inscription_sites {k : Catalog.Entry} (h : k ∈ inscriptions) :
    openingsFor k = opening k := of_decide_eq_true (List.all_eq_true.mp titles k h)

theorem sung_in_body :
    (wordsAt (ps 47 8)).getLast? = (phrase Catalog.maskil).head? ∧
    46 ∉ openingsFor Catalog.maskil := by
  decide

/-- Preserve attached letters in the forms selected for the index.
This checks the occurrences claimed by the readings, without treating
every homograph in a title as referring to the underworld. -/
def concordant (r : Ref) (entry : (Nat × Nat) × List String) : Bool :=
  (findLine book r).any fun l =>
    decide (l.ref = r) &&
    (l.clauses.any fun row => decide (row.part.douay = ps entry.1.1 entry.1.2)) &&
    decide (List.Sublist entry.2 l.words)

def attested (key : Catalog.Entry) (refs : List Ref) : Bool :=
  let entries := PsalmsOfRelease.readings key
  decide (entries.length = refs.length) && (refs.zip entries).all fun (r,e) => concordant r e

theorem underworld :
    attested Catalog.sheol
      [ps 6 6, ps 9 18, ps 16 10, ps 18 6, ps 30 4, ps 30 10, ps 31 18,
       ps 49 10, ps 49 15, ps 49 16, ps 55 16, ps 55 24, ps 86 13, ps 88 4,
       ps 89 49, ps 103 4, ps 116 3, ps 139 8, ps 141 7] = true ∧
    attested Catalog.abaddon [ps 88 12] = true := by
  decide

theorem closing_call (ending : List String) :
    Talmud.RecitationOpinions.support Talmud.Catalog.rava Talmud.Catalog.«rav-huna» ++ ending =
      wordsAt (ps 150 6) ↔ ending = PsalmsOfRelease.words Catalog.alleluia := by
  have words : wordsAt (ps 150 6) = ["כל","הנשמה","תהלל","יה","הללו","יה"] := by decide
  rw [words]
  exact PsalmsOfRelease.breath ending

end Bible.Psalter

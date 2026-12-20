import Versions.Library
import Versions.Alignment

/-!
The three complete translations and the two original-language editions
share one native concordance. Look up a text with Editions.find, its
local index with reader.note, and the proofs of the corresponding
passages with reader.proofs.
-/
namespace Bible.Versions
open Canon Register Citations

def reader : Library := ⟨texts, indexes, valid, checked, annotated, back⟩

theorem hebrew : reader.texts .he = Editions.texts .he := by
  funext b
  cases b <;> rfl

theorem greek : reader.texts .el = Editions.texts .el := by
  funext b
  cases b <;> rfl

theorem verse_coverage {lang : Version} {s : Ref} {l : Editions.Line}
    (found : Editions.find reader.texts lang s = some l) :
    ∃ item ∈ reader.proofs lang s, item.claim :=
  reader.every_line hebrew found

theorem at_water {lang : Version} {s : Ref} {t : Topic}
    (h : s ∈ reader.waters lang t) : ∃ item ∈ reader.proofs lang s, item.claim := by
  obtain ⟨⟨l,found⟩,_⟩ := (reader.mem_waters ..).mp h
  exact verse_coverage found

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000

/-- A name attached to an independent reading must occur as a constant
of its theorem type. The general title index is handled separately. -/
theorem local_subjects : supplement.all (fun p =>
    (reader.note .ru p.1).names.all fun k => !k.isSubject || decide (k ∈ p.2.keys)) = true := by
  decide +kernel

theorem unpaired_name {s : Ref} {k : Key} (hk : k.isSubject = true)
    (named : s ∈ reader.names .ru k) (gap : Editions.toDouay reader.texts .ru s = []) :
    ∃ item ∈ reader.proofs .ru s, k ∈ item.keys ∧ item.claim := by
  obtain ⟨⟨l,found⟩,linked⟩ := (reader.mem_names ..).mp named
  obtain ⟨item,hi,claim⟩ := (local_coverage s).mpr ((reader.unpaired_iff found).mpr gap)
  have registered := ((additional_iff ..).mp hi).2
  have hit := List.all_eq_true.mp (List.all_eq_true.mp local_subjects (s,item) registered) k linked
  refine ⟨item, List.mem_append_right _ hi, ?_, claim⟩
  simpa [hk] using hit

theorem all_translated : ∀ b, verifiedPlaces reader b = true := by
  intro b
  cases b <;> decide +kernel

theorem quotation_complete (lang : Translation) (c : Citation) :
    c ∈ directory ↔ ∃ s, c ∈ atTranslation lang s :=
  Library.quotation_iff all_translated lang c

theorem translation_reading {lang : Translation} {s : Ref} {c : Citation}
    (h : c ∈ atTranslation lang s) :
    s ∈ reader.parallels .he lang.version c.text.hebrew ∧
    (∃ l, Editions.find Editions.texts .he c.text.hebrew = some l ∧
      (l.words.drop c.text.offset).take c.text.length = c.text.sourceWords) ∧
    c.text.checks ∧ 3 ≤ c.text.sourceWords.length ∧
    ∃ r ∈ c.refs, r ∈ Editions.toDouay reader.texts lang.version s ∧
      ∃ a ∈ companions c, ∃ link ∈ c.text.imports, ∃ item ∈ arguments r,
        item.name = a.name ∧ link ∈ item.imports ∧ item ∈ reader.proofs lang.version s ∧
        item.claim := by
  obtain ⟨p,words,conditions,size,r,hr,pair,a,ha,link,used,item,hi,name,imports,mem,claim⟩ :=
    Library.shared_translation all_translated h
  exact ⟨p,words,conditions,size,r,hr,pair,a,ha,link,used,item,hi,name,imports,
    List.mem_append_left _ (List.mem_map.mpr ⟨(r,item),mem,rfl⟩),claim⟩

/-- The dog accompanies the travellers before they reach the Tigris.
The episode begins at the river and the name is kept there. -/
theorem tigris :
    reader.parallels .ru .la ⟨.Tob,6,2⟩ = [⟨.Tob,6,1⟩] ∧
    Key.tigris ∈ (reader.note .ru ⟨.Tob,6,2⟩).names ∧
    Key.tigris ∉ (reader.note .ru ⟨.Tob,5,17⟩).names ∧
    (reader.note .ru ⟨.Tob,6,2⟩).anchors .Tob = [⟨.Tob,6,1⟩] := by
  decide +kernel

theorem storm :
    Editions.toDouay reader.texts .la ⟨.Sir,33,1⟩ = [⟨.Sir,33,1⟩,⟨.Sir,33,2⟩] ∧
    Topic.«Ships & boats» ∉ (reader.note .la ⟨.Sir,33,1⟩).waters ∧
    Topic.«Ships & boats» ∈ (reader.note .la ⟨.Sir,33,2⟩).waters := by
  decide +kernel

theorem both_soundings :
    ∀ lang : Version, lang ≠ .he →
    (reader.note lang ⟨.Act,27,27⟩).stories = [(27,27),(27,26)] ∧
    (reader.note lang ⟨.Act,27,28⟩).stories = [(27,27),(27,26)] := by
  intro lang h
  cases lang <;> first | contradiction | decide +kernel

end Bible.Versions

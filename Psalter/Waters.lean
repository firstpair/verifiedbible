import Psalter.Verses
import Psalter.Images
import Canon

namespace Bible.Psalter
open Canon

/-- Use the actual Hebrew line at the selected address. -/
def agreesAt (douay r : Ref) : Bool :=
  (findLine book r).any fun l =>
    decide (l.ref = r) && l.clauses.any fun row => decide (row.part.douay = douay)

theorem agreed {douay r : Ref} (h : agreesAt douay r = true) :
    r ∈ parallels rows .en .he douay := by
  simp only [agreesAt, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨l, found, hr, row, hm, eq⟩ := h
  apply (mem_parallels ..).mpr
  refine ⟨row, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, in_verses found, hm⟩),
    congrArg some eq, ?_⟩
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
  exact congrArg some hr

def waterTopic : Topic := .«Water in the Psalms»

def imageMarked (a : Image) : Bool :=
  (lookup library a.douay).any (fun line => decide (waterTopic ∈ line.waters)) &&
    decide (a.hebrew ≠ []) && a.hebrew.all (agreesAt a.douay)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem all_images : images.length = 170 ∧ images.all imageMarked = true := by
  decide

theorem image_match {a : Image} (h : a ∈ images) :
    a.douay ∈ byWater library waterTopic ∧ a.hebrew ≠ [] ∧
      ∀ r ∈ a.hebrew, a.douay ∈ parallels rows .he .en r := by
  have ok := List.all_eq_true.mp all_images.2 a h
  simp only [imageMarked, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ok
  refine ⟨(mem_byWater ..).mpr ok.1.1, ok.1.2, fun r hr => ?_⟩
  exact (reciprocal ..).mp (agreed (ok.2 r hr))

/-- Search by the Hebrew address of an image, with a name required on
    the same water passage of the English index. -/
def waterWith (key : Key) (r : Ref) :=
  images.filter fun a =>
    decide (r ∈ a.hebrew) && (lookup library a.douay).any (fun v => decide (key ∈ v.names))

theorem mem_waterWith (a : Image) (key : Key) (r : Ref) :
    a ∈ waterWith key r ↔ a ∈ images ∧ r ∈ a.hebrew ∧
      a.douay ∈ parallels rows .he .en r ∧ a.douay ∈ atWater library key waterTopic := by
  simp only [waterWith, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Option.any_eq_true, same_verse, mem_byName]
  constructor
  · rintro ⟨h, hr, named⟩
    exact ⟨h, hr, (image_match h).2.2 r hr, named, (image_match h).1⟩
  · rintro ⟨h, hr, _, named, _⟩
    exact ⟨h, hr, named⟩

/-- Martini separates the ships and the creature. Only the second clause
    is quoted in the Talmud passage about Leviathan. -/
theorem ships_and_leviathan :
    (waterWith .leviathan (ps 104 26)).map Image.douay = [ps 103 26] ∧
    (findLine book (ps 104 26)).map Line.words =
      some ["שם","אניות","יהלכון","לויתן","זה","יצרת","לשחק","בו"] ∧
    (findLine book (ps 104 26)).bind (fun l => (l.window 0 3).map (places · .it)) =
      some [ps 103 26] ∧
    (findLine book (ps 104 26)).bind (fun l => (l.window 3 5).map (places · .it)) =
      some [ps 103 27] := by
  decide

def voyage (c : Nat) := (List.range 10).map (fun n => ps c (n+23))

theorem merchants :
    voyage 106 ∈ episodes ∧
    (images.filter (fun a => decide (a.douay ∈ voyage 106))).flatMap Image.hebrew = voyage 107 ∧
    (findLine book (ps 107 23)).map Line.words =
      some ["יורדי","הים","באניות","עשי","מלאכה","במים","רבים"] ∧
    (findLine book (ps 107 30)).map Line.words =
      some ["וישמחו","כי","ישתקו","וינחם","אל","מחוז","חפצם"] := by
  decide

end Bible.Psalter

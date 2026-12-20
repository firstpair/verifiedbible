import Versions.Index

/-! Inventory of reviewed gaps. Do not silently treat a verse with the
same number as a parallel. Texts with no separate content (including
two Martini punctuation marks in Sirach) are absent slots, not gaps. -/
namespace Bible.Versions
open Canon

def unpaired : Version → Book → List Ref
  | .he, b => Editions.withoutParallel .he b
  | .ru, .Gen => [⟨.Gen,49,32⟩]
  | .ru, .Jos => points .Jos [(24,34),(24,35),(24,36)]
  | .ru, .Tob => points .Tob [(4,1),(4,6),(5,8),(12,4),(14,15)]
  | .ru, .Jdt => points .Jdt [
      (1,14),(1,15),(1,16),(2,7),(2,8),(2,9),(2,12),(2,13),(4,3),(6,5),
      (7,6),(7,9),(7,14),(7,15),(7,18),(7,19),(7,22),(7,32),
      (8,14),(8,21),(8,22),(8,23),(8,29),(8,30),(9,3),(10,9),(10,20),
      (10,22),(11,4),(11,14),(14,8),(14,9)]
  | .ru, .Psa => points .Psa [(151,1),(151,2),(151,3),(151,4),(151,5),(151,6),(151,7)]
  | .ru, .Pro => [⟨.Pro,13,14⟩]
  | .ru, .Sir => [⟨.Sir,3,19⟩]
  | .ru, .Bar => [⟨.Bar,6,1⟩]
  | _, _ => []

theorem count_unpaired :
    (Book.all.flatMap (unpaired .ru)).length = 51 ∧
    (Book.all.flatMap (unpaired .he)).length = 2 ∧
    (Book.all.flatMap (unpaired .el)).length = 0 ∧
    (Book.all.flatMap (unpaired .la)).length = 0 ∧
    (Book.all.flatMap (unpaired .it)).length = 0 := by
  decide

end Bible.Versions

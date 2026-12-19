import Canon.Library
import Canon.Episodes

/-!
The complete Douay–Rheims reader and its editorial name and water indexes.
Use `lookup library ⟨.Jon, 1, 3⟩` for a verse and
`atWater library .jonah .«Ships & boats»` for a query.
-/
namespace Bible.Canon

def textAt (r : Ref) := (lookup library r).map Verse.text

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

end Bible.Canon

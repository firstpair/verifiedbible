import Bible.Catalog
import VerifiedTalmud.AbahuAndAbayeOnTheTwoFaces
import VerifiedTalmud.MichaelPleadsForTheGood

namespace Bible.FiguresAtTheRiver

/-! Ezk.9.3 Ezk.10.4 Ezk.10.18 Ezk.10.19 Ezk.11.22 | cherubim | Which movement reverses the passage to the threshold?
At first the glory rises from the figure to the threshold. It then leaves the threshold and stands over the figures. The east gate follows. The endpoints of the first two movements match in reverse order. Taking the gate into account makes a longer route. -/
theorem threshold (above : Catalog.Entry → Nat)
    (sill gate : Nat)
    (apart : above Catalog.cherubim ≠ sill)
    (exitGate : gate ≠ above Catalog.cherubim) :
    let first := [above Catalog.cherubim,sill]
    let next := [sill,above Catalog.cherubim]
    first.reverse = next ∧ first ≠ next ∧ (first ++ next.tail ++ [gate]).getLast? ≠ first.head? := by
  simp [apart,exitGate]

/-! Ezk.10.1 Ezk.10.2 Ezk.10.3 Ezk.10.4 Ezk.10.5 | cherubim | How far does the sound of the wings reach beyond the named inner court?
The cloud fills the inner court while the figures are on the right of the house. The sound of the wings reaches the outer court. With the outer court farther out, the hearing range reaches past the stated inner boundary. The text does not set an outer bound on the cloud. -/
theorem courts (inner outer : Nat)
    (heard : Catalog.Entry → Nat)
    (farther : inner < outer)
    (sound : outer ≤ heard Catalog.cherubim) :
    inner < heard Catalog.cherubim ∧ ∃ cloud : Nat, inner ≤ cloud ∧ cloud < heard Catalog.cherubim := by
  exact ⟨by omega,inner,Nat.le_refl inner,by omega⟩

/-! Ezk.10.2 Ezk.10.6 Ezk.10.7 Ezk.10.8 | cherubim | How does the hand that passes the coals enter the discussion of Michael’s plea?
The order sends the man in linen between the wheels. The quotation of verse 7 names the figure reaching for the fire. It places the quoted transfer after the decree that includes even the good. In the imported model a plea is effective precisely if made without that inclusion. -/
theorem fire (plea included : Bool) :
    let reaching := fun (k : Catalog.Entry) => if k = Catalog.cherubim then ["וישלח","הכרוב","את","ידו"] else []
    ((Talmud.MichaelPleadsForTheGood.paragraph2.drop 53).take 4 = reaching Catalog.cherubim ∧
       Talmud.MichaelPleadsForTheGood.goodSaveNation plea included = true) ↔
      plea = true ∧ included = false := by
  dsimp only
  rw [and_iff_right (by decide)]
  obtain ⟨excluded,permitted⟩ := (Talmud.MichaelPleadsForTheGood.consequence plea).2
  cases included
  · cases plea
    · decide
    · rw [permitted]
      decide
  · rw [excluded]
    simp

/-! Ezk.10.9 Ezk.10.15 Ezk.10.16 Ezk.10.17 Ezk.10.19 Ezk.10.20 Ezk.11.22 Sir.49.10 | cherubim chebar | Can the wheels by the river move during a complete standstill of the figures?
The wheels go with the figures and stand with them. The prophet identifies these with the living creature at Chobar and the later account recalls a chariot. Taking motion and rest as the two states, the two directions of the description force agreement at each time. -/
theorem wheels (move : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (roll : Nat → Prop)
    (go : ∀ t, move Catalog.cherubim Catalog.chebar t → roll t)
    (stop : ∀ t, ¬ move Catalog.cherubim Catalog.chebar t → ¬ roll t) :
    ∀ t, roll t ↔ move Catalog.cherubim Catalog.chebar t := by
  intro t
  exact ⟨fun h => Classical.byContradiction fun still => stop t still h,go t⟩

def firstFace (k : Catalog.Entry) := if k = Catalog.cherubim then "כרוב" else ""

/-! Ezk.10.14 Ezk.41.18 Ezk.41.19 | cherubim | Which faces in the later carving occur together in the earlier list of four?
In the vision the second and third faces are man and lion. The wall carving has this pair. The Talmud asks about the first two faces with the same introductory word twice. The two nouns in the question differ, even though the discussion compares the faces. -/
theorem twoFaces (startAt : Nat) :
    let four := [firstFace Catalog.cherubim,"אדם","אריה","נשר"]
    let words := Talmud.AbahuAndAbayeOnTheTwoFaces.words
    ((four.drop startAt).take 2 = ["אדם","אריה"] ∧ words[27]? ≠ words[29]?) ↔ startAt = 1 := by
  have pos := Talmud.AbahuAndAbayeOnTheTwoFaces.textualCase.2
  rw [pos.1] at pos
  have diff : Talmud.AbahuAndAbayeOnTheTwoFaces.words[27]? ≠
      Talmud.AbahuAndAbayeOnTheTwoFaces.words[29]? := pos.2.2
  dsimp only
  rw [and_iff_left diff]
  match startAt with
  | 0 | 1 | 2 | 3 => decide
  | n+4 => simp

/-! Ezk.41.18 Ezk.41.19 Ezk.41.20 Ezk.41.25 | cherubim | How many intervening palms result from a row that begins and ends with a cherub?
In the arrangement on wall and doors, a palm intervenes between two adjacent figures. In a linear row with one palm in each gap the number of visible faces on the figures is twice the number of palms plus two. The count assumes one row with both ends visible. -/
theorem palms (figures : Catalog.Entry → Nat)
    (palms : Nat)
    (row : figures Catalog.cherubim = palms + 1) :
    2 * figures Catalog.cherubim = 2 * palms + 2 ∧ palms < figures Catalog.cherubim := by
  omega

/-! Ezk.28.14 Ezk.28.16 | cherubim | Can protection on the holy mountain and expulsion from it have the same time in the lament over Tyre?
The lament places the covering cherub on the mountain before describing the iniquity of commerce and the casting out. A reading with presence at one stage and exclusion at another requires distinct stages. Their numerical order needs its own premise. -/
theorem mountain (present : Catalog.Entry → Nat → Prop)
    (before after : Nat)
    (placed : present Catalog.cherubim before)
    (removed : ¬ present Catalog.cherubim after) : before ≠ after := by
  exact fun h => removed (h ▸ placed)

end Bible.FiguresAtTheRiver

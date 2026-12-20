import Bible.Catalog
import VerifiedTalmud.BenSiraGoodSayings
import VerifiedTalmud.SolomonHandles

namespace Bible.WisdomSpeakers

/-! Ecc.1.1 Ecc.1.2 Ecc.1.12 Ecc.7.28 Ecc.12.8 Ecc.12.9 | ecclesiastes-speaker david jerusalem | Which voice links the opening, the inquiry and the closing declaration of vanity?
The speaker is introduced as a son of David and describes his reign over Israel in Jerusalem. Ecclesiastes names the speaker of the opening saying and of the inquiry, then identifies him as a teacher in the closing passage. The repeated attribution ties these roles to the same voice. -/
theorem voice (opening inquiry closing : Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (teaches : Talmud.Person → Prop)
    (heading : opening = Catalog.«ecclesiastes-speaker»)
    (search : inquiry = Catalog.«ecclesiastes-speaker»)
    (last : closing = Catalog.«ecclesiastes-speaker»)
    (line : father opening = Catalog.david)
    (king : rules opening Catalog.jerusalem)
    (taught : teaches closing) :
    father inquiry = Catalog.david ∧ rules closing Catalog.jerusalem ∧ teaches inquiry ∧
    [opening,inquiry,closing].eraseDups = [Catalog.«ecclesiastes-speaker»] := by
  rw [heading] at line king
  rw [last] at taught
  rw [heading,search,last]
  exact ⟨line,king,taught,by decide⟩

/-! Ecc.12.9 | ecclesiastes-speaker solomon | Which additional identification carries the teaching of Ecclesiastes into the comparison with Solomon’s handles?
The discussion names Solomon. A reading that takes the speaker to represent Solomon can use that attribution without equating their catalog entries. In the comparison a change in the presence of handles marks a change of period. -/
theorem teaching (readAs : Talmud.Person → Talmud.Person)
    (attribution : readAs Catalog.«ecclesiastes-speaker» = Catalog.solomon)
    (first second : Bool) :
    (Talmud.SolomonHandles.inPassage (readAs Catalog.«ecclesiastes-speaker») = true ∧
     Talmud.SolomonHandles.hasHandles first ≠ Talmud.SolomonHandles.hasHandles second) ↔ first ≠ second := by
  obtain ⟨people,change⟩ := Talmud.SolomonHandles.consequence first second
  rw [attribution]
  exact ⟨fun h => change.mp h.2,fun h => ⟨people.2.2.2.1,change.mpr h⟩⟩

/-! Sir.50.29 Sir.51.1 | jesus-ben-sirach sirach-father | Does the attribution to Ben Sira refer to the writer or to the father named in his signature?
The two headings describe Jesus as the son of Sirach. Under this reading of the signature, the person identified by the discussion of Ben Sira is the author. The separate key for his father fails the same name test. -/
theorem signature (author : Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (writer : author = Catalog.«jesus-ben-sirach»)
    (signature : father author = Catalog.«sirach-father»)
    (p : Talmud.Person)
    (choice : p = author ∨ p = father author) :
    Talmud.BenSiraGoodSayings.inPassage p = true ↔ p = author := by
  rw [signature] at choice
  rw [writer] at choice ⊢
  rcases choice with h | h
  · rw [h]
    exact ⟨fun _ => rfl,fun _ => (Talmud.BenSiraGoodSayings.consequence false false).1.2.1⟩
  · rw [h]
    decide

end Bible.WisdomSpeakers

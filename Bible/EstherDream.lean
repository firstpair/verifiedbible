import Bible.Catalog

namespace Bible.EstherDream

inductive Image where
  | fountain | river | light | sun | dragons
  deriving DecidableEq

def reading : Image → List Talmud.Person
  | .dragons => [Catalog.mordecai, Catalog.haman]
  | _ => [Catalog.esther]

/-! Est.11.5 Est.11.6 Est.11.7 Est.11.8 Est.11.9 Est.11.10 Est.11.11 Est.10.4 Est.10.5 Est.10.6 Est.10.7 Est.10.8 Est.10.9 | esther mordecai haman | How many people do the fountain, river, light and sun represent?
Mordecai identifies the changing image with Esther. The pair of dragons receives a different interpretation. Count the distinct referents across the four images, then check that the two adversaries are distinct from that one person. -/
theorem river  : ([Image.fountain, .river, .light, .sun].flatMap reading).eraseDups = [Catalog.esther] ∧
    (reading .dragons).length = 2 ∧ (reading .dragons).Nodup ∧ Catalog.esther ∉ reading .dragons := by
  decide

/-! Est.11.2 Est.11.3 Est.11.4 Est.11.12 Est.10.4 Est.10.5 | mordecai artaxerxes-esther | Which comes first, the dream or its explanation?
The addition describes the dream in the second regnal year. The explanation looks back on the dream, yet comes earlier in the Douay chapter order. Record chronology and chapter position as separate relations. -/
theorem order (dream explanation : Nat) (h : dream < explanation) :
    (dream < explanation ∧ (10 : Nat) < 11) ∧ ¬ explanation < dream := by
  omega

/-! Est.10.9 Est.10.10 Est.10.11 Est.10.12 | mordecai | Do two lots require two appointed days?
The lots distinguish Israel from the other nations. Both come to the appointed day. The common value prevents the day alone from identifying the party. -/
theorem lots {Day : Type} (whenDue : Bool → Day) (same : whenDue true = whenDue false) :
    ¬ (∀ a b, whenDue a = whenDue b → a = b) := by
  intro recover
  exact Bool.noConfusion (recover true false same)

/-! Est.10.13 Est.9.20 Est.9.21 Est.9.22 | adar purim | Can the two festival dates be observed on successive days of Adar?
The interpretation specifies the fourteenth and fifteenth. Check that this inclusive interval contains exactly the stated dates without any intervening date. -/
theorem date (day : Nat) : (14 ≤ day ∧ day ≤ 15) ↔ day = 14 ∨ day = 15 := by
  omega

/-! Est.11.1 | ptolemy-reign ptolemy-carrier ptolemy-father cleopatra-reign | Why does the name Ptolemy lead to three entries here?
Separate the dating formula, the son who carries the letter and the father of the translator. Three roles in a single verse do not prove three distinct historical individuals. Check distinct catalog records only. -/
theorem roles  : [Catalog.«ptolemy-reign», Catalog.«ptolemy-carrier», Catalog.«ptolemy-father»].Nodup := by
  decide

/-! Est.11.1 | dositheus-carrier ptolemy-carrier lysimachus-translator jerusalem purim | What is attributed to the carriers of the letter?
The text reports their attribution of the interpretation to Lysimachus. An inference from that report to the work itself needs a reliability premise. The theorem gives the exact condition under which a confirmed report supports the work. -/
theorem reported (reported translated : Prop) (r : reported) : (reported → translated) ↔ translated := by
  exact ⟨fun h => h r, fun t _ => t⟩

/-! Est.12.1 Est.12.2 Est.12.3 Est.12.4 Est.12.5 Est.12.6 Est.2.21 Est.2.22 Est.2.23 Est.6.1 Est.6.2 Est.6.3 | mordecai haman bigthan teresh | Do the two written accounts depend on the same writer?
The king makes a record and Mordecai also writes. Model two independent ways of preserving the report. If the royal record is unavailable, the surviving record depends on the other writer. This does not conflate the gifts in the addition with the later public honour. -/
theorem memory (royal personal : Prop) (missing : ¬ royal) : (royal ∨ personal) ↔ personal := by
  exact ⟨fun h => h.resolve_left missing, Or.inr⟩

end Bible.EstherDream

import Bible.Catalog
import VerifiedTalmud.CushTheBenjaminite
import VerifiedTalmud.SurroundedByMitzvotDavidAtTheBath
import VerifiedTalmud.ImpudentWhoSpellsOutHisSin

namespace Bible.PsalmInscriptions

def phrase (k : Catalog.Entry) : List String :=
    if k = Catalog.maskil then ["משכיל"]
    else if k = Catalog.miktam then ["מכתם"]
    else if k = Catalog.«al-taschith» then ["אל","תשחת"]
    else if k = Catalog.gittith then ["הגתית"]
    else if k = Catalog.sheminith then ["השמינית"]
    else if k = Catalog.shiggaion then ["שגיון"]
    else if k = Catalog.«shushan-eduth» then ["שושן","עדות"]
    else if k = Catalog.«jonath-elem-rechokim» then ["יונת","אלם","רחקים"]
    else if k = Catalog.alamoth then ["עלמות"]
    else if k = Catalog.«muth-labben» then ["עלמות","לבן"]
    else []

def opening (k : Catalog.Entry) : List Nat :=
    if k = Catalog.maskil then [31,41,43,44,51,52,53,54,73,77,87,88,141]
    else if k = Catalog.miktam then [15,55,56,57,58,59]
    else if k = Catalog.«al-taschith» then [56,57,58,74]
    else if k = Catalog.gittith then [8,80,83]
    else if k = Catalog.sheminith then [6,11]
    else if k = Catalog.shiggaion then [7]
    else if k = Catalog.«shushan-eduth» then [59]
    else if k = Catalog.«jonath-elem-rechokim» then [55]
    else if k = Catalog.alamoth then [9,45]
    else if k = Catalog.«muth-labben» then [9]
    else []

/-! Psa.31.1 Psa.41.1 Psa.43.1 Psa.44.1 Psa.46.8 Psa.51.1 Psa.52.1 Psa.53.1 Psa.54.1 Psa.73.1 Psa.77.1 Psa.87.1 Psa.88.1 Psa.141.1 | maskil | Why is there a fourteenth reference for a direction in thirteen titles?
The thirteen openings include the instruction to Asaph and the prayer from the cave. In Hebrew Psalm 47 the same consonants follow the command to sing within the psalm. The corresponding Douay line says “sing ye wisely”. Counting that use as a title would move the reference to the sons of Core. -/
theorem wisely :
    let line := ["כי","מלך","כל","הארץ","אלהים","זמרו","משכיל"]
    (opening Catalog.maskil).length = 13 ∧ 46 ∉ opening Catalog.maskil ∧
    line.drop 6 = phrase Catalog.maskil ∧ (46 :: opening Catalog.maskil).eraseDups.length = 14 := by
  decide

/-! Psa.31.1 Psa.31.5 | maskil | Does naming the sin receive the same evaluation as covering it in the interpretation of the opening blessing?
The title has Maskil, and the blessing praises one whose sin is covered. Verse 5 speaks of making the sin known. The imported discussion’s test concerns specifying a covered sin. It changes with the choice to specify it. -/
theorem confession (specified : Bool) :
    31 ∈ opening Catalog.maskil ∧ Talmud.ImpudentWhoSpellsOutHisSin.praised true specified = true ↔
    specified = false := by
  have absent := Talmud.ImpudentWhoSpellsOutHisSin.consequence.2
  have stated := (Talmud.ImpudentWhoSpellsOutHisSin.textualCase true).2
  have h : 31 ∈ opening Catalog.maskil := by decide
  cases specified <;> simp only [h,absent,stated] <;> decide

/-! Psa.15.1 Psa.55.1 Psa.56.1 Psa.57.1 Psa.58.1 Psa.59.1 Psa.74.1 | miktam al-taschith jonath-elem-rechokim shushan-eduth | Does every inscription also ask for preservation?
The six titles marked Miktam and the four marked Al-taschith overlap three times. The other request, “corrupt not” in Psalm 74, names Asaph. The titles about the distant dove and the lily of testimony stand on opposite sides of the three adjacent matches. -/
theorem inscription :
    let titled := opening Catalog.miktam
    let plea := opening Catalog.«al-taschith»
    titled.filter plea.contains = [56,57,58] ∧ plea.filter (fun c => !titled.contains c) = [74] ∧
    titled.filter (fun c => !plea.contains c) =
      [15] ++ opening Catalog.«jonath-elem-rechokim» ++ opening Catalog.«shushan-eduth» := by
  decide

/-! Psa.55.1 Psa.59.1 Psa.59.2 | jonath-elem-rechokim shushan-eduth miktam | Does the inscription precede or follow the distinctive words in the two Hebrew titles?
The literal title words appear before Miktam in both. The account of capture in Geth follows the inscription in the same line. The account of the campaign and the salt valley begins the next verse. -/
theorem doveAndLily :
    let dove := ["למנצח","על","יונת","אלם","רחקים","לדוד","מכתם","באחז","אתו","פלשתים","בגת"]
    let lily := ["למנצח","על","שושן","עדות","מכתם","לדוד","ללמד"]
    (dove.drop 2).take 3 = phrase Catalog.«jonath-elem-rechokim» ∧
    (lily.drop 2).take 2 = phrase Catalog.«shushan-eduth» ∧
    (dove.drop 6).take 1 = phrase Catalog.miktam ∧ (lily.drop 4).take 1 = phrase Catalog.miktam ∧
    dove.getLast? = some "בגת" ∧ "בגת" ∉ lily := by
  decide

/-! Psa.8.1 Psa.80.1 Psa.83.1 | david asaph korah gittith | Which headings about the presses distinguish David, Asaph and the sons of Core?
The three headings share the same Hebrew direction. The following words distinguish David from Asaph and the sons of Core. The final attribution is a family designation, so the comparison uses the directory key of its ancestor. -/
theorem presses (label : Nat → Talmud.Person)
    (one : label 8 = Catalog.david)
    (two : label 80 = Catalog.asaph)
    (three : label 83 = Catalog.korah) :
    (opening Catalog.gittith).map label = [Catalog.david,Catalog.asaph,Catalog.korah] ∧
    ((opening Catalog.gittith).map label).eraseDups.length = 3 := by
  have forms : opening Catalog.gittith = [8,80,83] := by decide
  rw [forms]
  simp only [List.map_cons,List.map_nil,one,two,three]
  decide

/-! Psa.9.1 Psa.45.1 | alamoth muth-labben | What is lost by keeping only the first of two title words?
Alamoth is indexed in both headings. In the first the next word is Labben. The more specific heading applies to just one of the two. This comparison leaves the meaning of the musical direction open. -/
theorem hidden :
    let short := phrase Catalog.alamoth
    let full := phrase Catalog.«muth-labben»
    full.take short.length = short ∧ full ≠ short ∧
    (opening Catalog.alamoth).filter (opening Catalog.«muth-labben»).contains = [9] ∧ 45 ∈ opening Catalog.alamoth := by
  decide

/-! Psa.7.1 | shiggaion | Can the musical heading and the proposed epithet identify the same part of the line?
Shiggaion precedes David’s name. Cush occurs later. The discussion takes Cush as an epithet while supplying Saul as the name. The proof checks both positions and the imported distinction between the epithet and the personal name. -/
theorem openingWord (named : Bool) :
    (Talmud.CushTheBenjaminite.words.drop 5).take 1 = phrase Catalog.shiggaion ∧
    Talmud.CushTheBenjaminite.words[12]? = some "כוש" ∧
    Talmud.CushTheBenjaminite.epithet true named = true ↔ named = true := by
  obtain ⟨yes,no⟩ := (Talmud.CushTheBenjaminite.textualCase true).2
  cases named <;> simp only [yes,no] <;> decide

/-! Psa.6.1 Psa.11.1 | sheminith | Does the account of the eighth day quote both headings for the octave?
Both headings use Sheminith. The five consecutive words cited in the account of David at the bath match the second heading. The first has a further word about stringed instruments. The imported comparison tests the effect of remembering circumcision. -/
theorem octave (circumcised : Bool) :
    (opening Catalog.sheminith = [6,11] ∧
    (Talmud.SurroundedByMitzvotDavidAtTheBath.paragraph11.drop 31).take 5 =
      ["למנצח","על"] ++ phrase Catalog.sheminith ++ ["מזמור","לדוד"] ∧
    Talmud.SurroundedByMitzvotDavidAtTheBath.distressed true circumcised = false) ↔
    circumcised = true := by
  obtain ⟨calm,distress,_⟩ := (Talmud.SurroundedByMitzvotDavidAtTheBath.consequence circumcised).2
  cases circumcised <;> simp only [calm,distress] <;> decide

end Bible.PsalmInscriptions

import Bible.Catalog

namespace Bible.FormsOfAddress

def greek (k : Catalog.Entry) : String :=
    if k = Catalog.rabbi then "ραββι" else if k = Catalog.hosanna then "ωσαννα"
    else if k = Catalog.asiarch then "ασιαρχων" else if k = Catalog.raca then "ρακα" else ""

/-! Mat.23.7 Mat.23.8 Mat.26.25 Mat.26.49 Mrk.14.45 | rabbi | Do the five uses in Matthew and Mark give five occurrences of Rabbi in both texts?
Douay gives Rabbi once at each address. The Greek text in the reader repeats it both in the description of greetings and at the betrayal in Mark. Matthew’s Greek greeting to Jesus uses the word for hail before Rabbi. -/
theorem doubling :
    let clauses := [["ανθρωπων","ραββι","ραββι"],["κληθητε","ραββι","εις"],
      ["εγω","ειμι","ραββι"],["χαιρε","ραββι","και"],["λεγει","ραββι","ραββι","και"]]
    clauses.map (fun l => l.count (greek Catalog.rabbi)) = [2,1,1,1,2] ∧
      clauses.flatten.count (greek Catalog.rabbi) = clauses.length + 2 := by
  decide

/-! Mrk.9.4 Mrk.11.21 Mat.26.25 Mat.26.49 Mrk.14.45 | rabbi jesus peter judas | Does the title identify the speaker addressing Jesus?
Peter uses the title in proposing shelters and on seeing the fig tree. Judas uses it at supper and in greeting Jesus. A function of just the title and addressee cannot return both speakers. -/
theorem whoSpeaks (speaker : Catalog.Entry → Talmud.Person → Talmud.Person)
    (peterSpeaks : speaker Catalog.rabbi Catalog.jesus = Catalog.peter) :
    speaker Catalog.rabbi Catalog.jesus ≠ Catalog.judas := by
  rw [peterSpeaks]
  decide

/-! Mrk.10.51 Jhn.1.38 Jhn.20.16 | rabbi | Are all the forms glossed Master in John spelled alike?
The disciples ask where Jesus stays. Mary turns at the sound of her name. Both John passages supply the same Greek gloss, while Douay distinguishes Rabbi and Rabboni. The Greek form used by the blind man in Mark differs again. -/
theorem gloss :
    let first := ["ραββι","ο","λεγεται","ερμηνευομενον","διδασκαλε"]
    let last := ["ραββουνι","ο","λεγεται","διδασκαλε"]
    let blind := ["ραββονι","ινα","αναβλεψω"]
    first.head? = some (greek Catalog.rabbi) ∧ first.getLast? = last.getLast? ∧
      [first.head?,last.head?,blind.head?].Nodup := by
  decide

/-! Jhn.1.38 Jhn.1.49 Jhn.3.2 Jhn.3.26 | rabbi jesus john | Does the same title in John always address the same person?
Nathanael and Nicodemus address Jesus. The report about the man baptizing beyond the Jordan addresses John. No uniqueness rule for the addressee of Rabbi can hold together with those two uses. -/
theorem addressed (addressed : Catalog.Entry → Talmud.Person → Prop)
    (first : addressed Catalog.rabbi Catalog.jesus)
    (second : addressed Catalog.rabbi Catalog.john) :
    ¬ ∃ p, ∀ q, addressed Catalog.rabbi q → p = q := by
  rintro ⟨p,h⟩
  exact (by decide : Catalog.jesus ≠ Catalog.john) ((h _ first).symm.trans (h _ second))

/-! Jhn.4.31 Jhn.6.25 Jhn.9.2 Jhn.11.8 | rabbi | Does the word after Rabbi always introduce the same kind of question?
The disciples urge Jesus to eat. Across the sea the crowd asks when he came. The question about blindness asks who sinned, and the question about returning begins by recalling the recent threat. The four Greek continuations differ. -/
theorem whatFollows :
    let lines := [["ραββι","φαγε"],["ραββι","ποτε","ωδε","γεγονας"],
      ["ραββι","τις","ημαρτεν"],["ραββι","νυν","εζητουν"]]
    lines.map List.head? = List.replicate 4 (some (greek Catalog.rabbi)) ∧
      (lines.map (fun l => l[1]?)).Nodup ∧ (lines.map List.length).min? = some 2 := by
  decide

def messias (k : Catalog.Entry) := if k = Catalog.messiah then ["μεσσιαν","μεσσιας"] else []

/-! Jhn.1.41 Jhn.4.25 | messiah | Does Christ gloss the same inflected form of Messias twice?
Andrew reports a discovery to Simon. The woman at the well speaks of someone who is to come. The Greek forms in the two clauses have different endings, while the explanatory name is the same. -/
theorem interpretation :
    let andrew := ["μεσσιαν","ο","εστιν","μεθερμηνευομενον","ο","χριστος"]
    let woman := ["μεσσιας","ερχεται","ο","λεγομενος","χριστος"]
    [andrew,woman].filterMap List.head? = messias Catalog.messiah ∧
      andrew.head? ≠ woman.head? ∧ andrew.getLast? = woman.getLast? ∧
      woman.getLast? = some "χριστος" := by
  decide

/-! Mat.21.9 Mat.21.15 Mrk.11.9 Mrk.11.10 Jhn.12.13 | hosanna | How are six cries of Hosanna distributed over five references?
Matthew records two in one verse at the entry, then one in the temple. Mark separates the two across adjacent verses. John combines the cry with the title king of Israel. The comparison uses the first word and the next two where the cry is followed by a phrase. -/
theorem cries :
    let david := ["ωσαννα","τω","υιω"]
    let high := ["ωσαννα","εν","τοις"]
    let blessed := ["ωσαννα","ευλογημενος","ο"]
    let calls := [david ++ high,david,blessed,high,blessed]
    calls.map (fun l => l.count (greek Catalog.hosanna)) = [2,1,1,1,1] ∧
      calls.flatten.count (greek Catalog.hosanna) = 6 ∧ david ≠ high ∧ blessed ≠ david := by
  decide

/-! Mat.5.22 | raca | Where does Raca fall in the three warnings about a brother?
The first warning concerns anger and judgment. The middle warning associates Raca with the council. The last associates the insult Fool with fire. The phrase in the middle has its own addressee and sanction. -/
theorem council :
    let middle := ["τω","αδελφω","αυτου","ρακα","ενοχος","εσται","τω","συνεδριω"]
    let dangers := ["judgment","council","hell fire"]
    middle[3]? = some (greek Catalog.raca) ∧ middle.drop 6 = ["τω","συνεδριω"] ∧
      dangers[1]? = some "council" ∧ dangers.Nodup := by
  decide

/-! Act.19.30 Act.19.31 | asiarch paul | Does the warning about the theatre imply that all the rulers of Asia were Paul’s friends?
The disciples prevent entry. Some of the Asiarchs also send a warning. The existential claim about the officials admits two of them with different attitudes toward Paul. -/
theorem friends :
    ∃ (inOffice : Bool → Catalog.Entry → Prop) (friend : Bool → Talmud.Person → Prop),
      (∃ a, inOffice a Catalog.asiarch ∧ friend a Catalog.paul) ∧
      ¬ ∀ a, inOffice a Catalog.asiarch → friend a Catalog.paul := by
  refine ⟨fun _ k => k = Catalog.asiarch,fun a _ => a = true,⟨true,rfl,rfl⟩,?_⟩
  intro h
  exact Bool.false_ne_true (h false rfl)

/-! Luk.8.30 Luk.8.32 Luk.8.33 Luk.8.36 Mrk.5.9 | legion | What does the single answer to the question of a name tell us about the number who enter the swine?
The name Legion is explained by a plurality. In Luke the devils leave the man and enter the swine before the herd runs into the lake. If all of them leave and enter, that plurality is preserved. No count of the herd follows from this assumption. -/
theorem legionAtLake (inMan entering : Catalog.Entry → Nat)
    (many : 1 < inMan Catalog.legion)
    (transfer : entering Catalog.legion = inMan Catalog.legion) :
    1 < entering Catalog.legion ∧ ∃ herd : Nat, 1 < herd ∧ herd ≠ entering Catalog.legion := by
  rw [transfer]
  exact ⟨many, inMan Catalog.legion + 1, by omega, by omega⟩

end Bible.FormsOfAddress

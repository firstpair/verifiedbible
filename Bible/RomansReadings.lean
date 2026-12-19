import Bible.Catalog

namespace Bible.RomansReadings

/-! Rom.1.16 |  | In which of the five openings is Christ explicitly named with the gospel?
Each reading identifies the gospel at this point. The Russian and Greek lines add the name of Christ. The flag tracks whether the chosen phrase contains an explicit name. The other three readings carry the bare noun in this clause. -/
theorem gospel :
    let readings := [("gospel.",false),("Evangelium.",false),("Vangelo.",false),("благовествования Христова",true),("ευαγγελιον του χριστου",true)]
  (readings.filter Prod.snd).map Prod.fst = ["благовествования Христова","ευαγγελιον του χριστου"] ∧ (readings.filter (fun p => !p.2)).length = 3 := by
  decide

/-! Rom.2.21 Rom.2.22 |  | Does the question about stealing always follow teaching oneself in the same verse?
The English, Latin, Italian and Greek readings put the question in verse 21. Russian carries it into the beginning of verse 22 before the question about adultery. Filtering by address leaves a single reading one verse later. -/
theorem theft :
    let question := [("stealest",21),("furaris",21),("rubi",21),("крадешь",22),("κλεπτεις",21)]
  (question.filter (fun p => p.2 == 22)).map Prod.fst = ["крадешь"] ∧ (question.filter (fun p => p.2 == 21)).length = 4 := by
  decide

/-! Rom.5.8 Rom.5.9 | jesus | Where does the statement of Christ’s death fall in the comparison of love and justification?
English, Latin and Italian begin verse 9 with the statement. Russian and Greek complete the thought about sinners in verse 8. The three later readings and two earlier ones still identify the same death for us. -/
theorem death :
    let death := [("Christ died for us",9),("Christus pro nobis mortuus est",9),("Cristo per noi morì",9),("Христос умер за нас",8),("χριστος υπερ ημων απεθανεν",8)]
  (death.take 3).map Prod.snd = [9,9,9] ∧ (death.drop 3).map Prod.snd = [8,8] := by
  decide

/-! Rom.8.35 Rom.10.17 | jesus | Do the readings divide in the same way on love and on hearing?
Romans 8 names the love of Christ in four readings. Russian has the love of God. In the sentence about hearing in Romans 10 both Russian and Greek have the word of God. Marking explicit reference to Christ gives exactly one change between the two sets of five. -/
theorem love :
    let love := [("love of Christ",true),("caritate Christi",true),("carità di Cristo",true),("любви Божией",false),("αγαπης του χριστου",true)]
  let word := [("word of Christ",true),("verbum Christi",true),("parola di Cristo",true),("слова Божия",false),("ρηματος θεου",false)]
  ((love.zip word).filter (fun p => p.1.2 != p.2.2)).map (fun p => p.1.1) = ["αγαπης του χριστου"] := by
  decide

/-! Rom.10.1 | israel | Do the opening words of the prayer give the name Israel in every edition?
The English and Latin readings use a pronoun, and Italian has a possessive expression. The Russian and Greek prayers name Israel. Assigning an explicit subject only to the final pair preserves the distinction between identifying a referent and printing the name. -/
theorem intercession :
    let forms := [("for them",(none : Option Talmud.Person)),("pro illis",none),("per la loro",none),("об Израиле",some Catalog.israel),("υπερ του ισραηλ",some Catalog.israel)]
  forms.filterMap Prod.snd = [Catalog.israel,Catalog.israel] ∧ (forms.take 3).filterMap Prod.snd = [] := by
  decide

/-! Rom.10.17 | jesus | What source is named for the hearing through which faith comes?
English, Latin and Italian say the word of Christ. Russian and Greek say the word of God. The five expressions in edition order fall into two contiguous groups. This check classifies the printed wording of the phrase. -/
theorem word :
    let forms := [("word of Christ","Christ"),("verbum Christi","Christ"),("parola di Cristo","Christ"),("слова Божия","God"),("ρηματος θεου","God")]
  forms.map Prod.snd = ["Christ","Christ","Christ","God","God"] ∧ (forms.map Prod.snd).eraseDups.length = 2 := by
  decide

/-! Rom.11.4 1Ki.19.18 | elijah baal | Does the number in the reply to Elijah change across the five readings?
The numeral is expressed in different forms, including a single Greek word. The five assigned values agree with the seven thousand in Kings. The agreement concerns the number in the reply and leaves the later remnant uncounted. -/
theorem remnant :
    let counts := [("seven thousand",7000),("septem millia",7000),("sette mila",7000),("семь тысяч",7000),("επτακισχιλιους",7000)]
  counts.map Prod.snd = List.replicate 5 (7 * 1000) ∧ (counts.map Prod.fst).Nodup := by
  decide

/-! Rom.16.1 Rom.16.2 Rom.16.13 Rom.16.15 | phoebe mother-rufus-rome sister-nereus | Do the spellings in the commendation point to different bearers?
The forms of Phebe include the Latin accusative and the Russian and Greek forms of the name. Each is assigned to the same woman. The commended sister remains distinct from both unnamed women greeted later in the chapter. -/
theorem servant :
    let recipients := [("Phebe",Catalog.phoebe),("Phœben",Catalog.phoebe),("Febe",Catalog.phoebe),("Фиву",Catalog.phoebe),("φοιβην",Catalog.phoebe)]
  (recipients.map Prod.snd).eraseDups = [Catalog.phoebe] ∧ Catalog.«mother-rufus-rome» ∉ recipients.map Prod.snd ∧ Catalog.«sister-nereus» ∉ recipients.map Prod.snd := by
  decide

/-! Rom.16.1 Act.18.18 | cenchreae corinth phoebe | What connects the church in the greeting with the place mentioned in Acts?
The place attached to Phebe’s church is also named in Acts in connection with the journey to Syria. The five forms are assigned to Cenchrae. This is a shared place with a separate key from Corinth. The identification alone does not put Phebe on that voyage. -/
theorem church :
    let places := [("Cenchrae",Catalog.cenchreae),("Cenchris",Catalog.cenchreae),("Chencre",Catalog.cenchreae),("Кенхрейской",Catalog.cenchreae),("κεγχρεαις",Catalog.cenchreae)]
  places.map Prod.snd = List.replicate 5 Catalog.cenchreae ∧ Catalog.corinth ∉ places.map Prod.snd := by
  decide

/-! Rom.16.3 Rom.16.4 Rom.16.5 | priscilla aquila | Does the longer form of Prisca’s name supply a third helper?
Russian and Greek use longer forms beside the shorter forms in the other three readings. All five are assigned to the same helper. Counting that key alongside Aquila gives two distinct people. -/
theorem helper :
    let names := [("Prisca",Catalog.priscilla),("Priscam",Catalog.priscilla),("Prisca",Catalog.priscilla),("Прискиллу",Catalog.priscilla),("πρισκιλλαν",Catalog.priscilla)]
  (Catalog.aquila :: names.map Prod.snd).eraseDups = [Catalog.aquila,Catalog.priscilla] := by
  decide

/-! Rom.16.5 | asia achaia epaenetus jesus | How many readings place Epenetus in each region?
English, Latin and Italian have Asia. Russian and Greek have Achaia. Grouping by the place in the actual conclusion of the verse yields three and two. The comparison describes the readings without taking a vote on the original text. -/
theorem province :
    let places := [("Asia",Catalog.asia),("Asiæ",Catalog.asia),("Asia",Catalog.asia),("Ахаии",Catalog.achaia),("αχαιας",Catalog.achaia)]
  (places.map Prod.snd).count Catalog.asia = 3 ∧ (places.map Prod.snd).count Catalog.achaia = 2 ∧ (places.map Prod.snd).eraseDups = [Catalog.asia,Catalog.achaia] := by
  decide

/-! Rom.16.7 Rom.16.15 | junia andronicus julia | Which forms accompany Andronicus in the five readings?
The English text has Junias and the directory uses Junia. Each of the five printed forms occupies the second place in the pair. Grouping the forms by that position keeps the companion of Andronicus distinct from Julia in verse 15. -/
theorem kinsfolk :
    let forms := [("Junias",Catalog.junia),("Juniam",Catalog.junia),("Giunia",Catalog.junia),("Юнию",Catalog.junia),("ιουνιαν",Catalog.junia)]
  (forms.map (fun p => (Catalog.andronicus,p.2))).eraseDups = [(Catalog.andronicus,Catalog.junia)] ∧ Catalog.julia ∉ forms.map Prod.snd := by
  decide

/-! Rom.16.10 Rom.16.11 | aristobulus house-aristobulus narcissus house-narcissus | Does the household of Aristobulus always appear in the same verse as the household of Narcissus?
In Russian and Greek the first household follows Apelles in verse 10. In English, Latin and Italian it opens verse 11. All five continue with the second household in verse 11. Thus the two households share an address in three editions. -/
theorem house :
    let first := [("Aristobulus",11),("Aristoboli",11),("Aristobulo",11),("Аристовулова",10),("αριστοβουλου",10)]
  let second := List.replicate 5 11
  ((first.zip second).filter (fun p => p.1.2 == p.2)).length = 3 ∧ (first.map Prod.snd).count 10 = 2 := by
  decide

/-! Rom.16.21 Act.20.4 | sopater | What can spelling alone establish for the last kinsman in the list of senders?
The five readings of Romans begin this name with a form of Sosi. The spelling Sopater in Acts is shorter. All five are grouped under the directory key shared with the traveller for comparison. No spelling here gives the shorter English form as printed. -/
theorem sender :
    let forms := [("Sosipater",Catalog.sopater),("Sosipater",Catalog.sopater),("Sosipatro",Catalog.sopater),("Сосипатр",Catalog.sopater),("σωσιπατρος",Catalog.sopater)]
  (forms.map Prod.snd).eraseDups = [Catalog.sopater] ∧ "Sopater" ∉ forms.map Prod.fst := by
  decide

/-! Rom.16.22 Rom.1.1 | tertius paul | Does the Italian form Terzo add a second scribe?
The greetings in all five readings identify the scribe under the Tertius key. The Italian form and the English form differ. The translated name does not add a new scribe or replace Paul in the opening. -/
theorem scribe :
    let forms := [("Tertius",Catalog.tertius),("Tertius",Catalog.tertius),("Terzo",Catalog.tertius),("Тертий",Catalog.tertius),("τερτιος",Catalog.tertius)]
  (forms.map Prod.snd).eraseDups = [Catalog.tertius] ∧ Catalog.paul ∉ forms.map Prod.snd ∧ (forms.map Prod.fst).eraseDups.length = 4 := by
  decide

/-! Rom.16.23 Act.19.29 Act.20.4 3Jn.1.1 | gaius gaius-g1050g gaius-g1050h gaius-g1050j | Which Caius is indexed as the host in this greeting?
The five spellings are assigned to the Gaius entry for the host. The names of other bearers in Acts and 3 John are kept under separate keys. This is a directory decision about a greeting that gives no place of origin. -/
theorem host :
    let names := [("Caius",Catalog.gaius),("Cajus",Catalog.gaius),("Gaio",Catalog.gaius),("Гаий",Catalog.gaius),("γαιος",Catalog.gaius)]
  (names.map Prod.snd).eraseDups = [Catalog.gaius] ∧ Catalog.«gaius-g1050g» ∉ names.map Prod.snd ∧ Catalog.«gaius-g1050h» ∉ names.map Prod.snd ∧ Catalog.«gaius-g1050j» ∉ names.map Prod.snd := by
  decide

/-! Rom.16.25 Rom.16.26 Rom.16.27 | jesus | Where do the three parts of the concluding doxology occur in the Russian edition?
The power to establish, the obedience of faith and the final praise are contiguous in all five. The Russian addresses are 14:24–26. The other four place them at 16:25–27. The sequence of the three phrases is preserved across that relocation. -/
theorem doxology :
    let opening := [("establish you",(16,25)),("vos confirmare",(16,25)),("rendervi costanti",(16,25)),("утвердить вас",(14,24)),("υμας στηριξαι",(16,25))]
  let middle := [("obedience of faith",(16,26)),("obeditionem fidei",(16,26)),("ubbidisse alla fede",(16,26)),("покорения их вере",(14,25)),("υπακοην πιστεως",(16,26))]
  let close := [("only wise",(16,27)),("soli sapienti",(16,27)),("Sapiente",(16,27)),("Премудрому",(14,26)),("μονω σοφω",(16,27))]
  let step := fun p : Nat × Nat => (p.1,p.2+1)
  (opening.map Prod.snd).map step = middle.map Prod.snd ∧ (middle.map Prod.snd).map step = close.map Prod.snd ∧ (close.map Prod.snd).count (14,26) = 1 ∧ (close.map Prod.snd).count (16,27) = 4 := by
  decide

end Bible.RomansReadings

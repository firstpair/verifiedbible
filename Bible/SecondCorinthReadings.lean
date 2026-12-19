import Bible.Catalog

namespace Bible.SecondCorinthReadings

/-! 2Co.1.6 2Co.1.7 |  | Which editions put consolation and hope in the same numbered verse?
In the Russian text both are in verse 7. Greek puts them together a verse earlier. English, Latin and Italian split the clauses in that order between verses 6 and 7. The result pairs the two addresses in each edition. -/
theorem hope :
    let comfort := [("whether we be comforted",6),("sive consolamur",6),("sia che siam consolati",6),("Утешаемся ли",7),("ειτε παρακαλουμεθα",6)]
  let hope := [("our hope",7),("spes nostra",7),("la speranza",7),("надежда наша",7),("η ελπις ημων",6)]
  ((comfort.map Prod.snd).zip (hope.map Prod.snd)).eraseDups = [(6,7),(7,7),(6,6)] := by
  decide

/-! 2Co.1.19 | silas timothy jesus paul | Which of the two named companions appears in the middle of the list of preachers?
The forms of Sylvanus are linked to Silas. Timothy comes after him. This distinction holds even for the Russian and Greek forms which begin like the Latin one. -/
theorem sylvanus :
    let forms := [("Sylvanus",Catalog.silas),("Silvanum",Catalog.silas),("Silvano",Catalog.silas),("Силуаном",Catalog.silas),("σιλουανου",Catalog.silas)]
  (forms.map Prod.snd).eraseDups = [Catalog.silas] ∧ Catalog.timothy ∉ forms.map Prod.snd := by
  decide

/-! 2Co.1.23 2Co.1.24 | corinth | Where does the claim to help the Corinthians in their joy appear?
Latin and Italian finish the chapter at 23. The same concluding clause stands in 24 in English, Russian and Greek. The Italian wording speaks here of consolation. -/
theorem joy :
    let help := [("helpers of your joy",24),("adjutores sumus gaudii vestri",23),("cooperiamo alla vostra consolazione",23),("споспешествуем радости вашей",24),("συνεργοι εσμεν της χαρας υμων",24)]
  (help.filter (fun r => r.2 == 23)).map Prod.fst = ["adjutores sumus gaudii vestri","cooperiamo alla vostra consolazione"] ∧ (help.map Prod.snd).count 24 = 3 := by
  decide

/-! 2Co.2.6 | rebuked-corinth man-at-corinth | Do the different words for rebuke supply a personal name for the recipient?
Each wording is attached to the person who is now to be comforted. A reference to rebuke or punishment is sufficient to index this role. Identifying the man with the one described in the first letter would require a further premise. -/
theorem rebuke :
    let rebukes := [("this rebuke",Catalog.«rebuked-corinth»),("objurgatio hæc",Catalog.«rebuked-corinth»),("questa riprensione",Catalog.«rebuked-corinth»),("сего наказания",Catalog.«rebuked-corinth»),("η επιτιμια αυτη",Catalog.«rebuked-corinth»)]
  (rebukes.map Prod.snd).eraseDups = [Catalog.«rebuked-corinth»] ∧ Catalog.«man-at-corinth» ∉ rebukes.map Prod.snd := by
  decide

/-! 2Co.2.13 | titus macedonia | Who is the brother for whom Paul looked, and which region does he then enter?
The five forms for the missing brother resolve to Titus. The movement at the end of the verse has Macedonia as its destination in each language. The pairs record the person sought and the destination without inferring that Titus was there already. -/
theorem titus :
    let sought := [("Titus my brother",Catalog.titus),("Titum fratrem meum",Catalog.titus),("il mio fratello Tito",Catalog.titus),("брата моего Тита",Catalog.titus),("τιτον τον αδελφον μου",Catalog.titus)]
  let region := [("Macedonia",Catalog.macedonia),("Macedoniam",Catalog.macedonia),("Macedonia",Catalog.macedonia),("Македонию",Catalog.macedonia),("μακεδονιαν",Catalog.macedonia)]
  ((sought.map Prod.snd).zip (region.map Prod.snd)).eraseDups = [(Catalog.titus,Catalog.macedonia)] := by
  decide

/-! 2Co.3.16 | israel | Which edition inserts an explicit name beside the turning to the Lord?
The Italian edition puts Israele in parentheses. The four other extracts give the turning without that spelling. The result concerns the explicit gloss and leaves the interpretation of the subject open. -/
theorem veil :
    let turning := [("converted to the Lord",false),("conversus fuerit ad Dominum",false),("(Israele) rivolto al Signore",true),("обращаются к Господу",false),("επιστρεψη προς κυριον",false)]
  (turning.filter Prod.snd).map Prod.fst = ["(Israele) rivolto al Signore"] := by
  decide

/-! 2Co.5.15 | jesus | Which readings name Christ again in the clause about dying for all?
All five have the claim about all. Four repeat the name Christ in the selected clause. The Greek continues with the verb alone. The preceding sentence can still supply the subject. -/
theorem all :
    let dying := [("Christ died for all",true),("pro omnibus mortuus est Christus",true),("per tutti Cristo morì",true),("Христос за всех умер",true),("υπερ παντων απεθανεν",false)]
  (dying.filter Prod.snd).length = 4 ∧ (dying.filter (fun r => !r.2)).map Prod.fst = ["υπερ παντων απεθανεν"] := by
  decide

/-! 2Co.6.8 2Co.6.9 |  | Where does the contrast between unknown and known fall?
The contrast ends verse 8 in English, Latin and Italian. Russian and Greek place both sides of it in verse 9. The result isolates the two later addresses. -/
theorem known :
    let contrast := [("unknown, and yet known",8),("ignoti, et cogniti",8),("ignoti, ma pur conosciuti",8),("мы неизвестны, но нас узнают",9),("αγνοουμενοι και επιγινωσκομενοι",9)]
  (contrast.filter (fun r => r.2 == 9)).map Prod.fst = ["мы неизвестны, но нас узнают","αγνοουμενοι και επιγινωσκομενοι"] ∧ (contrast.map Prod.snd).count 8 = 3 := by
  decide

/-! 2Co.6.15 | satan jesus | How many adversaries are indexed when the Greek line prints two spellings?
Greek places the forms ending in rho and lambda together. The other editions print one form apiece. Both Greek spellings belong to the same side of the question about concord. The name index records a single adversary opposed to Christ. -/
theorem belial :
    let opponents := [("Belial",[Catalog.satan]),("Belial",[Catalog.satan]),("Belial",[Catalog.satan]),("Велиаром",[Catalog.satan]),("βελιαρ βελιαλ",[Catalog.satan,Catalog.satan])]
  (opponents.flatMap Prod.snd).length = 6 ∧ (opponents.flatMap Prod.snd).eraseDups = [Catalog.satan] ∧ Catalog.jesus.slug ∉ (opponents.flatMap Prod.snd).map (fun e => e.slug) := by
  decide

/-! 2Co.6.17 2Co.6.18 |  | Is the promise of reception numbered with the command to leave or with the promise of fatherhood?
Russian and Greek put reception at the end of 17. The other three begin 18 with reception. The same promise therefore requires two possible verse addresses. -/
theorem receive :
    let reception := [("I will receive you",18),("ego recipiam vos",18),("io vi accoglierò",18),("Я прииму вас",17),("εισδεξομαι υμας",17)]
  (reception.map Prod.snd).eraseDups = [18,17] ∧ (reception.map Prod.snd).count 17 = 2 := by
  decide

/-! 2Co.7.12 |  | Which party to the wrong is mentioned first?
The English wording identifies the one who did the wrong before the injured party. So do the other four. The writer's first person in the surrounding sentence does not make him the agent of the wrong in this clause. -/
theorem parties :
    let firstParty := [("his sake that did the wrong",true),("eum qui fecit injuriam",true),("colui, che fece",true),("оскорбителя",true),("του αδικησαντος",true)]
  firstParty.length = 5 ∧ firstParty.all Prod.snd = true ∧ "his sake that I did the wrong" ∉ firstParty.map Prod.fst := by
  decide

/-! 2Co.7.12 2Co.7.13 |  | Which editions move the phrase before God across the verse boundary?
In English, Latin and Italian the phrase stands in 13. In Russian and Greek it belongs to 12. This checks its address independently of the pronouns used in the account of care. -/
theorem beforeGod :
    let before := [("Before God",13),("coram Deo",13),("Dinanzi a Dio",13),("пред Богом",12),("ενωπιον του θεου",12)]
  (before.filter (fun r => r.2 == 12)).map Prod.fst = ["пред Богом","ενωπιον του θεου"] ∧ (before.map Prod.snd).count 13 = 3 := by
  decide

/-! 2Co.8.13 2Co.8.14 2Co.8.15 |  | How far apart are the present abundance and the formula introducing the quotation?
Greek has the first clause in verse 13 and the formula in 15. Latin and Italian have both in 14. English and Russian put them in adjacent verses. Shifting the whole passage by one verse would miss these differences. -/
theorem surplus :
    let abundance := [("In this present time",14),("In præsenti tempore",14),("Al presente",14),("Ныне ваш избыток",14),("εν τω νυν καιρω",13)]
  let formula := [("As it is written",15),("sicut scriptum est",14),("conforme sta scritto",14),("как написано",15),("καθως γεγραπται",15)]
  ((abundance.map Prod.snd).zip (formula.map Prod.snd)).map (fun p => p.2 - p.1) = [1,0,0,1,2] := by
  decide

/-! 2Co.11.11 2Co.11.12 |  | Where does Paul say he will continue his practice?
The Russian line about present conduct and future conduct is in 11. The remaining editions place the pair of verbs in 12. The later purpose clause can still be found in 12 in Russian. -/
theorem continues :
    let practice := [("what I do, that I will do",12),("Quod autem facio, et faciam",12),("quello, che io fo, lo farò tuttora",12),("как поступаю, так и буду поступать",11),("ο δε ποιω και ποιησω",12)]
  (practice.filter (fun r => r.2 == 11)).map Prod.fst = ["как поступаю, так и буду поступать"] ∧ (practice.map Prod.snd).count 12 = 4 := by
  decide

/-! 2Co.11.24 | judah | What total does the phrase forty less one give across the five occasions?
Each of the five readings takes one from forty on each occasion. Applying that subtraction before multiplying by the number of occasions gives 195 in each edition. Subtracting once at the end would give 199. -/
theorem stripes :
    let perOccasion := [("forty stripes, save one",40 - 1),("quadragenas, una minus",40 - 1),("quaranta colpi, meno uno",40 - 1),("сорока ударов без одного",40 - 1),("τεσσαρακοντα παρα μιαν",40 - 1)]
  (perOccasion.map (fun p => 5 * p.2)).eraseDups = [195] ∧ 5 * 40 - 1 ∉ perOccasion.map (fun p => 5 * p.2) := by
  decide

/-! 2Co.11.25 | paul | How many wrecks and how many night-and-day intervals does each reading report?
Each wording reports three wrecks. Greek expresses the night and day in one word. The interval is reported once, without a multiplier or an assignment to any one of the wrecks. -/
theorem wrecks :
    let shipwrecks := [("thrice I suffered shipwreck",3),("ter naufragium feci",3),("tre volte naufragai",3),("три раза я терпел кораблекрушение",3),("τρις εναυαγησα",3)]
  let intervals := [("a night and a day",1),("nocte et die",1),("una notte, e un giorno",1),("ночь и день",1),("νυχθημερον",1)]
  ((shipwrecks.map Prod.snd).zip (intervals.map Prod.snd)).eraseDups = [(3,1)] ∧ (intervals.filter (fun r => r.1 == "νυχθημερον")).length = 1 := by
  decide

/-! 2Co.11.26 | gentile | Why index both rivers and sea in the list of dangers?
The English first phrase says waters. The other four explicitly mention rivers. A later phrase names the sea in all five. The paired flags record the explicit river term in the first phrase and the explicit sea term in the second. -/
theorem rivers :
    let river := [("perils of waters",false),("periculis fluminum",true),("pericoli delle fiumane",true),("опасностях на реках",true),("κινδυνοις ποταμων",true)]
  let sea := [("perils in the sea",true),("periculis in mari",true),("pericoli nel mare",true),("опасностях на море",true),("κινδυνοις εν θαλασση",true)]
  (river.filter (fun r => !r.2)).map Prod.fst = ["perils of waters"] ∧ ((river.map Prod.snd).zip (sea.map Prod.snd)).eraseDups = [(false,true),(true,true)] := by
  decide

/-! 2Co.11.27 |  | Does the next water reference describe another place of peril?
The list now pairs hunger with thirst. The five descriptions use the same order. The second term identifies a bodily need, without adding a third location to the river and sea pair. -/
theorem thirst :
    let needs := [("hunger and thirst",["hunger","thirst"]),("fame et siti",["hunger","thirst"]),("fame, e nella sete",["hunger","thirst"]),("голоде и жажде",["hunger","thirst"]),("λιμω και διψει",["hunger","thirst"])]
  (needs.map Prod.snd).eraseDups = [["hunger","thirst"]] ∧ "sea" ∉ needs.flatMap Prod.snd := by
  decide

/-! 2Co.11.32 2Co.11.33 | aretas damascus governor-damascus damascenes-nt paul | Can the name of the king and the basket at Damascus share one verse number?
The name Aretas is in 32 in all five editions. Russian continues there through the escape in the basket. The other four put the basket in 33. No edition puts it before the king's name. -/
theorem basket :
    let king := [("Aretas",(Catalog.aretas,32)),("Aretæ",(Catalog.aretas,32)),("Areta",(Catalog.aretas,32)),("Ареты",(Catalog.aretas,32)),("αρετα",(Catalog.aretas,32))]
  let escape := [("in a basket",33),("in sporta",33),("in una sporta",33),("в корзине",32),("εν σαργανη",33)]
  (king.map (fun p => p.2.1)).eraseDups = [Catalog.aretas] ∧ ((king.map (fun p => p.2.2)).zip (escape.map Prod.snd)).map (fun p => p.2 - p.1) = [1,1,1,0,1] := by
  decide

/-! 2Co.12.2 | man-third-heaven jesus | Do the time expressions all include the English qualification above?
The number fourteen occurs across the readings. English prints above fourteen. No such extra word for a greater number occurs in the selected expressions in the other four languages. The comparison stops short of computing a calendar year. -/
theorem years :
    let dates := [("above fourteen years ago",true),("ante annos quatuordecim",false),("quattordici anni fa",false),("четырнадцать лет",false),("προ ετων δεκατεσσαρων",false)]
  (dates.filter Prod.snd).map Prod.fst = ["above fourteen years ago"] ∧ (dates.filter (fun r => !r.2)).length = 4 := by
  decide

/-! 2Co.12.4 | paradise-nt man-third-heaven | Which destination is named in the second account of being caught up?
The Latin and Italian forms are close to the English name. The Russian and Greek forms are indexed under the same destination. The test separates this place from the person caught up. -/
theorem paradise :
    let destination := [("into paradise",Catalog.«paradise-nt»),("in paradisum",Catalog.«paradise-nt»),("in Paradiso",Catalog.«paradise-nt»),("в рай",Catalog.«paradise-nt»),("εις τον παραδεισον",Catalog.«paradise-nt»)]
  (destination.map Prod.snd).eraseDups = [Catalog.«paradise-nt»] ∧ destination.length = 5 := by
  decide

/-! 2Co.13.12 2Co.13.13 | jesus | Where do the greeting of all the saints and the closing blessing fall?
In four editions the greeting is in verse 12 and the blessing in 13. Greek gives the greeting a verse of its own and ends in 14. The two parts remain adjacent throughout. The subsequent Greek notice about the letter is indexed separately. -/
theorem close :
    let greeting := [("All the saints salute you",12),("Salutant vos omnes sancti",12),("I santi tutti vi salutano",12),("Приветствуют вас все святые",12),("ασπαζονται υμας οι αγιοι παντες",13)]
  let grace := [("grace of our Lord Jesus Christ",13),("Gratia Domini nostri Jesu Christi",13),("grazia del Signor nostro Gesù Cristo",13),("Благодать Господа нашего Иисуса Христа",13),("η χαρις του κυριου ιησου χριστου",14)]
  let paired := (greeting.map Prod.snd).zip (grace.map Prod.snd)
  paired.eraseDups = [(12,13),(13,14)] ∧ (paired.map (fun p => p.2 - p.1)).eraseDups = [1] := by
  decide

end Bible.SecondCorinthReadings

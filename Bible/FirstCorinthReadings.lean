import Bible.Catalog

namespace Bible.FirstCorinthReadings

/-! 1Co.1.11 | chloe house-chloe stephanas house-stephanas | Who is named in the source of the report about divisions?
The five expressions point to people associated with Chloe. The directory keeps the reporting group distinct from the woman who gives the house its name. Combining the forms yields one head and one household, neither of them the one later associated with Stephanas. -/
theorem chloe :
    let reports := [("house of Chloe",(Catalog.chloe,Catalog.«house-chloe»)),("qui sunt Chloës",(Catalog.chloe,Catalog.«house-chloe»)),("di Chloe",(Catalog.chloe,Catalog.«house-chloe»)),("домашних Хлоиных",(Catalog.chloe,Catalog.«house-chloe»)),("των χλοης",(Catalog.chloe,Catalog.«house-chloe»))]
  (reports.map Prod.snd).eraseDups = [(Catalog.chloe,Catalog.«house-chloe»)] ∧ (Catalog.stephanas,Catalog.«house-stephanas») ∉ reports.map Prod.snd := by
  decide

/-! 1Co.1.14 | crispus gaius gaius-g1050g | Does Caius occupy the same position when he is printed as Gajo or Gaius?
The five baptismal lists open with Crispus and put the man called Caius in English second. The catalog uses Gaius for him. The order leaves no place for the household head in this first pair and does not join other men called Gaius to the baptism. -/
theorem pair :
    let pairs := [("Crispus and Caius",[Catalog.crispus,Catalog.gaius]),("Crispum et Caium",[Catalog.crispus,Catalog.gaius]),("Crispo, e Gajo",[Catalog.crispus,Catalog.gaius]),("Криспа и Гаия",[Catalog.crispus,Catalog.gaius]),("κρισπον και γαιον",[Catalog.crispus,Catalog.gaius])]
  (pairs.map Prod.snd).eraseDups = [[Catalog.crispus,Catalog.gaius]] ∧ (pairs.flatMap Prod.snd).count Catalog.gaius = 5 ∧ Catalog.«gaius-g1050g» ∉ pairs.flatMap Prod.snd := by
  decide

/-! 1Co.1.16 1Co.16.15 | stephanas house-stephanas house-chloe | Does the form Stephanus introduce another household before the closing appeal?
The added baptismal recollection identifies the household of Stephanus, later Stephanas in English. All five forms are linked to the household record used at the close. It remains separate from the one that reported the divisions. -/
theorem house :
    let recollections := [("household of Stephanus",(Catalog.stephanas,Catalog.«house-stephanas»)),("Stephanæ domum",(Catalog.stephanas,Catalog.«house-stephanas»)),("famiglia dì Stefana",(Catalog.stephanas,Catalog.«house-stephanas»)),("Стефанов дом",(Catalog.stephanas,Catalog.«house-stephanas»)),("στεφανα οικον",(Catalog.stephanas,Catalog.«house-stephanas»))]
  (recollections.map Prod.snd).eraseDups = [(Catalog.stephanas,Catalog.«house-stephanas»)] ∧ Catalog.«house-chloe» ∉ recollections.map (fun r => r.2.2) := by
  decide

/-! 1Co.1.22 1Co.1.23 1Co.1.24 | greeks-nt gentile judah jesus | Which editions change the name of the second audience as the argument moves from request to response and call?
All five lines begin with Greeks. English and Latin change to a term for the nations and back again. Italian changes once and keeps Gentili for the called. Russian and Greek retain the designation Greeks throughout. The three patterns concern the words at each address. -/
theorem nations :
    let seek := [("Greeks",Catalog.«greeks-nt»),("Græci",Catalog.«greeks-nt»),("Greci",Catalog.«greeks-nt»),("Еллины",Catalog.«greeks-nt»),("ελληνες",Catalog.«greeks-nt»)]
  let hear := [("Gentiles",Catalog.gentile),("gentibus",Catalog.gentile),("Gentili",Catalog.gentile),("Еллинов",Catalog.«greeks-nt»),("ελλησιν",Catalog.«greeks-nt»)]
  let called := [("Greeks",Catalog.«greeks-nt»),("Græcis",Catalog.«greeks-nt»),("Gentili",Catalog.gentile),("Еллинов",Catalog.«greeks-nt»),("ελλησιν",Catalog.«greeks-nt»)]
  (seek.map Prod.snd).eraseDups = [Catalog.«greeks-nt»] ∧ ((hear.map Prod.snd).zip (called.map Prod.snd)).eraseDups = [(Catalog.gentile,Catalog.«greeks-nt»),(Catalog.gentile,Catalog.gentile),(Catalog.«greeks-nt»,Catalog.«greeks-nt»)] := by
  decide

/-! 1Co.2.1 | jesus god | Which object of testimony is explicit at the beginning of chapter 2?
English, Latin and Italian have the testimony of Christ. Russian and Greek name God here. The two groups are counted at this verse alone, before Jesus Christ is expressly named in the following verse. -/
theorem testimony :
    let readings := [("testimony of Christ",true),("testimonium Christi",true),("testimonianza di Cristo",true),("свидетельство Божие",false),("μαρτυριον του θεου",false)]
  (readings.filter Prod.snd).length = 3 ∧ (readings.filter (fun r => !r.2)).map Prod.fst = ["свидетельство Божие","μαρτυριον του θεου"] := by
  decide

/-! 1Co.3.4 1Co.3.5 | apollos paul | How do the verse break and the order of the names change together?
The first three editions put the question about Apollo and Paul in verse 4 with Apollo first. Russian and Greek move the question to verse 5 and put Paul first. These positions are for the question about the ministers and exclude the earlier slogans. -/
theorem ministers :
    let questions := [("What then is Apollo",(4,Catalog.apollos)),("Quid igitur est Apollo",(4,Catalog.apollos)),("Che è adunque Apollo",(4,Catalog.apollos)),("Кто Павел? кто Аполлос?",(5,Catalog.paul)),("τις ουν εστιν παυλος τις δε απολλως",(5,Catalog.paul))]
  (questions.map Prod.snd).eraseDups = [(4,Catalog.apollos),(5,Catalog.paul)] ∧ (questions.map Prod.snd).count (5,Catalog.paul) = 2 := by
  decide

/-! 1Co.3.6 | apollos paul | Does the reversal in the question change the person who watered?
The next verse has Apollo or a form of Apollos in the watering clause in every edition. Sorting those forms under the person key distinguishes the role from the separate first-person claim of planting. -/
theorem watering :
    let watered := [("Apollo watered",Catalog.apollos),("Apollo rigavit",Catalog.apollos),("Apollo innaffiò",Catalog.apollos),("Аполлос поливал",Catalog.apollos),("απολλως εποτισεν",Catalog.apollos)]
  (watered.map Prod.snd).count Catalog.apollos = 5 ∧ Catalog.paul ∉ watered.map Prod.snd ∧ watered.map Prod.fst ≠ [] := by
  decide

/-! 1Co.4.16 | paul jesus | Where does the appeal to imitate Paul stop without naming Christ?
The Greek line ends at the request to become imitators. The other four include a comparison with Christ in this verse. The shorter wording is tested at this address alone. The parallel appeal in chapter 11 stands separately. -/
theorem imitating :
    let appeals := [("as I also am of Christ",true),("sicut et ego Christi",true),("come io di Cristo",true),("как я Христу",true),("μιμηται μου γινεσθε",false)]
  (appeals.filter (fun x => !x.2)).map Prod.fst = ["μιμηται μου γινεσθε"] ∧ (appeals.filter Prod.snd).length = 4 := by
  decide

/-! 1Co.6.9 1Co.6.10 |  | Does the same word begin verse 10 in all five lists?
The item at the start of verse 10 in English, Latin and Italian occurs in verse 9 in Russian and Greek. Locating the printed forms gives a split over two adjacent verses. It does not require making a lexical judgment about the broader list. -/
theorem list :
    let positions := [("effeminate",10),("molles",10),("effeminati",10),("малакии",9),("μαλακοι",9)]
  (positions.map Prod.snd).count 10 = 3 ∧ (positions.filter (fun p => p.2 == 9)).map Prod.fst = ["малакии","μαλακοι"] := by
  decide

/-! 1Co.7.33 1Co.7.34 |  | Where does the language of division occur in the comparison of married and unmarried people?
The expression ends the description of the husband in the first three editions. Russian speaks of a difference between women in verse 33. Greek has the verb at the start of verse 34. A common address alone thus does not guarantee a common grammatical subject. -/
theorem division :
    let forms := [("he is divided",33),("divisus est",33),("è diviso",33),("Есть разность",33),("μεμερισται",34)]
  (forms.map Prod.snd).count 33 = 4 ∧ (forms.filter (fun p => p.2 == 34)).map Prod.fst = ["μεμερισται"] := by
  decide

/-! 1Co.9.18 | jesus | Where does the description of preaching without charge explicitly name Christ?
The first three lines name the gospel in this clause without a personal name. Russian and Greek specify Christ. The pattern is the reverse of the reference to the testimony at the beginning of chapter 2. -/
theorem preaching :
    let readings := [("gospel without charge",false),("sine sumptu ponam Evangelium",false),("gratis il Vangelo",false),("о Христе безмездно",true),("το ευαγγελιον του χριστου",true)]
  (readings.filter Prod.snd).map Prod.fst = ["о Христе безмездно","το ευαγγελιον του χριστου"] ∧ (readings.map Prod.snd).count false = 3 := by
  decide

/-! 1Co.9.20 1Co.9.21 | judah jesus | Which verse includes the description of those under the law?
The clause follows the reference to the Jews in all five editions. In Russian and Greek it shares verse 20 with that reference. The other three open verse 21 with it. The explicit reference to Christ in the later discussion of those without the law stays in verse 21. -/
theorem law :
    let addresses := [("under the law",21),("sub lege",21),("sotto la legge",21),("подзаконных",20),("υπο νομον",20)]
  (addresses.map Prod.snd).count 20 = 2 ∧ (addresses.take 3).map Prod.snd = [21,21,21] := by
  decide

/-! 1Co.10.2 | moses | What pair of settings accompanies baptism in Moses in the five editions?
The five expressions all give the cloud before the sea in the baptismal sentence. The catalog links the actor's name to Moses. The selected phrases name the sea without adding the adjective Red. The more specific place identification can be followed through the crossing comparison. -/
theorem sea :
    let passages := [("in the cloud, and in the sea",(Catalog.moses,["cloud","sea"])),("in nube, et in mari",(Catalog.moses,["cloud","sea"])),("nella nube, e nel mare",(Catalog.moses,["cloud","sea"])),("в облаке и в море",(Catalog.moses,["cloud","sea"])),("εν τη νεφελη και εν τη θαλασση",(Catalog.moses,["cloud","sea"]))]
  (passages.map Prod.snd).eraseDups = [(Catalog.moses,["cloud","sea"])] ∧ (passages.map Prod.fst).Nodup := by
  decide

/-! 1Co.10.8 Num.25.9 |  | Does the one-day number differ between the five editions of the letter?
All five expressions give twenty-three thousand. The figure in Numbers is twenty-four thousand. Subtracting the day's count from that figure gives one thousand in every comparison, with no further reconstruction of the event. -/
theorem day :
    let readings := [("three and twenty thousand",23000),("viginti tria millia",23000),("ventitre mila",23000),("двадцать три тысячи",23000),("εικοσιτρεις χιλιαδες",23000)]
  (readings.map Prod.snd).count 23000 = 5 ∧ (readings.map (fun r => 24000 - r.2)).eraseDups = [1000] := by
  decide

/-! 1Co.10.20 1Co.10.21 |  | Which edition places the Lord's cup before the verse that mentions the two tables?
Italian has the comparison of cups in verse 20 and that of tables in verse 21. The other four give both comparisons in verse 21. Thus a link from the whole English verse leads to two Italian verses. -/
theorem chalice :
    let cups := [("chalice of the Lord",21),("calicem Domini",21),("il calice del Signore",20),("чашу Господню",21),("ποτηριον κυριου",21)]
  (cups.filter (fun p => p.2 < 21)).map Prod.fst = ["il calice del Signore"] ∧ (cups.map Prod.snd).count 21 = 4 := by
  decide

/-! 1Co.10.22 1Co.10.23 |  | Is the clause about benefit grouped with jealousy or with building up?
The qualification about benefit follows the jealousy question in verse 22 of English, Latin and Italian. Russian and Greek group it with the next qualification about building up in verse 23. Each placement can be distinguished even though both verses belong to the same discussion. -/
theorem benefit :
    let benefit := [("not expedient",22),("non omnia expediunt",22),("non tutto è spediente",22),("не все полезно",23),("ου παντα συμφερει",23)]
  (benefit.map Prod.snd).count 22 = 3 ∧ (benefit.filter (fun x => x.2 == 23)).map Prod.fst = ["не все полезно","ου παντα συμφερει"] := by
  decide

/-! 1Co.10.32 1Co.12.13 | gentile greeks-nt | Does the second audience in the warning recur by the same designation at baptism?
The English, Latin and Italian editions use their forms of Gentiles at both locations. Russian and Greek use their forms of Greeks at both. Aligning the two lists by edition produces exactly two repeated pairs and no change of group within an edition. -/
theorem groups :
    let warning := [("Gentiles",Catalog.gentile),("gentibus",Catalog.gentile),("Gentili",Catalog.gentile),("Еллинам",Catalog.«greeks-nt»),("ελλησιν",Catalog.«greeks-nt»)]
  let baptism := [("Gentiles",Catalog.gentile),("gentiles",Catalog.gentile),("Gentili",Catalog.gentile),("Еллины",Catalog.«greeks-nt»),("ελληνες",Catalog.«greeks-nt»)]
  warning.map Prod.snd = baptism.map Prod.snd ∧ ((warning.map Prod.snd).zip (baptism.map Prod.snd)).eraseDups = [(Catalog.gentile,Catalog.gentile),(Catalog.«greeks-nt»,Catalog.«greeks-nt»)] := by
  decide

/-! 1Co.15.5 | peter witnesses-after-cephas | What numbers follow Cephas in the five accounts?
The three readings with eleven and the two with twelve refer to the same position in the list. The directory uses a single group key defined by its place after Cephas. The numbers are kept as readings and do not determine the identity of any unnamed witness. -/
theorem cephas :
    let followers := [("eleven",11),("undecim",11),("undici",11),("двенадцати",12),("δωδεκα",12)]
  (followers.map Prod.snd).count 11 = 3 ∧ (followers.filter (fun p => p.2 == 12)).map Prod.fst = ["двенадцати","δωδεκα"] := by
  decide

/-! 1Co.15.6 | five-hundred-brethren | How do the editions describe the part of the group still alive?
English and Latin use expressions for many. Italian, Russian and Greek have a comparative expression for the larger part. The flag tests for that stronger expression and does not place an upper bound on what the other two wordings could allow. -/
theorem living :
    let forms := [("many remain",false),("multi manent",false),("i più vivon",true),("большая часть",true),("οι πλειους",true)]
  (forms.filter Prod.snd).length = 3 ∧ (forms.filter (fun r => !r.2)).map Prod.fst = ["many remain","multi manent"] := by
  decide

/-! 1Co.15.26 1Co.15.27 Psa.8.8 |  | Does the clause about subjection under the feet share its verse with the last enemy?
The line from the Psalm follows the destruction of death in verse 26 in the first three readings. It opens the next verse in Russian and Greek, joining the explanation of the one exception. -/
theorem feet :
    let locations := [("under his feet",26),("pedibus ejus",26),("a' piedi di lui",26),("под ноги Его",27),("υπο τους ποδας αυτου",27)]
  (locations.map Prod.snd).count 26 = 3 ∧ (locations.drop 3).map Prod.snd = [27,27] := by
  decide

/-! 1Co.15.39 |  | Do fish occupy the same place in all five comparisons of flesh?
The three readings ending in fish list birds just before them. The last two give fish first in that pair and end with birds. The four examples are unchanged across the reversal. The positions here are numbered from one. -/
theorem fish :
    let places := [("birds, another of fishes",4),("volucrum, alia autem piscium",4),("uccelli, altra quella de' pesci",4),("у рыб, иная у птиц",3),("ιχθυων αλλη δε πτηνων",3)]
  (places.map Prod.snd).count 4 = 3 ∧ (places.filter (fun p => p.2 == 3)).map Prod.fst = ["у рыб, иная у птиц","ιχθυων αλλη δε πτηνων"] := by
  decide

/-! 1Co.15.44 1Co.15.45 Gen.2.7 | adam | Where does the introductory formula for the citation about Adam occur?
The quotation formula closes verse 44 in English, Latin and Italian. In Russian and Greek it opens verse 45 immediately before the account of the first man. The name of Adam stays in verse 45 throughout. -/
theorem written :
    let formula := [("as it is written",44),("sicut scriptum est",44),("come sta scritto",44),("Так и написано",45),("ουτως και γεγραπται",45)]
  (formula.map Prod.snd).count 44 = 3 ∧ (formula.filter (fun p => p.2 == 45)).map Prod.fst = ["Так и написано","ουτως και γεγραπται"] := by
  decide

/-! 1Co.15.51 |  | Is universal change affirmed or denied in the five readings of the mystery?
English, Latin and Italian say that all rise but deny that all will be changed. Russian and Greek deny that all die or sleep and affirm universal change. The flag records the polarity of the second clause. It does not harmonize the two first clauses. -/
theorem change :
    let changed := [("not all be changed",false),("non omnes immutabimur",false),("non tutti saremo cangiati",false),("все изменимся",true),("παντες δε αλλαγησομεθα",true)]
  (changed.filter Prod.snd).map Prod.fst = ["все изменимся","παντες δε αλλαγησομεθα"] ∧ (changed.map Prod.snd).count false = 3 := by
  decide

/-! 1Co.15.55 Hos.13.14 |  | Who is addressed in the question about victory?
English, Latin and Italian direct the victory question to death before asking about the sting. Russian and Greek first ask death about the sting and then put the victory question to Hades. The position and the addressee change together. -/
theorem victory :
    let victory := [("O death, where is thy victory",(1,"death")),("mors victoria tua",(1,"death")),("o morte, la tua vittoria",(1,"death")),("ад! где твоя победа",(2,"Hades")),("αδη το νικος",(2,"Hades"))]
  (victory.map Prod.snd).eraseDups = [(1,"death"),(2,"Hades")] ∧ (victory.map Prod.snd).count (2,"Hades") = 2 := by
  decide

/-! 1Co.16.8 | ephesus pentecost corinth macedonia | Where does Paul plan to wait, and until which feast?
The five forms of the place and the feast are linked as one ordered pair. Ephesus is the place of waiting, distinct from Macedonia on the proposed route and Corinth at its destination. The feast supplies an endpoint for this part of the plan. -/
theorem stay :
    let stay := [("Ephesus until Pentecost",(Catalog.ephesus,Catalog.pentecost)),("Ephesi usque ad Pentecosten",(Catalog.ephesus,Catalog.pentecost)),("in Efeso sino alla pentecoste",(Catalog.ephesus,Catalog.pentecost)),("В Ефесе же я пробуду до Пятидесятницы",(Catalog.ephesus,Catalog.pentecost)),("εν εφεσω εως της πεντηκοστης",(Catalog.ephesus,Catalog.pentecost))]
  (stay.map Prod.snd).eraseDups = [(Catalog.ephesus,Catalog.pentecost)] ∧ Catalog.corinth ∉ stay.map (fun p => p.2.1) ∧ Catalog.macedonia ∉ stay.map (fun p => p.2.1) := by
  decide

/-! 1Co.16.15 1Co.16.17 | stephanas fortunatus achaicus house-stephanas | Which of the three visitors are named in the description of service as well as in the report of arrival?
English, Latin and Italian name Stephanas, Fortunatus and Achaicus twice here. Russian and Greek have only the household of Stephanas in verse 15 but name all three men in verse 17. The difference concerns the list of personal names and does not settle the membership of any household. -/
theorem visitors :
    let three := [Catalog.stephanas,Catalog.fortunatus,Catalog.achaicus]
  let service := [("Stephanas, and of Fortunatus, and of Achaicus",three),("Stephanæ, et Fortunati, et Achaici",three),("Stefana, e quella di Fortunato, e di Acaico",three),("семейство Стефаново",[Catalog.stephanas]),("οικιαν στεφανα",[Catalog.stephanas])]
  let arrival := [("Stephanas, and Fortunatus, and Achaicus",three),("Stephanæ, et Fortunati, et Achaici",three),("Stefana, e di Fortunato, e di Acaico",three),("Стефана, Фортуната и Ахаика",three),("στεφανα και φουρτουνατου και αχαικου",three)]
  (service.map (fun x => x.2.length)) = [3,3,3,1,1] ∧ (arrival.map Prod.snd).eraseDups = [three] ∧ (service.zip arrival).countP (fun p => p.1.2 != p.2.2) = 2 := by
  decide

/-! 1Co.16.19 | aquila priscilla asia | Do all five household greetings mention the writer's lodging?
All five include the church at the house of Aquila and Priscilla. Three end with a clause about the writer staying there. Russian and Greek conclude with the house church. Absence of the lodging clause is a feature of the printed line, not a claim about where the writer stayed. -/
theorem lodging :
    let endings := [("with whom I also lodge",true),("apud quos et hospitor",true),("de' quali sono ospite",true),("с домашнею их церковью",false),("συν τη κατ οικον αυτων εκκλησια",false)]
  (endings.map Prod.snd).count true = 3 ∧ (endings.filter (fun p => !p.2)).map Prod.fst = ["с домашнею их церковью","συν τη κατ οικον αυτων εκκλησια"] := by
  decide

/-! 1Co.16.22 | maranatha jesus | How many written forms of the closing Maranatha are represented?
The English text writes the formula together. Latin and Italian use the same two words with initial capitals. The Russian form has a hyphen and the Greek two separate words. Grouping the four distinct strings under one lexical entry keeps the formula apart from the personal name earlier in the verse. -/
theorem formula :
    let forms := [("maranatha",Catalog.maranatha),("Maran Atha",Catalog.maranatha),("Maran Atha",Catalog.maranatha),("маран-афа",Catalog.maranatha),("μαραν αθα",Catalog.maranatha)]
  (forms.map Prod.fst).eraseDups.length = 4 ∧ (forms.map Prod.snd).eraseDups = [Catalog.maranatha] ∧ (forms.map Prod.fst).count "Maran Atha" = 2 := by
  decide

end Bible.FirstCorinthReadings

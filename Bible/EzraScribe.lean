import Bible.Catalog

namespace Bible.EzraScribe

-- The heads of families who came up with Esdras and the men with each (8:3–14).
def company : List (String × Nat) :=
  [("Pharos", 150), ("Phahath Moab", 200), ("Sechenias", 300), ("Adan", 50), ("Alam", 70), ("Saphatia", 80),
   ("Joab", 218), ("Selomith", 160), ("Bebai", 28), ("Azgad", 110), ("Adonicam", 60), ("Begui", 70)]

/-! Ezr.7.1 Ezr.7.2 Ezr.7.3 Ezr.7.4 Ezr.7.5 | persia artaxerxes ezra seraiah azariah-h5838l hilkiah shallum zadok-h6659i ahitub-h0285i amariah-h0568h azariah-h5838k meraioth zerahiah uzzi bukki abishua phinehas eleazar aaron | How many links lead from Esdras back to Aaron, and where does Azarias occur?
Under Artaxerxes of Persia the account traces the scribe through sixteen forebears. The second and eighth positions have the same English name and separate catalog identities. -/
theorem descent (king : Catalog.Entry → Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (court : king Catalog.persia = Catalog.artaxerxes)
    (descent : line Catalog.ezra = [Catalog.seraiah,Catalog.«azariah-h5838l»,Catalog.hilkiah,Catalog.shallum,Catalog.«zadok-h6659i»,Catalog.«ahitub-h0285i»,
       Catalog.«amariah-h0568h»,Catalog.«azariah-h5838k»,Catalog.meraioth,Catalog.zerahiah,Catalog.uzzi,Catalog.bukki,Catalog.abishua,Catalog.phinehas,Catalog.eleazar,Catalog.aaron]) :
    (line Catalog.ezra).length = 16 ∧ (line Catalog.ezra).getLast? = some Catalog.aaron ∧
    (line Catalog.ezra)[1]? ≠ (line Catalog.ezra)[7]? ∧ king Catalog.persia ∉ line Catalog.ezra := by
  rw [descent,court]
  decide

/-! Ezr.7.6 Ezr.7.7 Ezr.7.8 Ezr.7.9 Ezr.7.10 | ezra moses israel artaxerxes babylon jerusalem levi nathinites-temple | How long is the interval between the two first days?
The scribe of the law of Moses leaves Babylon on the first of the first month and comes to Jerusalem on the first of the fifth. Both dates are in Artaxerxes’ seventh year. The four-month difference needs no assumption about days per month. -/
theorem fourMonths (teaches : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (date : Talmud.Person → Catalog.Entry → Nat × Nat × Nat)
    (year : Talmud.Person → Nat)
    (groups : List (Sum Talmud.Person Catalog.Entry))
    (law : teaches Catalog.ezra Catalog.moses Catalog.israel)
    (royal : year Catalog.artaxerxes = 7)
    (depart : date Catalog.ezra Catalog.babylon = (7,1,1))
    (arrive : date Catalog.ezra Catalog.jerusalem = (7,5,1))
    (party : groups = [.inl Catalog.israel,.inl Catalog.levi,.inr Catalog.«nathinites-temple»]) :
    let start := date Catalog.ezra Catalog.babylon
    let finish := date Catalog.ezra Catalog.jerusalem
    start.1 = year Catalog.artaxerxes ∧ start.1 = finish.1 ∧ start.2.2 = finish.2.2 ∧ finish.2.1 - start.2.1 = 4 ∧
    ∃ p, teaches Catalog.ezra Catalog.moses p ∧ Sum.inl p ∈ groups := by
  rw [depart,arrive,party,royal]
  exact ⟨rfl,rfl,rfl,rfl,_,law,by decide⟩

/-! Ezr.7.11 Ezr.7.12 Ezr.7.13 Ezr.7.14 Ezr.7.15 Ezr.7.16 Ezr.7.17 Ezr.7.18 Ezr.7.19 Ezr.7.20 | israel levi ezra jerusalem artaxerxes judea babylon | Who may accompany Esdras, and where are the offerings going?
The king’s letter includes willing Levites among the people of Israel. It sends Esdras to Judea and Jerusalem and directs the offerings from Babylon to the house in Jerusalem. -/
theorem willing (sends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (willing : Talmud.Person → Prop)
    (mayGo : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (destination : Catalog.Entry → Catalog.Entry)
    (decree : ∀ p ∈ [Catalog.israel,Catalog.levi], willing p → mayGo p Catalog.ezra Catalog.jerusalem)
    (visit : sends Catalog.artaxerxes Catalog.ezra Catalog.judea)
    (gifts : destination Catalog.babylon = Catalog.jerusalem) :
    ∃ scribe, sends Catalog.artaxerxes scribe Catalog.judea ∧ (willing Catalog.levi → mayGo Catalog.levi scribe (destination Catalog.babylon)) := by
  rw [gifts]
  exact ⟨_,visit,decree _ (by decide)⟩

/-! Ezr.7.21 Ezr.7.22 Ezr.7.23 Ezr.7.24 | artaxerxes ezra euphrates levi nathinites-temple | What can the treasurers beyond the river combine in a single measure?
The order for Esdras caps silver in talents, wheat in cores, and wine and oil in bates. Only the last two bounds combine in bates. Salt has no specified cap. The tax exemption separately covers Levites and Nathinites. -/
theorem limits (authorises : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (order : authorises Catalog.artaxerxes Catalog.ezra Catalog.euphrates)
    (exempt : Sum Talmud.Person Catalog.Entry → Prop)
    (ministers : exempt (.inl Catalog.levi) ∧ exempt (.inr Catalog.«nathinites-temple»))
    (silverTalents wheatCores wineBates oilBates : Nat)
    (metal : silverTalents ≤ 100)
    (grain : wheatCores ≤ 100)
    (wine : wineBates ≤ 100)
    (oil : oilBates ≤ 100) :
    authorises Catalog.artaxerxes Catalog.ezra Catalog.euphrates ∧ exempt (.inl Catalog.levi) ∧ exempt (.inr Catalog.«nathinites-temple») ∧
    wineBates + oilBates ≤ 200 ∧ (wineBates + oilBates = 200 ↔ wineBates = 100 ∧ oilBates = 100) ∧
    silverTalents < 101 ∧ wheatCores < 101 := by
  exact ⟨order,ministers.1,ministers.2,by omega,by omega,by omega,by omega⟩

/-! Ezr.7.25 Ezr.7.26 Ezr.7.27 Ezr.7.28 | ezra israel jerusalem euphrates | How do teaching and judging divide the instruction beyond the river?
Esdras gathers leaders of Israel for Jerusalem. In the district beyond the river his charge distinguishes those who know the law and those who need instruction. Each resident falls under at least one branch. -/
theorem judges (gathers : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (resident : Talmud.Person → Catalog.Entry → Prop)
    (knows judged taught : Talmud.Person → Prop)
    (heads : gathers Catalog.ezra Catalog.israel Catalog.jerusalem)
    (court : ∀ p, resident p Catalog.euphrates → knows p → judged p)
    (lesson : ∀ p, resident p Catalog.euphrates → ¬ knows p → taught p) :
    gathers Catalog.ezra Catalog.israel Catalog.jerusalem ∧ ∀ p, resident p Catalog.euphrates → judged p ∨ taught p := by
  refine ⟨heads,?_⟩
  intro p h
  by_cases k : knows p
  · exact Or.inl (court p h k)
  · exact Or.inr (lesson p h k)

/-! Ezr.8.1 Ezr.8.2 Ezr.8.3 Ezr.8.4 Ezr.8.5 Ezr.8.6 Ezr.8.7 Ezr.8.8 Ezr.8.9 Ezr.8.10 Ezr.8.11 Ezr.8.12 Ezr.8.13 Ezr.8.14 | artaxerxes babylon phinehas gershom-h1647i ithamar daniel-h1841g david hattush-h2407h parosh-h6551h shecaniah-h7935j zechariah-h2148q eliehoenai-h0454g pahath-moab zerahiah-h2228h jahaziel-h3166k shecaniah-h7935k zattu adin ebed-h5651h jonathan-h3129h athaliah-h6271i elam-h5867b jeshaiah-h3470i michael-h4317p shephatiah zebadiah-h2069n jehiel-h3171n joab-h3097j obadiah-h5662p bani-h1137q josiphiah shelomith-h8019h bebai bebai-h0893h zechariah-h2148r azgad hakkatan johanan-h3110k adonikam eliphelet-h0467k jeuel-h3273n shemaiah-h8098n bigvai uthai-h5793h zaccur-h2139k | Which parties contribute to the subtotal of 1,496 men?
The opening families of Phinees, Ithamar and David have no number here. The next twelve verses give counts. The catalog keys on a line include family connections and are grouped by verse, without counting those keys as additional travellers. -/
theorem men (departureInReign : Talmud.Person → Catalog.Entry → Prop)
    (start : departureInReign Catalog.artaxerxes Catalog.babylon)
    (first : List (Talmud.Person × Talmud.Person))
    (opening : first = [(Catalog.phinehas,Catalog.«gershom-h1647i»),(Catalog.ithamar,Catalog.«daniel-h1841g»),(Catalog.david,Catalog.«hattush-h2407h»)])
    (keys : List (List Talmud.Person))
    (groups : keys = [
     [Catalog.«parosh-h6551h»,Catalog.«shecaniah-h7935j»,Catalog.«zechariah-h2148q»],
     [Catalog.«eliehoenai-h0454g»,Catalog.«pahath-moab»,Catalog.«zerahiah-h2228h»],
     [Catalog.«jahaziel-h3166k»,Catalog.«shecaniah-h7935k»,Catalog.zattu],
     [Catalog.adin,Catalog.«ebed-h5651h»,Catalog.«jonathan-h3129h»],
     [Catalog.«athaliah-h6271i»,Catalog.«elam-h5867b»,Catalog.«jeshaiah-h3470i»],
     [Catalog.«michael-h4317p»,Catalog.shephatiah,Catalog.«zebadiah-h2069n»],
     [Catalog.«jehiel-h3171n»,Catalog.«joab-h3097j»,Catalog.«obadiah-h5662p»],
     [Catalog.«bani-h1137q»,Catalog.josiphiah,Catalog.«shelomith-h8019h»],
     [Catalog.bebai,Catalog.«bebai-h0893h»,Catalog.«zechariah-h2148r»],
     [Catalog.azgad,Catalog.hakkatan,Catalog.«johanan-h3110k»],
     [Catalog.adonikam,Catalog.«eliphelet-h0467k»,Catalog.«jeuel-h3273n»,Catalog.«shemaiah-h8098n»],
     [Catalog.bigvai,Catalog.«uthai-h5793h»,Catalog.«zaccur-h2139k»]]) :
    let counted := keys.zip (company.map Prod.snd)
    first.length = 3 ∧ departureInReign Catalog.artaxerxes Catalog.babylon ∧ counted.length = 12 ∧ (counted.map Prod.snd).sum = 1496 ∧
    (counted.filter (fun r => 3 < r.1.length)).map Prod.snd = [60] ∧ counted[11]?.map Prod.snd = some 70 := by
  rw [opening,groups]
  exact ⟨rfl,start,by decide,by decide,by decide,by decide⟩

/-! Ezr.8.15 Ezr.8.16 Ezr.8.17 Ezr.8.18 Ezr.8.19 Ezr.8.20 | ahava levi casiphia iddo-h0112 eliezer-h0461m ariel-h0740g shemaiah-h8098o elnathan-h0494h jarib-h3402g elnathan-h0494i nathan-h5416k zechariah-h2148s meshullam-h4918o joiarib-h3114h elnathan-h0494j israel mahli sherebiah hashabiah jeshaiah-h3470j merari david nathinites-temple | What changes between the inspection at Ahava and the answer from Chasphia?
No Levites appear at the first inspection. Eleven envoys go to Eddo, among them three separately indexed Elnathans. The numbered parties of eighteen and twenty are distinguished from the 220 Nathinites put into service under David. -/
theorem levites (number : Catalog.Entry → Talmud.Person → Nat)
    (before : number Catalog.ahava Catalog.levi = 0)
    (envoys : Talmud.Person → List Talmud.Person)
    (chief : Catalog.Entry → Talmud.Person)
    (station : chief Catalog.casiphia = Catalog.«iddo-h0112»)
    (mission : envoys Catalog.«iddo-h0112» = [Catalog.«eliezer-h0461m»,Catalog.«ariel-h0740g»,Catalog.«shemaiah-h8098o»,Catalog.«elnathan-h0494h»,
       Catalog.«jarib-h3402g»,Catalog.«elnathan-h0494i»,Catalog.«nathan-h5416k»,Catalog.«zechariah-h2148s»,Catalog.«meshullam-h4918o»,Catalog.«joiarib-h3114h»,Catalog.«elnathan-h0494j»])
    (line : List Talmud.Person)
    (descent : line = [Catalog.israel,Catalog.levi,Catalog.mahli])
    (party : Talmud.Person → Nat)
    (sarabias : party Catalog.sherebiah = 18)
    (hasabias : party Catalog.hashabiah = 20)
    (secondLine : Talmud.Person → Talmud.Person)
    (merari : secondLine Catalog.«jeshaiah-h3470j» = Catalog.merari)
    (servants : Talmud.Person → Catalog.Entry → Nat)
    (service : servants Catalog.david Catalog.«nathinites-temple» = 220) :
    (envoys (chief Catalog.casiphia)).length = 11 ∧ (envoys (chief Catalog.casiphia)).Nodup ∧ line[1]? = some Catalog.levi ∧
    secondLine Catalog.«jeshaiah-h3470j» ∉ line ∧ number Catalog.ahava Catalog.levi < party Catalog.sherebiah + party Catalog.hashabiah ∧
    party Catalog.sherebiah + party Catalog.hashabiah + servants Catalog.david Catalog.«nathinites-temple» = 258 := by
  rw [station,mission,descent,merari,before,sarabias,hasabias,service]
  decide

/-! Ezr.8.21 Ezr.8.22 Ezr.8.23 | ezra ahava | Does fasting at Ahava amount to asking the king for a guard?
The company petitions for safe passage for the people, children and possessions. Esdras is ashamed to request a royal escort. The two petitions have different addressees. -/
theorem ashamed (fast safePassage horsemen : Talmud.Person → Catalog.Entry → Prop)
    (gather : fast Catalog.ezra Catalog.ahava)
    (petition : safePassage Catalog.ezra Catalog.ahava)
    (restraint : ¬ horsemen Catalog.ezra Catalog.ahava) :
    ¬ ∀ p r, fast p r → safePassage p r → horsemen p r := by
  exact fun law => restraint (law _ _ gather petition)

/-! Ezr.8.24 Ezr.8.25 Ezr.8.26 Ezr.8.27 Ezr.8.28 Ezr.8.29 Ezr.8.30 | sherebiah hashabiah levi jerusalem israel | Which quantities can be added in the inventory entrusted to the guards?
The two named men and ten brethren make twelve. The weights in talents total 750 across the two metals. The item counts of silver vessels, gold cups and brass vessels total 122. The thousand solids are a separate valuation. -/
theorem weighed (leaders : List Talmud.Person)
    (names : leaders = [Catalog.sherebiah,Catalog.hashabiah])
    (bearers : Talmud.Person → Catalog.Entry → Prop)
    (carried : bearers Catalog.levi Catalog.jerusalem)
    (offered : Talmud.Person → Prop)
    (gift : offered Catalog.israel)
    (silver gold vessels cups brass : Nat)
    (mass : silver = 650 ∧ gold = 100)
    (items : vessels = 100 ∧ cups = 20 ∧ brass = 2) :
    leaders.Nodup ∧ leaders.length + 10 = 12 ∧ silver + gold = 750 ∧ vessels + cups + brass = 122 ∧
    offered Catalog.israel ∧ bearers Catalog.levi Catalog.jerusalem := by
  rw [names]
  exact ⟨by decide,rfl,by omega,by omega,gift,carried⟩

/-! Ezr.8.31 Ezr.8.32 Ezr.8.33 Ezr.8.34 Ezr.8.35 Ezr.8.36 | ahava jerusalem meremoth uriah-h0223h eleazar-h0499k phinehas-h6372i jozabad-h3107m jeshua-h3442k noadiah binnui-h1131h levi israel euphrates | Who witnesses the weighing at Jerusalem after the departure from Ahava?
The deposition after three days names four men by their fathers. The two Levites come last. The offerings for Israel total 197 and the edicts go to governors beyond the river, a separate transaction. -/
theorem offering (route : Catalog.Entry × Catalog.Entry)
    (trip : route = (Catalog.ahava,Catalog.jerusalem))
    (roll : List (Talmud.Person × Talmud.Person))
    (names : roll = [(Catalog.meremoth,Catalog.«uriah-h0223h»),(Catalog.«eleazar-h0499k»,Catalog.«phinehas-h6372i»),
       (Catalog.«jozabad-h3107m»,Catalog.«jeshua-h3442k»),(Catalog.noadiah,Catalog.«binnui-h1131h»)])
    (members : Talmud.Person → List Talmud.Person)
    (levites : members Catalog.levi = [Catalog.«jozabad-h3107m»,Catalog.noadiah])
    (offered : Talmud.Person → Nat)
    (gifts : offered Catalog.israel = 12 + 96 + 77 + 12)
    (district : Catalog.Entry)
    (edicts : district = Catalog.euphrates) :
    route.1 ≠ route.2 ∧ roll.length = 4 ∧ (roll.map Prod.fst).drop 2 = members Catalog.levi ∧
    offered Catalog.israel = 197 ∧ district ≠ route.2 := by
  rw [trip,names,levites,gifts,edicts]
  decide

/-! Ezr.9.1 Ezr.9.2 Ezr.9.3 Ezr.9.4 Ezr.9.5 | israel levi canaan heth perizzites jebusites ammon moab egypt amorites | How wide is the list in the princes’ report?
The report about Israel includes priests and Levites and names eight groups. Its headings use both personal and collective directory keys. The count concerns the terms in the report and says nothing about individual responsibility. -/
theorem mourning (subjects : List Talmud.Person)
    (parties : List (Sum Talmud.Person Catalog.Entry))
    (report : subjects = [Catalog.israel,Catalog.levi])
    (names : parties = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.perizzites,.inr Catalog.jebusites,.inr Catalog.ammon,.inr Catalog.moab,.inr Catalog.egypt,.inr Catalog.amorites]) :
    parties.Nodup ∧ parties.length = 4 * subjects.length ∧ Sum.inl Catalog.levi ∉ parties := by
  rw [report,names]
  decide

/-! Ezr.9.6 Ezr.9.7 Ezr.9.8 Ezr.9.9 | persia judea jerusalem | Does the prayer describe protection as the end of servitude?
The people still describe themselves as bondmen while recalling favour under the Persian king and protection in Judea and Jerusalem. Both can hold together in the prayer. -/
theorem remnant (bound : Prop)
    (favour sheltered : Catalog.Entry → Prop)
    (condition : bound)
    (king : favour Catalog.persia)
    (land : sheltered Catalog.judea)
    (city : sheltered Catalog.jerusalem) :
    ¬ (favour Catalog.persia ∧ sheltered Catalog.judea ∧ sheltered Catalog.jerusalem → ¬ bound) := by
  exact fun h => h ⟨king,land,city⟩ condition

/-! Ezr.9.10 Ezr.9.11 Ezr.9.12 Ezr.9.13 Ezr.9.14 Ezr.9.15 | israel | Does survival of the remnant imply vindication?
Esdras acknowledges the survival of Israel while denying any standing before God on this charge. Those two clauses give a counterexample to the proposed implication. -/
theorem just (remains vindicated : Talmud.Person → Prop)
    (alive : remains Catalog.israel)
    (confession : ¬ vindicated Catalog.israel) :
    ¬ ∀ p, remains p → vindicated p := by
  exact fun rule => confession (rule _ alive)

/-! Ezr.10.1 Ezr.10.2 Ezr.10.3 Ezr.10.4 Ezr.10.5 | shecaniah-h7935l jehiel-h3171o elam-h5867b ezra levi israel | Who addresses Esdras and who is called to swear?
Sechenias is identified by his father Jehiel and the family of Elam. His proposal precedes the oath taken by the Levites and Israel. The genealogical description and the classes taking the oath have different functions. -/
theorem hope (father family : Talmud.Person → Talmud.Person)
    (answers swears : Talmud.Person → Talmud.Person → Prop)
    (parent : father Catalog.«shecaniah-h7935l» = Catalog.«jehiel-h3171o»)
    (house : family Catalog.«jehiel-h3171o» = Catalog.«elam-h5867b»)
    (reply : answers Catalog.«shecaniah-h7935l» Catalog.ezra)
    (charge : ∀ p ∈ [Catalog.levi,Catalog.israel], swears p Catalog.ezra) :
    ∃ p, answers p Catalog.ezra ∧ family (father p) = Catalog.«elam-h5867b» ∧ swears Catalog.levi Catalog.ezra ∧ swears Catalog.israel Catalog.ezra := by
  exact ⟨_,reply,by rw [parent,house],charge _ (by decide),charge _ (by decide)⟩

/-! Ezr.10.6 Ezr.10.7 Ezr.10.8 | jehohanan-h3076m eliashib-h0475i ezra judah jerusalem | Does the three-day rule penalise someone who arrives on the third day?
Esdras eats no bread and drinks no water in Johanan’s chamber. The proclamation in Juda requires assembly at Jerusalem within three days. Someone who retains either goods or membership must have met the limit if the penalties were enforced. -/
theorem threeDays (father chamber : Talmud.Person → Talmud.Person)
    (relation : father Catalog.«jehohanan-h3076m» = Catalog.«eliashib-h0475i»)
    (room : chamber Catalog.ezra = Catalog.«jehohanan-h3076m»)
    (proclaim : Talmud.Person → Catalog.Entry → Prop)
    (order : proclaim Catalog.judah Catalog.jerusalem)
    (day : Nat)
    (lost excluded : Prop)
    (penalty : 3 < day → lost ∧ excluded) :
    father (chamber Catalog.ezra) = Catalog.«eliashib-h0475i» ∧ proclaim Catalog.judah Catalog.jerusalem ∧
    (¬ lost ∨ ¬ excluded → day ≤ 3) ∧ ¬ 3 < (3 : Nat) := by
  rw [room,relation]
  refine ⟨rfl,order,?_,by decide⟩
  intro h
  exact Nat.le_of_not_lt fun late => h.elim (fun no => no (penalty late).1) (fun no => no (penalty late).2)

/-! Ezr.10.9 Ezr.10.10 Ezr.10.11 Ezr.10.12 Ezr.10.13 Ezr.10.14 Ezr.10.15 | judah benjamin jerusalem ezra israel jonathan-h3129i asahel-h6214j jahzeiah tikvah-h8616h levi meshullam-h4918p shabbethai | Why can the assembly meet on time yet need later appointments?
Juda and Benjamin gather in Jerusalem within three days. The rain and the size of the enquiry prevent resolution in a day or two. Esdras addresses Israel and the account distinguishes the two appointees and their two Levite helpers. -/
theorem rain (atCity : Talmud.Person → Catalog.Entry → Nat)
    (deadline : ∀ p ∈ [Catalog.judah,Catalog.benjamin], atCity p Catalog.jerusalem ≤ 3)
    (days : Nat)
    (long : 2 < days)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (speech : addresses Catalog.ezra Catalog.israel)
    (appointed : List (Talmud.Person × Talmud.Person))
    (officers : appointed = [(Catalog.«jonathan-h3129i»,Catalog.«asahel-h6214j»),(Catalog.jahzeiah,Catalog.«tikvah-h8616h»)])
    (helpers : Talmud.Person → List Talmud.Person)
    (staff : helpers Catalog.levi = [Catalog.«meshullam-h4918p»,Catalog.shabbethai]) :
    addresses Catalog.ezra Catalog.israel ∧ atCity Catalog.judah Catalog.jerusalem ≤ days ∧ atCity Catalog.benjamin Catalog.jerusalem ≤ days ∧
    appointed.length = (helpers Catalog.levi).length ∧ ((appointed.map Prod.fst) ++ helpers Catalog.levi).Nodup := by
  have j := deadline Catalog.judah (by decide)
  have b := deadline Catalog.benjamin (by decide)
  rw [officers,staff]
  exact ⟨speech,by omega,by omega,rfl,by decide⟩

/-! Ezr.10.16 Ezr.10.17 Ezr.10.18 Ezr.10.19 | ezra jeshua-h3442g jozadak maaseiah-h4641l eliezer-h0461n jarib gedaliah-h1436a | What assumption gives three month boundaries between the two first days?
The examination starts in month ten and ends on the first of month one. A twelve-month reckoning gives three months. An extra month changes the result. The first group named under Josue has four men. -/
theorem threeMonths (year : Nat)
    (start : Talmud.Person → Nat)
    (began : start Catalog.ezra = 10)
    (months : 10 ≤ year)
    (father : Talmud.Person → Talmud.Person)
    (house : father Catalog.«jeshua-h3442g» = Catalog.jozadak)
    (group : Talmud.Person → List Talmud.Person)
    (roll : group Catalog.«jeshua-h3442g» = [Catalog.«maaseiah-h4641l»,Catalog.«eliezer-h0461n»,Catalog.jarib,Catalog.«gedaliah-h1436a»]) :
    (year + 1 - start Catalog.ezra = 3 ↔ year = 12) ∧ (year = 13 → year + 1 - start Catalog.ezra = 4) ∧
    ∃ p, father p = Catalog.jozadak ∧ (group p).length = 4 ∧ (group p).Nodup := by
  exact ⟨by omega,by omega,_,house,by rw [roll]; decide,by rw [roll]; decide⟩

/-! Ezr.10.20 Ezr.10.21 Ezr.10.22 Ezr.10.23 Ezr.10.24 Ezr.10.25 Ezr.10.26 Ezr.10.27 Ezr.10.28 Ezr.10.29 Ezr.10.30 Ezr.10.31 Ezr.10.32 Ezr.10.33 Ezr.10.34 Ezr.10.35 Ezr.10.36 Ezr.10.37 Ezr.10.38 Ezr.10.39 Ezr.10.40 Ezr.10.41 Ezr.10.42 Ezr.10.43 Ezr.10.44 | hanani-h2607i immer zebadiah-h2069o elijah-h0452i harim jehiel-h3171p maaseiah-h4641m shemaiah-h8098p uzziah-h5818j elasah elioenai-h0454j ishmael-h3458l jozabad-h3107n maaseiah-h4641n nethanel-h5417n pashhur eliezer-h0461o jozabad-h3107o judah-h3063h kelaiah levi pethahiah-h6611h shimei-h8096r eliashib-h0475j shallum-h7967o telem uri-h0221i benaiah-h1141n eleazar-h0499l israel izziah malchijah-h4441j malchijah-h4441k mijamin-h4326h parosh ramiah abdi-h5660i elam-h5867b elijah-h0452j jehiel-h3171q jeremoth-h3406p mattaniah-h4983k zechariah-h2148t aziza eliashib-h0475k elioenai-h0454k jeremoth-h3406q mattaniah-h4983l zabad-h2066j zattu athlai bebai hananiah-h2608r jehohanan-h3076n zabbai adaiah-h5718k bani-h1137q jashub-h3437g jeremoth-h3406r malluch-h4409h meshullam-h4918q sheal adna benaiah-h1141o bezalel-h1212h binnui chelal maaseiah-h4641o manasseh-h4519i mattaniah-h4983m pahath-moab eliezer-h0461p isshijah malchijah-h4441l shemaiah-h8098q shimeon benjamin-h1144i malluch-h4409i shemariah-h8114i eliphelet-h0467l hashum jeremai manasseh-h4519j mattattah mattenai shimei-h8096s zabad-h2066k amram-h6019h bani-h1137j maadai uel bedeiah benaiah-h1141p cheluhi eliashib-h0475l meremoth-h4822h vaniah jaasu mattaniah-h4983n mattenai-h4982h bani-h1137k binnui-h1131j shimei-h8096t adaiah-h5718l nathan-h5416l shelemiah-h8018g machnadebai sharai shashai azarel-h5832i shelemiah-h8018h shemariah-h8114j amariah-h0568l joseph-h3130j shallum-h7967p benaiah-h1141q jaddai jeiel-h3273o joel-h3100r mattithiah-h4993i nebo-h5015g zabad-h2066l zebina | How are the names grouped at the end of the enquiry?
The twenty-four rows correspond to verses 20 through 43. The keys include families and the place Nebo as well as the people named. Counting these directory links would overstate the number of individuals in the list. Verse 44 gives a collective notice. -/
theorem named (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (register : rows = [
     [.inl Catalog.«hanani-h2607i»,.inl Catalog.immer,.inl Catalog.«zebadiah-h2069o»],
     [.inl Catalog.«elijah-h0452i»,.inl Catalog.harim,.inl Catalog.«jehiel-h3171p»,.inl Catalog.«maaseiah-h4641m»,.inl Catalog.«shemaiah-h8098p»,.inl Catalog.«uzziah-h5818j»],
     [.inl Catalog.elasah,.inl Catalog.«elioenai-h0454j»,.inl Catalog.«ishmael-h3458l»,.inl Catalog.«jozabad-h3107n»,.inl Catalog.«maaseiah-h4641n»,.inl Catalog.«nethanel-h5417n»,.inl Catalog.pashhur],
     [.inl Catalog.«eliezer-h0461o»,.inl Catalog.«jozabad-h3107o»,.inl Catalog.«judah-h3063h»,.inl Catalog.kelaiah,.inl Catalog.levi,.inl Catalog.«pethahiah-h6611h»,.inl Catalog.«shimei-h8096r»],
     [.inl Catalog.«eliashib-h0475j»,.inl Catalog.«shallum-h7967o»,.inl Catalog.telem,.inl Catalog.«uri-h0221i»],
     [.inl Catalog.«benaiah-h1141n»,.inl Catalog.«eleazar-h0499l»,.inl Catalog.israel,.inl Catalog.izziah,.inl Catalog.«malchijah-h4441j»,.inl Catalog.«malchijah-h4441k»,.inl Catalog.«mijamin-h4326h»,.inl Catalog.parosh,.inl Catalog.ramiah],
     [.inl Catalog.«abdi-h5660i»,.inl Catalog.«elam-h5867b»,.inl Catalog.«elijah-h0452j»,.inl Catalog.«jehiel-h3171q»,.inl Catalog.«jeremoth-h3406p»,.inl Catalog.«mattaniah-h4983k»,.inl Catalog.«zechariah-h2148t»],
     [.inl Catalog.aziza,.inl Catalog.«eliashib-h0475k»,.inl Catalog.«elioenai-h0454k»,.inl Catalog.«jeremoth-h3406q»,.inl Catalog.«mattaniah-h4983l»,.inl Catalog.«zabad-h2066j»,.inl Catalog.zattu],
     [.inl Catalog.athlai,.inl Catalog.bebai,.inl Catalog.«hananiah-h2608r»,.inl Catalog.«jehohanan-h3076n»,.inl Catalog.zabbai],
     [.inl Catalog.«adaiah-h5718k»,.inl Catalog.«bani-h1137q»,.inl Catalog.«jashub-h3437g»,.inl Catalog.«jeremoth-h3406r»,.inl Catalog.«malluch-h4409h»,.inl Catalog.«meshullam-h4918q»,.inl Catalog.sheal],
     [.inl Catalog.adna,.inl Catalog.«benaiah-h1141o»,.inl Catalog.«bezalel-h1212h»,.inl Catalog.binnui,.inl Catalog.chelal,.inl Catalog.«maaseiah-h4641o»,.inl Catalog.«manasseh-h4519i»,.inl Catalog.«mattaniah-h4983m»,.inl Catalog.«pahath-moab»],
     [.inl Catalog.«eliezer-h0461p»,.inl Catalog.harim,.inl Catalog.isshijah,.inl Catalog.«malchijah-h4441l»,.inl Catalog.«shemaiah-h8098q»,.inl Catalog.shimeon],
     [.inl Catalog.«benjamin-h1144i»,.inl Catalog.«malluch-h4409i»,.inl Catalog.«shemariah-h8114i»],
     [.inl Catalog.«eliphelet-h0467l»,.inl Catalog.hashum,.inl Catalog.jeremai,.inl Catalog.«manasseh-h4519j»,.inl Catalog.mattattah,.inl Catalog.mattenai,.inl Catalog.«shimei-h8096s»,.inl Catalog.«zabad-h2066k»],
     [.inl Catalog.«amram-h6019h»,.inl Catalog.«bani-h1137j»,.inl Catalog.maadai,.inl Catalog.uel],
     [.inl Catalog.bedeiah,.inl Catalog.«benaiah-h1141p»,.inl Catalog.cheluhi],
     [.inl Catalog.«eliashib-h0475l»,.inl Catalog.«meremoth-h4822h»,.inl Catalog.vaniah],
     [.inl Catalog.jaasu,.inl Catalog.«mattaniah-h4983n»,.inl Catalog.«mattenai-h4982h»],
     [.inl Catalog.«bani-h1137k»,.inl Catalog.«binnui-h1131j»,.inl Catalog.«shimei-h8096t»],
     [.inl Catalog.«adaiah-h5718l»,.inl Catalog.«nathan-h5416l»,.inl Catalog.«shelemiah-h8018g»],
     [.inl Catalog.machnadebai,.inl Catalog.sharai,.inl Catalog.shashai],
     [.inl Catalog.«azarel-h5832i»,.inl Catalog.«shelemiah-h8018h»,.inl Catalog.«shemariah-h8114j»],
     [.inl Catalog.«amariah-h0568l»,.inl Catalog.«joseph-h3130j»,.inl Catalog.«shallum-h7967p»],
     [.inl Catalog.«benaiah-h1141q»,.inl Catalog.jaddai,.inl Catalog.«jeiel-h3273o»,.inl Catalog.«joel-h3100r»,.inl Catalog.«mattithiah-h4993i»,.inr Catalog.«nebo-h5015g»,.inl Catalog.«zabad-h2066l»,.inl Catalog.zebina]]) :
    rows.length = 24 ∧ (rows.map List.length).sum = 124 ∧
    (rows.take 3).map List.length = [3,6,7] ∧
    (rows[5]?.map List.length) = some 9 ∧ (rows[23]?.map List.length) = some 8 ∧
    (rows[23]?.map (fun ks => ks.contains (.inr Catalog.«nebo-h5015g»))) = some true := by
  rw [register]
  decide

end Bible.EzraScribe

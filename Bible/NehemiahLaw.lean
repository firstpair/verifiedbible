import Bible.Catalog

namespace Bible.NehemiahLaw

-- The high priests from Josue to Jeddoa (12:10–11).
def highPriests : List String := ["Josue", "Joacim", "Eliasib", "Joiada", "Jonathan", "Jeddoa"]

-- Those who dwelt in Jerusalem by house (11:6–19).
def dwellers : List (String × Nat) :=
  [("sons of Phares", 468), ("Benjamin", 928), ("priests of the temple works", 822), ("chiefs of the fathers", 242),
   ("mighty men", 128), ("Levites", 284), ("porters", 172)]

/-! Neh.8.1 Neh.8.2 Neh.8.3 Neh.8.4 Neh.8.5 Neh.8.6 | mattithiah-h4993j shema-h8087j anaiah-h6043g uriah-h0223i hilkiah-h2518k maaseiah-h4641q pedaiah-h6305k mishael-h4332h malchijah-h4441p hashum-h2828h hashbaddanah zechariah-h2148u meshullam-h4918t ezra moses israel water-gate | Which side of Esdras has the extra speaker at the Water Gate?
Six names stand to the right and seven to the left. The count with Esdras is fourteen. The public reading of the law of Moses to Israel runs from morning to midday. The text gives the endpoints without a duration in hours. -/
theorem midday (right left : List Talmud.Person)
    (east : right = [Catalog.«mattithiah-h4993j»,Catalog.«shema-h8087j»,Catalog.«anaiah-h6043g»,Catalog.«uriah-h0223i»,Catalog.«hilkiah-h2518k»,Catalog.«maaseiah-h4641q»])
    (west : left = [Catalog.«pedaiah-h6305k»,Catalog.«mishael-h4332h»,Catalog.«malchijah-h4441p»,Catalog.«hashum-h2828h»,Catalog.hashbaddanah,Catalog.«zechariah-h2148u»,Catalog.«meshullam-h4918t»])
    (readAt : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Nat → Nat → Prop)
    (morning noon : Nat)
    (sequence : morning < noon)
    (reading : readAt Catalog.ezra Catalog.moses Catalog.israel Catalog.«water-gate» morning noon) :
    left.length = right.length + 1 ∧ (right ++ Catalog.ezra :: left).length = 14 ∧
    ∃ duration, 0 < duration ∧ readAt Catalog.ezra Catalog.moses Catalog.israel Catalog.«water-gate» morning (morning + duration) := by
  rw [east,west]
  refine ⟨by decide,by decide,noon - morning,by omega,?_⟩
  rwa [Nat.add_sub_of_le (Nat.le_of_lt sequence)]

/-! Neh.8.7 Neh.8.8 Neh.8.9 Neh.8.10 Neh.8.11 Neh.8.12 | jeshua bani sherebiah jamin-h3226i akkub-h6126j shabbethai-h7678h hodiah maaseiah-h4641r kelita azariah-h5838y jozabad-h3107p hanan-h2605k pelaiah nehemiah ezra levi | What happens after the interpreters still the people?
Thirteen interpreters precede the collective heading for the Levites. Nehemias, Esdras and the Levites address a weeping assembly. The people understand, eat and send portions. The holy day and the initial tears occur together. -/
theorem holyDay (teachers : List Talmud.Person)
    (roll : teachers = [Catalog.jeshua,Catalog.bani,Catalog.sherebiah,Catalog.«jamin-h3226i»,Catalog.«akkub-h6126j»,Catalog.«shabbethai-h7678h»,Catalog.hodiah,Catalog.«maaseiah-h4641r»,Catalog.kelita,Catalog.«azariah-h5838y»,Catalog.«jozabad-h3107p»,Catalog.«hanan-h2605k»,Catalog.pelaiah])
    (announces : Talmud.Person → Prop)
    (voices : ∀ p ∈ [Catalog.nehemiah,Catalog.ezra,Catalog.levi], announces p)
    (holy wept understood ate shared : Prop)
    (declaration : announces Catalog.levi → holy)
    (tears : wept)
    (heard : understood)
    (answer : understood → ate ∧ shared) :
    teachers.length = 13 ∧ announces Catalog.nehemiah ∧ announces Catalog.ezra ∧
    holy ∧ wept ∧ ate ∧ shared := by
  rw [roll]
  exact ⟨by decide,voices _ (by decide),voices _ (by decide),declaration (voices _ (by decide)),tears,answer heard⟩

/-! Neh.8.13 Neh.8.14 Neh.8.15 Neh.8.16 Neh.8.17 Neh.8.18 | ezra levi moses israel water-gate ephraim-gate jerusalem joshua nun | How do the streets and the days of the feast fit together?
Esdras and the Levites study the command to Israel through Moses. The streets at the Water Gate and the gate of Ephraim are two public locations in Jerusalem. Josue son of Nun is the point of comparison. The assembly follows seven days of celebration. -/
theorem booths (finds : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (study : finds Catalog.ezra Catalog.levi Catalog.moses Catalog.israel)
    (street : Catalog.Entry → Catalog.Entry → Prop)
    (sites : ∀ g ∈ [Catalog.«water-gate»,Catalog.«ephraim-gate»], street Catalog.jerusalem g)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.joshua = Catalog.nun)
    (days assembly : Nat)
    (week : days = 7)
    (after : assembly = days + 1) :
    finds Catalog.ezra Catalog.levi Catalog.moses Catalog.israel ∧ street Catalog.jerusalem Catalog.«water-gate» ∧
    street Catalog.jerusalem Catalog.«ephraim-gate» ∧ Catalog.«water-gate» ≠ Catalog.«ephraim-gate» ∧
    (father Catalog.joshua,assembly) = (Catalog.nun,8) := by
  rw [after,week,line]
  exact ⟨study,sites _ (by decide),sites _ (by decide),by decide,rfl⟩

/-! Neh.9.1 Neh.9.2 Neh.9.3 Neh.9.4 Neh.9.5 | jeshua bani kadmiel shebaniah-h7645h bunni-h1138g sherebiah bani-h1137p chenani hashabneiah-h2813h hodiah pethahiah-h6611i levi israel | How much of the group on the steps reappears in the call to bless?
The Levites lead Israel on the twenty-fourth day. Both lists have eight names. Five catalog identities recur. The two Bani entries in the first list stay distinct. Four readings and four confessions give eight acts in this wording. -/
theorem fourth (first second : List Talmud.Person)
    (steps : first = [Catalog.jeshua,Catalog.bani,Catalog.kadmiel,Catalog.«shebaniah-h7645h»,Catalog.«bunni-h1138g»,Catalog.sherebiah,Catalog.«bani-h1137p»,Catalog.chenani])
    (call : second = [Catalog.jeshua,Catalog.kadmiel,Catalog.bani,Catalog.«hashabneiah-h2813h»,Catalog.sherebiah,Catalog.hodiah,Catalog.«shebaniah-h7645h»,Catalog.«pethahiah-h6611i»])
    (assembly : Talmud.Person → Talmud.Person → Nat × Nat × Nat)
    (order : assembly Catalog.levi Catalog.israel = (24,4,4)) :
    first.length = 8 ∧ second.length = 8 ∧
    first.filter (fun p => second.contains p) = [Catalog.jeshua,Catalog.bani,Catalog.kadmiel,Catalog.«shebaniah-h7645h»,Catalog.sherebiah] ∧
    (assembly Catalog.levi Catalog.israel).2.1 + (assembly Catalog.levi Catalog.israel).2.2 = 8 := by
  rw [steps,call,order]
  decide

/-! Neh.9.6 Neh.9.7 Neh.9.8 Neh.9.9 Neh.9.10 Neh.9.11 Neh.9.12 Neh.9.13 Neh.9.14 Neh.9.15 | abraham ur chaldea canaan heth amorites perizzites jebusites girgashite egypt pharaoh red-sea moses sinai | How does the prayer place the crossing between the promise and the law?
The prayer names six peoples in the promise to Abraham. Ur is the directory parallel for the Douay wording “fire of the Chaldeans”. The cry at the Red Sea and the signs against Pharao come before the crossing, the crossing before Sinai and the law through Moses. The prayer recalls water from the rock after that. -/
theorem recalled (origin : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (parallel : origin Catalog.abraham = (Catalog.ur,Catalog.chaldea))
    (peoples : List (Sum Talmud.Person Catalog.Entry))
    (promise : peoples = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.perizzites,.inr Catalog.jebusites,.inr Catalog.girgashite])
    (cry : Catalog.Entry → Nat)
    (signs : Talmud.Person → Nat)
    (crossing : Catalog.Entry → Nat)
    (law : Talmud.Person → Catalog.Entry → Nat)
    (water : Nat)
    (distress : cry Catalog.egypt < signs Catalog.pharaoh)
    (before : signs Catalog.pharaoh < crossing Catalog.«red-sea»)
    (after : crossing Catalog.«red-sea» < law Catalog.moses Catalog.sinai)
    (rock : law Catalog.moses Catalog.sinai < water) :
    origin Catalog.abraham = (Catalog.ur,Catalog.chaldea) ∧ peoples.length = 6 ∧
    cry Catalog.egypt < crossing Catalog.«red-sea» ∧ crossing Catalog.«red-sea» < water ∧ signs Catalog.pharaoh < law Catalog.moses Catalog.sinai := by
  rw [promise,parallel]
  exact ⟨rfl,rfl,Nat.lt_trans distress before,Nat.lt_trans after rock,Nat.lt_trans before after⟩

/-! Neh.9.16 Neh.9.17 Neh.9.18 Neh.9.19 Neh.9.20 Neh.9.21 | egypt | What evidence of provision accompanies the proposal to return to Egypt?
In the prayer the proposal to turn back is followed by protection and food. For each of forty years the model records sufficiency. Any proposed year of want inside this interval contradicts that premise. The water and manna clauses are both retained. -/
theorem nothingLacking (turnBack : Catalog.Entry → Prop)
    (plan : turnBack Catalog.egypt)
    (fed lacks : Nat → Prop)
    (care : ∀ y, 1 ≤ y → y ≤ 40 → fed y)
    (enough : ∀ y, fed y → ¬ lacks y)
    (manna water : Prop)
    (gifts : manna ∧ water) :
    turnBack Catalog.egypt ∧ manna ∧ water ∧ ¬ ∃ y, 1 ≤ y ∧ y ≤ 40 ∧ lacks y := by
  refine ⟨plan,gifts.1,gifts.2,?_⟩
  rintro ⟨y,lo,hi,missing⟩
  exact enough y (care y lo hi) missing

/-! Neh.9.22 Neh.9.23 Neh.9.24 Neh.9.25 Neh.9.26 Neh.9.27 Neh.9.28 Neh.9.29 Neh.9.30 Neh.9.31 | sihon heshbon og bashan canaan | Does rescue after the first cry rule out a further cycle of distress?
The prayer moves from the lands of Sehon and Og to Chanaan. Deliverance leads to rest, followed by renewed wrongdoing, oppression and another cry. Two ordered cries refute a reading with only one intervention. -/
theorem cycle (territory : Talmud.Person → Catalog.Entry)
    (first : territory Catalog.sihon = Catalog.heshbon)
    (second : territory Catalog.og = Catalog.bashan)
    (arrival : Catalog.Entry → Nat)
    (cry help rest evil next rescue : Nat)
    (settled : arrival Catalog.canaan < cry)
    (hears : cry < help)
    (quiet : help < rest)
    (relapse : rest < evil)
    (again : evil < next)
    (hearsAgain : next < rescue) :
    territory Catalog.sihon ≠ territory Catalog.og ∧ arrival Catalog.canaan < help ∧
    help < next ∧ cry ≠ next ∧ help ≠ rescue := by
  rw [first,second]
  exact ⟨by decide,by omega,by omega,by omega,by omega⟩

/-! Neh.9.32 Neh.9.33 Neh.9.34 Neh.9.35 Neh.9.36 Neh.9.37 Neh.9.38 | assyria levi | Which three groups sign after the community admits its distress?
The prayer looks back to the king of Assur. The covenant is written and the three classes that sign it include the Levites. The long list of those who suffered is wider than this set of signatories. -/
theorem sealed (sinceAssur : Catalog.Entry → List String)
    (troubled : sinceAssur Catalog.assyria = ["kings","princes","priests","prophets","fathers","people"])
    (title : Talmud.Person → String)
    (office : title Catalog.levi = "Levites")
    (signers : List String)
    (record : signers = ["princes",title Catalog.levi,"priests"]) :
    signers.length = 3 ∧ signers.filter (fun k => (sinceAssur Catalog.assyria).contains k) = ["princes","priests"] ∧
    title Catalog.levi ∈ signers ∧ "kings" ∉ signers := by
  rw [record,office,troubled]
  decide

/-! Neh.10.1 Neh.10.2 Neh.10.3 Neh.10.4 Neh.10.5 Neh.10.6 Neh.10.7 Neh.10.8 Neh.10.9 Neh.10.10 Neh.10.11 Neh.10.12 Neh.10.13 Neh.10.14 Neh.10.15 Neh.10.16 Neh.10.17 Neh.10.18 Neh.10.19 Neh.10.20 Neh.10.21 Neh.10.22 Neh.10.23 Neh.10.24 Neh.10.25 Neh.10.26 Neh.10.27 | hacaliah nehemiah zedekiah-h6667j azariah-h5838x jeremiah-h3414m seraiah-h8304l amariah malchijah-h4441q pashhur-h6583h hattush malluch shebaniah meremoth obadiah-h5662q rehum baruch-h1263h daniel-h1841g ginnethon abijah-h0029m meshullam-h4918u mijamin bilgah maaziah shemaiah-h8098t azaniah bani henadad jeshua kadmiel levi hanan-h2605k hodiah kelita pelaiah shebaniah-h7645h hashabiah mica-h4316h rehob-h7340j shebaniah-h7645j sherebiah-h8274h zaccur-h2139m bani-h1137p beninu hodiah-h1941h bani-h1137n elam-h5867i pahath-moab-h6355i parosh-h6551j zattu-h2240h azgad-h5803h bebai-h0893i bunni adin-h5720h adonijah-h0138i bigvai-h0902i ater-h0333i azzur-h5809g hezekiah-h2396j bezai-h1209h hashum-h2828i hodiah-h1941i anathoth-h6068i hariph nebai hezir-h2387h magpiash meshullam-h4918v jaddua-h3037g meshezabel zadok-h6659l anaiah hanan-h2605l pelatiah-h6410i hananiah-h2608i hasshub-h2815j hoshea-h1954i hallohesh pilha shobek hashabnah maaseiah-h4641s rehum-h7348h ahiah anan hanan-h2605m baanah-h1196j harim-h2766j malluch-h4409a | How many subscribers remain when fathers and the Levite heading are set aside?
The first line gives Nehemias son of Hachelai and Sedecias. In the Levite list Azanias and Henadad identify other men. Removing these three family references and the collective heading from the verse groups gives 23, 17 and 44 signatories in succession. -/
theorem first (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inl Catalog.hacaliah,.inl Catalog.nehemiah,.inl Catalog.«zedekiah-h6667j»],
     [.inl Catalog.«azariah-h5838x»,.inl Catalog.«jeremiah-h3414m»,.inl Catalog.«seraiah-h8304l»],
     [.inl Catalog.amariah,.inl Catalog.«malchijah-h4441q»,.inl Catalog.«pashhur-h6583h»],
     [.inl Catalog.hattush,.inl Catalog.malluch,.inl Catalog.shebaniah],
     [.inl Catalog.meremoth,.inl Catalog.«obadiah-h5662q»,.inl Catalog.rehum],
     [.inl Catalog.«baruch-h1263h»,.inl Catalog.«daniel-h1841g»,.inl Catalog.ginnethon],
     [.inl Catalog.«abijah-h0029m»,.inl Catalog.«meshullam-h4918u»,.inl Catalog.mijamin],
     [.inl Catalog.bilgah,.inl Catalog.maaziah,.inl Catalog.«shemaiah-h8098t»],
     [.inl Catalog.azaniah,.inl Catalog.bani,.inl Catalog.henadad,.inl Catalog.jeshua,.inl Catalog.kadmiel,.inl Catalog.levi],
     [.inl Catalog.«hanan-h2605k»,.inl Catalog.hodiah,.inl Catalog.kelita,.inl Catalog.pelaiah,.inl Catalog.«shebaniah-h7645h»],
     [.inl Catalog.hashabiah,.inl Catalog.«mica-h4316h»,.inl Catalog.«rehob-h7340j»],
     [.inl Catalog.«shebaniah-h7645j»,.inl Catalog.«sherebiah-h8274h»,.inl Catalog.«zaccur-h2139m»],
     [.inl Catalog.«bani-h1137p»,.inl Catalog.beninu,.inl Catalog.«hodiah-h1941h»],
     [.inl Catalog.«bani-h1137n»,.inl Catalog.«elam-h5867i»,.inl Catalog.«pahath-moab-h6355i»,.inl Catalog.«parosh-h6551j»,.inl Catalog.«zattu-h2240h»],
     [.inl Catalog.«azgad-h5803h»,.inl Catalog.«bebai-h0893i»,.inl Catalog.bunni],
     [.inl Catalog.«adin-h5720h»,.inl Catalog.«adonijah-h0138i»,.inl Catalog.«bigvai-h0902i»],
     [.inl Catalog.«ater-h0333i»,.inl Catalog.«azzur-h5809g»,.inl Catalog.«hezekiah-h2396j»],
     [.inl Catalog.«bezai-h1209h»,.inl Catalog.«hashum-h2828i»,.inl Catalog.«hodiah-h1941i»],
     [.inl Catalog.«anathoth-h6068i»,.inl Catalog.hariph,.inl Catalog.nebai],
     [.inl Catalog.«hezir-h2387h»,.inl Catalog.magpiash,.inl Catalog.«meshullam-h4918v»],
     [.inl Catalog.«jaddua-h3037g»,.inl Catalog.meshezabel,.inl Catalog.«zadok-h6659l»],
     [.inl Catalog.anaiah,.inl Catalog.«hanan-h2605l»,.inl Catalog.«pelatiah-h6410i»],
     [.inl Catalog.«hananiah-h2608i»,.inl Catalog.«hasshub-h2815j»,.inl Catalog.«hoshea-h1954i»],
     [.inl Catalog.hallohesh,.inl Catalog.pilha,.inl Catalog.shobek],
     [.inl Catalog.hashabnah,.inl Catalog.«maaseiah-h4641s»,.inl Catalog.«rehum-h7348h»],
     [.inl Catalog.ahiah,.inl Catalog.anan,.inl Catalog.«hanan-h2605m»],
     [.inl Catalog.«baanah-h1196j»,.inl Catalog.«harim-h2766j»,.inl Catalog.«malluch-h4409a»]]) :
    let first := (rows.take 8).flatten.erase (.inl Catalog.hacaliah)
    let middle := ((((rows.drop 8).take 5).flatten.erase (.inl Catalog.levi)).erase (.inl Catalog.azaniah)).erase (.inl Catalog.henadad)
    let last := (rows.drop 13).flatten
    first.take 2 = [.inl Catalog.nehemiah,.inl Catalog.«zedekiah-h6667j»] ∧
    (first.length,middle.length,last.length) = (23,17,44) ∧
    (first ++ middle ++ last).length = 84 := by
  rw [roll]
  decide

/-! Neh.10.28 Neh.10.29 Neh.10.30 Neh.10.31 | levi nathinites-temple moses | Does the promise about buying apply even on a holy day that is not the sabbath?
The Levites and Nathinites appear among those joining the oath to follow the law given through Moses. The stated refusal to buy covers either a sabbath or a holy day. A sale offered on such a day cannot be accepted while keeping the promise. -/
theorem sworn (swear : Sum Talmud.Person Catalog.Entry → Talmud.Person → Prop)
    (pledge : ∀ k ∈ [.inl Catalog.levi,.inr Catalog.«nathinites-temple»], swear k Catalog.moses)
    (sabbath holy offered buying : Prop)
    (rule : offered → sabbath ∨ holy → ¬buying) :
    swear (.inl Catalog.levi) Catalog.moses ∧ swear (.inr Catalog.«nathinites-temple») Catalog.moses ∧
    (holy → offered → ¬buying) ∧ (offered → buying → ¬sabbath ∧ ¬holy) := by
  refine ⟨pledge _ (by decide),pledge _ (by decide),fun h o => rule o (.inr h),?_⟩
  exact fun o b => ⟨fun s => rule o (.inl s) b,fun h => rule o (.inr h) b⟩

/-! Neh.10.32 Neh.10.33 Neh.10.34 Neh.10.35 Neh.10.36 Neh.10.37 Neh.10.38 Neh.10.39 | israel levi aaron moses | How do the annual third and the tithe of tithes compare in their own units?
Three yearly thirds make a sicle. On an exact division the Levites’ tenth of a tenth gives one part in a hundred of the original produce. The Aaronic priest attends the collection. The lot for wood follows the law of Moses and is a separate obligation. -/
theorem third (years thirds crop tithe store : Nat)
    (time : years = 3)
    (dues : thirds = years)
    (first : crop = 10 * tithe)
    (second : tithe = 10 * store)
    (collection : Talmud.Person → Talmud.Person → Talmud.Person → Nat → Prop)
    (witness : collection Catalog.israel Catalog.levi Catalog.aaron tithe)
    (wood : Talmud.Person → Talmud.Person → Prop)
    (lot : wood Catalog.levi Catalog.moses) :
    thirds / 3 = 1 ∧ thirds % 3 = 0 ∧ crop = 100 * store ∧
    collection Catalog.israel Catalog.levi Catalog.aaron (10 * store) ∧ wood Catalog.levi Catalog.moses := by
  rw [← second]
  exact ⟨by omega,by omega,by omega,witness,lot⟩

/-! Neh.11.1 Neh.11.2 | jerusalem | What share of the lot goes to Jerusalem once the princes have been set aside?
Of the population casting lots, one part settles in the holy city and nine parts in other cities. The text also mentions princes already resident and volunteers. The ratio applies to the lots alone. -/
theorem tenth (places : Catalog.Entry → Nat)
    (others pool part : Nat)
    (selected : places Catalog.jerusalem = part)
    (elsewhere : others = 9 * part)
    (split : pool = places Catalog.jerusalem + others) :
    pool = 10 * places Catalog.jerusalem ∧ pool / 10 = places Catalog.jerusalem ∧
    pool % 10 = 0 ∧ others = 9 * places Catalog.jerusalem := by
  omega

/-! Neh.11.3 Neh.11.4 Neh.11.5 Neh.11.6 Neh.11.7 Neh.11.8 Neh.11.9 Neh.11.10 Neh.11.11 Neh.11.12 Neh.11.13 Neh.11.14 Neh.11.15 Neh.11.16 Neh.11.17 Neh.11.18 Neh.11.19 Neh.11.20 Neh.11.21 Neh.11.22 Neh.11.23 Neh.11.24 | israel jerusalem judah levi nathinites-temple solomon amariah-h0568n athaiah benjamin mahalalel-h4111h perez shephatiah-h8203n uzziah-h5818k zechariah-h2148v-neh-11-4 adaiah-h5718m baruch-h1263i col-hozeh hazaiah joiarib-h3114i maaseiah-h4641t shilonites zechariah-h2148w-neh-11-5 ithiel jeshaiah-h3470k joed kolaiah-h6964g maaseiah-h4641u meshullam-h4918w pedaiah-h6305l sallu-h5543g gabbai sallai joel-h3100s judah-h3063i senaah zichri-h2147q jachin-h3199i jedaiah joiarib hilkiah meraioth-register seraiah shallum zadok-h6659i ahitub-register adaiah amzi-h0557h jeroham-h3395j malchijah pashhur pelaliah zechariah-h2148x adiel immer-h0564g maasai meshillemith meshullam-h4918m haggedolim zabdiel-h2068h azrikam-h5840i bunni-h1138i hashabiah-h2811h hasshub shemaiah-h8098e jozabad-h3107q shabbethai-h7678i asaph-h0623i bakbukiah galal jeduthun-h3038h mattaniah mica obadiah-h5662k shemaiah-h8098f zichri akkub talmon gishpa ophel ziha-h6727h asaph bani-h1137o hashabiah-h2811o mattaniah-h4983o mica-h4316i uzzi-h5813k meshezabel-h4898i pethahiah-h6611j zerah | Which subtotals yield 3,044 in the list of Jerusalem residents?
The first two numbers count the sons of Phares and the group of Benjamin. Three priestly groups follow. The final counts are the Levites and the porters. The indexed names also locate the Nathinites in Ophel and keep the porter pair together. These seven figures need not exhaust the population. -/
theorem dwelt (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inl Catalog.israel,.inr Catalog.jerusalem,.inl Catalog.judah,.inl Catalog.levi,.inr Catalog.«nathinites-temple»,.inl Catalog.solomon],
     [.inl Catalog.«amariah-h0568n»,.inl Catalog.athaiah,.inl Catalog.benjamin,.inr Catalog.jerusalem,.inl Catalog.judah,.inl Catalog.«mahalalel-h4111h»,.inl Catalog.perez,.inl Catalog.«shephatiah-h8203n»,.inl Catalog.«uzziah-h5818k»,.inl Catalog.«zechariah-h2148v-neh-11-4»],
     [.inl Catalog.«adaiah-h5718m»,.inl Catalog.«baruch-h1263i»,.inl Catalog.«col-hozeh»,.inl Catalog.hazaiah,.inl Catalog.«joiarib-h3114i»,.inl Catalog.«maaseiah-h4641t»,.inr Catalog.shilonites,.inl Catalog.«zechariah-h2148w-neh-11-5»],
     [.inr Catalog.jerusalem,.inl Catalog.perez],
     [.inl Catalog.benjamin,.inl Catalog.ithiel,.inl Catalog.«jeshaiah-h3470k»,.inl Catalog.joed,.inl Catalog.«kolaiah-h6964g»,.inl Catalog.«maaseiah-h4641u»,.inl Catalog.«meshullam-h4918w»,.inl Catalog.«pedaiah-h6305l»,.inl Catalog.«sallu-h5543g»],
     [.inl Catalog.gabbai,.inl Catalog.sallai],
     [.inl Catalog.«joel-h3100s»,.inl Catalog.«judah-h3063i»,.inl Catalog.senaah,.inl Catalog.«zichri-h2147q»],
     [.inl Catalog.«jachin-h3199i»,.inl Catalog.jedaiah,.inl Catalog.joiarib],
     [.inl Catalog.hilkiah,.inl Catalog.«meraioth-register»,.inl Catalog.seraiah,.inl Catalog.shallum,.inl Catalog.«zadok-h6659i»,.inl Catalog.«ahitub-register»],
     [.inl Catalog.adaiah,.inl Catalog.«amzi-h0557h»,.inl Catalog.«jeroham-h3395j»,.inl Catalog.malchijah,.inl Catalog.pashhur,.inl Catalog.pelaliah,.inl Catalog.«zechariah-h2148x»],
     [.inl Catalog.adiel,.inl Catalog.«immer-h0564g»,.inl Catalog.maasai,.inl Catalog.meshillemith,.inl Catalog.«meshullam-h4918m»],
     [.inl Catalog.haggedolim,.inl Catalog.«zabdiel-h2068h»],
     [.inl Catalog.«azrikam-h5840i»,.inl Catalog.«bunni-h1138i»,.inl Catalog.«hashabiah-h2811h»,.inl Catalog.hasshub,.inl Catalog.levi,.inl Catalog.«shemaiah-h8098e»],
     [.inl Catalog.«jozabad-h3107q»,.inl Catalog.levi,.inl Catalog.«shabbethai-h7678i»],
     [.inl Catalog.«asaph-h0623i»,.inl Catalog.bakbukiah,.inl Catalog.galal,.inl Catalog.«jeduthun-h3038h»,.inl Catalog.mattaniah,.inl Catalog.mica,.inl Catalog.«obadiah-h5662k»,.inl Catalog.«shemaiah-h8098f»,.inl Catalog.zichri],
     [.inl Catalog.levi],
     [.inl Catalog.akkub,.inl Catalog.talmon],
     [.inl Catalog.israel,.inl Catalog.judah,.inl Catalog.levi],
     [.inl Catalog.gishpa,.inr Catalog.«nathinites-temple»,.inr Catalog.ophel,.inl Catalog.«ziha-h6727h»],
     [.inl Catalog.asaph,.inl Catalog.«bani-h1137o»,.inl Catalog.«hashabiah-h2811o»,.inr Catalog.jerusalem,.inl Catalog.levi,.inl Catalog.«mattaniah-h4983o»,.inl Catalog.«mica-h4316i»,.inl Catalog.«uzzi-h5813k»],
     [],
     [.inl Catalog.judah,.inl Catalog.«meshezabel-h4898i»,.inl Catalog.«pethahiah-h6611j»,.inl Catalog.zerah]]) :
    let counts := dwellers.map Prod.snd
    .inl Catalog.perez ∈ (rows[3]?.getD []) ∧ .inl Catalog.benjamin ∈ (rows[4]?.getD []) ∧
    rows[15]? = some [.inl Catalog.levi] ∧ rows[16]? = some [.inl Catalog.akkub,.inl Catalog.talmon] ∧
    .inr Catalog.«nathinites-temple» ∈ (rows[18]?.getD []) ∧ .inr Catalog.ophel ∈ (rows[18]?.getD []) ∧
    (counts.take 2).sum = 1396 ∧ ((counts.drop 2).take 3).sum = 1192 ∧
    (counts.drop 5).sum = 456 ∧ counts.sum = 3044 := by
  rw [roll]
  decide

/-! Neh.11.25 Neh.11.26 Neh.11.27 Neh.11.28 Neh.11.29 Neh.11.30 Neh.11.31 Neh.11.32 Neh.11.33 Neh.11.34 Neh.11.35 Neh.11.36 | dibon-h1769h hebron jekabzeel judah beth-pelet jeshua-h3442m moladah beersheba hazar-shual meconah ziklag ain jarmuth zorah adullam azekah lachish topheth zanoah ai benjamin bethel geba michmash ananiah-h6055h anathoth nob gittaim hazor-h2674j ramah hadid lod neballat zeboim ge-harashim ono levi | Where does the account of villages pass from Juda to Benjamin?
The first six verses put Bersabee twice on the side of Juda, ending with the valley of Ennom. The next five begin at Geba and include Lod before Ono. The closing statement assigns portions to Levites on both sides. -/
theorem villages (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inr Catalog.«dibon-h1769h»,.inr Catalog.hebron,.inr Catalog.jekabzeel,.inl Catalog.judah],
     [.inr Catalog.«beth-pelet»,.inr Catalog.«jeshua-h3442m»,.inr Catalog.moladah],
     [.inr Catalog.beersheba,.inr Catalog.«hazar-shual»],
     [.inr Catalog.meconah,.inr Catalog.ziklag],
     [.inr Catalog.ain,.inr Catalog.jarmuth,.inr Catalog.zorah],
     [.inr Catalog.adullam,.inr Catalog.azekah,.inr Catalog.beersheba,.inr Catalog.lachish,.inr Catalog.topheth,.inr Catalog.zanoah],
     [.inr Catalog.ai,.inl Catalog.benjamin,.inr Catalog.bethel,.inr Catalog.geba,.inr Catalog.michmash],
     [.inr Catalog.«ananiah-h6055h»,.inr Catalog.anathoth,.inr Catalog.nob],
     [.inr Catalog.gittaim,.inr Catalog.«hazor-h2674j»,.inr Catalog.ramah],
     [.inr Catalog.hadid,.inr Catalog.lod,.inr Catalog.neballat,.inr Catalog.zeboim],
     [.inr Catalog.«ge-harashim»,.inr Catalog.ono],
     [.inl Catalog.benjamin,.inl Catalog.judah,.inl Catalog.levi]]) :
    let south := (rows.take 6).flatten
    let north := ((rows.drop 6).take 5).flatten
    south.count (.inr Catalog.beersheba) = 2 ∧ .inr Catalog.topheth ∈ south ∧
    .inr Catalog.geba ∈ north ∧ .inr Catalog.beersheba ∉ north ∧
    .inr Catalog.lod ∈ (rows[9]?.getD []) ∧ .inr Catalog.ono ∈ (rows[10]?.getD []) ∧
    rows.getLast? = some [.inl Catalog.benjamin,.inl Catalog.judah,.inl Catalog.levi] := by
  rw [roll]
  decide

/-! Neh.12.1 Neh.12.2 Neh.12.3 Neh.12.4 Neh.12.5 Neh.12.6 Neh.12.7 Neh.12.8 Neh.12.9 | ezra-h5830h jeremiah-h3414m joshua-h3091j levi seraiah-h8304l shealtiel zerubbabel amariah hattush malluch meremoth rehum shebaniah abijah-h0029m ginnethon iddo-h5714k bilgah maaziah mijamin amok hilkiah-h2518l jedaiah joiarib sallu shemaiah-h8098t jedaiah-h3048i bani hodiah jeshua kadmiel mattaniah sherebiah-h8274h bakbukiah unni-h6042h | How many priestly names follow the introduction of Zorobabel and Josue?
The introduction includes Salathiel as Zorobabel’s father, the heading for the Levites and two occurrences of Josue across the list. Setting those references aside leaves twenty-two priestly names including two entries for Idaia. The hymn leaders follow in a separate verse. -/
theorem withZorobabel (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inl Catalog.«ezra-h5830h»,.inl Catalog.«jeremiah-h3414m»,.inl Catalog.«joshua-h3091j»,.inl Catalog.levi,.inl Catalog.«seraiah-h8304l»,.inl Catalog.shealtiel,.inl Catalog.zerubbabel],
     [.inl Catalog.amariah,.inl Catalog.hattush,.inl Catalog.malluch],
     [.inl Catalog.meremoth,.inl Catalog.rehum,.inl Catalog.shebaniah],
     [.inl Catalog.«abijah-h0029m»,.inl Catalog.ginnethon,.inl Catalog.«iddo-h5714k»],
     [.inl Catalog.bilgah,.inl Catalog.maaziah,.inl Catalog.mijamin],
     [.inl Catalog.amok,.inl Catalog.«hilkiah-h2518l»,.inl Catalog.jedaiah,.inl Catalog.joiarib,.inl Catalog.sallu,.inl Catalog.«shemaiah-h8098t»],
     [.inl Catalog.«jedaiah-h3048i»,.inl Catalog.«joshua-h3091j»],
     [.inl Catalog.bani,.inl Catalog.hodiah,.inl Catalog.jeshua,.inl Catalog.kadmiel,.inl Catalog.levi,.inl Catalog.mattaniah,.inl Catalog.«sherebiah-h8274h»],
     [.inl Catalog.bakbukiah,.inl Catalog.«unni-h6042h»]]) :
    let heads := ((rows.take 7).flatten.filter fun k =>
        ![Sum.inl Catalog.shealtiel,.inl Catalog.zerubbabel,.inl Catalog.«joshua-h3091j»,.inl Catalog.levi].contains k)
    heads.length = 22 ∧ .inl Catalog.jedaiah ∈ heads ∧ .inl Catalog.«jedaiah-h3048i» ∈ heads ∧
    Catalog.jedaiah ≠ Catalog.«jedaiah-h3048i» ∧ ((rows[7]?.getD []).erase (.inl Catalog.levi)).length = 6 ∧
    rows[8]? = some [.inl Catalog.bakbukiah,.inl Catalog.«unni-h6042h»] := by
  rw [roll]
  decide

/-! Neh.12.10 Neh.12.11 | joiakim joshua-h3091j eliashib joiada johanan-h3110l jaddua | How many generations separate Josue from Jeddoa in the line of succession?
Five successive father links connect six names. The directory pairs Jonathan in this line with the Johanan entry. The proof follows the five links in verses 10 and 11 without extending the claim to the different wording in verse 23. -/
theorem priests (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.joiakim = Catalog.«joshua-h3091j»)
    (b : father Catalog.eliashib = Catalog.joiakim)
    (c : father Catalog.joiada = Catalog.eliashib)
    (d : father Catalog.«johanan-h3110l» = Catalog.joiada)
    (e : father Catalog.jaddua = Catalog.«johanan-h3110l») :
    highPriests.length = 6 ∧ highPriests[4]? = some "Jonathan" ∧
    father (father (father (father (father Catalog.jaddua)))) = Catalog.«joshua-h3091j» ∧
    father (father Catalog.jaddua) ≠ Catalog.eliashib := by
  rw [e,d,c,b,a]
  decide

/-! Neh.12.12 Neh.12.13 Neh.12.14 Neh.12.15 Neh.12.16 Neh.12.17 Neh.12.18 Neh.12.19 Neh.12.20 Neh.12.21 Neh.12.22 Neh.12.23 Neh.12.24 Neh.12.25 Neh.12.26 | hananiah-h2608j jeremiah-h3414m joiakim meraiah seraiah-h8304l amariah ezra-h5830h jehohanan-h3076p meshullam-h4918x jonathan-h3129j joseph-h3130k malluch shebaniah adna-h5733h helkai meremoth rehum ginnethon iddo-h5714k meshullam-h4918y zechariah-h2148y abijah-h0029m maaziah mijamin piltai zichri-h2147r bilgah jehonathan-h3083m shammua-h8051i shemaiah-h8098t jedaiah joiarib mattenai-h4982i uzzi-h5813l amok eber-h5677k kallai sallu hashabiah-h2811p hilkiah-h2518l jedaiah-h3048i nethanel-h5417o darius-h1867g eliashib jaddua johanan-h3110l joiada levi persia david hashabiah jeshua-h3442n kadmiel sherebiah-h8274h akkub bakbukiah mattaniah meshullam-h4918z obadiah-h5662k talmon ezra jehozadak joshua-h3091j nehemiah | Which priestly heading shares one recorded representative with another?
In Joacim’s list the Miamin and Moadia line gives Phelti alongside both, in addition to Zechri of Abia. The group of six keepers occurs later, after the record under Darius. The last line names Nehemias and Esdras. The proof tracks these verse groups without treating all names as contemporaries. -/
theorem recorded (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inl Catalog.«hananiah-h2608j»,.inl Catalog.«jeremiah-h3414m»,.inl Catalog.joiakim,.inl Catalog.meraiah,.inl Catalog.«seraiah-h8304l»],
     [.inl Catalog.amariah,.inl Catalog.«ezra-h5830h»,.inl Catalog.«jehohanan-h3076p»,.inl Catalog.«meshullam-h4918x»],
     [.inl Catalog.«jonathan-h3129j»,.inl Catalog.«joseph-h3130k»,.inl Catalog.malluch,.inl Catalog.shebaniah],
     [.inl Catalog.«adna-h5733h»,.inl Catalog.helkai,.inl Catalog.meremoth,.inl Catalog.rehum],
     [.inl Catalog.ginnethon,.inl Catalog.«iddo-h5714k»,.inl Catalog.«meshullam-h4918y»,.inl Catalog.«zechariah-h2148y»],
     [.inl Catalog.«abijah-h0029m»,.inl Catalog.maaziah,.inl Catalog.mijamin,.inl Catalog.piltai,.inl Catalog.«zichri-h2147r»],
     [.inl Catalog.bilgah,.inl Catalog.«jehonathan-h3083m»,.inl Catalog.«shammua-h8051i»,.inl Catalog.«shemaiah-h8098t»],
     [.inl Catalog.jedaiah,.inl Catalog.joiarib,.inl Catalog.«mattenai-h4982i»,.inl Catalog.«uzzi-h5813l»],
     [.inl Catalog.amok,.inl Catalog.«eber-h5677k»,.inl Catalog.kallai,.inl Catalog.sallu],
     [.inl Catalog.«hashabiah-h2811p»,.inl Catalog.«hilkiah-h2518l»,.inl Catalog.«jedaiah-h3048i»,.inl Catalog.«nethanel-h5417o»],
     [.inl Catalog.«darius-h1867g»,.inl Catalog.eliashib,.inl Catalog.jaddua,.inl Catalog.«johanan-h3110l»,.inl Catalog.joiada,.inl Catalog.levi,.inr Catalog.persia],
     [.inl Catalog.eliashib,.inl Catalog.«johanan-h3110l»,.inl Catalog.levi],
     [.inl Catalog.david,.inl Catalog.hashabiah,.inl Catalog.«jeshua-h3442n»,.inl Catalog.kadmiel,.inl Catalog.levi,.inl Catalog.«sherebiah-h8274h»],
     [.inl Catalog.akkub,.inl Catalog.bakbukiah,.inl Catalog.mattaniah,.inl Catalog.«meshullam-h4918z»,.inl Catalog.«obadiah-h5662k»,.inl Catalog.talmon],
     [.inl Catalog.ezra,.inl Catalog.jehozadak,.inl Catalog.joiakim,.inl Catalog.«joshua-h3091j»,.inl Catalog.nehemiah]])
    (represents : Talmud.Person → Talmud.Person → Prop)
    (paired : ∀ k ∈ [Catalog.mijamin,Catalog.maaziah], represents Catalog.piltai k) :
    rows[5]? = some [.inl Catalog.«abijah-h0029m»,.inl Catalog.maaziah,.inl Catalog.mijamin,.inl Catalog.piltai,.inl Catalog.«zichri-h2147r»] ∧
    represents Catalog.piltai Catalog.mijamin ∧ represents Catalog.piltai Catalog.maaziah ∧
    .inl Catalog.«darius-h1867g» ∈ (rows[10]?.getD []) ∧ (rows[13]?.map List.length) = some 6 ∧
    .inl Catalog.nehemiah ∈ (rows[14]?.getD []) ∧ .inl Catalog.ezra ∈ (rows[14]?.getD []) := by
  rw [roll]
  exact ⟨by decide,paired _ (by decide),paired _ (by decide),by decide,by decide,by decide,by decide⟩

/-! Neh.12.27 Neh.12.28 Neh.12.29 Neh.12.30 | netophah gilgal geba beth-azmaveth jerusalem levi | What must be purified in addition to those gathered for the dedication?
Singers come from the villages and fields around Jerusalem. The priests and Levites purify themselves, the people, the gates and the wall. The last two objects include both points of entry and the enclosure. -/
theorem purified (singers : Catalog.Entry → Catalog.Entry → Prop)
    (gathered : ∀ p ∈ [Catalog.netophah,Catalog.gilgal,Catalog.geba,Catalog.«beth-azmaveth»], singers p Catalog.jerusalem)
    (cleans : Talmud.Person → String → Prop)
    (work : ∀ t ∈ ["themselves","people","gates","wall"], cleans Catalog.levi t) :
    singers Catalog.geba Catalog.jerusalem ∧ singers Catalog.netophah Catalog.jerusalem ∧
    cleans Catalog.levi "gates" ∧ cleans Catalog.levi "wall" ∧ cleans Catalog.levi "people" := by
  exact ⟨gathered _ (by decide),gathered _ (by decide),work _ (by decide),work _ (by decide),work _ (by decide)⟩

/-! Neh.12.31 Neh.12.32 Neh.12.33 Neh.12.34 Neh.12.35 Neh.12.36 Neh.12.37 Neh.12.38 Neh.12.39 Neh.12.40 Neh.12.41 Neh.12.42 Neh.12.43 | dung-gate judah hoshaiah-h1955g azariah-h5838x benjamin-h1144k ezra-h5830h jeremiah-h3414m judah-h3063j meshullam-h4918u shemaiah-h8098t asaph jonathan-h3129k mattaniah-h4983o mica-h4316i shemaiah-h8098u zaccur zechariah-h2148z-neh-12-35 azarel-h5832j david ezra fountain-gate gilalai hanani-h2607k judah-h3063k maai milalai nethanel-h5417p shemaiah-h8098v water-gate broad-wall tower-of-the-ovens ephraim-gate fish-gate guard-gate sheep-gate tower-of-hananel tower-of-the-hundred yeshanah-gate eliakim-h0471h elioenai-h0454l hananiah-h2608k maaseiah-h4641v micaiah-h4320h miniamin-h4509h zechariah-h2148y-neh-12-41 elam-h5867j eleazar-h0499m ezer-h5827 jehohanan-h3076q jezrahiah maaseiah-h4641w malchijah-h4441r shemaiah-h8098w uzzi-h5813m jerusalem levi | Which choir passes the Water Gate and which passes the Fish Gate?
The choir on the right passes the dunghill gate and the fountain gate before the Water Gate. The other passes the furnaces, the broad wall and the Fish Gate on the way to the watch gate. They meet at the house of God. The verse groups keep the two sets of leaders and musicians alongside the routes. -/
theorem twoChoirs (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inr Catalog.«dung-gate»,.inl Catalog.judah],
     [.inl Catalog.«hoshaiah-h1955g»,.inl Catalog.judah],
     [.inl Catalog.«azariah-h5838x»,.inl Catalog.«benjamin-h1144k»,.inl Catalog.«ezra-h5830h»,.inl Catalog.«jeremiah-h3414m»,.inl Catalog.«judah-h3063j»,.inl Catalog.«meshullam-h4918u»,.inl Catalog.«shemaiah-h8098t»],
     [.inl Catalog.asaph,.inl Catalog.«jonathan-h3129k»,.inl Catalog.«mattaniah-h4983o»,.inl Catalog.«mica-h4316i»,.inl Catalog.«shemaiah-h8098u»,.inl Catalog.zaccur,.inl Catalog.«zechariah-h2148z-neh-12-35»],
     [.inl Catalog.«azarel-h5832j»,.inl Catalog.david,.inl Catalog.ezra,.inr Catalog.«fountain-gate»,.inl Catalog.gilalai,.inl Catalog.«hanani-h2607k»,.inl Catalog.«judah-h3063k»,.inl Catalog.maai,.inl Catalog.milalai,.inl Catalog.«nethanel-h5417p»,.inl Catalog.«shemaiah-h8098v»],
     [.inl Catalog.david,.inr Catalog.«water-gate»],
     [.inr Catalog.«broad-wall»,.inr Catalog.«tower-of-the-ovens»],
     [.inr Catalog.«ephraim-gate»,.inr Catalog.«fish-gate»,.inr Catalog.«guard-gate»,.inr Catalog.«sheep-gate»,.inr Catalog.«tower-of-hananel»,.inr Catalog.«tower-of-the-hundred»,.inr Catalog.«yeshanah-gate»],
     [],
     [.inl Catalog.«eliakim-h0471h»,.inl Catalog.«elioenai-h0454l»,.inl Catalog.«hananiah-h2608k»,.inl Catalog.«maaseiah-h4641v»,.inl Catalog.«micaiah-h4320h»,.inl Catalog.«miniamin-h4509h»,.inl Catalog.«zechariah-h2148y-neh-12-41»],
     [.inl Catalog.«elam-h5867j»,.inl Catalog.«eleazar-h0499m»,.inl Catalog.«ezer-h5827»,.inl Catalog.«jehohanan-h3076q»,.inl Catalog.jezrahiah,.inl Catalog.«maaseiah-h4641w»,.inl Catalog.«malchijah-h4441r»,.inl Catalog.«shemaiah-h8098w»,.inl Catalog.«uzzi-h5813m»],
     [.inr Catalog.jerusalem],
     [.inl Catalog.judah,.inl Catalog.levi]])
    (right opposite : List Catalog.Entry)
    (first : right = [Catalog.«dung-gate»,Catalog.«fountain-gate»,Catalog.«water-gate»])
    (second : opposite = [Catalog.«tower-of-the-ovens»,Catalog.«broad-wall»,Catalog.«ephraim-gate»,Catalog.«yeshanah-gate»,Catalog.«fish-gate»,
        Catalog.«tower-of-hananel»,Catalog.«tower-of-the-hundred»,Catalog.«sheep-gate»,Catalog.«guard-gate»])
    (stop : List Catalog.Entry → String)
    (a : stop right = "house of God")
    (b : stop opposite = "house of God") :
    stop right = stop opposite ∧ right.getLast? = some Catalog.«water-gate» ∧
    opposite[4]? = some Catalog.«fish-gate» ∧ opposite.getLast? = some Catalog.«guard-gate» ∧
    right.filter (fun gate => opposite.contains gate) = [] ∧
    .inl Catalog.ezra ∈ (rows[4]?.getD []) ∧ .inr Catalog.«fountain-gate» ∈ (rows[4]?.getD []) ∧
    .inr Catalog.«water-gate» ∈ (rows[5]?.getD []) ∧ .inr Catalog.«fish-gate» ∈ (rows[7]?.getD []) ∧
    rows[11]? = some [.inr Catalog.jerusalem] := by
  rw [a,b,first,second,roll]
  decide

/-! Neh.12.44 Neh.12.45 Neh.12.46 | david solomon asaph zerubbabel nehemiah israel levi aaron | What links the daily gifts of two periods with the portions of the sons of Aaron?
David and Solomon are cited for the service, David and Asaph for the early singers. In the periods of Zorobabel and Nehemias, Israel supports the singers and porters daily. The act of setting apart passes through the Levites to the sons of Aaron. -/
theorem portions (order singers : List Talmud.Person)
    (watch : order = [Catalog.david,Catalog.solomon])
    (song : singers = [Catalog.david,Catalog.asaph])
    (pays : Talmud.Person → Talmud.Person → String → Prop)
    (each : ∀ age ∈ [Catalog.zerubbabel,Catalog.nehemiah], ∀ job ∈ ["singers","porters"], pays Catalog.israel age job)
    (setsApart : Talmud.Person → Talmud.Person → Prop)
    (first : setsApart Catalog.israel Catalog.levi)
    (next : setsApart Catalog.levi Catalog.aaron) :
    order.filter (fun p => singers.contains p) = [Catalog.david] ∧
    pays Catalog.israel Catalog.zerubbabel "singers" ∧ pays Catalog.israel Catalog.nehemiah "porters" ∧
    ∃ p, setsApart Catalog.israel p ∧ setsApart p Catalog.aaron := by
  rw [watch,song]
  exact ⟨by decide,each _ (by decide) _ (by decide),each _ (by decide) _ (by decide),Catalog.levi,first,next⟩

/-! Neh.13.1 Neh.13.2 Neh.13.3 | ammon moab moses israel balaam | How does the reading of Moses connect the exclusion with the refusal of bread and water?
This passage names Ammon and Moab, recalls the hiring of Balaam and describes the curse turned into a blessing. The prohibition and the failure of hospitality are kept as claims of this reading. No rule about other peoples is inferred. -/
theorem notEnter (excludes : Talmud.Person → Catalog.Entry → Prop)
    (welcome : Catalog.Entry → Talmud.Person → Prop)
    (law : ∀ p ∈ [Catalog.ammon,Catalog.moab], excludes Catalog.moses p)
    (refusal : ∀ p ∈ [Catalog.ammon,Catalog.moab], ¬welcome p Catalog.israel)
    (hired : Talmud.Person → Talmud.Person → Prop)
    (curse : hired Catalog.balaam Catalog.israel)
    (blessing : Prop)
    (turned : hired Catalog.balaam Catalog.israel → blessing) :
    blessing ∧ ∀ p ∈ [Catalog.ammon,Catalog.moab], excludes Catalog.moses p ∧ ¬welcome p Catalog.israel := by
  exact ⟨turned curse,fun p h => ⟨law p h,refusal p h⟩⟩

/-! Neh.13.4 Neh.13.5 Neh.13.6 Neh.13.7 Neh.13.8 Neh.13.9 | eliashib-h0475o tobiah levi artaxerxes babylon jerusalem | When are the vessels of Tobias removed in relation to the return and cleansing?
Eliasib gives Tobias a room formerly used for offerings and portions for the Levites. After the visit to Artaxerxes, called king of Babylon here, the return to Jerusalem precedes the removal. Cleansing comes before the restoration of the sacred vessels. -/
theorem castOut (gives : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (room : gives Catalog.«eliashib-h0475o» Catalog.tobiah Catalog.levi)
    (visit : Talmud.Person → Catalog.Entry → Nat)
    (returns : Catalog.Entry → Nat)
    (removes : Talmud.Person → Nat)
    (clean restore : Nat)
    (a : visit Catalog.artaxerxes Catalog.babylon < returns Catalog.jerusalem)
    (b : returns Catalog.jerusalem < removes Catalog.tobiah)
    (c : removes Catalog.tobiah < clean)
    (d : clean < restore) :
    gives Catalog.«eliashib-h0475o» Catalog.tobiah Catalog.levi ∧ visit Catalog.artaxerxes Catalog.babylon < removes Catalog.tobiah ∧
    returns Catalog.jerusalem < restore ∧ removes Catalog.tobiah < restore := by
  exact ⟨room,by omega,by omega,by omega⟩

/-! Neh.13.10 Neh.13.11 Neh.13.12 Neh.13.13 Neh.13.14 | judah hanan-h2605n zaccur-h2139n mattaniah-h4983p shelemiah-h8018j zadok-h6659m pedaiah-h6305m levi | What changes after the Levites leave for their fields?
The return of corn, wine and oil from Juda is followed by a four-person commission. Hanan is identified through Zachur and Mathania. The duty to distribute portions extends to him and to Phadaia the Levite. -/
theorem fled (stores : Talmud.Person → List String)
    (deposits : stores Catalog.judah = ["corn","wine","oil"])
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.«hanan-h2605n» = Catalog.«zaccur-h2139n»)
    (earlier : father Catalog.«zaccur-h2139n» = Catalog.«mattaniah-h4983p»)
    (team : List Talmud.Person)
    (four : team = [Catalog.«shelemiah-h8018j»,Catalog.«zadok-h6659m»,Catalog.«pedaiah-h6305m»,Catalog.«hanan-h2605n»])
    (pays : Talmud.Person → Talmud.Person → Prop)
    (charge : ∀ p ∈ team, pays p Catalog.levi) :
    team.length = (stores Catalog.judah).length + 1 ∧ father (father Catalog.«hanan-h2605n») = Catalog.«mattaniah-h4983p» ∧
    pays Catalog.«hanan-h2605n» Catalog.levi ∧ pays Catalog.«pedaiah-h6305m» Catalog.levi := by
  rw [four,deposits,line,earlier]
  exact ⟨rfl,rfl,charge _ (by rw [four]; decide),charge _ (by rw [four]; decide)⟩

/-! Neh.13.15 Neh.13.16 Neh.13.17 Neh.13.18 Neh.13.19 Neh.13.20 Neh.13.21 Neh.13.22 | tyre judah jerusalem israel levi | Can a Tyrian load enter by a guarded gate while Jerusalem observes the closure?
Fish and other goods from Tyre are sold to the children of Juda. Nehemias recalls the consequences for Israel and calls the Levites to guard the gates. Under the closure order a merchant waiting outside cannot make a delivery through an open gate until the sabbath has passed. -/
theorem shut (market : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (trade : market Catalog.tyre Catalog.judah Catalog.jerusalem)
    (warned : Talmud.Person → Prop)
    (memory : warned Catalog.israel)
    (guard : Talmud.Person → Catalog.Entry → Prop)
    (watch : guard Catalog.levi Catalog.jerusalem)
    (sabbath : Prop)
    (openGate : Catalog.Entry → Prop)
    (enters : Catalog.Entry → Catalog.Entry → Prop)
    (requires : enters Catalog.tyre Catalog.jerusalem → openGate Catalog.jerusalem)
    (closure : guard Catalog.levi Catalog.jerusalem → sabbath → ¬openGate Catalog.jerusalem) :
    market Catalog.tyre Catalog.judah Catalog.jerusalem ∧ warned Catalog.israel ∧
    (sabbath → ¬enters Catalog.tyre Catalog.jerusalem) ∧ (enters Catalog.tyre Catalog.jerusalem → ¬sabbath) := by
  exact ⟨trade,memory,fun s e => closure watch s (requires e),fun e s => closure watch s (requires e)⟩

/-! Neh.13.23 Neh.13.24 Neh.13.25 Neh.13.26 Neh.13.27 | judah ashdod ammon moab solomon israel | Does the phrase about speaking half in the speech of Azotus give a headcount?
The text names three origins of wives and describes the children’s speech without numbering the children. Two different sample sizes can each support a half share. The warning draws on Solomon’s kingship over Israel. Neither example is a census. -/
theorem halfSpeech (wives : Talmud.Person → List Catalog.Entry)
    (origins : wives Catalog.judah = [Catalog.ashdod,Catalog.ammon,Catalog.moab])
    (king : Talmud.Person → Talmud.Person → Prop)
    (exampleKing : king Catalog.solomon Catalog.israel) :
    Catalog.ashdod ∈ wives Catalog.judah ∧ (wives Catalog.judah).length = 3 ∧ king Catalog.solomon Catalog.israel ∧
    ∃ a b x y : Nat, 0 < a ∧ a < b ∧ a = 2*x ∧ b = 2*y := by
  rw [origins]
  exact ⟨by decide,rfl,exampleKing,2,4,1,2,by decide⟩

/-! Neh.13.28 Neh.13.29 Neh.13.30 Neh.13.31 | son-of-joiada joiada eliashib daughter-of-sanballat sanballat horonites levi | How is the man dismissed by Nehemias related to Eliasib and Sanaballat?
His father is Joiada, son of Eliasib. His marriage makes Sanaballat the Horonite his father-in-law. The conclusion distinguishes ancestry from marriage and retains the appointment of the Levite courses at the close. -/
theorem rememberMe (father wife : Talmud.Person → Talmud.Person)
    (family : father Catalog.«son-of-joiada» = Catalog.joiada)
    (line : father Catalog.joiada = Catalog.eliashib)
    (marriage : wife Catalog.«son-of-joiada» = Catalog.«daughter-of-sanballat»)
    (bride : father Catalog.«daughter-of-sanballat» = Catalog.sanballat)
    (origin : Talmud.Person → Catalog.Entry)
    (horonite : origin Catalog.sanballat = Catalog.horonites)
    (appointed : Talmud.Person → Prop)
    (courses : appointed Catalog.levi) :
    father (father Catalog.«son-of-joiada») = Catalog.eliashib ∧
    father (wife Catalog.«son-of-joiada») = Catalog.sanballat ∧
    father (father Catalog.«son-of-joiada») ≠ father (wife Catalog.«son-of-joiada») ∧
    origin (father (wife Catalog.«son-of-joiada»)) = Catalog.horonites ∧ appointed Catalog.levi := by
  rw [family,line,marriage,bride,horonite]
  exact ⟨rfl,rfl,by decide,rfl,courses⟩

end Bible.NehemiahLaw

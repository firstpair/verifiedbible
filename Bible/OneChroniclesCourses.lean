import Bible.Catalog

namespace Bible.OneChroniclesCourses

-- The twenty-four priestly lots in order (24:7–18).
def priestlyLots : List String :=
  ["Joiarib", "Jedei", "Harim", "Seorim", "Melchia", "Maiman", "Accos", "Abia", "Jesua", "Sechenia",
   "Eliasib", "Jacim", "Hoppha", "Isbaab", "Belga", "Emmer", "Hezir", "Aphses", "Pheteia", "Hezechiel",
   "Jachin", "Gamul", "Dalaiau", "Maaziau"]

-- The division of the thirty-eight thousand Levites (23:3–5).
def levites : List (String × Nat) :=
  [("ministry of the house", 24000), ("overseers and judges", 6000), ("porters", 4000), ("singers", 4000)]

-- The monthly army: twelve companies of twenty-four thousand (27:1–15).
def companies : List Nat := List.replicate 12 24000

/-! 1Ch.23.1 1Ch.23.2 1Ch.23.3 1Ch.23.4 1Ch.23.5 1Ch.23.6 | david israel solomon levi gershon kohath merari | How were the Levites divided?
After the appointment of Solomon, David distributes the Levites by three families. The four service totals sum to 38,000. The 24,000 in the house exceed the other three duties together by 10,000. -/
theorem thirtyEight (appoints : Talmud.Person → Talmud.Person → Talmud.Person)
    (houses : Talmud.Person → Talmud.Person → List Talmud.Person)
    (duties : Talmud.Person → List (String × Nat))
    (a : appoints Catalog.david Catalog.israel = Catalog.solomon)
    (b : houses Catalog.david Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (c : duties Catalog.levi = levites) :
    let work := (duties Catalog.levi).map Prod.snd
    appoints Catalog.david Catalog.israel ∉ houses Catalog.david Catalog.levi ∧ (houses Catalog.david Catalog.levi).length = 3 ∧
    work.length = 4 ∧ work.sum = 38000 ∧ work.head? = some (work.tail.sum + 10000) := by
  rw [a,b,c]
  decide

/-! 1Ch.23.7 1Ch.23.8 1Ch.23.9 1Ch.23.10 1Ch.23.11 | gershon libni shimei-h8096g jehiel zetham joel-h3100o shimei-h8096v shelomoth-h8013g haziel haran-h2039h jahath zizah jeush-h3266j beriah-h1283j | Why were Jaus and Baria counted as one?
One Semei appears with the heads of Leedan. The four names under the other Semei yield three families when Jaus and Baria are counted together. The two profiles preserve that distinction. -/
theorem counted (sons : Talmud.Person → List Talmud.Person)
    (family : Talmud.Person → Talmud.Person)
    (a : sons Catalog.gershon = [Catalog.libni,Catalog.«shimei-h8096g»])
    (b : sons Catalog.libni = [Catalog.jehiel,Catalog.zetham,Catalog.«joel-h3100o»] ∧ sons Catalog.«shimei-h8096v» = [Catalog.«shelomoth-h8013g»,Catalog.haziel,Catalog.«haran-h2039h»])
    (c : sons Catalog.«shimei-h8096g» = [Catalog.jahath,Catalog.zizah,Catalog.«jeush-h3266j»,Catalog.«beriah-h1283j»])
    (d : family Catalog.jahath = Catalog.jahath ∧ family Catalog.zizah = Catalog.zizah)
    (e : family Catalog.«jeush-h3266j» = Catalog.«jeush-h3266j» ∧ family Catalog.«beriah-h1283j» = Catalog.«jeush-h3266j») :
    Catalog.«shimei-h8096v» ∉ sons Catalog.gershon ∧ (sons Catalog.libni ++ sons Catalog.«shimei-h8096v»).length = 6 ∧
    (sons Catalog.«shimei-h8096g»).length = 4 ∧
    ((sons Catalog.«shimei-h8096g»).map family).eraseDups = [Catalog.jahath,Catalog.zizah,Catalog.«jeush-h3266j»] := by
  rw [a,b.1,b.2,c]
  simp only [List.map_cons,List.map_nil,d.1,d.2,e.1,e.2]
  decide

/-! 1Ch.23.12 1Ch.23.13 1Ch.23.14 | kohath amram izhar hebron-h2275b uzziel aaron moses tribe-levi levi | Why was Aaron separated?
Of the four branches of Caath the first is Amram. His two sons are distinguished by Aaron’s ministry and the numbering of the descendants of Moses in Levi. -/
theorem separated (sons : Talmud.Person → List Talmud.Person)
    (incense : Talmud.Person → Prop)
    (registered tribe : Talmud.Person → Catalog.Entry)
    (a : sons Catalog.kohath = [Catalog.amram,Catalog.izhar,Catalog.«hebron-h2275b»,Catalog.uzziel])
    (b : sons Catalog.amram = [Catalog.aaron,Catalog.moses])
    (c : incense Catalog.aaron ∧ registered Catalog.moses = Catalog.«tribe-levi» ∧ tribe Catalog.levi = Catalog.«tribe-levi») :
    (sons Catalog.kohath).length = 4 ∧ ∃ p q, sons Catalog.amram = [p,q] ∧ p ≠ q ∧
    incense p ∧ registered q = tribe Catalog.levi := by
  rw [a]
  exact ⟨rfl,_,_,b,by decide,c.1,c.2.1.trans c.2.2.symm⟩

/-! 1Ch.23.15 1Ch.23.16 1Ch.23.17 1Ch.23.18 1Ch.23.19 1Ch.23.20 | moses gershom eliezer shebuel rehabiah izhar shelomith hebron-h2275b jeriah amariah-h0568i jahaziel jekameam uzziel micah-h4318j isshiah | Were Eliezer’s sons many?
Eliezer’s only son is Rohobia, whose sons in turn are numerous. The other lines distinguish the chiefs under Gersom and Isaar and the four sons of Hebron from the two of Oziel. -/
theorem multiplied (sons : Talmud.Person → List Talmud.Person)
    (first : Talmud.Person → Talmud.Person)
    (a : sons Catalog.moses = [Catalog.gershom,Catalog.eliezer] ∧ first Catalog.gershom = Catalog.shebuel)
    (b : sons Catalog.eliezer = [Catalog.rehabiah] ∧ 1 < (sons Catalog.rehabiah).length)
    (c : first Catalog.izhar = Catalog.shelomith)
    (d : sons Catalog.«hebron-h2275b» = [Catalog.jeriah,Catalog.«amariah-h0568i»,Catalog.jahaziel,Catalog.jekameam])
    (e : sons Catalog.uzziel = [Catalog.«micah-h4318j»,Catalog.isshiah]) :
    first Catalog.gershom ≠ first Catalog.izhar ∧ (sons Catalog.«hebron-h2275b»).length = 2*(sons Catalog.uzziel).length ∧
    ∃ p ∈ sons Catalog.moses, ∃ q, sons p = [q] ∧ (sons p).length < (sons q).length := by
  rw [a.1,a.2,c,d,e]
  refine ⟨by decide,rfl,Catalog.eliezer,by decide,_,b.1,?_⟩
  rw [b.1]
  exact b.2

/-! 1Ch.23.21 1Ch.23.22 1Ch.23.23 | merari mahli mushi eleazar-h0499j kish-h7027h mahli-h4249h eder jerimoth | Whom did Eleazar’s daughters marry?
The two Moholis occupy different positions, one a son of Merari and the other a son of Musi. The daughters of Eleazar married into his brother Cis’s branch. -/
theorem daughters (sons : Talmud.Person → List Talmud.Person)
    (marriedInto : Talmud.Person → Talmud.Person)
    (a : sons Catalog.merari = [Catalog.mahli,Catalog.mushi])
    (b : sons Catalog.mahli = [Catalog.«eleazar-h0499j»,Catalog.«kish-h7027h»])
    (c : sons Catalog.«eleazar-h0499j» = [] ∧ marriedInto Catalog.«eleazar-h0499j» = Catalog.«kish-h7027h»)
    (d : sons Catalog.mushi = [Catalog.«mahli-h4249h»,Catalog.eder,Catalog.jerimoth]) :
    Catalog.«mahli-h4249h» ∈ sons Catalog.mushi ∧ Catalog.«mahli-h4249h» ∉ sons Catalog.merari ∧
    ∃ p ∈ sons Catalog.mahli, sons p = [] ∧ marriedInto p ∈ sons Catalog.mahli ∧ marriedInto p ≠ p := by
  rw [a,b,d]
  refine ⟨by decide,by decide,_,List.mem_cons_self,c.1,?_⟩
  rw [c.2]
  decide

/-! 1Ch.23.3 1Ch.23.24 1Ch.23.25 1Ch.23.26 1Ch.23.27 | israel jerusalem levi david | Why from twenty years now?
David connects rest in Jerusalem to the end of carrying the tabernacle. Relative to the count from thirty in verse 3, his final instruction admits exactly the ten ages from twenty through twenty-nine in addition. -/
theorem twenty (rest : Talmud.Person → Catalog.Entry)
    (carry : Talmud.Person → Prop)
    (minimum : Talmud.Person → Talmud.Person → Nat)
    (a : rest Catalog.israel = Catalog.jerusalem)
    (b : rest Catalog.israel = Catalog.jerusalem → ¬ carry Catalog.levi)
    (c : minimum Catalog.david Catalog.levi = 20) :
    ¬ carry Catalog.levi ∧ 30 - minimum Catalog.david Catalog.levi = 10 ∧
    ∀ n, (minimum Catalog.david Catalog.levi ≤ n ∧ ¬ 30 ≤ n) ↔ 20 ≤ n ∧ n ≤ 29 := by
  refine ⟨b a,?_⟩
  rw [c]
  exact ⟨rfl,by intro n; omega⟩

/-! 1Ch.23.28 1Ch.23.29 1Ch.23.30 1Ch.23.31 1Ch.23.32 | levi aaron sabbath | When do the Levites give thanks?
The Levites serve under the sons of Aaron. On a daily schedule with thanksgiving both morning and evening, even a feast day cannot be a day with no thanksgiving. -/
theorem morningEvening (under : Talmud.Person → Talmud.Person → Prop)
    (praise : Talmud.Person → Nat → Bool → Prop)
    (date : Catalog.Entry → Nat)
    (a : under Catalog.levi Catalog.aaron)
    (b : under Catalog.levi Catalog.aaron → ∀ day, praise Catalog.levi day true ∧ praise Catalog.levi day false) :
    (∀ day phase, praise Catalog.levi day phase) ∧
    praise Catalog.levi (date Catalog.sabbath) true ∧ praise Catalog.levi (date Catalog.sabbath) false := by
  refine ⟨?_,b a _⟩
  intro day phase
  cases phase
  · exact (b a day).2
  · exact (b a day).1

/-! 1Ch.24.1 1Ch.24.2 1Ch.24.3 1Ch.24.4 1Ch.24.5 1Ch.24.6 | aaron nadab abihu eleazar ithamar zadok ahimelech-h0288i david abiathar levi shemaiah-h8098h nethanel-h5417j | How were Eleazar’s and Ithamar’s houses divided?
Nadab and Abiu die childless. David divides the two remaining lines. Sadoc’s branch has twice the heads of Achimelech’s. The Levitical scribe Semeias records the lots. -/
theorem sixteenEight (sons : Talmud.Person → List Talmud.Person)
    (childless : List Talmud.Person)
    (line father : Talmud.Person → Talmud.Person)
    (heads : Talmud.Person → Talmud.Person → Nat)
    (scribe : Talmud.Person → Talmud.Person)
    (a : sons Catalog.aaron = [Catalog.nadab,Catalog.abihu,Catalog.eleazar,Catalog.ithamar] ∧ childless = [Catalog.nadab,Catalog.abihu])
    (b : line Catalog.zadok = Catalog.eleazar ∧ line Catalog.«ahimelech-h0288i» = Catalog.ithamar)
    (c : heads Catalog.david Catalog.eleazar = 16 ∧ heads Catalog.david Catalog.ithamar = 8)
    (d : father Catalog.«ahimelech-h0288i» = Catalog.abiathar ∧ scribe Catalog.levi = Catalog.«shemaiah-h8098h» ∧ father Catalog.«shemaiah-h8098h» = Catalog.«nethanel-h5417j») :
    let e := line Catalog.zadok
    let i := line Catalog.«ahimelech-h0288i»
    (sons Catalog.aaron).filter (· ∉ childless) = [e,i] ∧ heads Catalog.david e = 2*heads Catalog.david i ∧
    heads Catalog.david e + heads Catalog.david i = 24 ∧ father (scribe Catalog.levi) ≠ father Catalog.«ahimelech-h0288i» := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2.1,d.2.2]
  decide

/-! 1Ch.24.7 1Ch.24.8 1Ch.24.9 1Ch.24.10 1Ch.24.11 1Ch.24.12 1Ch.24.13 1Ch.24.14 1Ch.24.15 1Ch.24.16 1Ch.24.17 1Ch.24.18 1Ch.24.19 | israel aaron jehoiarib jedaiah-h3048h harim seorim malchijah-h4441i mijamin-h4326g hakkoz-h6976h abijah-h0029l jeshua-h3442g shecaniah-h7935h eliashib-h0475h jakim huppah jeshebeab bilgah-h1083g immer hezir happizzez pethahiah jehezkel jachin-h3199j gamul delaiah-h1806h maaziah-h4590g | How many priestly courses?
The twenty-four lots for Aaron’s descendants in Israel are distinct. Pairing their labels with the catalog keys preserves the eighth lot for Abia, from Joiarib first to Maaziau last. -/
theorem courses (lots : Talmud.Person → Talmud.Person → List Talmud.Person)
    (a : lots Catalog.israel Catalog.aaron = [Catalog.jehoiarib,Catalog.«jedaiah-h3048h»,Catalog.harim,Catalog.seorim,
       Catalog.«malchijah-h4441i»,Catalog.«mijamin-h4326g»,Catalog.«hakkoz-h6976h»,
       Catalog.«abijah-h0029l»,Catalog.«jeshua-h3442g»,Catalog.«shecaniah-h7935h»,
       Catalog.«eliashib-h0475h»,Catalog.jakim,Catalog.huppah,Catalog.jeshebeab,
       Catalog.«bilgah-h1083g»,Catalog.immer,Catalog.hezir,Catalog.happizzez,Catalog.pethahiah,
       Catalog.jehezkel,Catalog.«jachin-h3199j»,Catalog.gamul,Catalog.«delaiah-h1806h»,
       Catalog.«maaziah-h4590g»]) :
    let order := lots Catalog.israel Catalog.aaron
    order.length = 24 ∧ priestlyLots.length = order.length ∧ order.Nodup ∧ priestlyLots.Nodup ∧
    order.head? = some Catalog.jehoiarib ∧ (priestlyLots.zip order)[7]? = some ("Abia",Catalog.«abijah-h0029l») ∧
    order.getLast? = some Catalog.«maaziah-h4590g» := by
  rw [a]
  decide

/-! 1Ch.24.20 1Ch.24.21 1Ch.24.22 1Ch.24.23 1Ch.24.24 1Ch.24.25 1Ch.24.26 1Ch.24.27 1Ch.24.28 1Ch.24.29 1Ch.24.30 1Ch.24.31 | levi amram shebuel jehdeiah rehabiah isshiah-h3449j izhar shelomith jahath-h3189j jeriah amariah-h0568i jahaziel jekameam uzziel micah-h4318j shamir-h8069i isshiah zechariah-h2148e merari mahli mushi jaaziah beno shoham zaccur-h2139i ibri eleazar-h0499j kish-h7027h jerahmeel-h3396h mahli-h4249h eder jerimoth aaron david zadok ahimelech-h0288i | How did the other Levites cast lots?
The further register gives the lines of Amram, Isaar, Hebron, Oziel and Merari. Both elder and younger houses of Levi cast lots alongside the sons of Aaron before David, Sadoc and Achimelech. -/
theorem equally (record : Talmud.Person → List Talmud.Person)
    (branches : Talmud.Person → List Talmud.Person)
    (before : Talmud.Person → Talmud.Person → List Talmud.Person)
    (casts : Talmud.Person → Prop)
    (a : record Catalog.levi = [Catalog.amram,Catalog.shebuel,Catalog.jehdeiah,Catalog.rehabiah,
       Catalog.«isshiah-h3449j»,Catalog.izhar,Catalog.shelomith,Catalog.«jahath-h3189j»,
       Catalog.jeriah,Catalog.«amariah-h0568i»,Catalog.jahaziel,Catalog.jekameam,
       Catalog.uzziel,Catalog.«micah-h4318j»,Catalog.«shamir-h8069i»,Catalog.isshiah,
       Catalog.«zechariah-h2148e»])
    (b : branches Catalog.merari = [Catalog.mahli,Catalog.mushi,Catalog.jaaziah,Catalog.beno,Catalog.shoham,
       Catalog.«zaccur-h2139i»,Catalog.ibri,Catalog.«eleazar-h0499j»,Catalog.«kish-h7027h»,
       Catalog.«jerahmeel-h3396h»,Catalog.«mahli-h4249h»,Catalog.eder,Catalog.jerimoth])
    (c : before Catalog.levi Catalog.aaron = [Catalog.david,Catalog.zadok,Catalog.«ahimelech-h0288i»])
    (elder younger : Talmud.Person)
    (d : ∀ p ∈ [elder,younger], casts p) :
    let names := record Catalog.levi ++ branches Catalog.merari
    names.length = 30 ∧ (names.filter (· ∈ before Catalog.levi Catalog.aaron)) = [] ∧
    (before Catalog.levi Catalog.aaron).length = 3 ∧ casts elder ∧ casts younger := by
  rw [a,b,c]
  exact ⟨rfl,by decide,rfl,d _ List.mem_cons_self,d _ (by simp)⟩

/-! 1Ch.25.1 1Ch.25.2 1Ch.25.3 1Ch.25.4 1Ch.25.5 1Ch.25.6 | david asaph heman jeduthun zaccur joseph-h3130i nethaniah-h5418h asharelah gedaliah-h1436i zeri jeshaiah hashabiah-h2811i mattithiah bukkiah mattaniah-h4983h uzziel-h5816j shebuel-h7619h jerimoth-h3406l hananiah-h2608p hanani-h2607h eliathah giddalti romamti-ezer joshbekashah mallothi hothir mahazioth | Who prophesied with harps?
David’s three houses list four names under Asaph, five under Idithun and fourteen under Heman. The stated six for Idithun brings the total to 24, one above the names here. Heman’s three daughters bring his children to seventeen. -/
theorem heman (houses named : Talmud.Person → List Talmud.Person)
    (stated daughters : Talmud.Person → Nat)
    (a : houses Catalog.david = [Catalog.asaph,Catalog.heman,Catalog.jeduthun])
    (b : named Catalog.asaph = [Catalog.zaccur,Catalog.«joseph-h3130i»,Catalog.«nethaniah-h5418h»,Catalog.asharelah])
    (c : named Catalog.jeduthun = [Catalog.«gedaliah-h1436i»,Catalog.zeri,Catalog.jeshaiah,Catalog.«hashabiah-h2811i»,
       Catalog.mattithiah] ∧ stated Catalog.jeduthun = 6)
    (d : named Catalog.heman = [Catalog.bukkiah,Catalog.«mattaniah-h4983h»,Catalog.«uzziel-h5816j»,Catalog.«shebuel-h7619h»,
       Catalog.«jerimoth-h3406l»,Catalog.«hananiah-h2608p»,Catalog.«hanani-h2607h»,Catalog.eliathah,
       Catalog.giddalti,Catalog.«romamti-ezer»,Catalog.joshbekashah,Catalog.mallothi,
       Catalog.hothir,Catalog.mahazioth] ∧ daughters Catalog.heman = 3) :
    let groups := (houses Catalog.david).map named
    groups.flatten.length = 23 ∧ (named Catalog.heman).length + daughters Catalog.heman = 17 ∧
    (named Catalog.asaph).length + stated Catalog.jeduthun + (named Catalog.heman).length = 24 ∧
    stated Catalog.jeduthun = (named Catalog.jeduthun).length + 1 := by
  dsimp only
  rw [a]
  simp only [List.map_cons,List.map_nil,b,c.1,c.2,d.1,d.2]
  decide

/-! 1Ch.25.7 1Ch.25.8 1Ch.25.9 1Ch.25.10 1Ch.25.11 1Ch.25.12 1Ch.25.13 1Ch.25.14 1Ch.25.15 1Ch.25.16 1Ch.25.17 1Ch.25.18 1Ch.25.19 1Ch.25.20 1Ch.25.21 1Ch.25.22 1Ch.25.23 1Ch.25.24 1Ch.25.25 1Ch.25.26 1Ch.25.27 1Ch.25.28 1Ch.25.29 1Ch.25.30 1Ch.25.31 |  | How many singers taught the song?
The text gives the number of trained singers. On an equal division into the twenty-four courses that follow, each course must have twelve. The lots are cast by learned and unlearned together. -/
theorem singers (each : Nat)
    (a : 24 * each = 288) :
    each = 12 ∧ (List.replicate 24 each).sum = 288 := by
  have e : each = 12 := by omega
  rw [e]
  decide

/-! 1Ch.25.7 1Ch.25.9 1Ch.25.10 1Ch.25.11 1Ch.25.12 1Ch.25.13 1Ch.25.14 1Ch.25.15 1Ch.25.16 1Ch.25.17 1Ch.25.18 1Ch.25.19 1Ch.25.20 1Ch.25.21 1Ch.25.22 1Ch.25.23 1Ch.25.24 1Ch.25.25 1Ch.25.26 1Ch.25.27 1Ch.25.28 1Ch.25.29 1Ch.25.30 1Ch.25.31 | joseph-h3130i gedaliah-h1436i zaccur zeri nethaniah-h5418h bukkiah asharelah jeshaiah mattaniah-h4983h shimei-musician uzziel-h5816j hashabiah-h2811i shebuel-h7619h mattithiah jerimoth-h3406l hananiah-h2608p joshbekashah hanani-h2607h mallothi eliathah hothir giddalti mahazioth romamti-ezer asaph | How were the twenty-four lots filled?
Joseph of Asaph receives the first lot. The next twenty-three name twelve for each. Deducting those groups from 288 determines twelve for Joseph too. The tenth is Semeias and the last Romemthiezer. -/
theorem twelveEach (lots : List Talmud.Person)
    (house : Talmud.Person → Talmud.Person)
    (first : Nat)
    (a : lots = [Catalog.«joseph-h3130i»,Catalog.«gedaliah-h1436i»,Catalog.zaccur,Catalog.zeri,
       Catalog.«nethaniah-h5418h»,Catalog.bukkiah,Catalog.asharelah,Catalog.jeshaiah,
       Catalog.«mattaniah-h4983h»,Catalog.«shimei-musician»,Catalog.«uzziel-h5816j»,
       Catalog.«hashabiah-h2811i»,Catalog.«shebuel-h7619h»,Catalog.mattithiah,
       Catalog.«jerimoth-h3406l»,Catalog.«hananiah-h2608p»,Catalog.joshbekashah,
       Catalog.«hanani-h2607h»,Catalog.mallothi,Catalog.eliathah,Catalog.hothir,
       Catalog.giddalti,Catalog.mahazioth,Catalog.«romamti-ezer»])
    (b : house Catalog.«joseph-h3130i» = Catalog.asaph)
    (c : first + (lots.tail.map fun _ => 12).sum = 288) :
    lots.Nodup ∧ lots.length = 24 ∧ lots.head?.map house = some Catalog.asaph ∧
    lots[9]? = some Catalog.«shimei-musician» ∧ lots.getLast? = some Catalog.«romamti-ezer» ∧ first = 12 := by
  rw [a] at c ⊢
  change first + 276 = 288 at c
  refine ⟨by decide,rfl,?_,rfl,rfl,by omega⟩
  exact congrArg some b

/-! 1Ch.26.1 1Ch.26.2 1Ch.26.3 1Ch.26.4 1Ch.26.5 1Ch.26.6 1Ch.26.7 1Ch.26.8 1Ch.26.9 1Ch.26.10 1Ch.26.11 | meshelemiah korah ebiasaph kore hosah merari zechariah-h2148a jediael-h3043j zebadiah-h2069j jathniel elam-h5867h jehohanan eliehoenai obed-edom shemaiah-h8098i jehozabad-h3075h joah-h3098i sachar nethanel-h5417k ammiel-h5988i issachar-h3485h peullethai othni rephael obed-h5744j elzabad-h0443h elihu-h0453i semachiah shimri-h8113i hilkiah-h2518j tebaliah zechariah-h2148f | How many of Obededom?
Obededom’s eight named sons include Semeias, whose six sons follow. The totals for service include relatives and therefore exceed the named sons. The three house totals give 93. The two men called Zacharias occupy different places. -/
theorem obededom (line sons : Talmud.Person → List Talmud.Person)
    (service : Talmud.Person → Nat)
    (a : line Catalog.meshelemiah = [Catalog.korah,Catalog.ebiasaph,Catalog.kore] ∧ line Catalog.hosah = [Catalog.merari])
    (b : sons Catalog.meshelemiah = [Catalog.«zechariah-h2148a»,Catalog.«jediael-h3043j»,Catalog.«zebadiah-h2069j»,
       Catalog.jathniel,Catalog.«elam-h5867h»,Catalog.jehohanan,Catalog.eliehoenai])
    (c : sons Catalog.«obed-edom» = [Catalog.«shemaiah-h8098i»,Catalog.«jehozabad-h3075h»,Catalog.«joah-h3098i»,Catalog.sachar,
       Catalog.«nethanel-h5417k»,Catalog.«ammiel-h5988i»,Catalog.«issachar-h3485h»,
       Catalog.peullethai])
    (d : sons Catalog.«shemaiah-h8098i» = [Catalog.othni,Catalog.rephael,Catalog.«obed-h5744j»,Catalog.«elzabad-h0443h»,
       Catalog.«elihu-h0453i»,Catalog.semachiah])
    (e : sons Catalog.hosah = [Catalog.«shimri-h8113i»,Catalog.«hilkiah-h2518j»,Catalog.tebaliah,Catalog.«zechariah-h2148f»])
    (f : service Catalog.«obed-edom» = 62 ∧ service Catalog.meshelemiah = 18 ∧ service Catalog.hosah = 13) :
    line Catalog.meshelemiah ≠ line Catalog.hosah ∧ (sons Catalog.meshelemiah).head? ≠ (sons Catalog.hosah).getLast? ∧
    (sons Catalog.«obed-edom»).head?.map sons = some (sons Catalog.«shemaiah-h8098i») ∧
    (sons Catalog.«obed-edom»).length + (sons Catalog.«shemaiah-h8098i»).length = 14 ∧
    service Catalog.«obed-edom» = 2*(service Catalog.meshelemiah + service Catalog.hosah) ∧
    service Catalog.«obed-edom» + service Catalog.meshelemiah + service Catalog.hosah = 93 := by
  rw [a.1,a.2,b,c,d,e,f.1,f.2.1,f.2.2]
  exact ⟨by decide,by decide,congrArg some d,by decide⟩

/-! 1Ch.26.12 1Ch.26.13 1Ch.26.14 1Ch.26.15 1Ch.26.16 1Ch.26.17 1Ch.26.18 1Ch.26.19 | levi meshelemiah zechariah-h2148a obed-edom korah merari shallecheth shuppim-h8206h hosah parbar | How were the gates kept?
The east, north, south and two pairs give eighteen. Four on the western way and two at each cell make a total of 22 plus twice the number of cells. This retains Douay’s wording. Shallecheth and Parbar are the Hebrew location labels. -/
theorem gates (keepers : Talmud.Person → List Talmud.Person)
    (houses : Talmud.Person → List Talmud.Person)
    (west : Catalog.Entry → List Talmud.Person)
    (stations : Talmud.Person → List Nat)
    (cells : Catalog.Entry → Nat)
    (a : keepers Catalog.levi = [Catalog.meshelemiah,Catalog.«zechariah-h2148a»,Catalog.«obed-edom»])
    (b : houses Catalog.levi = [Catalog.korah,Catalog.merari])
    (c : west Catalog.shallecheth = [Catalog.«shuppim-h8206h»,Catalog.hosah])
    (d : stations Catalog.levi = [6,4,4,2,2]) :
    (keepers Catalog.levi ++ west Catalog.shallecheth).Nodup ∧ (houses Catalog.levi).length = 2 ∧
    (stations Catalog.levi).sum = 18 ∧
    (stations Catalog.levi).sum + (4 + 2*cells Catalog.parbar) = 22 + 2*cells Catalog.parbar := by
  rw [a,b,c,d]
  exact ⟨by decide,rfl,rfl,(Nat.add_assoc 18 4 _).symm⟩

/-! 1Ch.26.20 1Ch.26.21 1Ch.26.22 1Ch.26.23 1Ch.26.24 1Ch.26.25 1Ch.26.26 1Ch.26.27 1Ch.26.28 | levi ahijah-h0281m gershon libni jehiel zetham joel-h3100o amram izhar hebron-h2275b uzziel moses gershom shebuel eliezer rehabiah isshiah-h3449j joram-h3141i zichri-h2147l shelomoth david samuel saul abner joab kish ner zeruiah | What was in the treasures of the holy things?
The treasury list runs down two lines of Moses. Subael is chief and Selemith has care of the dedicated goods. The donors include David and the four named in the closing verse. The two brothers under Jehieli are distinct from those donors. -/
theorem dedicators (charge : Talmud.Person → Talmud.Person)
    (names : Talmud.Person → List Talmud.Person)
    (chief : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (gifts : Talmud.Person → List Talmud.Person)
    (parent : Talmud.Person → Talmud.Person)
    (a : charge Catalog.levi = Catalog.«ahijah-h0281m» ∧ line Catalog.gershon = [Catalog.libni,Catalog.jehiel])
    (b : names Catalog.jehiel = [Catalog.zetham,Catalog.«joel-h3100o»] ∧ names Catalog.levi = [Catalog.amram,Catalog.izhar,Catalog.«hebron-h2275b»,Catalog.uzziel])
    (c : line Catalog.moses = [Catalog.gershom,Catalog.shebuel] ∧ chief Catalog.gershom = Catalog.shebuel)
    (d : line Catalog.eliezer = [Catalog.rehabiah,Catalog.«isshiah-h3449j»,Catalog.«joram-h3141i»,Catalog.«zichri-h2147l»,
       Catalog.shelomoth])
    (e : gifts Catalog.shelomoth = [Catalog.david,Catalog.samuel,Catalog.saul,Catalog.abner,Catalog.joab])
    (f : parent Catalog.saul = Catalog.kish ∧ parent Catalog.abner = Catalog.ner ∧ parent Catalog.joab = Catalog.zeruiah) :
    let donors := gifts Catalog.shelomoth
    (line Catalog.moses).getLast? = some (chief Catalog.gershom) ∧ (line Catalog.eliezer).getLast? = some Catalog.shelomoth ∧
    (line Catalog.gershon).getLast? = some Catalog.jehiel ∧ (names Catalog.levi).length = 4 ∧ charge Catalog.levi ∉ donors ∧
    donors.length = 5 ∧ (names Catalog.jehiel).filter (· ∈ donors) = [] ∧
    ((donors.drop 2).map parent).Nodup := by
  rw [a.1,a.2,b.1,b.2,c.1,c.2,d,e]
  refine ⟨rfl,rfl,rfl,rfl,by decide,rfl,by decide,?_⟩
  change [parent Catalog.saul,parent Catalog.abner,parent Catalog.joab].Nodup
  rw [f.1,f.2.1,f.2.2]
  decide

/-! 1Ch.26.29 1Ch.26.30 1Ch.26.31 1Ch.26.32 | israel izhar chenaniah jordan hashabiah-h2811j hebron-h2275b jerijah david jazer gilead reuben gad manasseh tribe-manasseh | How many Hebronites were set over the tribes?
Chonenias of Isaar handles outside business. The two Hebronite counts on the Jordan differ by 1,000. Jeria’s appointment covers Ruben, Gad and the half of Manasses, following the search at Jazer in Galaad in David’s fortieth year. -/
theorem hebronites (outside : Talmud.Person → Talmud.Person → Talmud.Person)
    (west : Catalog.Entry → Talmud.Person → Nat)
    (chief : Talmud.Person → Talmud.Person)
    (examined : Talmud.Person → Nat → Catalog.Entry → Catalog.Entry)
    (under : Talmud.Person → List Talmud.Person)
    (half : Talmud.Person → Catalog.Entry)
    (east : Talmud.Person → Nat)
    (a : outside Catalog.israel Catalog.izhar = Catalog.chenaniah)
    (b : west Catalog.jordan Catalog.«hashabiah-h2811j» = 1700 ∧ chief Catalog.«hebron-h2275b» = Catalog.jerijah)
    (c : examined Catalog.david 40 Catalog.jazer = Catalog.gilead)
    (d : under Catalog.jerijah = [Catalog.reuben,Catalog.gad,Catalog.manasseh] ∧ half Catalog.manasseh = Catalog.«tribe-manasseh»)
    (e : east Catalog.jerijah = 2700) :
    let h := chief Catalog.«hebron-h2275b»
    outside Catalog.israel Catalog.izhar ≠ h ∧ examined Catalog.david 40 Catalog.jazer ≠ Catalog.jordan ∧
    (under h).length = 3 ∧ (under h).getLast?.map half = some Catalog.«tribe-manasseh» ∧
    east h = west Catalog.jordan Catalog.«hashabiah-h2811j» + 1000 ∧ east h + west Catalog.jordan Catalog.«hashabiah-h2811j» = 4400 := by
  dsimp only
  rw [a,b.1,b.2,c,d.1,e]
  exact ⟨by decide,by decide,rfl,congrArg some d.2,rfl,rfl⟩

/-! 1Ch.27.1 1Ch.27.2 1Ch.27.3 1Ch.27.4 1Ch.27.5 1Ch.27.6 1Ch.27.7 1Ch.27.8 1Ch.27.9 1Ch.27.10 1Ch.27.11 1Ch.27.12 1Ch.27.13 1Ch.27.14 1Ch.27.15 | israel jashobeam dodo benaiah asahel shamhuth ira helez sibbecai abiezer-h0044g maharai benaiah-h1141h heleb zabdiel perez ahoah mikloth-h4732h ammizabad zebadiah-h2069k jehoiada-h3077g joab zerah ikkesh tekoa pelonites ephraim hushathites anathoth benjamin netophah pirathon othniel | How many places does the annual rotation provide?
Twelve companies provide 288,000 monthly places. Three notices add a second commander or successor. Banaias in the third month and Banaias in the eleventh are distinguished by ancestry and town. The annual total gives no count of distinct soldiers present together. -/
theorem army (chiefs : Talmud.Person → List Talmud.Person)
    (father house brother : Talmud.Person → Talmud.Person)
    (other : Talmud.Person → List Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (a : chiefs Catalog.israel = [Catalog.jashobeam,Catalog.dodo,Catalog.benaiah,Catalog.asahel,Catalog.shamhuth,
       Catalog.ira,Catalog.helez,Catalog.sibbecai,Catalog.«abiezer-h0044g»,Catalog.maharai,
       Catalog.«benaiah-h1141h»,Catalog.heleb])
    (b : father Catalog.jashobeam = Catalog.zabdiel ∧ house Catalog.jashobeam = Catalog.perez ∧ house Catalog.dodo = Catalog.ahoah)
    (c : other Catalog.israel = [Catalog.«mikloth-h4732h»,Catalog.ammizabad,Catalog.«zebadiah-h2069k»])
    (d : father Catalog.benaiah = Catalog.«jehoiada-h3077g» ∧ brother Catalog.asahel = Catalog.joab ∧ house Catalog.shamhuth = Catalog.zerah)
    (e : father Catalog.ira = Catalog.ikkesh ∧ town Catalog.ira = Catalog.tekoa ∧ town Catalog.helez = Catalog.pelonites)
    (f : house Catalog.helez = Catalog.ephraim ∧ town Catalog.sibbecai = Catalog.hushathites ∧ house Catalog.sibbecai = Catalog.zerah)
    (g : town Catalog.«abiezer-h0044g» = Catalog.anathoth ∧ house Catalog.«abiezer-h0044g» = Catalog.benjamin)
    (h : town Catalog.maharai = Catalog.netophah ∧ town Catalog.«benaiah-h1141h» = Catalog.pirathon)
    (i : town Catalog.heleb = Catalog.netophah ∧ house Catalog.heleb = Catalog.othniel ∧ house Catalog.«benaiah-h1141h» = Catalog.ephraim) :
    let months := chiefs Catalog.israel
    months.length = companies.length ∧ companies.sum = 288000 ∧
    (months ++ other Catalog.israel).Nodup ∧ months[2]? ≠ months[10]? ∧
    [father Catalog.jashobeam,house Catalog.jashobeam,house Catalog.dodo,father Catalog.benaiah,brother Catalog.asahel,father Catalog.ira].Nodup ∧
    house Catalog.shamhuth = house Catalog.sibbecai ∧ house Catalog.helez = house Catalog.«benaiah-h1141h» ∧
    [town Catalog.ira,town Catalog.helez,town Catalog.sibbecai,town Catalog.«abiezer-h0044g»,town Catalog.maharai,town Catalog.«benaiah-h1141h»].Nodup ∧
    town Catalog.heleb = town Catalog.maharai ∧ house Catalog.«abiezer-h0044g» ≠ house Catalog.heleb := by
  rw [a,b.1,b.2.1,b.2.2,c,d.1,d.2.1,d.2.2,e.1,e.2.1,e.2.2,f.1,f.2.1,f.2.2,
      g.1,g.2,h.1,h.2,i.1,i.2.1,i.2.2]
  decide

/-! 1Ch.27.16 1Ch.27.17 1Ch.27.18 1Ch.27.19 1Ch.27.20 1Ch.27.21 1Ch.27.22 | israel reuben eliezer-h0461k zichri-h2147m simeon shephatiah-h8203j maacah-h4601p levi hashabiah-h2811k kemuel judah elihu-h0453j david issachar omri-h6018j michael-h4317n zebulun ishmaiah-h3460h obadiah-h5662m naphtali jerimoth-h3406m azriel ephraim hoshea-h1954h azaziah-h5812h manasseh joel-h3100p pedaiah-h6305i iddo-h3035g zechariah-h2148g benjamin jaasiel-h3300h abner aaron zadok dan azarel-h5832h jeroham-h3395l tribe-manasseh gilead | Who ruled over Juda?
The third name in each triple identifies the chief by a relative. For Eliu it gives his brother David. Manasses has two appointments, including the one in Galaad. With Sadoc for Aaron and Ezrihel for Dan there are thirteen named heads. -/
theorem eliu (records : Talmud.Person → List (Talmud.Person × Talmud.Person × Talmud.Person))
    (assigned : Talmud.Person → Talmud.Person)
    (overDan : Catalog.Entry → Talmud.Person × Talmud.Person)
    (half : Talmud.Person → Catalog.Entry)
    (inRegion : Catalog.Entry → Catalog.Entry → Talmud.Person)
    (a : records Catalog.israel = [(Catalog.reuben,Catalog.«eliezer-h0461k»,Catalog.«zichri-h2147m»),
       (Catalog.simeon,Catalog.«shephatiah-h8203j»,Catalog.«maacah-h4601p»),
       (Catalog.levi,Catalog.«hashabiah-h2811k»,Catalog.kemuel),(Catalog.judah,Catalog.«elihu-h0453j»,Catalog.david),
       (Catalog.issachar,Catalog.«omri-h6018j»,Catalog.«michael-h4317n»),
       (Catalog.zebulun,Catalog.«ishmaiah-h3460h»,Catalog.«obadiah-h5662m»),
       (Catalog.naphtali,Catalog.«jerimoth-h3406m»,Catalog.azriel),
       (Catalog.ephraim,Catalog.«hoshea-h1954h»,Catalog.«azaziah-h5812h»),
       (Catalog.manasseh,Catalog.«joel-h3100p»,Catalog.«pedaiah-h6305i»),
       (Catalog.manasseh,Catalog.«iddo-h3035g»,Catalog.«zechariah-h2148g»),
       (Catalog.benjamin,Catalog.«jaasiel-h3300h»,Catalog.abner)])
    (b : assigned Catalog.aaron = Catalog.zadok ∧ overDan Catalog.dan = (Catalog.«azarel-h5832h»,Catalog.«jeroham-h3395l»))
    (c : half Catalog.manasseh = Catalog.«tribe-manasseh» ∧ inRegion Catalog.«tribe-manasseh» Catalog.gilead = Catalog.«iddo-h3035g») :
    let names := records Catalog.israel
    let leaders := (names.map (·.2.1)) ++ [assigned Catalog.aaron,(overDan Catalog.dan).1]
    (names.filter (·.1 = Catalog.judah)) = [(Catalog.judah,Catalog.«elihu-h0453j»,Catalog.david)] ∧
    (names.filter (·.1 = Catalog.manasseh)).map (·.2.1) = [Catalog.«joel-h3100p»,inRegion (half Catalog.manasseh) Catalog.gilead] ∧
    leaders.length = 13 ∧ leaders.Nodup ∧ (overDan Catalog.dan).2 ∉ leaders := by
  rw [a,b.1,b.2,c.1,c.2]
  decide

/-! 1Ch.27.23 1Ch.27.24 | david joab zeruiah israel | Why did David not number those under twenty?
The exemption of those twenty and under is separate from Joab’s failure to complete the count. If registering a count requires its completion, the unfinished count cannot enter David’s chronicle. -/
theorem stars (numbers : Talmud.Person → Nat → Prop)
    (parent : Talmud.Person → Talmud.Person)
    (began finished : Talmud.Person → Talmud.Person → Prop)
    (book : Talmud.Person → Talmud.Person → Prop)
    (a : ∀ age ≤ 20, ¬ numbers Catalog.david age)
    (b : parent Catalog.joab = Catalog.zeruiah ∧ began Catalog.joab Catalog.israel ∧ ¬ finished Catalog.joab Catalog.israel)
    (c : book Catalog.david Catalog.israel → finished Catalog.joab Catalog.israel) :
    ¬ numbers Catalog.david 20 ∧ (∃ p, parent p = Catalog.zeruiah ∧ began p Catalog.israel ∧ ¬ finished p Catalog.israel) ∧
    ¬ book Catalog.david Catalog.israel := by
  exact ⟨a _ (Nat.le_refl _),⟨_,b⟩,fun h => b.2.2 (c h)⟩

/-! 1Ch.27.25 1Ch.27.26 1Ch.27.27 1Ch.27.28 1Ch.27.29 1Ch.27.30 1Ch.27.31 | david azmaveth-h5820j jonathan-h3083k ezri shimei-h8096o zabdi-h2067i baal-hanan-h1177h joash-h3135h shitrai shaphat-h8202k obil jehdeiah-h3165h jaziz adiel-h5717i uzziah-h5818i chelub adlai ramathites shiphmites shephelah gederah sharon ishmael meronothite hagrites | Who ruled the king’s substance?
Twelve overseers attend to David’s property. The vineyard and wine cellar, like the trees in the plain and the oil cellar, have different managers. The herd in Saron and the oxen of the valleys also have separate keepers. -/
theorem substance (officers : Talmud.Person → List Talmud.Person)
    (patronymics : List (Talmud.Person × Talmud.Person))
    (origin : Talmud.Person → Catalog.Entry)
    (olives herds : Catalog.Entry → Talmud.Person)
    (people : Talmud.Person → Talmud.Person)
    (a : officers Catalog.david = [Catalog.«azmaveth-h5820j»,Catalog.«jonathan-h3083k»,Catalog.ezri,Catalog.«shimei-h8096o»,
       Catalog.«zabdi-h2067i»,Catalog.«baal-hanan-h1177h»,Catalog.«joash-h3135h»,Catalog.shitrai,
       Catalog.«shaphat-h8202k»,Catalog.obil,Catalog.«jehdeiah-h3165h»,Catalog.jaziz])
    (b : patronymics = [(Catalog.«azmaveth-h5820j»,Catalog.«adiel-h5717i»),(Catalog.«jonathan-h3083k»,Catalog.«uzziah-h5818i»),
       (Catalog.ezri,Catalog.chelub),(Catalog.«shaphat-h8202k»,Catalog.adlai)])
    (c : origin Catalog.«shimei-h8096o» = Catalog.ramathites ∧ origin Catalog.«zabdi-h2067i» = Catalog.shiphmites)
    (d : olives Catalog.shephelah = Catalog.«baal-hanan-h1177h» ∧ origin Catalog.«baal-hanan-h1177h» = Catalog.gederah)
    (e : herds Catalog.sharon = Catalog.shitrai ∧ people Catalog.obil = Catalog.ishmael)
    (f : origin Catalog.«jehdeiah-h3165h» = Catalog.meronothite ∧ origin Catalog.jaziz = Catalog.hagrites) :
    let names := officers Catalog.david
    names.length = 12 ∧ names.Nodup ∧ names[3]? ≠ names[4]? ∧
    names[6]? ≠ some (olives Catalog.shephelah) ∧ names[8]? ≠ some (herds Catalog.sharon) ∧
    names.filter (· ∈ patronymics.map Prod.fst) = patronymics.map Prod.fst ∧
    people Catalog.obil ∉ names ∧ [origin Catalog.«shimei-h8096o»,origin Catalog.«zabdi-h2067i»,origin Catalog.«baal-hanan-h1177h»,
      origin Catalog.«jehdeiah-h3165h»,origin Catalog.jaziz].Nodup := by
  rw [a,b,c.1,c.2,d.1,d.2,e.1,e.2,f.1,f.2]
  decide

/-! 1Ch.27.32 1Ch.27.33 1Ch.27.34 | david jonathan-counsellor jehiel-h3171i ahithophel hachmoni hushai archites jehoiada-h3077i abiathar benaiah-h1141k joab | Does the list assign all four men at the start to one office?
Jonathan is both with David’s sons and a counsellor. Jahiel son of Hachamoni shares the first role. Achitophel shares the second. Joiada son of Banaias and Abiathar come after him. Chusai the Arachite is the king’s friend and Joab commands the army. -/
theorem counsellors (withSons counsel after : Talmud.Person → List Talmud.Person)
    (father friend commands : Talmud.Person → Talmud.Person)
    (clan : Talmud.Person → Catalog.Entry)
    (a : withSons Catalog.david = [Catalog.«jonathan-counsellor»,Catalog.«jehiel-h3171i»])
    (b : counsel Catalog.david = [Catalog.«jonathan-counsellor»,Catalog.ahithophel])
    (c : father Catalog.«jehiel-h3171i» = Catalog.hachmoni ∧ friend Catalog.david = Catalog.hushai ∧ clan Catalog.hushai = Catalog.archites)
    (d : after Catalog.ahithophel = [Catalog.«jehoiada-h3077i»,Catalog.abiathar] ∧ father Catalog.«jehoiada-h3077i» = Catalog.«benaiah-h1141k»)
    (e : commands Catalog.david = Catalog.joab) :
    (withSons Catalog.david).filter (· ∈ counsel Catalog.david) = [Catalog.«jonathan-counsellor»] ∧
    clan (friend Catalog.david) = Catalog.archites ∧ father Catalog.«jehiel-h3171i» ≠ father Catalog.«jehoiada-h3077i» ∧
    (counsel Catalog.david ++ after Catalog.ahithophel ++ [friend Catalog.david,commands Catalog.david]).Nodup := by
  rw [a,b,c.1,c.2.1,c.2.2,d.1,d.2,e]
  decide

/-! 1Ch.28.1 1Ch.28.2 1Ch.28.3 1Ch.28.4 1Ch.28.5 1Ch.28.6 1Ch.28.7 | israel jerusalem david judah solomon | Why was Solomon chosen?
David assembles Israel in Jerusalem. The choice of his house in Juda for the throne is compatible with the prohibition on his own building. The son chosen to succeed him is the one commissioned to build. -/
theorem chosen (assembly : Talmud.Person → Catalog.Entry)
    (house successor : Talmud.Person → Talmud.Person)
    (throne : Talmud.Person → Talmud.Person → Prop)
    (builds : Talmud.Person → Prop)
    (a : assembly Catalog.israel = Catalog.jerusalem ∧ house Catalog.david = Catalog.judah)
    (b : throne Catalog.israel Catalog.david ∧ ¬ builds Catalog.david)
    (c : successor Catalog.david = Catalog.solomon)
    (d : throne Catalog.israel Catalog.solomon ∧ builds Catalog.solomon) :
    assembly Catalog.israel = Catalog.jerusalem ∧ ∃ k, house k = Catalog.judah ∧ throne Catalog.israel k ∧
    throne Catalog.israel (successor k) ∧ builds (successor k) ∧ ¬ builds k := by
  refine ⟨a.1,_,a.2,b.1,?_⟩
  rw [c]
  exact ⟨d.1,d.2,b.2⟩

/-! 1Ch.28.8 1Ch.28.9 1Ch.28.10 | israel solomon | What was Solomon charged?
The charge is given before Israel. Seeking leads to finding and desertion to rejection. With these two implications, a case of seeking without finding or forsaking without rejection is excluded. -/
theorem seek (hears : Talmud.Person → Talmud.Person → Prop)
    (seeks finds forsakes rejected : Talmud.Person → Prop)
    (a : hears Catalog.israel Catalog.solomon)
    (b : hears Catalog.israel Catalog.solomon → (seeks Catalog.solomon → finds Catalog.solomon) ∧
       (forsakes Catalog.solomon → rejected Catalog.solomon)) :
    ¬ ((seeks Catalog.solomon ∧ ¬ finds Catalog.solomon) ∨ (forsakes Catalog.solomon ∧ ¬ rejected Catalog.solomon)) := by
  obtain ⟨s,f⟩ := b a
  rintro (⟨h,k⟩|⟨h,k⟩)
  · exact k (s h)
  · exact k (f h)

/-! 1Ch.28.11 1Ch.28.12 1Ch.28.13 1Ch.28.14 1Ch.28.15 1Ch.28.16 1Ch.28.17 1Ch.28.18 1Ch.28.19 | david solomon levi | Where did the pattern come from?
David gives Solomon the pattern. It includes the service of the Levites alongside the temple plan and weights of the vessels. If every component was given in writing, the divisions too were in that instruction. -/
theorem pattern (plan : Talmud.Person → Talmud.Person → List String)
    (courses : Talmud.Person → String)
    (written : Talmud.Person → String → Prop)
    (a : plan Catalog.david Catalog.solomon = ["porch","temple","treasures","upper floor","inner chambers",
        "mercy seat","courts",courses Catalog.levi,"weights"])
    (b : ∀ x ∈ plan Catalog.david Catalog.solomon, written Catalog.david x) :
    written Catalog.david (courses Catalog.levi) ∧ written Catalog.david "mercy seat" ∧ written Catalog.david "weights" := by
  refine ⟨b _ ?_,b _ ?_,b _ ?_⟩ <;> simp [a]

/-! 1Ch.28.20 1Ch.28.21 | david solomon levi | What did David say to Solomon?
David’s promise extends to completion of the work. Given the readiness of the Levites, there is no earlier stage at which Solomon is left without the promised help. -/
theorem courage (charges : Talmud.Person → Talmud.Person → Prop)
    (ready : Talmud.Person → Talmud.Person → Prop)
    (withHim : Talmud.Person → Nat → Prop)
    (finish : Nat)
    (a : charges Catalog.david Catalog.solomon ∧ ready Catalog.levi Catalog.solomon)
    (b : charges Catalog.david Catalog.solomon → ∀ n < finish, withHim Catalog.solomon n) :
    ready Catalog.levi Catalog.solomon ∧ ¬ ∃ n < finish, ¬ withHim Catalog.solomon n := by
  refine ⟨a.2,?_⟩
  rintro ⟨n,h,k⟩
  exact k (b a.1 n h)

/-! 1Ch.29.1 1Ch.29.2 1Ch.29.3 1Ch.29.4 1Ch.29.5 | david solomon paros-marble ophir | What did David give of his own?
The marble of Paros belongs to the earlier preparations in Douay. David adds his own gold of Ophir and refined silver for Solomon’s work. These two gifts total 10,000 talents, of which silver accounts for seven tenths. -/
theorem ownGift (prepares : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (gold : Talmud.Person → Catalog.Entry → Nat)
    (silver : Talmud.Person → Nat)
    (a : prepares Catalog.david Catalog.solomon Catalog.«paros-marble»)
    (b : gold Catalog.david Catalog.ophir = 3000 ∧ silver Catalog.david = 7000) :
    ∃ p, prepares p Catalog.solomon Catalog.«paros-marble» ∧ gold p Catalog.ophir + silver p = 10000 ∧
    10*silver p = 7*(gold p Catalog.ophir + silver p) := by
  refine ⟨_,a,?_⟩
  rw [b.1,b.2]
  decide

/-! 1Ch.29.6 1Ch.29.7 1Ch.29.8 1Ch.29.9 | israel gershon jehiel david | What did the princes give?
The four amounts in talents total 133,000. The additional ten thousand solids of gold are in another unit. Jahiel the Gersonite is named for the stones and David rejoices. -/
theorem princes (talents : Talmud.Person → List Nat)
    (solids : Talmud.Person → Nat)
    (stones : Talmud.Person → Talmud.Person)
    (rejoices : Talmud.Person → Prop)
    (a : talents Catalog.israel = [5000,10000,18000,100000] ∧ solids Catalog.israel = 10000)
    (b : stones Catalog.gershon = Catalog.jehiel ∧ rejoices Catalog.david) :
    (talents Catalog.israel).sum = 133000 ∧ (talents Catalog.israel).tail.sum = 128000 ∧
    solids Catalog.israel = 10000 ∧ stones Catalog.gershon ≠ Catalog.david ∧ rejoices Catalog.david := by
  rw [a.1,a.2,b.1]
  exact ⟨rfl,rfl,rfl,by decide,b.2⟩

/-! 1Ch.29.10 1Ch.29.11 1Ch.29.12 1Ch.29.13 1Ch.29.14 1Ch.29.15 1Ch.29.16 1Ch.29.17 1Ch.29.18 1Ch.29.19 | israel david abraham isaac solomon | Whose is it all?
David says the people return what they received. Under that description an offering with no prior gift is excluded. He invokes the God of Abraham, Isaac and Israel and asks a perfect heart for Solomon. -/
theorem thine (offered received : Talmud.Person → Nat → Prop)
    (invokes : Talmud.Person → List Talmud.Person)
    (prays : Talmud.Person → Talmud.Person → Prop)
    (a : ∀ item, offered Catalog.israel item → received Catalog.israel item)
    (b : invokes Catalog.david = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (c : prays Catalog.david Catalog.solomon) :
    (invokes Catalog.david).length = 3 ∧ prays Catalog.david Catalog.solomon ∧ Catalog.solomon ∉ invokes Catalog.david ∧
    ¬ ∃ item, offered Catalog.israel item ∧ ¬ received Catalog.israel item := by
  rw [b]
  refine ⟨rfl,c,by decide,?_⟩
  rintro ⟨x,h,k⟩
  exact k (a x h)

/-! 1Ch.29.20 1Ch.29.21 1Ch.29.22 1Ch.29.23 1Ch.29.24 1Ch.29.25 | israel david solomon zadok | What was offered the next day?
The three groups of a thousand are counted as burnt offerings. Israel obeys Solomon, anointed for the second time. Sadoc is anointed to a separate office. -/
theorem thousands (burnt : Talmud.Person → List Nat)
    (successor obey priest : Talmud.Person → Talmud.Person)
    (anointings : Talmud.Person → Nat)
    (a : burnt Catalog.israel = [1000,1000,1000])
    (b : successor Catalog.david = Catalog.solomon ∧ obey Catalog.israel = Catalog.solomon)
    (c : anointings Catalog.solomon = 2 ∧ priest Catalog.israel = Catalog.zadok) :
    (burnt Catalog.israel).sum = 3000 ∧ obey Catalog.israel = successor Catalog.david ∧
    anointings (obey Catalog.israel) = 1+1 ∧ priest Catalog.israel ≠ successor Catalog.david := by
  rw [a,b.1,b.2,c.1,c.2]
  decide

/-! 1Ch.29.26 1Ch.29.27 1Ch.29.28 1Ch.29.29 1Ch.29.30 | david jesse solomon israel hebron jerusalem chronicles samuel nathan gad-h1410h | How long did David reign?
The two periods of the reign of David son of Isai total forty years. Jerusalem exceeds Hebron by twenty-six. The closing notice gives three authorities for his acts and names Solomon as successor. -/
theorem davidForty (father : Talmud.Person → Talmud.Person)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (books : Catalog.Entry → Talmud.Person → List Talmud.Person)
    (successor : Talmud.Person → Talmud.Person)
    (a : father Catalog.david = Catalog.jesse ∧ successor Catalog.david = Catalog.solomon)
    (b : years Catalog.david Catalog.israel Catalog.hebron = 7 ∧ years Catalog.david Catalog.israel Catalog.jerusalem = 33)
    (c : books Catalog.chronicles Catalog.david = [Catalog.samuel,Catalog.nathan,Catalog.«gad-h1410h»]) :
    let reign := years Catalog.david Catalog.israel
    reign Catalog.hebron + reign Catalog.jerusalem = 40 ∧ reign Catalog.jerusalem = reign Catalog.hebron + 26 ∧
    (books Catalog.chronicles Catalog.david).length = 3 ∧
    ([father Catalog.david,Catalog.david,successor Catalog.david] ++ books Catalog.chronicles Catalog.david).Nodup := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c]
  decide

end Bible.OneChroniclesCourses

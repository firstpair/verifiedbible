import Bible.Catalog

namespace Bible.OneChroniclesTribes

-- The kings of Juda from Solomon to Josias (3:10–14).
def kingsOfJuda : List String :=
  ["Solomon", "Roboam", "Abia", "Asa", "Josaphat", "Joram", "Ochozias", "Joas", "Amasias", "Azarias",
   "Joathan", "Achaz", "Ezechias", "Manasses", "Amon", "Josias"]

-- The high priests from Eleazar to Josedec (6:4–15).
def highPriests : List String :=
  ["Eleazar", "Phinees", "Abisue", "Bocci", "Ozi", "Zaraias", "Maraioth", "Amarias", "Achitob", "Sadoc",
   "Achimaas", "Azarias", "Johanan", "Azarias", "Amarias", "Achitob", "Sadoc", "Sellum", "Helcias", "Azarias",
   "Saraias", "Josedec"]

-- Heman’s line from Heman back to Israel (6:33–38).
def hemanLine : List String :=
  ["Hemam", "Joel", "Samuel", "Elcana", "Jeroham", "Eliel", "Thohu", "Suph", "Elcana", "Mahath", "Amasai",
   "Elcana", "Johel", "Azarias", "Sophonias", "Thahath", "Asir", "Abiasaph", "Core", "Isaar", "Caath", "Levi", "Israel"]

/-! 1Ch.3.1 1Ch.3.2 1Ch.3.3 1Ch.3.4 | david hebron amnon ahinoam chileab abigail absalom maacah-h4601i adonijah haggith shephatiah-h8203g abital ithream eglah jezreel-h3157g carmel talmai geshur jerusalem | How many sons were born to David in Hebron?
Six mother and son pairs appear in birth order. Daniel here occupies the place of Cheleab in Samuel. The two reigns together span 486 months on a twelve-month count. -/
theorem hebronSons (births : Talmud.Person → Catalog.Entry → List (Talmud.Person × Talmud.Person))
    (home : Talmud.Person → Catalog.Entry)
    (king : Catalog.Entry → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (months : Talmud.Person → Catalog.Entry → Nat)
    (list : births Catalog.david Catalog.hebron = [(Catalog.amnon,Catalog.ahinoam),(Catalog.chileab,Catalog.abigail),
       (Catalog.absalom,Catalog.«maacah-h4601i»),(Catalog.adonijah,Catalog.haggith),(Catalog.«shephatiah-h8203g»,Catalog.abital),(Catalog.ithream,Catalog.eglah)])
    (a : home Catalog.ahinoam = Catalog.«jezreel-h3157g»)
    (b : home Catalog.abigail = Catalog.carmel)
    (c : father Catalog.«maacah-h4601i» = Catalog.talmai ∧ king Catalog.geshur = Catalog.talmai)
    (early : months Catalog.david Catalog.hebron = 7*12+6)
    (late : months Catalog.david Catalog.jerusalem = 33*12) :
    (births Catalog.david Catalog.hebron).length = 6 ∧ ((births Catalog.david Catalog.hebron).map Prod.fst).Nodup ∧
    home Catalog.ahinoam ≠ home Catalog.abigail ∧ (births Catalog.david Catalog.hebron)[2]? = some (Catalog.absalom,Catalog.«maacah-h4601i») ∧
    father Catalog.«maacah-h4601i» = king Catalog.geshur ∧ months Catalog.david Catalog.hebron + months Catalog.david Catalog.jerusalem = 486 := by
  rw [list,a,b,c.1,c.2,early,late]
  decide

/-! 1Ch.3.5 1Ch.3.6 1Ch.3.7 1Ch.3.8 1Ch.3.9 | bathsheba eliam shammua shobab nathan-h5416g solomon david jerusalem ibhar elishua elpelet nogah nepheg japhia elishama-h0476h eliada eliphelet tamar | How many were born in Jerusalem?
Four by Bethsabee and nine other sons are listed before the notice of Thamar and the sons of concubines. The two occurrences of Elisama have different keys in the parallel registers. -/
theorem jerusalemSons (births : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (byMother : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (sister : Talmud.Person → Talmud.Person → Prop)
    (f : father Catalog.bathsheba = Catalog.eliam)
    (m : byMother Catalog.bathsheba = [Catalog.shammua,Catalog.shobab,Catalog.«nathan-h5416g»,Catalog.solomon])
    (all : births Catalog.david Catalog.jerusalem = byMother Catalog.bathsheba ++
       [Catalog.ibhar,Catalog.elishua,Catalog.elpelet,Catalog.nogah,Catalog.nepheg,
       Catalog.japhia,Catalog.«elishama-h0476h»,Catalog.eliada,Catalog.eliphelet])
    (t : ∀ p ∈ births Catalog.david Catalog.jerusalem, sister Catalog.tamar p) :
    let sons := births Catalog.david Catalog.jerusalem
    sons.length = 13 ∧ sons.Nodup ∧ Catalog.tamar ∉ sons ∧
    sons[5]? = some Catalog.elishua ∧ sons[10]? = some Catalog.«elishama-h0476h» ∧
    ∃ mother, father mother = Catalog.eliam ∧ sons.take 4 = byMother mother ∧ sister Catalog.tamar Catalog.solomon := by
  have h := t Catalog.solomon (by rw [all,m]; decide)
  dsimp only
  rw [all,m]
  exact ⟨rfl,by decide,by decide,rfl,rfl,Catalog.bathsheba,f,by rw [m]; rfl,h⟩

/-! 1Ch.3.10 1Ch.3.11 1Ch.3.12 1Ch.3.13 1Ch.3.14 | solomon rehoboam abijah asa jehoshaphat jehoram ahaziah joash amaziah uzziah jotham ahaz hezekiah manasseh-h4519h amon josiah | How many kings from Solomon to Josias?
The sixteen names make fifteen steps from Solomon to Josias. Azarias of this sequence is indexed under Ozias. -/
theorem sixteenKings (line : List Talmud.Person)
    (roll : line = [Catalog.solomon,Catalog.rehoboam,Catalog.abijah,Catalog.asa,Catalog.jehoshaphat,
       Catalog.jehoram,Catalog.ahaziah,Catalog.joash,Catalog.amaziah,Catalog.uzziah,
       Catalog.jotham,Catalog.ahaz,Catalog.hezekiah,Catalog.«manasseh-h4519h»,Catalog.amon,
       Catalog.josiah]) :
    line.length = kingsOfJuda.length ∧ line.length - 1 = 15 ∧ line.Nodup ∧
    line.head? = some Catalog.solomon ∧ line.getLast? = some Catalog.josiah ∧ line[9]? = some Catalog.uzziah := by
  rw [roll]
  decide

/-! 1Ch.3.15 1Ch.3.16 | josiah jehoahaz-h3059h jehoiakim zedekiah shallum-h7967j jehoiachin zedekiah-h6667i a-wife-of-josiah | Who were the sons of Josias?
Four names occur under Josias. The directory follows the identification of Johanan with Joachaz. The Sedecias under Joakim has a separate key. The maternal key for Sellum is an unnamed role in the index. -/
theorem josiasSons (under : Talmud.Person → List Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (j : under Catalog.josiah = [Catalog.«jehoahaz-h3059h»,Catalog.jehoiakim,Catalog.zedekiah,Catalog.«shallum-h7967j»])
    (k : under Catalog.jehoiakim = [Catalog.jehoiachin,Catalog.«zedekiah-h6667i»])
    (m : mother Catalog.«shallum-h7967j» = Catalog.«a-wife-of-josiah») :
    (under Catalog.josiah).length = 4 ∧ (under Catalog.josiah)[1]? = some Catalog.jehoiakim ∧
    Catalog.zedekiah ∉ under Catalog.jehoiakim ∧ Catalog.«zedekiah-h6667i» ∉ under Catalog.josiah ∧
    ∃ p ∈ under Catalog.josiah, mother p = Catalog.«a-wife-of-josiah» := by
  rw [j,k]
  exact ⟨rfl,rfl,by decide,by decide,Catalog.«shallum-h7967j»,by decide,m⟩

/-! 1Ch.3.17 1Ch.3.18 1Ch.3.19 1Ch.3.20 | jehoiachin assir-exile shealtiel malchiram pedaiah shenazzar jekamiah-h3359h hoshama nedabiah zerubbabel shimei-h8096j meshullam-h4918h hananiah-h2608l shelomith-h8019i hashubah ohel berechiah-h1296g hasadiah jushab-hesed | Whose son was Zorobabel?
Here Phadaia fathers Zorobabel and Semei. Counting Asir as a name gives eight entries under Jechonias. Reading it as a description of captivity leaves seven. Salomith is called a sister. -/
theorem jechonias (under : Talmud.Person → List Talmud.Person)
    (sister : Talmud.Person → Talmud.Person → Prop)
    (a : under Catalog.jehoiachin = [Catalog.«assir-exile»,Catalog.shealtiel,Catalog.malchiram,Catalog.pedaiah,
       Catalog.shenazzar,Catalog.«jekamiah-h3359h»,Catalog.hoshama,Catalog.nedabiah])
    (b : under Catalog.pedaiah = [Catalog.zerubbabel,Catalog.«shimei-h8096j»])
    (c : under Catalog.zerubbabel = [Catalog.«meshullam-h4918h»,Catalog.«hananiah-h2608l»,Catalog.«shelomith-h8019i»,
       Catalog.hashubah,Catalog.ohel,Catalog.«berechiah-h1296g»,Catalog.hasadiah,
       Catalog.«jushab-hesed»])
    (d : sister Catalog.«shelomith-h8019i» Catalog.«meshullam-h4918h» ∧ sister Catalog.«shelomith-h8019i» Catalog.«hananiah-h2608l») :
    (under Catalog.jehoiachin).length = 8 ∧ ((under Catalog.jehoiachin).erase Catalog.«assir-exile»).length = 7 ∧
    Catalog.pedaiah ∈ under Catalog.jehoiachin ∧ (under Catalog.pedaiah).head? = some Catalog.zerubbabel ∧
    ((under Catalog.zerubbabel).drop 3).length = 5 ∧
    ∀ p ∈ (under Catalog.zerubbabel).take 2, sister Catalog.«shelomith-h8019i» p := by
  rw [a,b,c]
  refine ⟨rfl,by decide,by decide,rfl,rfl,?_⟩
  simpa using d

/-! 1Ch.3.21 1Ch.3.22 1Ch.3.23 1Ch.3.24 | hananiah-h2608l pelatiah-h6410g jeshaiah-h3470b rephaiah arnan obadiah-h5662h shecaniah shemaiah-h8098b hattush-h2407g igal bariah neariah shaphat-h8202i elioenai hizkiah azrikam-h5840g hodaviah-h1938g eliashib-h0475g pelaiah-h6411b akkub-h6126g johanan-h3110i delaiah-h1806g anani | How many sons had Elioenai?
Seven names end the list. The preceding lists give three sons to Naaria, but only five names follow Semeia where the verse says six. -/
theorem elioenai (chain : List Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (roll : chain = [Catalog.«hananiah-h2608l»,Catalog.«pelatiah-h6410g»,Catalog.«jeshaiah-h3470b»,
       Catalog.rephaiah,Catalog.arnan,Catalog.«obadiah-h5662h»,Catalog.shecaniah,
       Catalog.«shemaiah-h8098b»])
    (s : sons Catalog.«shemaiah-h8098b» = [Catalog.«hattush-h2407g»,Catalog.igal,Catalog.bariah,Catalog.neariah,
       Catalog.«shaphat-h8202i»])
    (n : sons Catalog.neariah = [Catalog.elioenai,Catalog.hizkiah,Catalog.«azrikam-h5840g»])
    (e : sons Catalog.elioenai = [Catalog.«hodaviah-h1938g»,Catalog.«eliashib-h0475g»,Catalog.«pelaiah-h6411b»,
       Catalog.«akkub-h6126g»,Catalog.«johanan-h3110i»,Catalog.«delaiah-h1806g»,Catalog.anani]) :
    chain.getLast? = some Catalog.«shemaiah-h8098b» ∧ (sons Catalog.«shemaiah-h8098b»).length + 1 = 6 ∧
    Catalog.neariah ∈ sons Catalog.«shemaiah-h8098b» ∧ (sons Catalog.neariah).head? = some Catalog.elioenai ∧
    (sons Catalog.neariah).length = 3 ∧ (sons Catalog.elioenai).length = 7 ∧ (sons Catalog.elioenai).Nodup := by
  rw [roll,s,n,e]
  decide

/-! 1Ch.4.1 1Ch.4.2 1Ch.4.3 1Ch.4.4 1Ch.4.5 1Ch.4.6 1Ch.4.7 1Ch.4.8 | judah perez hezron caleb-h3612h hur shobal-h7732h jahath-h3189g haroeh ahumai lahad zorathites etam jezreel-h3157j ishma idbash hazzelelponi penuel ezer-h5829g gedor hushah ephrathah bethlehem tekoa ashhur helah naarah ahuzzam hepher-h2660g temeni haahashtari zereth izhar-h3328 ethnan koz anub zobebah aharhel harum | Who were the sons of Juda in this list?
Five names open the line of Juda, with Charmi under the Caleb key. The following groups include Raia’s family, the sister in the list of Etam and seven names under the two wives of Assur. -/
theorem judaFive (under : Talmud.Person → List Talmud.Person)
    (familyAt : Catalog.Entry → List Talmud.Person)
    (founder : Catalog.Entry → Talmud.Person)
    (father mother : Talmud.Person → Talmud.Person)
    (a : under Catalog.judah = [Catalog.perez,Catalog.hezron,Catalog.«caleb-h3612h»,Catalog.hur,Catalog.«shobal-h7732h»])
    (b : father Catalog.«jahath-h3189g» = Catalog.haroeh ∧ father Catalog.haroeh = Catalog.«shobal-h7732h»)
    (c : under Catalog.«jahath-h3189g» = [Catalog.ahumai,Catalog.lahad] ∧ familyAt Catalog.zorathites = under Catalog.«jahath-h3189g»)
    (d : familyAt Catalog.etam = [Catalog.«jezreel-h3157j»,Catalog.ishma,Catalog.idbash,Catalog.hazzelelponi])
    (e : under Catalog.hur = [Catalog.penuel,Catalog.«ezer-h5829g»] ∧ founder Catalog.gedor = Catalog.penuel ∧ father Catalog.hushah = Catalog.«ezer-h5829g»)
    (f : mother Catalog.hur = Catalog.ephrathah ∧ founder Catalog.bethlehem = Catalog.hur)
    (g : founder Catalog.tekoa = Catalog.ashhur ∧ under Catalog.ashhur = [Catalog.helah,Catalog.naarah])
    (h : under Catalog.naarah = [Catalog.ahuzzam,Catalog.«hepher-h2660g»,Catalog.temeni,Catalog.haahashtari])
    (i : under Catalog.helah = [Catalog.zereth,Catalog.«izhar-h3328»,Catalog.ethnan])
    (j : under Catalog.koz = [Catalog.anub,Catalog.zobebah,Catalog.aharhel] ∧ father Catalog.aharhel = Catalog.harum) :
    (under Catalog.judah).length = 5 ∧ father (father Catalog.«jahath-h3189g») ∈ under Catalog.judah ∧
    (familyAt Catalog.zorathites).length = 2 ∧ (familyAt Catalog.etam).getLast? = some Catalog.hazzelelponi ∧
    mother (founder Catalog.bethlehem) = Catalog.ephrathah ∧ under Catalog.hur = [founder Catalog.gedor, father Catalog.hushah] ∧
    under (founder Catalog.tekoa) = [Catalog.helah,Catalog.naarah] ∧ (under Catalog.naarah ++ under Catalog.helah).length = 7 ∧
    (under Catalog.koz).length = (under Catalog.helah).length ∧ father Catalog.aharhel ∉ under Catalog.koz := by
  rw [a,b.1,b.2,c.2,c.1,d,f.2,f.1,e.1,e.2.1,e.2.2,g.1,g.2,h,i,j.1,j.2]
  decide

/-! 1Ch.4.9 1Ch.4.10 | jabez israel | What did Jabes ask?
Jabes asks the God of Israel for blessing, a wider border, help and protection. In the model, granting the whole petition entails granting the request for a wider border even when each request is evaluated separately. -/
theorem jabes (asks receives : Talmud.Person → Talmud.Person → Nat → Prop)
    (requests : ∀ n < 4, asks Catalog.jabez Catalog.israel n)
    (grant : ∀ n, asks Catalog.jabez Catalog.israel n → receives Catalog.jabez Catalog.israel n) :
    receives Catalog.jabez Catalog.israel 1 ∧ ∀ n ∈ [0,1,2,3], receives Catalog.jabez Catalog.israel n := by
  refine ⟨grant 1 (requests 1 (by decide)), ?_⟩
  intro n hn
  apply grant
  apply requests
  simp at hn
  omega

/-! 1Ch.4.11 1Ch.4.12 1Ch.4.13 1Ch.4.14 1Ch.4.15 | shuhah chelub-h3620g mehir eshton beth-rapha paseah-h6454g tehinnah ir-nahash recah kenaz othniel seraiah-h8304j hathath meonothai ophrah-h6084i joab-h3097h ge-harashim caleb jephunneh iru elah-h0425j naam kenaz-h7073h | Why the Valley of artificers?
Joab, son of Saraia and grandson of Cenez, is named as father of the valley where the craftsmen lived. The other Cenez follows Ela in Caleb’s branch. -/
theorem artificers (children : Talmud.Person → List Talmud.Person)
    (father brother : Talmud.Person → Talmud.Person)
    (founder : Catalog.Entry → Talmud.Person)
    (artisans : Catalog.Entry → Prop)
    (district : Catalog.Entry → Catalog.Entry)
    (a : brother Catalog.shuhah = Catalog.«chelub-h3620g» ∧ father Catalog.mehir = Catalog.«chelub-h3620g» ∧ father Catalog.eshton = Catalog.mehir)
    (b : children Catalog.eshton = [Catalog.«beth-rapha»,Catalog.«paseah-h6454g»,Catalog.tehinnah] ∧ founder Catalog.«ir-nahash» = Catalog.tehinnah ∧ district Catalog.«ir-nahash» = Catalog.recah)
    (c : children Catalog.kenaz = [Catalog.othniel,Catalog.«seraiah-h8304j»])
    (d : children Catalog.othniel = [Catalog.hathath,Catalog.meonothai] ∧ father Catalog.«ophrah-h6084i» = Catalog.meonothai)
    (e : father Catalog.«joab-h3097h» = Catalog.«seraiah-h8304j» ∧ founder Catalog.«ge-harashim» = Catalog.«joab-h3097h» ∧ artisans Catalog.«ge-harashim»)
    (f : father Catalog.caleb = Catalog.jephunneh ∧ children Catalog.caleb = [Catalog.iru,Catalog.«elah-h0425j»,Catalog.naam] ∧ father Catalog.«kenaz-h7073h» = Catalog.«elah-h0425j») :
    father (father Catalog.eshton) = brother Catalog.shuhah ∧ founder Catalog.«ir-nahash» ∈ children Catalog.eshton ∧
    district Catalog.«ir-nahash» ≠ Catalog.«ge-harashim» ∧ father Catalog.«ophrah-h6084i» ∈ children Catalog.othniel ∧
    father (founder Catalog.«ge-harashim») ∈ children Catalog.kenaz ∧ artisans Catalog.«ge-harashim» ∧
    father Catalog.«kenaz-h7073h» ∈ children Catalog.caleb ∧ father Catalog.caleb ≠ Catalog.kenaz ∧ Catalog.kenaz ≠ Catalog.«kenaz-h7073h» := by
  rw [a.2.2,a.2.1,a.1,b.2.1,b.1,b.2.2,d.2,d.1,e.2.1,e.1,c,f.2.2,f.2.1,f.1]
  exact ⟨rfl,by decide,by decide,by decide,by decide,e.2.2,by decide⟩

/-! 1Ch.4.16 1Ch.4.17 1Ch.4.18 1Ch.4.19 1Ch.4.20 | jehallelel ziph-h2128j ziphah tiria asarel ezrah jether-h3500j mered epher-h6081h jalon miriam-h4813h shammai-h8060i ishbah eshtemoa jehudijah jered heber-h2268i jekuthiel gedor soco zanoah bithiah pharaoh-h6547m hodiah-h1940g father-of-hodiah naham keilah garmites maacah shimon amnon-h0550h rinnah ben-hanan tilon ishi-h3469h zoheth ben-zoheth | Whose daughter was Bethia?
Bethia is called the daughter of Pharao and wife of Mered. Three names under Judaia have notices about Gedor, Socho and Zanoe. The surrounding lists are kept separate. -/
theorem bethia (roll : Talmud.Person → List Talmud.Person)
    (father spouse : Talmud.Person → Talmud.Person)
    (place : Talmud.Person → Catalog.Entry)
    (notices : Talmud.Person → List Catalog.Entry)
    (a : roll Catalog.jehallelel = [Catalog.«ziph-h2128j»,Catalog.ziphah,Catalog.tiria,Catalog.asarel])
    (b : roll Catalog.ezrah = [Catalog.«jether-h3500j»,Catalog.mered,Catalog.«epher-h6081h»,Catalog.jalon])
    (c : roll Catalog.mered = [Catalog.«miriam-h4813h»,Catalog.«shammai-h8060i»,Catalog.ishbah] ∧ place Catalog.ishbah = Catalog.eshtemoa)
    (d : roll Catalog.jehudijah = [Catalog.jered,Catalog.«heber-h2268i»,Catalog.jekuthiel] ∧ place Catalog.jered = Catalog.gedor ∧ father Catalog.soco = Catalog.«heber-h2268i» ∧ place Catalog.jekuthiel = Catalog.zanoah)
    (e : father Catalog.bithiah = Catalog.«pharaoh-h6547m» ∧ spouse Catalog.mered = Catalog.bithiah)
    (f : father Catalog.«hodiah-h1940g» = Catalog.«father-of-hodiah» ∧ father Catalog.naham = Catalog.«father-of-hodiah»)
    (g : notices Catalog.«hodiah-h1940g» = [Catalog.keilah,Catalog.garmites,Catalog.eshtemoa,Catalog.maacah])
    (h : roll Catalog.shimon = [Catalog.«amnon-h0550h»,Catalog.rinnah,Catalog.«ben-hanan»,Catalog.tilon] ∧ roll Catalog.«ishi-h3469h» = [Catalog.zoheth,Catalog.«ben-zoheth»]) :
    (roll Catalog.jehallelel).length = (roll Catalog.ezrah).length ∧
    (∃ p ∈ roll Catalog.ezrah, father (spouse p) = Catalog.«pharaoh-h6547m») ∧
    (roll Catalog.mered).length = (roll Catalog.jehudijah).length ∧ father Catalog.soco ∈ roll Catalog.jehudijah ∧
    place Catalog.jered ≠ place Catalog.jekuthiel ∧ father Catalog.«hodiah-h1940g» = father Catalog.naham ∧
    place Catalog.ishbah ∈ notices Catalog.«hodiah-h1940g» ∧ (roll Catalog.shimon).length = 2 * (roll Catalog.«ishi-h3469h»).length := by
  rw [a,b,c.1,c.2,d.1,d.2.1,d.2.2.1,d.2.2.2,f.1,f.2,g,h.1,h.2]
  exact ⟨rfl,⟨Catalog.mered,by decide,by rw [e.2,e.1]⟩,by decide⟩

/-! 1Ch.4.21 1Ch.4.22 1Ch.4.23 | shelah-h7956 judah er-h6147h laadah lecah mareshah-h4762h beth-ashbea moab jokim achzib joash-h3101k saraph bethlehem netaim gederah | Who were the potters?
The last two settlements of the workers are rendered Plantations and Hedges. Keep them separate from the house of the linen workers. The intermediate notices use the Hebrew keys behind Douay’s descriptive phrases. -/
theorem potters (father : Talmud.Person → Talmud.Person)
    (workshops : Talmud.Person → List Catalog.Entry)
    (princes : Catalog.Entry → List (Sum Talmud.Person Catalog.Entry))
    (returned : Catalog.Entry → Catalog.Entry)
    (potters : List Catalog.Entry)
    (a : father Catalog.«shelah-h7956» = Catalog.judah ∧ father Catalog.«er-h6147h» = Catalog.«shelah-h7956» ∧ father Catalog.laadah = Catalog.«shelah-h7956»)
    (b : father Catalog.lecah = Catalog.«er-h6147h» ∧ father Catalog.«mareshah-h4762h» = Catalog.laadah)
    (c : workshops Catalog.«shelah-h7956» = [Catalog.«beth-ashbea»])
    (d : princes Catalog.moab = [.inl Catalog.jokim,.inr Catalog.achzib,.inl Catalog.«joash-h3101k»,.inl Catalog.saraph] ∧ returned Catalog.moab = Catalog.bethlehem)
    (e : potters = [Catalog.netaim,Catalog.gederah]) :
    father (father Catalog.lecah) = father (father Catalog.«mareshah-h4762h») ∧
    father (father (father Catalog.lecah)) = Catalog.judah ∧ (princes Catalog.moab).length = 4 ∧
    potters.length = 2 ∧ returned Catalog.moab ∉ potters ∧ Catalog.«beth-ashbea» ∈ workshops Catalog.«shelah-h7956» ∧ Catalog.«beth-ashbea» ∉ potters := by
  rw [b.1,b.2,a.2.1,a.2.2,a.1,d.1,d.2,e,c]
  decide

/-! 1Ch.4.24 1Ch.4.25 1Ch.4.26 1Ch.4.27 | simeon jemuel jamin jachin zerah-h2226l shaul-h7586h shallum-h7967k mibsam-h4017h mishma hammuel zaccur-h2139h shimei-h8096k judah | Did Simeon multiply like Juda?
The five names under Simeon lead to a line through Saul and Masma to Semei. His sixteen sons and six daughters give twenty-two children. Even the whole kindred is described as smaller than Juda’s. -/
theorem semei (names : Talmud.Person → List Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (sons daughters total : Talmud.Person → Nat)
    (roll : names Catalog.simeon = [Catalog.jemuel,Catalog.jamin,Catalog.jachin,Catalog.«zerah-h2226l»,Catalog.«shaul-h7586h»])
    (desc : line Catalog.«shaul-h7586h» = [Catalog.«shallum-h7967k»,Catalog.«mibsam-h4017h»,Catalog.mishma,Catalog.hammuel,
       Catalog.«zaccur-h2139h»,Catalog.«shimei-h8096k»])
    (a : sons Catalog.«shimei-h8096k» = 16)
    (b : daughters Catalog.«shimei-h8096k» = 6)
    (c : sons Catalog.«shimei-h8096k» + daughters Catalog.«shimei-h8096k» ≤ total Catalog.simeon)
    (d : total Catalog.simeon < total Catalog.judah) :
    (names Catalog.simeon).getLast? = some Catalog.«shaul-h7586h» ∧ (line Catalog.«shaul-h7586h»).getLast? = some Catalog.«shimei-h8096k» ∧
    sons Catalog.«shimei-h8096k» + daughters Catalog.«shimei-h8096k» = 22 ∧ 22 < total Catalog.judah := by
  rw [roll,desc]
  exact ⟨rfl,rfl,by omega⟩

/-! 1Ch.4.28 1Ch.4.29 1Ch.4.30 1Ch.4.31 1Ch.4.32 1Ch.4.33 | david beersheba moladah hazar-shual bilhah-h1090b ezem tolad bethel-h1008h hormah ziklag madmannah hazar-susim beth-biri sharuhen etam ain rimmon-h7417i tochen ashan baalath-beer | Where did Simeon dwell?
Thirteen cities precede the notice of David. The five additional towns make eighteen separate entries. Baal marks the outer reach of the villages. -/
theorem fiveCities (before : Talmud.Person → List Catalog.Entry)
    (towns : List Catalog.Entry)
    (limit : Catalog.Entry)
    (a : before Catalog.david = [Catalog.beersheba,Catalog.moladah,Catalog.«hazar-shual»,Catalog.«bilhah-h1090b»,
       Catalog.ezem,Catalog.tolad,Catalog.«bethel-h1008h»,Catalog.hormah,Catalog.ziklag,
       Catalog.madmannah,Catalog.«hazar-susim»,Catalog.«beth-biri»,Catalog.sharuhen])
    (b : towns = [Catalog.etam,Catalog.ain,Catalog.«rimmon-h7417i»,Catalog.tochen,Catalog.ashan])
    (c : limit = Catalog.«baalath-beer») :
    (before Catalog.david).length = 13 ∧ towns.length = 5 ∧ (before Catalog.david ++ towns).length = 18 ∧
    (before Catalog.david ++ towns).Nodup ∧ limit ∉ before Catalog.david ++ towns := by
  rw [a,b,c]
  decide

/-! 1Ch.4.34 1Ch.4.35 1Ch.4.36 1Ch.4.37 1Ch.4.38 1Ch.4.39 1Ch.4.40 1Ch.4.41 | meshobab jamlech joshah joel-h3100h jehu-h3058j elioenai-h0454h jaakobah jeshohaiah asaiah-h6222h adiel-h5717g jesimiel benaiah-h1141i ziza amaziah-h0558h joshibiah seraiah-h8304k asiel shiphi allon jedaiah-h3042g shimri-h8113g shemaiah-h8098c gedor-h1446h ham judah hezekiah meunites | What did the princes of Simeon find at Gador?
The register names thirteen leaders when their ancestors are counted separately. They seek pasture at Gador, where descendants of Cham had lived. The settlement is dated to Ezechias of Juda. -/
theorem pastures (leaders : List Talmud.Person)
    (ancestors : Talmud.Person → List Talmud.Person)
    (earlier king : Catalog.Entry → Talmud.Person)
    (rules : Talmud.Person → Talmud.Person)
    (pasture : Catalog.Entry → Prop)
    (displaced : Catalog.Entry → Catalog.Entry)
    (list : leaders = [Catalog.meshobab,Catalog.jamlech,Catalog.joshah,Catalog.«joel-h3100h»,
       Catalog.«jehu-h3058j»,Catalog.«elioenai-h0454h»,Catalog.jaakobah,Catalog.jeshohaiah,
       Catalog.«asaiah-h6222h»,Catalog.«adiel-h5717g»,Catalog.jesimiel,Catalog.«benaiah-h1141i»,
       Catalog.ziza])
    (a : ancestors Catalog.joshah = [Catalog.«amaziah-h0558h»])
    (b : ancestors Catalog.«jehu-h3058j» = [Catalog.joshibiah,Catalog.«seraiah-h8304k»,Catalog.asiel])
    (c : ancestors Catalog.ziza = [Catalog.shiphi,Catalog.allon,Catalog.«jedaiah-h3042g»,Catalog.«shimri-h8113g»,
       Catalog.«shemaiah-h8098c»])
    (d : earlier Catalog.«gedor-h1446h» = Catalog.ham ∧ pasture Catalog.«gedor-h1446h»)
    (e : rules Catalog.judah = Catalog.hezekiah ∧ king Catalog.«gedor-h1446h» = Catalog.hezekiah)
    (f : displaced Catalog.«gedor-h1446h» = Catalog.meunites) :
    let fathers := ancestors Catalog.joshah ++ ancestors Catalog.«jehu-h3058j» ++ ancestors Catalog.ziza
    leaders.length = 13 ∧ fathers.length = 9 ∧ (leaders ++ fathers).Nodup ∧
    earlier Catalog.«gedor-h1446h» ≠ king Catalog.«gedor-h1446h» ∧ king Catalog.«gedor-h1446h» = rules Catalog.judah ∧
    ∃ place, pasture place ∧ displaced place = Catalog.meunites := by
  rw [a,b,c,list,d.1,e.1,e.2]
  exact ⟨rfl,rfl,by decide,by decide,rfl,Catalog.«gedor-h1446h»,d.2,f⟩

/-! 1Ch.4.42 1Ch.4.43 | simeon seir-mount ishi-h3469i pelatiah-h6410h neariah-h5294h rephaiah-h7509h uzziel-h5816h amalek | How many went to mount Seir?
Five hundred of Simeon go to Seir under four sons of Jesi. Under an equal division each would command 125. The text supplies the total and the names, leaving the division open. -/
theorem fiveHundred (party : Talmud.Person → Catalog.Entry → Nat)
    (leaders : Talmud.Person → List Talmud.Person)
    (remnant : Catalog.Entry → Catalog.Entry)
    (a : party Catalog.simeon Catalog.«seir-mount» = 500)
    (b : leaders Catalog.«ishi-h3469i» = [Catalog.«pelatiah-h6410h»,Catalog.«neariah-h5294h»,Catalog.«rephaiah-h7509h»,
       Catalog.«uzziel-h5816h»])
    (c : remnant Catalog.«seir-mount» = Catalog.amalek) :
    (leaders Catalog.«ishi-h3469i»).length = 4 ∧ (leaders Catalog.«ishi-h3469i»).Nodup ∧
    party Catalog.simeon Catalog.«seir-mount» = 125 * (leaders Catalog.«ishi-h3469i»).length ∧ remnant Catalog.«seir-mount» ≠ Catalog.«seir-mount» := by
  rw [a,b,c]
  decide

/-! 1Ch.5.1 1Ch.5.2 | israel reuben joseph judah | Why was Ruben not counted firstborn?
Ruben is Israel’s firstborn by birth. The birthright goes to Joseph’s line and the princes come from Juda. The three roles therefore have different keys. -/
theorem birthright (first right rulers : Talmud.Person → Talmud.Person)
    (a : first Catalog.israel = Catalog.reuben)
    (b : right Catalog.israel = Catalog.joseph)
    (c : rulers Catalog.israel = Catalog.judah) :
    [first Catalog.israel,right Catalog.israel,rulers Catalog.israel].Nodup := by
  rw [a,b,c]
  decide

/-! 1Ch.5.3 1Ch.5.4 1Ch.5.5 1Ch.5.6 1Ch.5.7 1Ch.5.8 1Ch.5.9 1Ch.5.10 | israel reuben hanoch pallu hezron-h2696g carmi joel-h3100i shemaiah-h8098d gog-h1463g shimei-h8096l micah-h4318i reaiah-h7211g baal-h1168g beerah tiglath-pileser assyria tribe-reuben jeiel-h3273g zechariah-h2148d joel-h3100j shema-h8087h azaz bela-h1106h aroer-h6177g nebo baal-meon euphrates saul gilead hagrites | Who was carried away of Ruben?
Beera ends the line beginning with Joel and is the prince taken by the king of Assyria. Bala’s branch gives another Joel and traces the reach of the settlements eastward to the Euphrates. -/
theorem ruben (sons : Talmud.Person → List Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (captive : Talmud.Person → Talmud.Person → Prop)
    (princes : Catalog.Entry → List Talmud.Person)
    (reach : Talmud.Person → List Catalog.Entry)
    (foes : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (first : Talmud.Person → Talmud.Person)
    (a : first Catalog.israel = Catalog.reuben ∧ sons Catalog.reuben = [Catalog.hanoch,Catalog.pallu,Catalog.«hezron-h2696g»,Catalog.carmi])
    (b : line Catalog.«joel-h3100i» = [Catalog.«shemaiah-h8098d»,Catalog.«gog-h1463g»,Catalog.«shimei-h8096l»,Catalog.«micah-h4318i»,
       Catalog.«reaiah-h7211g»,Catalog.«baal-h1168g»,Catalog.beerah])
    (c : captive Catalog.«tiglath-pileser» Catalog.beerah ∧ king Catalog.assyria = Catalog.«tiglath-pileser»)
    (d : princes Catalog.«tribe-reuben» = [Catalog.beerah,Catalog.«jeiel-h3273g»,Catalog.«zechariah-h2148d»])
    (e : line Catalog.«joel-h3100j» = [Catalog.«shema-h8087h»,Catalog.azaz,Catalog.«bela-h1106h»])
    (f : reach Catalog.«bela-h1106h» = [Catalog.«aroer-h6177g»,Catalog.nebo,Catalog.«baal-meon»,Catalog.euphrates])
    (g : foes Catalog.saul Catalog.gilead = Catalog.hagrites) :
    (sons (first Catalog.israel)).length = 4 ∧ (line Catalog.«joel-h3100i»).getLast? = some Catalog.beerah ∧
    Catalog.beerah ∈ princes Catalog.«tribe-reuben» ∧ captive (king Catalog.assyria) Catalog.beerah ∧
    (line Catalog.«joel-h3100j»).getLast? = some Catalog.«bela-h1106h» ∧ Catalog.beerah ∉ line Catalog.«joel-h3100j» ∧
    (reach Catalog.«bela-h1106h»).getLast? = some Catalog.euphrates ∧ foes Catalog.saul Catalog.gilead ∉ reach Catalog.«bela-h1106h» := by
  rw [a.1,a.2,b,c.2,d,e,f,g]
  exact ⟨rfl,rfl,by decide,c.1,by decide⟩

/-! 1Ch.5.11 1Ch.5.12 1Ch.5.13 1Ch.5.14 1Ch.5.15 1Ch.5.16 1Ch.5.17 | gad bashan salecah gilead sharon-h8289h joel-h3100k shapham janai shaphat-h8202j abihail-h0032i michael-h4317h meshullam-h4918i sheba-h7652g jorai jacan zia eber-h5677h huri jaroah gilead-h1568j michael-h4317i jeshishai jahdo buz ahi abdiel guni-h1476h judah jotham israel jeroboam-h3379h | When were Gad numbered?
The register names Joathan in Juda and Jeroboam in Israel. The seven brethren under Abihail include a Michael distinct from the Michael higher up his family line. The Hebrew key Ahi stands at the notice about Abdiel. -/
theorem gadNumbered (range : Talmud.Person → List Catalog.Entry)
    (chiefs : Catalog.Entry → List Talmud.Person)
    (sons ancestors : Talmud.Person → List Talmud.Person)
    (king : Talmud.Person → Talmud.Person)
    (dated : Talmud.Person → List Talmud.Person)
    (a : range Catalog.gad = [Catalog.bashan,Catalog.salecah,Catalog.gilead,Catalog.«sharon-h8289h»])
    (b : chiefs Catalog.bashan = [Catalog.«joel-h3100k»,Catalog.shapham,Catalog.janai,Catalog.«shaphat-h8202j»])
    (c : sons Catalog.«abihail-h0032i» = [Catalog.«michael-h4317h»,Catalog.«meshullam-h4918i»,Catalog.«sheba-h7652g»,Catalog.jorai,
       Catalog.jacan,Catalog.zia,Catalog.«eber-h5677h»])
    (d : ancestors Catalog.«abihail-h0032i» = [Catalog.huri,Catalog.jaroah,Catalog.«gilead-h1568j»,Catalog.«michael-h4317i»,
       Catalog.jeshishai,Catalog.jahdo,Catalog.buz])
    (e : ancestors Catalog.ahi = [Catalog.abdiel,Catalog.«guni-h1476h»])
    (f : king Catalog.judah = Catalog.jotham ∧ king Catalog.israel = Catalog.«jeroboam-h3379h»)
    (g : dated Catalog.gad = [Catalog.jotham,Catalog.«jeroboam-h3379h»]) :
    dated Catalog.gad = [king Catalog.judah,king Catalog.israel] ∧ Catalog.bashan ∈ range Catalog.gad ∧
    (chiefs Catalog.bashan).take 2 = [Catalog.«joel-h3100k»,Catalog.shapham] ∧ (sons Catalog.«abihail-h0032i»).length = 7 ∧
    (sons Catalog.«abihail-h0032i» ++ ancestors Catalog.«abihail-h0032i»).Nodup ∧
    (ancestors Catalog.«abihail-h0032i»).length = (ancestors Catalog.ahi).length + 5 := by
  rw [g,f.1,f.2,a,b,c,d,e]
  decide

/-! 1Ch.5.18 1Ch.5.19 1Ch.5.20 1Ch.5.21 1Ch.5.22 | reuben gad manasseh tribe-manasseh hagrites itureans-people naphish-people nodab | How many fighting men, and what spoil?
The three contingents supply 44,760 fighters. The inventory lists 302,000 animals in three groups. The 100,000 people taken are counted separately. The four communities are named together without deciding how to construe the help in verse 20. -/
theorem spoil (fighters : List Talmud.Person → Nat)
    (half : Talmud.Person → Catalog.Entry)
    (communities : List Catalog.Entry)
    (camels sheep asses captives : Nat)
    (men : fighters [Catalog.reuben,Catalog.gad,Catalog.manasseh] = 44000 + 700 + 60)
    (m : half Catalog.manasseh = Catalog.«tribe-manasseh»)
    (others : communities = [Catalog.hagrites,Catalog.«itureans-people»,Catalog.«naphish-people»,Catalog.nodab])
    (a : camels = 50000)
    (b : sheep = 250000)
    (c : asses = 2000)
    (d : captives = 100000) :
    fighters [Catalog.reuben,Catalog.gad,Catalog.manasseh] = 44760 ∧ communities.length = 4 ∧ half Catalog.manasseh ∉ communities ∧
    camels + sheep + asses = 302000 ∧ sheep = 5 * camels ∧ captives = 2 * camels ∧
    fighters [Catalog.reuben,Catalog.gad,Catalog.manasseh] < captives := by
  rw [men,m,others,a,b,c,d]
  decide

/-! 1Ch.5.23 1Ch.5.24 1Ch.5.25 1Ch.5.26 | tribe-manasseh bashan hermon-mount epher-h6081i ishi-h3469j eliel-h0447g azriel-h5837g jeremiah-h3414h hodaviah-h1938h jahdiel assyria tiglath-pileser reuben gad manasseh halah habor hara gozan israel | Why were the two and a half tribes carried away?
After the seven chiefs of the half tribe the account describes a breach of allegiance and the removal of Ruben, Gad and half Manasses. The fourth destination is the river of Gozan. -/
theorem carried (limits : Catalog.Entry → List Catalog.Entry)
    (chiefs : Catalog.Entry → List Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (removed : Talmud.Person → List Talmud.Person)
    (route : Talmud.Person → List Catalog.Entry)
    (forsook exile : Talmud.Person → Prop)
    (a : limits Catalog.«tribe-manasseh» = [Catalog.bashan,Catalog.«hermon-mount»])
    (b : chiefs Catalog.«tribe-manasseh» = [Catalog.«epher-h6081i»,Catalog.«ishi-h3469j»,Catalog.«eliel-h0447g»,Catalog.«azriel-h5837g»,
       Catalog.«jeremiah-h3414h»,Catalog.«hodaviah-h1938h»,Catalog.jahdiel])
    (c : king Catalog.assyria = Catalog.«tiglath-pileser»)
    (d : removed Catalog.«tiglath-pileser» = [Catalog.reuben,Catalog.gad,Catalog.manasseh])
    (e : route Catalog.«tiglath-pileser» = [Catalog.halah,Catalog.habor,Catalog.hara,Catalog.gozan])
    (f : forsook Catalog.israel)
    (g : forsook Catalog.israel → exile Catalog.israel) :
    exile Catalog.israel ∧ (chiefs Catalog.«tribe-manasseh»).length = 7 ∧ (removed (king Catalog.assyria)).length = 3 ∧
    Catalog.manasseh ∈ removed (king Catalog.assyria) ∧ (route (king Catalog.assyria)).getLast? = some Catalog.gozan ∧
    (limits Catalog.«tribe-manasseh» ++ route (king Catalog.assyria)).Nodup := by
  rw [b,c,d,e,a]
  exact ⟨g f,by decide⟩

/-! 1Ch.6.1 1Ch.6.2 1Ch.6.3 | levi gershon kohath merari amram izhar hebron-h2275b uzziel aaron moses miriam nadab abihu eleazar ithamar | Who were the children of Amram?
Aaron, Moses and Mary are the three children listed under Amram. The four sons under Aaron form the next branch after Levi, Caath and Amram. -/
theorem amram (children : Talmud.Person → List Talmud.Person)
    (a : children Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (b : children Catalog.kohath = [Catalog.amram,Catalog.izhar,Catalog.«hebron-h2275b»,Catalog.uzziel])
    (c : children Catalog.amram = [Catalog.aaron,Catalog.moses,Catalog.miriam])
    (d : children Catalog.aaron = [Catalog.nadab,Catalog.abihu,Catalog.eleazar,Catalog.ithamar]) :
    Catalog.kohath ∈ children Catalog.levi ∧ Catalog.amram ∈ children Catalog.kohath ∧ (children Catalog.amram).length = 3 ∧
    (children Catalog.amram).head? = some Catalog.aaron ∧ (children Catalog.aaron).length = 4 ∧
    (children Catalog.amram ++ children Catalog.aaron).Nodup := by
  rw [a,b,c,d]
  decide

/-! 1Ch.6.4 1Ch.6.5 1Ch.6.6 1Ch.6.7 1Ch.6.8 1Ch.6.9 1Ch.6.10 1Ch.6.11 1Ch.6.12 1Ch.6.13 1Ch.6.14 1Ch.6.15 | eleazar phinehas abishua bukki uzzi zerahiah meraioth amariah-h0568g ahitub-h0285h zadok ahimaaz azariah-h5838g johanan-h3110j azariah-h5838k amariah-h0568h ahitub-h0285i zadok-h6659i shallum hilkiah azariah-h5838l seraiah jehozadak jerusalem solomon judah nebuchadnezzar | How many names run from Eleazar to Josedec?
The twenty-two names include three distinct entries called Azarias. The middle one serves at the house built by Solomon. Josedec ends the register at the removal of Juda and Jerusalem. -/
theorem priests (roll : List Talmud.Person)
    (builder officiant : Catalog.Entry → Talmud.Person)
    (exiledBy : Talmud.Person → Catalog.Entry → Talmud.Person → Talmud.Person)
    (chain : roll = [Catalog.eleazar,Catalog.phinehas,Catalog.abishua,Catalog.bukki,Catalog.uzzi,
       Catalog.zerahiah,Catalog.meraioth,Catalog.«amariah-h0568g»,Catalog.«ahitub-h0285h»,
       Catalog.zadok,Catalog.ahimaaz,Catalog.«azariah-h5838g»,Catalog.«johanan-h3110j»,
       Catalog.«azariah-h5838k»,Catalog.«amariah-h0568h»,Catalog.«ahitub-h0285i»,
       Catalog.«zadok-h6659i»,Catalog.shallum,Catalog.hilkiah,Catalog.«azariah-h5838l»,
       Catalog.seraiah,Catalog.jehozadak])
    (temple : builder Catalog.jerusalem = Catalog.solomon ∧ officiant Catalog.jerusalem = Catalog.«azariah-h5838k»)
    (endOfLine : exiledBy Catalog.judah Catalog.jerusalem Catalog.nebuchadnezzar = Catalog.jehozadak) :
    roll.length = highPriests.length ∧ roll.length = 22 ∧ roll.Nodup ∧
    roll[13]? = some (officiant Catalog.jerusalem) ∧ builder Catalog.jerusalem ≠ officiant Catalog.jerusalem ∧
    roll.getLast? = some (exiledBy Catalog.judah Catalog.jerusalem Catalog.nebuchadnezzar) := by
  rw [chain,temple.1,temple.2,endOfLine]
  decide

/-! 1Ch.6.16 1Ch.6.17 1Ch.6.18 1Ch.6.19 1Ch.6.20 1Ch.6.21 1Ch.6.22 1Ch.6.23 1Ch.6.24 1Ch.6.25 1Ch.6.26 1Ch.6.27 1Ch.6.28 1Ch.6.29 1Ch.6.30 | levi gershon kohath merari libni shimei-h8096g amram izhar hebron-h2275b uzziel mahli mushi jehiel zimmah joah-h3098h iddo-h5714h zerah-h2226j jeatherai korah assir-h0617g elkanah-h0511g ebiasaph assir tahath uriel-h0222g uzziah-h5818h shaul-h7586j elkanah-h0511i amasai ahimoth elkanah-h0511j zuph tohu elihu-h0453g jeroham elkanah samuel joel abijah-h0029g libni-h3845h shimei-h8096m uzzah-h5798b shimea haggiah asaiah-h6222i | Who were the three sons of Levi?
Gerson, Caath and Merari lead groups of two, four and two. The later sequences name two Asirs and return to Samuel’s sons. Vasseni here is indexed with Joel in the line of Hemam. -/
theorem levi (sons lines : Talmud.Person → List Talmud.Person)
    (groups : sons Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (g : sons Catalog.gershon = [Catalog.libni,Catalog.«shimei-h8096g»])
    (c : sons Catalog.kohath = [Catalog.amram,Catalog.izhar,Catalog.«hebron-h2275b»,Catalog.uzziel])
    (m : sons Catalog.merari = [Catalog.mahli,Catalog.mushi])
    (one : lines Catalog.gershon = [Catalog.libni,Catalog.jehiel,Catalog.zimmah,Catalog.«joah-h3098h»,Catalog.«iddo-h5714h»,
       Catalog.«zerah-h2226j»,Catalog.jeatherai])
    (two : lines Catalog.kohath = [Catalog.izhar,Catalog.korah,Catalog.«assir-h0617g»,Catalog.«elkanah-h0511g»,
       Catalog.ebiasaph,Catalog.assir,Catalog.tahath,Catalog.«uriel-h0222g»,
       Catalog.«uzziah-h5818h»,Catalog.«shaul-h7586j»])
    (more : lines Catalog.«elkanah-h0511i» = [Catalog.amasai,Catalog.ahimoth,Catalog.«elkanah-h0511j»,Catalog.zuph,Catalog.tohu,
       Catalog.«elihu-h0453g»,Catalog.jeroham,Catalog.elkanah])
    (family : sons Catalog.samuel = [Catalog.joel,Catalog.«abijah-h0029g»])
    (three : lines Catalog.merari = [Catalog.mahli,Catalog.«libni-h3845h»,Catalog.«shimei-h8096m»,Catalog.«uzzah-h5798b»,
       Catalog.shimea,Catalog.haggiah,Catalog.«asaiah-h6222i»]) :
    (sons Catalog.levi).length = 3 ∧ ((sons Catalog.gershon ++ sons Catalog.kohath) ++ sons Catalog.merari).length = 8 ∧
    (lines Catalog.gershon).length = (lines Catalog.merari).length ∧ (lines Catalog.kohath).Nodup ∧
    (lines Catalog.kohath)[2]? = some Catalog.«assir-h0617g» ∧ (lines Catalog.kohath)[5]? = some Catalog.assir ∧
    (lines Catalog.«elkanah-h0511i»).getLast? = some Catalog.elkanah ∧ (sons Catalog.samuel).head? = some Catalog.joel := by
  rw [groups,g,c,m,one,two,more,family,three]
  decide

/-! 1Ch.6.31 1Ch.6.32 1Ch.6.33 1Ch.6.34 1Ch.6.35 1Ch.6.36 1Ch.6.37 1Ch.6.38 | david solomon jerusalem heman joel samuel elkanah jeroham elihu-h0453g tohu zuph elkanah-h0511j ahimoth amasai elkanah-h0511i shaul-h7586j uzziah-h5818h uriel-h0222g tahath assir ebiasaph korah izhar kohath levi israel | How far back does Heman’s line reach?
Hemam’s line reaches Israel in twenty-two steps. It begins with the singer, Joel and Samuel, and ends with Caath, Levi and Israel. David’s appointment precedes Solomon’s building in Jerusalem. -/
theorem heman (line : List Talmud.Person)
    (began : Talmud.Person → Nat)
    (built : Talmud.Person → Catalog.Entry → Nat)
    (time : began Catalog.david < built Catalog.solomon Catalog.jerusalem)
    (l : line = [Catalog.heman,Catalog.joel,Catalog.samuel,Catalog.elkanah,Catalog.jeroham,
       Catalog.«elihu-h0453g»,Catalog.tohu,Catalog.zuph,Catalog.«elkanah-h0511j»,Catalog.ahimoth,
       Catalog.amasai,Catalog.«elkanah-h0511i»,Catalog.«shaul-h7586j»,Catalog.«uzziah-h5818h»,
       Catalog.«uriel-h0222g»,Catalog.tahath,Catalog.assir,Catalog.ebiasaph,Catalog.korah,
       Catalog.izhar,Catalog.kohath,Catalog.levi,Catalog.israel]) :
    line.length = hemanLine.length ∧ line.length - 1 = 22 ∧ line.Nodup ∧
    line.take 3 = [Catalog.heman,Catalog.joel,Catalog.samuel] ∧ line.drop 20 = [Catalog.kohath,Catalog.levi,Catalog.israel] ∧
    0 < built Catalog.solomon Catalog.jerusalem - began Catalog.david := by
  rw [l]
  exact ⟨rfl,rfl,by decide,rfl,rfl,by omega⟩

/-! 1Ch.6.39 1Ch.6.40 1Ch.6.41 1Ch.6.42 1Ch.6.43 | heman asaph berechiah shimea-h8092h michael-h4317j baaseiah malchijah-h4441g jeatherai zerah-h2226j iddo-h5714h joah-h3098h zimmah shimei-h8096v jehiel gershon levi | Who stood at Heman’s right hand?
Asaph is on Hemam’s right. Reading back through Barachias and Gerson gives fifteen names through Levi. -/
theorem asaph (right : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (r : right Catalog.heman = Catalog.asaph)
    (l : line Catalog.asaph = [Catalog.asaph,Catalog.berechiah,Catalog.«shimea-h8092h»,Catalog.«michael-h4317j»,
       Catalog.baaseiah,Catalog.«malchijah-h4441g»,Catalog.jeatherai,Catalog.«zerah-h2226j»,
       Catalog.«iddo-h5714h»,Catalog.«joah-h3098h»,Catalog.zimmah,Catalog.«shimei-h8096v»,
       Catalog.jehiel,Catalog.gershon,Catalog.levi]) :
    (line (right Catalog.heman)).length = 15 ∧ (line (right Catalog.heman)).drop 13 = [Catalog.gershon,Catalog.levi] ∧
    (line (right Catalog.heman)).take 2 = [Catalog.asaph,Catalog.berechiah] ∧ (line Catalog.asaph).Nodup := by
  rw [r,l]
  decide

/-! 1Ch.6.44 1Ch.6.45 1Ch.6.46 1Ch.6.47 1Ch.6.48 | heman jeduthun kishi abdi malluch-h4409g hashabiah-h2811g amaziah-h0558i hilkiah-h2518i amzi bani-h1137h shemer mahli-h4249h mushi merari levi | Who stood on the left?
Ethan is on the left. The directory follows the identification with Idithun. From the singer to Levi there are thirteen steps by the Merari branch. -/
theorem ethan (left : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (l : left Catalog.heman = Catalog.jeduthun)
    (descent : line Catalog.jeduthun = [Catalog.jeduthun,Catalog.kishi,Catalog.abdi,Catalog.«malluch-h4409g»,
       Catalog.«hashabiah-h2811g»,Catalog.«amaziah-h0558i»,Catalog.«hilkiah-h2518i»,Catalog.amzi,
       Catalog.«bani-h1137h»,Catalog.shemer,Catalog.«mahli-h4249h»,Catalog.mushi,Catalog.merari,
       Catalog.levi]) :
    (line (left Catalog.heman)).length - 1 = 13 ∧ (line (left Catalog.heman)).drop 11 = [Catalog.mushi,Catalog.merari,Catalog.levi] ∧
    (line Catalog.jeduthun).Nodup ∧ Catalog.«amaziah-h0558i» ≠ Catalog.amzi := by
  rw [l,descent]
  decide

/-! 1Ch.6.4 1Ch.6.5 1Ch.6.6 1Ch.6.7 1Ch.6.8 1Ch.6.9 1Ch.6.49 1Ch.6.50 1Ch.6.51 1Ch.6.52 1Ch.6.53 | moses most-holy-place israel aaron eleazar phinehas abishua bukki uzzi zerahiah meraioth amariah-h0568g ahitub-h0285h zadok ahimaaz | Who offered on the altars?
Aaron and his sons offer and intercede for Israel as Moses commanded. The second register repeats the first eleven names of the priestly sequence beginning with Eleazar and adds Aaron at the head. -/
theorem aaron (performs : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (prescribes : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (line : List Talmud.Person)
    (order : prescribes Catalog.moses Catalog.«most-holy-place» Catalog.israel)
    (office : prescribes Catalog.moses Catalog.«most-holy-place» Catalog.israel → performs Catalog.aaron Catalog.«most-holy-place» Catalog.israel)
    (list : line = [Catalog.aaron,Catalog.eleazar,Catalog.phinehas,Catalog.abishua,Catalog.bukki,
       Catalog.uzzi,Catalog.zerahiah,Catalog.meraioth,Catalog.«amariah-h0568g»,
       Catalog.«ahitub-h0285h»,Catalog.zadok,Catalog.ahimaaz]) :
    (∃ p, line.head? = some p ∧ performs p Catalog.«most-holy-place» Catalog.israel) ∧
    line.tail.length = 11 ∧ line.getLast? = some Catalog.ahimaaz ∧ line.Nodup := by
  rw [list]
  exact ⟨⟨Catalog.aaron,rfl,office order⟩,by decide⟩

/-! 1Ch.6.54 1Ch.6.55 1Ch.6.56 1Ch.6.57 1Ch.6.58 1Ch.6.59 1Ch.6.60 | aaron kohath judah hebron libnah jattir eshtemoa holon debir ashan beth-shemesh benjamin geba alemeth-h5964g anathoth tribe-benjamin caleb jephunneh | What was given to the sons of Aaron?
Count Hebron once, since the second mention begins the refuge list. Eight cities are named before Benjamin’s three. Eleven named cities leave a gap of two against the stated thirteen. The fields and villages at Hebron belong to Caleb. -/
theorem hebron (cities : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (tribe : Talmud.Person → Catalog.Entry)
    (branch father : Talmud.Person → Talmud.Person)
    (fields : Catalog.Entry → Talmud.Person)
    (h : branch Catalog.aaron = Catalog.kohath)
    (j : cities Catalog.aaron Catalog.judah = [Catalog.hebron,Catalog.libnah,Catalog.jattir,Catalog.eshtemoa,Catalog.holon,
       Catalog.debir,Catalog.ashan,Catalog.«beth-shemesh»])
    (b : cities Catalog.aaron Catalog.benjamin = [Catalog.geba,Catalog.«alemeth-h5964g»,Catalog.anathoth] ∧ tribe Catalog.benjamin = Catalog.«tribe-benjamin»)
    (f : fields Catalog.hebron = Catalog.caleb ∧ father Catalog.caleb = Catalog.jephunneh) :
    let listed := cities Catalog.aaron Catalog.judah ++ cities Catalog.aaron Catalog.benjamin
    listed.length + 2 = 13 ∧ listed.Nodup ∧ listed.head? = some Catalog.hebron ∧
    tribe Catalog.benjamin ∉ listed ∧ father (fields Catalog.hebron) = Catalog.jephunneh ∧ fields Catalog.hebron ≠ branch Catalog.aaron := by
  rw [j,b.1,b.2,f.1,f.2,h]
  decide

/-! 1Ch.6.61 1Ch.6.62 1Ch.6.63 1Ch.6.64 1Ch.6.65 1Ch.6.66 | israel levi kohath gershon merari manasseh tribe-manasseh bashan issachar tribe-issachar asher tribe-asher naphtali tribe-naphtali reuben tribe-reuben gad tribe-gad zebulun tribe-zebulun judah simeon benjamin ephraim tribe-ephraim | How were the Levites’ cities given?
Ten, thirteen and twelve cities are assigned to the remaining Caathites, the sons of Gerson and the sons of Merari. The three awards add to thirty-five. The notices about Manasses and Ephraim describe the contributing territories. -/
theorem byLot (lot : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (tribe : Talmud.Person → Catalog.Entry)
    (region : Talmud.Person → Catalog.Entry)
    (first : List Talmud.Person)
    (a : lot Catalog.israel Catalog.levi Catalog.kohath = 10)
    (b : lot Catalog.israel Catalog.levi Catalog.gershon = 13)
    (c : lot Catalog.israel Catalog.levi Catalog.merari = 12)
    (d : tribe Catalog.manasseh = Catalog.«tribe-manasseh» ∧ region Catalog.manasseh = Catalog.bashan)
    (e : tribe Catalog.issachar = Catalog.«tribe-issachar» ∧ tribe Catalog.asher = Catalog.«tribe-asher» ∧ tribe Catalog.naphtali = Catalog.«tribe-naphtali»)
    (f : tribe Catalog.reuben = Catalog.«tribe-reuben» ∧ tribe Catalog.gad = Catalog.«tribe-gad» ∧ tribe Catalog.zebulun = Catalog.«tribe-zebulun»)
    (g : first = [Catalog.judah,Catalog.simeon,Catalog.benjamin] ∧ tribe Catalog.ephraim = Catalog.«tribe-ephraim») :
    lot Catalog.israel Catalog.levi Catalog.kohath + lot Catalog.israel Catalog.levi Catalog.gershon + lot Catalog.israel Catalog.levi Catalog.merari = 35 ∧
    Catalog.ephraim ∉ first ∧ region Catalog.manasseh ≠ tribe Catalog.manasseh ∧
    [tribe Catalog.manasseh,tribe Catalog.issachar,tribe Catalog.asher,tribe Catalog.naphtali,
     tribe Catalog.reuben,tribe Catalog.gad,tribe Catalog.zebulun,tribe Catalog.ephraim].Nodup := by
  rw [a,b,c,g.1,g.2,d.1,d.2,e.1,e.2.1,e.2.2,f.1,f.2.1,f.2.2]
  decide

/-! 1Ch.6.61 1Ch.6.67 1Ch.6.68 1Ch.6.69 1Ch.6.70 | kohath ephraim shechem gezer kibzaim beth-horon-lower aijalon gath-rimmon manasseh taanach ibleam tribe-manasseh ephraim-mount | Which cities of refuge in Ephraim?
Sichem on mount Ephraim heads the list. Six cities precede the pair supplied from half Manasses. These eight names fall two short of the ten assigned to the remaining Caathites. -/
theorem ephraim (cities : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (mountain : Catalog.Entry → Catalog.Entry)
    (tribe : Talmud.Person → Catalog.Entry)
    (a : cities Catalog.kohath Catalog.ephraim = [Catalog.shechem,Catalog.gezer,Catalog.kibzaim,Catalog.«beth-horon-lower»,
       Catalog.aijalon,Catalog.«gath-rimmon»])
    (b : cities Catalog.kohath Catalog.manasseh = [Catalog.taanach,Catalog.ibleam])
    (c : tribe Catalog.manasseh = Catalog.«tribe-manasseh» ∧ mountain Catalog.shechem = Catalog.«ephraim-mount») :
    let all := cities Catalog.kohath Catalog.ephraim ++ cities Catalog.kohath Catalog.manasseh
    all.length + 2 = 10 ∧ all.Nodup ∧ all.head? = some Catalog.shechem ∧
    mountain Catalog.shechem ∉ all ∧ tribe Catalog.manasseh ∉ all := by
  rw [a,b,c.1,c.2]
  decide

/-! 1Ch.6.62 1Ch.6.71 1Ch.6.72 1Ch.6.73 1Ch.6.74 1Ch.6.75 1Ch.6.76 | gershon tribe-manasseh golan ashtaroth manasseh tribe-issachar kishion daberath remeth en-gannim issachar tribe-asher mishal abdon helkath rehob asher tribe-naphtali kedesh hammath kiriathaim-h7156i naphtali bashan galilee | What had the sons of Gersom?
The four groups have two, four, four and three names. The two places spelled Cedes are distinct. The second is in Galilee. The total agrees with the thirteen of verse 62. -/
theorem gersom (cities : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (group : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (a : cities Catalog.gershon Catalog.«tribe-manasseh» = [Catalog.golan,Catalog.ashtaroth] ∧ group Catalog.manasseh = Catalog.«tribe-manasseh»)
    (b : cities Catalog.gershon Catalog.«tribe-issachar» = [Catalog.kishion,Catalog.daberath,Catalog.remeth,Catalog.«en-gannim»] ∧ group Catalog.issachar = Catalog.«tribe-issachar»)
    (c : cities Catalog.gershon Catalog.«tribe-asher» = [Catalog.mishal,Catalog.abdon,Catalog.helkath,Catalog.rehob] ∧ group Catalog.asher = Catalog.«tribe-asher»)
    (d : cities Catalog.gershon Catalog.«tribe-naphtali» = [Catalog.kedesh,Catalog.hammath,Catalog.«kiriathaim-h7156i»] ∧ group Catalog.naphtali = Catalog.«tribe-naphtali»)
    (e : region Catalog.golan = Catalog.bashan ∧ region Catalog.kedesh = Catalog.galilee) :
    let all := cities Catalog.gershon (group Catalog.manasseh) ++ cities Catalog.gershon (group Catalog.issachar) ++
      cities Catalog.gershon (group Catalog.asher) ++ cities Catalog.gershon (group Catalog.naphtali)
    all.length = 13 ∧ all.Nodup ∧ all[2]? = some Catalog.kishion ∧ all[10]? = some Catalog.kedesh ∧
    region Catalog.golan ≠ region Catalog.kedesh := by
  rw [a.2,b.2,c.2,d.2,a.1,b.1,c.1,d.1,e.1,e.2]
  decide

/-! 1Ch.6.63 1Ch.6.77 1Ch.6.78 1Ch.6.79 1Ch.6.80 1Ch.6.81 | merari tribe-zebulun dimnah chesulloth zebulun tribe-reuben bezer jahaz kedemoth mephaath reuben tribe-gad ramoth mahanaim heshbon jazer gad jordan jericho gilead | What had the sons of Merari?
Two cities are listed for Zabulon. Across the Jordan opposite Jericho, four come from Ruben and four from Gad. The ten names leave a gap of two against the twelve assigned by lot. -/
theorem merari (cities : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (group : Talmud.Person → Catalog.Entry)
    (opposite region : Catalog.Entry → Catalog.Entry)
    (a : cities Catalog.merari Catalog.«tribe-zebulun» = [Catalog.dimnah,Catalog.chesulloth] ∧ group Catalog.zebulun = Catalog.«tribe-zebulun»)
    (b : cities Catalog.merari Catalog.«tribe-reuben» = [Catalog.bezer,Catalog.jahaz,Catalog.kedemoth,Catalog.mephaath] ∧ group Catalog.reuben = Catalog.«tribe-reuben»)
    (c : cities Catalog.merari Catalog.«tribe-gad» = [Catalog.ramoth,Catalog.mahanaim,Catalog.heshbon,Catalog.jazer] ∧ group Catalog.gad = Catalog.«tribe-gad»)
    (d : opposite Catalog.jordan = Catalog.jericho ∧ region Catalog.ramoth = Catalog.gilead) :
    let east := cities Catalog.merari (group Catalog.reuben) ++ cities Catalog.merari (group Catalog.gad)
    east.length = 8 ∧ Catalog.ramoth ∈ east ∧ opposite Catalog.jordan ∉ east ∧ region Catalog.ramoth ∉ east ∧
    (cities Catalog.merari (group Catalog.zebulun) ++ east).length + 2 = 12 ∧
    (cities Catalog.merari (group Catalog.zebulun) ++ east).Nodup := by
  rw [a.2,b.2,c.2,a.1,b.1,c.1,d.1,d.2]
  decide

end Bible.OneChroniclesTribes

import Bible.Catalog

namespace Bible.OneChroniclesReturn

-- The line of Ephraim to Josue (7:25–27).
def toJosue : List String := ["Rapha", "Reseph", "Thale", "Thaan", "Laadan", "Ammiud", "Elisama", "Nun", "Josue"]

-- The five sons of Benjamin in order (8:1–2).
def benjamin : List String := ["Bale", "Asbel", "Ahara", "Nohaa", "Rapha"]

-- The sons of Saul (8:33, 9:39).
def saulsSons : List String := ["Jonathan", "Melchisua", "Abinadab", "Esbaal"]

-- The six sons of Asel (8:38, 9:44).
def asel : List String := ["Ezricam", "Bochru", "Ismahel", "Saria", "Obdia", "Hanan"]

/-! 1Ch.7.1 1Ch.7.2 1Ch.7.3 1Ch.7.4 1Ch.7.5 | issachar tola puah jashub shimron uzzi-h5813h rephaiah-h7509i jeriel jahmai ibsam shemuel izrahiah michael-h4317k obadiah-h5662i joel-h3100l isshiah-h3449g david | How many valiant men of Issachar?
Four sons of Issachar head the list. Izrahia with his four named sons gives five leaders. The two local counts total 58,600. Even with no overlap they fall at least 28,400 short of the 87,000 for the whole house. -/
theorem issachar (sons : Talmud.Person → List Talmud.Person)
    (during : Talmud.Person → Talmud.Person → Nat)
    (ready : Talmud.Person → Nat)
    (shared : Nat)
    (roll : sons Catalog.issachar = [Catalog.tola,Catalog.puah,Catalog.jashub,Catalog.shimron])
    (t : sons Catalog.tola = [Catalog.«uzzi-h5813h»,Catalog.«rephaiah-h7509i»,Catalog.jeriel,Catalog.jahmai,
       Catalog.ibsam,Catalog.shemuel])
    (u : sons Catalog.«uzzi-h5813h» = [Catalog.izrahiah])
    (i : sons Catalog.izrahiah = [Catalog.«michael-h4317k»,Catalog.«obadiah-h5662i»,Catalog.«joel-h3100l»,
       Catalog.«isshiah-h3449g»])
    (a : during Catalog.david Catalog.tola = 22600)
    (b : ready Catalog.izrahiah = 36000)
    (c : ready Catalog.issachar = 87000)
    (bound : shared ≤ during Catalog.david Catalog.tola) :
    (sons Catalog.issachar).length = 4 ∧ Catalog.«uzzi-h5813h» ∈ sons Catalog.tola ∧
    (sons Catalog.«uzzi-h5813h» ++ sons Catalog.izrahiah).length = 5 ∧
    ready Catalog.issachar - (during Catalog.david Catalog.tola + ready Catalog.izrahiah - shared) = 28400 + shared := by
  rw [roll,t,u,i]
  exact ⟨rfl,by decide,rfl,by omega⟩

/-! 1Ch.7.6 1Ch.7.7 1Ch.7.8 1Ch.7.9 1Ch.7.10 1Ch.7.11 1Ch.7.12 | benjamin bela becher jediael ezbon-h0675h uzzi-h5813i uzziel-h5816i jerimoth-h3406g iri zemirah joash-h3135g eliezer-h0461i elioenai-h0454i omri-h6018h jeremoth abijah-h0029k anathoth-h6068h alemeth-h5964h bilhan-h1092h jeush-h3266h benjamin-h1144h ehud-h0164h chenaanah-h3668h zethan tarshish-h8659i ahishahar ir shuppim huppim-h2650g aher hushim-h2366g | How many valiant men of Benjamin?
The three counts are 22,034, 20,200 and 17,200. Their sum is 59,434. The younger Benjamin in Balan’s line has his own key. The notices about Hir and Aher give no further count. -/
theorem benjaminMen (sons : Talmud.Person → List Talmud.Person)
    (force : Talmud.Person → Nat)
    (roll : sons Catalog.benjamin = [Catalog.bela,Catalog.becher,Catalog.jediael])
    (a : sons Catalog.bela = [Catalog.«ezbon-h0675h»,Catalog.«uzzi-h5813i»,Catalog.«uzziel-h5816i»,Catalog.«jerimoth-h3406g»,
       Catalog.iri] ∧ force Catalog.bela = 22034)
    (b : sons Catalog.becher = [Catalog.zemirah,Catalog.«joash-h3135g»,Catalog.«eliezer-h0461i»,Catalog.«elioenai-h0454i»,
       Catalog.«omri-h6018h»,Catalog.jeremoth,Catalog.«abijah-h0029k»,Catalog.«anathoth-h6068h»,
       Catalog.«alemeth-h5964h»] ∧ force Catalog.becher = 20200)
    (c : sons Catalog.jediael = [Catalog.«bilhan-h1092h»] ∧ force Catalog.jediael = 17200)
    (d : sons Catalog.«bilhan-h1092h» = [Catalog.«jeush-h3266h»,Catalog.«benjamin-h1144h»,Catalog.«ehud-h0164h»,
       Catalog.«chenaanah-h3668h»,Catalog.zethan,Catalog.«tarshish-h8659i»,Catalog.ahishahar])
    (e : sons Catalog.ir = [Catalog.shuppim,Catalog.«huppim-h2650g»] ∧ sons Catalog.aher = [Catalog.«hushim-h2366g»]) :
    ((sons Catalog.benjamin).map force).sum = 59434 ∧ (sons Catalog.bela).length = 5 ∧ (sons Catalog.becher).length = 9 ∧
    (sons Catalog.jediael).head? = some Catalog.«bilhan-h1092h» ∧ Catalog.benjamin ∉ sons Catalog.«bilhan-h1092h» ∧
    Catalog.«benjamin-h1144h» ∈ sons Catalog.«bilhan-h1092h» ∧ (sons Catalog.ir ++ sons Catalog.aher).length = 3 := by
  rw [roll,a.1,b.1,c.1,d,e.1,e.2]
  simp only [List.map_cons,List.map_nil,a.2,b.2,c.2]
  decide

/-! 1Ch.7.13 | naphtali jahzeel guni jezer shillem bilhah | Who were the sons of Nephtali?
Jasiel, Guni, Jezer and Sellum. The four belong to the line of Bala through Nephtali. -/
theorem nephtali (sons : Talmud.Person → List Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (line : sons Catalog.naphtali = [Catalog.jahzeel,Catalog.guni,Catalog.jezer,Catalog.shillem])
    (m : mother Catalog.naphtali = Catalog.bilhah) :
    (sons Catalog.naphtali).Nodup ∧ (sons Catalog.naphtali).length = 4 ∧
    (sons Catalog.naphtali).getLast? = some Catalog.shillem ∧ mother Catalog.naphtali ∉ sons Catalog.naphtali := by
  rw [line,m]
  decide

/-! 1Ch.7.14 1Ch.7.15 1Ch.7.16 1Ch.7.17 1Ch.7.18 1Ch.7.19 | manasseh asriel-h0844h machir aramitess gilead-h1568h maacah-h4601m huppim-h2650g shuppim peresh sheresh zelophehad ulam rakem bedan hammolecheth ishhod abiezer-h0044h mahlah-h4244h husband-of-hammolecheth shemida ahian shechem-h7928h likhi aniam | What was Salphaad’s portion?
Salphaad had daughters. The notice does not list their number here. The adjoining families of Machir, Maacha, the woman called Queen and Semida have separate lists. -/
theorem salphaad (children : Talmud.Person → List Talmud.Person)
    (parent mother wife : Talmud.Person → Talmud.Person)
    (daughters : Talmud.Person → List Talmud.Person)
    (a : children Catalog.manasseh = [Catalog.«asriel-h0844h»,Catalog.machir] ∧ mother Catalog.machir = Catalog.aramitess)
    (b : parent Catalog.«gilead-h1568h» = Catalog.machir ∧ wife Catalog.machir = Catalog.«maacah-h4601m»)
    (c : children Catalog.machir = [Catalog.«huppim-h2650g»,Catalog.shuppim,Catalog.«gilead-h1568h»,Catalog.peresh,
       Catalog.sheresh])
    (d : daughters Catalog.zelophehad ≠ [])
    (e : children Catalog.«maacah-h4601m» = [Catalog.peresh,Catalog.sheresh] ∧ children Catalog.sheresh = [Catalog.ulam,Catalog.rakem] ∧ parent Catalog.bedan = Catalog.ulam)
    (f : children Catalog.hammolecheth = [Catalog.ishhod,Catalog.«abiezer-h0044h»,Catalog.«mahlah-h4244h»] ∧ wife Catalog.«husband-of-hammolecheth» = Catalog.hammolecheth)
    (g : children Catalog.shemida = [Catalog.ahian,Catalog.«shechem-h7928h»,Catalog.likhi,Catalog.aniam]) :
    (daughters Catalog.zelophehad).length > 0 ∧ parent Catalog.«gilead-h1568h» ∈ children Catalog.manasseh ∧
    mother Catalog.machir ≠ wife Catalog.machir ∧ Catalog.peresh ∈ children (wife Catalog.machir) ∧ Catalog.sheresh ∈ children Catalog.machir ∧
    parent Catalog.bedan ∈ children Catalog.sheresh ∧
    (children (wife Catalog.«husband-of-hammolecheth»)).length + 1 = (children Catalog.shemida).length := by
  rw [b.1,a.1,a.2,b.2,e.1,c,e.2.2,e.2.1,f.2,f.1,g]
  exact ⟨List.length_pos_iff.mpr d,by decide⟩

/-! 1Ch.7.20 1Ch.7.21 1Ch.7.22 1Ch.7.23 | ephraim shuthelah bered tahath-h8480i eleadah tahath-h8480j zabad-h2066h shuthelah-h7803h gath ezer-h5829k elead beriah-h1283h | Why was Beria so named?
The register distinguishes both pairs of repeated names. Ephraim mourns the losses at Geth. The name Beria recalls the trouble in the household at the time of the new birth. -/
theorem beria (line : Talmud.Person → List Talmud.Person)
    (loss : Catalog.Entry → List Talmud.Person)
    (mourner : Catalog.Entry → Talmud.Person)
    (namedAfter : Talmud.Person → Talmud.Person)
    (badTime : Talmud.Person → Prop)
    (a : line Catalog.ephraim = [Catalog.shuthelah,Catalog.bered,Catalog.«tahath-h8480i»,Catalog.eleadah,
       Catalog.«tahath-h8480j»,Catalog.«zabad-h2066h»,Catalog.«shuthelah-h7803h»])
    (b : loss Catalog.gath = [Catalog.«ezer-h5829k»,Catalog.elead])
    (c : mourner Catalog.gath = Catalog.ephraim)
    (d : badTime Catalog.ephraim ∧ namedAfter Catalog.ephraim = Catalog.«beriah-h1283h») :
    (line Catalog.ephraim).Nodup ∧ (line Catalog.ephraim)[2]? ≠ (line Catalog.ephraim)[4]? ∧
    (line Catalog.ephraim).head? ≠ (line Catalog.ephraim).getLast? ∧
    badTime (mourner Catalog.gath) ∧ namedAfter (mourner Catalog.gath) ∉ loss Catalog.gath ∧ (loss Catalog.gath).length = 2 := by
  rw [a,c,d.2,b]
  exact ⟨by decide,by decide,by decide,d.1,by decide⟩

/-! 1Ch.7.24 1Ch.7.25 1Ch.7.26 1Ch.7.27 | sheerah beth-horon-lower beth-horon-upper uzzen-sheerah rephah resheph telah tahan ladan ammihud elishama nun joshua | What closes the sequence leading to Josue?
Nine names run from Rapha to Josue. The last three are Elisama, Nun and Josue. Sara’s building notice distinguishes upper and lower Bethoron and Ozensara. -/
theorem josue (built : Talmud.Person → List Catalog.Entry)
    (line : List Talmud.Person)
    (towns : built Catalog.sheerah = [Catalog.«beth-horon-lower»,Catalog.«beth-horon-upper»,Catalog.«uzzen-sheerah»])
    (a : line = [Catalog.rephah,Catalog.resheph,Catalog.telah,Catalog.tahan,Catalog.ladan,
       Catalog.ammihud,Catalog.elishama,Catalog.nun,Catalog.joshua]) :
    line.length = toJosue.length ∧ line.length = 9 ∧ line.drop 6 = [Catalog.elishama,Catalog.nun,Catalog.joshua] ∧
    (built Catalog.sheerah).length = 3 ∧ (built Catalog.sheerah).Nodup := by
  rw [a,towns]
  decide

/-! 1Ch.7.28 1Ch.7.29 | joseph bethel naaran gezer shechem ayyah-ephraim manasseh beth-shean taanach megiddo dor israel | What did the sons of Joseph possess?
Five places in the first notice are followed by four on the border of Manasses. The final boundary called Ass in Douay has its own key, preserving the reading Ayyah. -/
theorem joseph (places : Talmud.Person → List Catalog.Entry)
    (border : Talmud.Person → List Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (a : places Catalog.joseph = [Catalog.bethel,Catalog.naaran,Catalog.gezer,Catalog.shechem,Catalog.«ayyah-ephraim»])
    (b : border Catalog.manasseh = [Catalog.«beth-shean»,Catalog.taanach,Catalog.megiddo,Catalog.dor])
    (c : father Catalog.joseph = Catalog.israel ∧ father Catalog.manasseh = Catalog.joseph) :
    let all := places Catalog.joseph ++ border Catalog.manasseh
    all.Nodup ∧ all.length = 9 ∧ all.drop 5 = border Catalog.manasseh ∧
    (places Catalog.joseph).getLast? = some Catalog.«ayyah-ephraim» ∧ father (father Catalog.manasseh) = Catalog.israel := by
  rw [a,b,c.2,c.1]
  decide

/-! 1Ch.7.30 1Ch.7.31 1Ch.7.32 1Ch.7.33 1Ch.7.34 1Ch.7.35 1Ch.7.36 1Ch.7.37 1Ch.7.38 1Ch.7.39 1Ch.7.40 | asher imnah-h3232g ishvah ishvi beriah serah heber malchiel birzaith japhlet shomer hotham shua-h7774 pasach bimhal ashvath ahi-h0277h rohgah jehubbah aram-h0758j zophah imna shelesh amal suah harnepher shual beri imrah bezer-h1221h hod shamma shilshah ithran beera jephunneh-h3312h pispa ara ulla arah-h0733g hanniel rizia | How many of Aser for war?
The full number ready for war is 26,000. The names of the families are a different count. Eleven appear under Supha and three each under Jether and Olla. Olla heads his own list. -/
theorem aser (family : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (fit : Talmud.Person → Nat)
    (root : family Catalog.asher = [Catalog.«imnah-h3232g»,Catalog.ishvah,Catalog.ishvi,Catalog.beriah,Catalog.serah])
    (a : family Catalog.beriah = [Catalog.heber,Catalog.malchiel] ∧ father Catalog.birzaith = Catalog.malchiel)
    (b : family Catalog.heber = [Catalog.japhlet,Catalog.shomer,Catalog.hotham,Catalog.«shua-h7774»])
    (c : family Catalog.japhlet = [Catalog.pasach,Catalog.bimhal,Catalog.ashvath])
    (d : family Catalog.shomer = [Catalog.«ahi-h0277h»,Catalog.rohgah,Catalog.jehubbah,Catalog.«aram-h0758j»])
    (e : family Catalog.hotham = [Catalog.zophah,Catalog.imna,Catalog.shelesh,Catalog.amal])
    (f : family Catalog.zophah = [Catalog.suah,Catalog.harnepher,Catalog.shual,Catalog.beri,Catalog.imrah,
       Catalog.«bezer-h1221h»,Catalog.hod,Catalog.shamma,Catalog.shilshah,Catalog.ithran,
       Catalog.beera])
    (g : family Catalog.ithran = [Catalog.«jephunneh-h3312h»,Catalog.pispa,Catalog.ara])
    (h : family Catalog.ulla = [Catalog.«arah-h0733g»,Catalog.hanniel,Catalog.rizia])
    (men : fit Catalog.asher = 26 * 1000) :
    fit Catalog.asher = 26000 ∧ (family Catalog.asher).length = 5 ∧ father Catalog.birzaith ∈ family Catalog.beriah ∧
    Catalog.hotham ∈ family Catalog.heber ∧ Catalog.zophah ∈ family Catalog.hotham ∧ (family Catalog.zophah).length = 11 ∧
    (family Catalog.japhlet).length = (family Catalog.ithran).length ∧ (family Catalog.shomer).length = 4 ∧
    (family Catalog.ithran ++ family Catalog.ulla).length = 6 ∧ Catalog.shual ∈ family Catalog.zophah ∧ Catalog.ulla ∉ family Catalog.zophah := by
  rw [men,root,a.2,a.1,b,e,f,c,g,d,h]
  decide

/-! 1Ch.8.1 1Ch.8.2 1Ch.8.3 1Ch.8.4 1Ch.8.5 1Ch.8.6 1Ch.8.7 | benjamin bela ashbel ahiram nohah rapha-benjamin addar gera-h1617i abihud abishua-h0050h naaman-h5283h ahoah gera-h1617g muppim huppim ehud-geba geba manahath-h4506a naaman-h5283j ahijah-h0281k gera-h1617j uzza-h5798h ahihud | How many sons had Benjamin here?
Five sons are listed, beginning with Bale. The two Gera entries under Bale are distinguished. In the next notice the families of Ahod go from Gabaa to Manahath. -/
theorem benjaminFive (sons : Talmud.Person → List Talmud.Person)
    (moved : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (house : Talmud.Person → List Talmud.Person)
    (a : sons Catalog.benjamin = [Catalog.bela,Catalog.ashbel,Catalog.ahiram,Catalog.nohah,Catalog.«rapha-benjamin»])
    (b : sons Catalog.bela = [Catalog.addar,Catalog.«gera-h1617i»,Catalog.abihud,Catalog.«abishua-h0050h»,
       Catalog.«naaman-h5283h»,Catalog.ahoah,Catalog.«gera-h1617g»,Catalog.muppim,Catalog.huppim])
    (c : moved Catalog.«ehud-geba» = (Catalog.geba,Catalog.«manahath-h4506a»))
    (d : house Catalog.«ehud-geba» = [Catalog.«naaman-h5283j»,Catalog.«ahijah-h0281k»,Catalog.«gera-h1617j»,Catalog.«uzza-h5798h»,
       Catalog.ahihud]) :
    (sons Catalog.benjamin).length = benjamin.length ∧ (sons Catalog.benjamin).head? = some Catalog.bela ∧
    (sons Catalog.benjamin).length = 5 ∧ (sons Catalog.bela).length = 9 ∧ (sons Catalog.bela).Nodup ∧
    (moved Catalog.«ehud-geba»).1 ≠ (moved Catalog.«ehud-geba»).2 ∧ Catalog.«gera-h1617j» ∈ house Catalog.«ehud-geba» ∧
    Catalog.«gera-h1617j» ∉ sons Catalog.bela := by
  rw [a,b,c,d]
  decide

/-! 1Ch.8.8 1Ch.8.9 1Ch.8.10 1Ch.8.11 1Ch.8.12 1Ch.8.13 | shaharaim moab hushim-h2366a baara hodesh jobab-h3103j zibia mesha-h4331 malcam jeuz sachia mirmah abitub elpaal eber-h5677i misham shemed ono lod aijalon gath beriah-h1283i shema-h8087i | Who drove out the inhabitants of Geth?
Baria and Sama in Aialon drove out the inhabitants of Geth. The preceding list names two wives sent away and seven sons by Hodes. The two names after Mehusim follow the Hebrew reading of Husim in the index. -/
theorem aialon (dismissed : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (built : Talmud.Person → List Catalog.Entry)
    (drove : Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (a : dismissed Catalog.shaharaim Catalog.moab = [Catalog.«hushim-h2366a»,Catalog.baara])
    (b : sons Catalog.hodesh = [Catalog.«jobab-h3103j»,Catalog.zibia,Catalog.«mesha-h4331»,Catalog.malcam,Catalog.jeuz,
       Catalog.sachia,Catalog.mirmah])
    (c : sons Catalog.«hushim-h2366a» = [Catalog.abitub,Catalog.elpaal])
    (d : sons Catalog.elpaal = [Catalog.«eber-h5677i»,Catalog.misham,Catalog.shemed])
    (e : built Catalog.shemed = [Catalog.ono,Catalog.lod])
    (f : drove Catalog.aijalon Catalog.gath = [Catalog.«beriah-h1283i»,Catalog.«shema-h8087i»]) :
    Catalog.hodesh ∉ dismissed Catalog.shaharaim Catalog.moab ∧ (sons Catalog.hodesh).length = 7 ∧ Catalog.elpaal ∈ sons Catalog.«hushim-h2366a» ∧
    Catalog.shemed ∈ sons Catalog.elpaal ∧ Catalog.gath ∉ built Catalog.shemed ∧ (built Catalog.shemed).length = 2 ∧
    Catalog.«beriah-h1283i» ∈ drove Catalog.aijalon Catalog.gath ∧ Catalog.«shema-h8087i» ∈ drove Catalog.aijalon Catalog.gath ∧
    (drove Catalog.aijalon Catalog.gath).length = 2 := by
  rw [a,b,c,d,e,f]
  decide

/-! 1Ch.8.14 1Ch.8.15 1Ch.8.16 1Ch.8.17 1Ch.8.18 1Ch.8.19 1Ch.8.20 1Ch.8.21 1Ch.8.22 1Ch.8.23 1Ch.8.24 1Ch.8.25 1Ch.8.26 1Ch.8.27 1Ch.8.28 | jerusalem beriah-h1283i elpaal shimei-h8096n shashak jeroham-h3395h ahio-h0283h jeremoth-h3406i zebadiah-h2069g arad-h6166b eder-h5738 michael-h4317l ishpah joha-h3109g zebadiah-h2069h meshullam-h4918j hizki heber-h2268j ishmerai izliah jobab-h3103k jakim-h3356g zichri-h2147h zabdi-h2067h elienai zillethai-h6769g eliel-h0447h adaiah-h5718h beraiah shimrath ishpan eber-h5677j eliel-h0447i abdon-h5658i zichri-h2147i hanan-h2605g hananiah-h2608o elam-h5867g anthothijah iphdeiah penuel-h6439i shamsherai shehariah athaliah-h6271h jaareshiah elijah-h0452h zichri-h2147j | Where did these heads dwell?
The five groups in Jerusalem have nine, seven, nine, eleven and six entries. Sesac in the first group heads the fourth. The three forms of Zechri in separate families have different keys. -/
theorem inJerusalem (chiefs : Catalog.Entry → List Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (place : chiefs Catalog.jerusalem = [Catalog.«beriah-h1283i»,Catalog.elpaal,Catalog.«shimei-h8096n»,Catalog.shashak,
       Catalog.«jeroham-h3395h»])
    (a : sons Catalog.«beriah-h1283i» = [Catalog.«ahio-h0283h»,Catalog.shashak,Catalog.«jeremoth-h3406i»,Catalog.«zebadiah-h2069g»,
       Catalog.«arad-h6166b»,Catalog.«eder-h5738»,Catalog.«michael-h4317l»,Catalog.ishpah,
       Catalog.«joha-h3109g»])
    (b : sons Catalog.elpaal = [Catalog.«zebadiah-h2069h»,Catalog.«meshullam-h4918j»,Catalog.hizki,Catalog.«heber-h2268j»,
       Catalog.ishmerai,Catalog.izliah,Catalog.«jobab-h3103k»])
    (c : sons Catalog.«shimei-h8096n» = [Catalog.«jakim-h3356g»,Catalog.«zichri-h2147h»,Catalog.«zabdi-h2067h»,Catalog.elienai,
       Catalog.«zillethai-h6769g»,Catalog.«eliel-h0447h»,Catalog.«adaiah-h5718h»,Catalog.beraiah,
       Catalog.shimrath])
    (d : sons Catalog.shashak = [Catalog.ishpan,Catalog.«eber-h5677j»,Catalog.«eliel-h0447i»,Catalog.«abdon-h5658i»,
       Catalog.«zichri-h2147i»,Catalog.«hanan-h2605g»,Catalog.«hananiah-h2608o»,Catalog.«elam-h5867g»,
       Catalog.anthothijah,Catalog.iphdeiah,Catalog.«penuel-h6439i»])
    (e : sons Catalog.«jeroham-h3395h» = [Catalog.shamsherai,Catalog.shehariah,Catalog.«athaliah-h6271h»,Catalog.jaareshiah,
       Catalog.«elijah-h0452h»,Catalog.«zichri-h2147j»]) :
    (chiefs Catalog.jerusalem).map (fun p => (sons p).length) = [9,7,9,11,6] ∧
    ((chiefs Catalog.jerusalem).flatMap sons).length = 42 ∧ Catalog.shashak ∈ sons Catalog.«beriah-h1283i» ∧
    (chiefs Catalog.jerusalem)[3]? = some Catalog.shashak ∧ [Catalog.«zichri-h2147h»,Catalog.«zichri-h2147i»,Catalog.«zichri-h2147j»].Nodup := by
  simp only [place,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,a,b,c,d,e]
  decide

/-! 1Ch.8.29 1Ch.8.30 1Ch.8.31 1Ch.8.32 | gibeon jeiel-gibeon maacah-h4601n abdon-h5658j zur kish-gibeon baal-h1168b nadab-h5070j gedor-h1446i ahio-h0283i zecher mikloth shimeah-h8039 jerusalem | Who dwelt at Gabaon?
The first list gives nine sons under the father of Gabaon and Maacha. Cis is third. Macelloth, the last, fathers Samaa and appears at Jerusalem. -/
theorem gabaon (house : Catalog.Entry → Talmud.Person)
    (wife : Talmud.Person → Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (dwells : Talmud.Person → Catalog.Entry)
    (h : house Catalog.gibeon = Catalog.«jeiel-gibeon»)
    (w : wife Catalog.«jeiel-gibeon» = Catalog.«maacah-h4601n»)
    (n : sons Catalog.«jeiel-gibeon» = [Catalog.«abdon-h5658j»,Catalog.zur,Catalog.«kish-gibeon»,Catalog.«baal-h1168b»,
       Catalog.«nadab-h5070j»,Catalog.«gedor-h1446i»,Catalog.«ahio-h0283i»,Catalog.zecher,
       Catalog.mikloth])
    (m : sons Catalog.mikloth = [Catalog.«shimeah-h8039»] ∧ dwells Catalog.mikloth = Catalog.jerusalem) :
    let first := sons (house Catalog.gibeon)
    first.length = 9 ∧ first[2]? = some Catalog.«kish-gibeon» ∧ wife (house Catalog.gibeon) = Catalog.«maacah-h4601n» ∧
    ∃ p, first.getLast? = some p ∧ Catalog.«shimeah-h8039» ∈ sons p ∧ dwells p ≠ Catalog.gibeon := by
  rw [h,n,w]
  exact ⟨rfl,rfl,rfl,Catalog.mikloth,rfl,by rw [m.1,m.2]; decide⟩

/-! 1Ch.8.33 1Ch.8.34 1Ch.8.35 1Ch.8.36 1Ch.8.37 | saul kish ner-father-kish jonathan malchi-shua abinadab ish-bosheth micah-h4318h mephibosheth pithon melech tarea ahaz-h0271h jehoaddah alemeth azmaveth zimri-h2174h moza binea raphah eleasah azel | Who were Saul’s sons?
Jonathan heads the four sons of Saul. Meribbaal and Micha take the line forward. After the two groups of four and three beneath Micha and Joada the list continues through Zamri to Asel. -/
theorem saul (sons : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (before : father Catalog.saul = Catalog.kish ∧ father Catalog.kish = Catalog.«ner-father-kish»)
    (roll : sons Catalog.saul = [Catalog.jonathan,Catalog.«malchi-shua»,Catalog.abinadab,Catalog.«ish-bosheth»])
    (a : father Catalog.«micah-h4318h» = Catalog.mephibosheth ∧ father Catalog.mephibosheth = Catalog.jonathan)
    (b : sons Catalog.«micah-h4318h» = [Catalog.pithon,Catalog.melech,Catalog.tarea,Catalog.«ahaz-h0271h»])
    (c : father Catalog.jehoaddah = Catalog.«ahaz-h0271h» ∧ sons Catalog.jehoaddah = [Catalog.alemeth,Catalog.azmaveth,Catalog.«zimri-h2174h»])
    (d : line Catalog.«zimri-h2174h» = [Catalog.moza,Catalog.binea,Catalog.raphah,Catalog.eleasah,Catalog.azel]) :
    father (father Catalog.saul) = Catalog.«ner-father-kish» ∧ (sons Catalog.saul).length = saulsSons.length ∧
    (sons Catalog.saul).head? = some (father (father Catalog.«micah-h4318h»)) ∧
    (sons Catalog.«micah-h4318h»).getLast? = some (father Catalog.jehoaddah) ∧
    Catalog.«zimri-h2174h» ∈ sons Catalog.jehoaddah ∧ (line Catalog.«zimri-h2174h»).getLast? = some Catalog.azel := by
  rw [before.1,before.2,roll,a.1,a.2,b,c.1,c.2,d]
  decide

/-! 1Ch.8.38 1Ch.8.39 1Ch.8.40 | azel azrikam bocheru ishmael-h3458i sheariah obadiah-h5662j hanan eshek ulam-h0198h jeush-h3266i eliphelet-h0467j benjamin | How many sons had Asel?
Asel’s six are twice the three in the list of his brother Esec. Ulam stands first under Esec. The 150 sons and grandsons belong to Ulam’s line in Benjamin. -/
theorem aselSix (sons : Talmud.Person → List Talmud.Person)
    (descendants : Talmud.Person → Talmud.Person → Nat)
    (a : sons Catalog.azel = [Catalog.azrikam,Catalog.bocheru,Catalog.«ishmael-h3458i»,Catalog.sheariah,
       Catalog.«obadiah-h5662j»,Catalog.hanan])
    (e : sons Catalog.eshek = [Catalog.«ulam-h0198h»,Catalog.«jeush-h3266i»,Catalog.«eliphelet-h0467j»])
    (n : descendants Catalog.benjamin Catalog.«ulam-h0198h» = 150) :
    (sons Catalog.azel).length = asel.length ∧ (sons Catalog.azel).length = 6 ∧
    (sons Catalog.azel).length = 2 * (sons Catalog.eshek).length ∧ (sons Catalog.azel ++ sons Catalog.eshek).Nodup ∧
    ∃ p, (sons Catalog.eshek).head? = some p ∧ descendants Catalog.benjamin p = 150 := by
  rw [a,e]
  exact ⟨rfl,rfl,rfl,by decide,Catalog.«ulam-h0198h»,rfl,n⟩

/-! 1Ch.9.1 1Ch.9.2 1Ch.9.3 1Ch.9.4 1Ch.9.5 1Ch.9.6 | judah babylon israel levi nathinites-temple jerusalem benjamin ephraim manasseh uthai ammihud-h5989k imri omri-h6018i bani-h1137i perez shiloh asaiah-h6222j zerah jeuel | Who first dwelt again in their cities?
Israelites, priests, Levites and Nathineans appear at the resettlement. Four tribal names occur in the account of Jerusalem. Othei’s list reaches Phares, while Jehuel stands under Zara with the group of 690. -/
theorem firstDwellers (exile : Talmud.Person → Catalog.Entry)
    (offices : List (Sum String (Sum Talmud.Person Catalog.Entry)))
    (tribes : Catalog.Entry → List Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (first : Catalog.Entry → Talmud.Person)
    (leader : Talmud.Person → Talmud.Person)
    (number : Talmud.Person → Nat)
    (a : exile Catalog.judah = Catalog.babylon)
    (b : offices = [.inr (.inl Catalog.israel),.inl "priests",.inr (.inl Catalog.levi),.inr (.inr Catalog.«nathinites-temple»)])
    (c : tribes Catalog.jerusalem = [Catalog.judah,Catalog.benjamin,Catalog.ephraim,Catalog.manasseh])
    (d : line Catalog.uthai = [Catalog.«ammihud-h5989k»,Catalog.imri,Catalog.«omri-h6018i»,Catalog.«bani-h1137i»,
       Catalog.perez,Catalog.judah])
    (e : first Catalog.shiloh = Catalog.«asaiah-h6222j»)
    (f : leader Catalog.zerah = Catalog.jeuel ∧ number Catalog.jeuel = 690) :
    exile Catalog.judah ≠ Catalog.jerusalem ∧ offices.length = 4 ∧ .inr (.inr Catalog.«nathinites-temple») ∈ offices ∧ (tribes Catalog.jerusalem).length = 4 ∧
    (line Catalog.uthai).drop 4 = [Catalog.perez,Catalog.judah] ∧ first Catalog.shiloh ≠ leader Catalog.zerah ∧ number (leader Catalog.zerah) = 690 := by
  rw [a,b,c,d,e,f.1,f.2]
  decide

/-! 1Ch.9.7 1Ch.9.8 1Ch.9.9 | benjamin sallu-h5543d ibneiah elah-h0425k meshullam-h4918l meshullam-h4918k hodaviah-h1938i senaah jeroham-h3395i uzzi-h5813j michri shephatiah-h8203h reuel-h7467h ibnijah | How many of Benjamin?
The families number 956. The four notices have separate lines. The name in Salo’s ancestry and the name at the head of the fourth line have different keys. -/
theorem benjaminReturned (heads : Talmud.Person → List Talmud.Person)
    (back : Talmud.Person → List Talmud.Person)
    (count : Talmud.Person → Nat)
    (h : heads Catalog.benjamin = [Catalog.«sallu-h5543d»,Catalog.ibneiah,Catalog.«elah-h0425k»,Catalog.«meshullam-h4918l»])
    (a : back Catalog.«sallu-h5543d» = [Catalog.«meshullam-h4918k»,Catalog.«hodaviah-h1938i»,Catalog.senaah])
    (b : back Catalog.ibneiah = [Catalog.«jeroham-h3395i»])
    (c : back Catalog.«elah-h0425k» = [Catalog.«uzzi-h5813j»,Catalog.michri])
    (d : back Catalog.«meshullam-h4918l» = [Catalog.«shephatiah-h8203h»,Catalog.«reuel-h7467h»,Catalog.ibnijah])
    (n : count Catalog.benjamin = 900+56) :
    count Catalog.benjamin = 956 ∧ (heads Catalog.benjamin).length = 4 ∧
    Catalog.«meshullam-h4918l» ∉ back Catalog.«sallu-h5543d» ∧
    (back Catalog.«sallu-h5543d» ++ back Catalog.ibneiah ++ back Catalog.«elah-h0425k» ++ back Catalog.«meshullam-h4918l»).Nodup := by
  rw [n,h,a,b,c,d]
  decide

/-! 1Ch.9.10 1Ch.9.11 1Ch.9.12 1Ch.9.13 | jedaiah joiarib jachin-h3199i azariah-h5838l adaiah maasai hilkiah shallum zadok-h6659i meraioth-register ahitub-register jeroham-h3395j pashhur malchijah adiel jahzerah meshullam-h4918m meshillemith immer-h0564g | How many priests?
The number of priests fit for service is 1,760. The three longer notices reach Achitob, Melchias and Emmer. The two Mosollam entries in these lists are kept distinct. -/
theorem priests (names : List Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (fit : Nat)
    (t : names = [Catalog.jedaiah,Catalog.joiarib,Catalog.«jachin-h3199i»,Catalog.«azariah-h5838l»,
       Catalog.adaiah,Catalog.maasai])
    (a : line Catalog.«azariah-h5838l» = [Catalog.hilkiah,Catalog.shallum,Catalog.«zadok-h6659i»,Catalog.«meraioth-register»,
       Catalog.«ahitub-register»])
    (b : line Catalog.adaiah = [Catalog.«jeroham-h3395j»,Catalog.pashhur,Catalog.malchijah])
    (c : line Catalog.maasai = [Catalog.adiel,Catalog.jahzerah,Catalog.«meshullam-h4918m»,Catalog.meshillemith,
       Catalog.«immer-h0564g»])
    (n : fit = 1000+700+60) :
    fit = 1760 ∧ names.drop 3 = [Catalog.«azariah-h5838l»,Catalog.adaiah,Catalog.maasai] ∧
    (line Catalog.«azariah-h5838l»).drop 2 = [Catalog.«zadok-h6659i»,Catalog.«meraioth-register»,Catalog.«ahitub-register»] ∧
    (line Catalog.adaiah).getLast? = some Catalog.malchijah ∧ (line Catalog.maasai).getLast? = some Catalog.«immer-h0564g» ∧
    (line Catalog.«azariah-h5838l» ++ line Catalog.maasai).Nodup := by
  rw [n,t,a,b,c]
  decide

/-! 1Ch.9.14 1Ch.9.15 1Ch.9.16 | levi shemaiah-h8098e bakbakkar galal-h1559g mattaniah obadiah-h5662k berechiah-h1296i hasshub azrikam-h5840i hashabiah-h2811h merari heresh mica zichri asaph-h0623i shemaiah-h8098f galal jeduthun-h3038h asa-h0609h elkanah-h0511k netophah | Which Levites dwelt there?
Six names head the descriptions of Levites in Douay. The word rendered carpenter is indexed under the Hebrew reading Heresh. The two Semeias and the two Galals have separate keys. -/
theorem levites (heads : Talmud.Person → List Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (atVillage : Catalog.Entry → Talmud.Person)
    (word : Talmud.Person → Talmud.Person)
    (a : heads Catalog.levi = [Catalog.«shemaiah-h8098e»,Catalog.bakbakkar,Catalog.«galal-h1559g»,Catalog.mattaniah,
       Catalog.«obadiah-h5662k»,Catalog.«berechiah-h1296i»])
    (b : line Catalog.«shemaiah-h8098e» = [Catalog.hasshub,Catalog.«azrikam-h5840i»,Catalog.«hashabiah-h2811h»,Catalog.merari])
    (c : word Catalog.bakbakkar = Catalog.heresh)
    (d : line Catalog.mattaniah = [Catalog.mica,Catalog.zichri,Catalog.«asaph-h0623i»])
    (e : line Catalog.«obadiah-h5662k» = [Catalog.«shemaiah-h8098f»,Catalog.galal,Catalog.«jeduthun-h3038h»])
    (f : line Catalog.«berechiah-h1296i» = [Catalog.«asa-h0609h»,Catalog.«elkanah-h0511k»] ∧ atVillage Catalog.netophah = Catalog.«berechiah-h1296i») :
    (heads Catalog.levi).length = 6 ∧ word Catalog.bakbakkar ∉ heads Catalog.levi ∧ Catalog.galal ∉ heads Catalog.levi ∧
    Catalog.«shemaiah-h8098e» ∉ line Catalog.«obadiah-h5662k» ∧ (line Catalog.«shemaiah-h8098e»).getLast? = some Catalog.merari ∧
    (line Catalog.mattaniah).getLast? = some Catalog.«asaph-h0623i» ∧ (line (atVillage Catalog.netophah)).length = 2 := by
  rw [a,b,c,d,e,f.2,f.1]
  decide

/-! 1Ch.9.17 1Ch.9.18 1Ch.9.19 1Ch.9.20 1Ch.9.21 1Ch.9.22 | levi shallum-h7967m akkub talmon ahiman-h0289h kore ebiasaph korah phinehas eleazar zechariah-h2148a meshelemiah david samuel | How many porters?
The register of David and Samuel has 212 gatekeepers. Four are named at the head of the notice and Sellum comes first. The register distinguishes the two occurrences rendered Core in his line. -/
theorem porters (roster : Talmud.Person → List Talmud.Person)
    (ancestors : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (appointed : Talmud.Person → Talmud.Person → Nat)
    (a : roster Catalog.levi = [Catalog.«shallum-h7967m»,Catalog.akkub,Catalog.talmon,Catalog.«ahiman-h0289h»])
    (b : ancestors Catalog.«shallum-h7967m» = [Catalog.kore,Catalog.ebiasaph,Catalog.korah])
    (c : father Catalog.phinehas = Catalog.eleazar ∧ father Catalog.«zechariah-h2148a» = Catalog.meshelemiah)
    (d : appointed Catalog.david Catalog.samuel = 200+12) :
    appointed Catalog.david Catalog.samuel = 212 ∧ (roster Catalog.levi).head? = some Catalog.«shallum-h7967m» ∧
    (roster Catalog.levi).length = 4 ∧ (ancestors Catalog.«shallum-h7967m»).Nodup ∧
    father Catalog.phinehas ≠ father Catalog.«zechariah-h2148a» := by
  rw [a,b,c.1,c.2,d]
  decide

/-! 1Ch.9.23 1Ch.9.24 1Ch.9.25 1Ch.9.26 1Ch.9.27 | levi | How were the gates kept?
The four sides correspond in number to the four Levites in charge. A group arriving at seven-day intervals would cover four turns in twenty-eight days. -/
theorem fourQuarters (sides : List String)
    (keepers : Talmud.Person → Nat)
    (interval : Nat)
    (a : sides = ["east","west","north","south"])
    (b : keepers Catalog.levi = 4)
    (c : interval = 7) :
    sides.Nodup ∧ sides.length = keepers Catalog.levi ∧ sides.length * interval = 28 := by
  rw [a,b,c]
  decide

/-! 1Ch.9.28 1Ch.9.29 1Ch.9.30 1Ch.9.31 1Ch.9.32 1Ch.9.33 1Ch.9.34 | sabbath kohath mattithiah-h4993g shallum-h7967m korah levi jerusalem | Who prepared fresh loaves for the sabbath?
The sons of Caath have the loaves. Mathathias son of Sellum the Corite supervises the pans. The Levitical heads live in Jerusalem. A matching count in and out leaves no vessels unaccounted for. -/
theorem everySabbath (office : Talmud.Person → String)
    (dayFor :  String → Catalog.Entry)
    (fresh : dayFor "loaves" = Catalog.sabbath)
    (father clan : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (incoming outgoing : Nat)
    (a : office Catalog.kohath = "loaves" ∧ office Catalog.«mattithiah-h4993g» = "pans")
    (b : father Catalog.«mattithiah-h4993g» = Catalog.«shallum-h7967m» ∧ clan Catalog.«shallum-h7967m» = Catalog.korah)
    (c : home Catalog.levi = Catalog.jerusalem)
    (balance : incoming = outgoing) :
    dayFor (office Catalog.kohath) = Catalog.sabbath ∧ office Catalog.kohath ≠ office Catalog.«mattithiah-h4993g» ∧ clan (father Catalog.«mattithiah-h4993g») = Catalog.korah ∧
    home Catalog.levi = Catalog.jerusalem ∧ incoming - outgoing = 0 := by
  rw [a.1,a.2,b.1,b.2,c,balance,fresh]
  exact ⟨rfl,by decide,rfl,rfl,Nat.sub_self _⟩

/-! 1Ch.8.29 1Ch.8.30 1Ch.8.31 1Ch.8.32 1Ch.9.35 1Ch.9.36 1Ch.9.37 1Ch.9.38 | jeiel-gibeon abdon-h5658j zur kish-gibeon baal-h1168b nadab-h5070j gedor-h1446i ahio-h0283i zecher mikloth ner-gibeon gibeon maacah-h4601n shimeah-h8039 jerusalem | Who dwelt in Gabaon?
Jehiel and Maacha appear in the second register. Inserting Ner after Baal raises the count from nine to ten. Removing that one key restores the earlier sequence, including the correspondence of Zacher and Zacharias. -/
theorem jehiel (early late : Talmud.Person → List Talmud.Person)
    (fatherOf : Catalog.Entry → Talmud.Person)
    (wife father : Talmud.Person → Talmud.Person)
    (residence : Talmud.Person → Catalog.Entry)
    (a : early Catalog.«jeiel-gibeon» = [Catalog.«abdon-h5658j»,Catalog.zur,Catalog.«kish-gibeon»,Catalog.«baal-h1168b»,
       Catalog.«nadab-h5070j»,Catalog.«gedor-h1446i»,Catalog.«ahio-h0283i»,Catalog.zecher,
       Catalog.mikloth])
    (b : late Catalog.«jeiel-gibeon» = [Catalog.«abdon-h5658j»,Catalog.zur,Catalog.«kish-gibeon»,Catalog.«baal-h1168b»,
       Catalog.«ner-gibeon»,Catalog.«nadab-h5070j»,Catalog.«gedor-h1446i»,Catalog.«ahio-h0283i»,
       Catalog.zecher,Catalog.mikloth])
    (c : fatherOf Catalog.gibeon = Catalog.«jeiel-gibeon» ∧ wife Catalog.«jeiel-gibeon» = Catalog.«maacah-h4601n»)
    (d : father Catalog.«shimeah-h8039» = Catalog.mikloth ∧ residence Catalog.mikloth = Catalog.jerusalem) :
    let head := fatherOf Catalog.gibeon
    (late head).length = 10 ∧ (early head).length = 9 ∧ (late head)[4]? = some Catalog.«ner-gibeon» ∧
    (late head).erase Catalog.«ner-gibeon» = early head ∧ wife head = Catalog.«maacah-h4601n» ∧
    (late head).getLast? = some (father Catalog.«shimeah-h8039») ∧ residence (father Catalog.«shimeah-h8039») ≠ Catalog.gibeon := by
  dsimp only
  rw [c.1,a,b,c.2,d.1,d.2]
  decide

/-! 1Ch.8.33 1Ch.8.34 1Ch.8.35 1Ch.8.36 1Ch.8.37 1Ch.8.38 1Ch.9.39 1Ch.9.40 1Ch.9.41 1Ch.9.42 1Ch.9.43 1Ch.9.44 | ner-father-kish kish saul jonathan mephibosheth micah-h4318h ahaz-h0271h jehoaddah zimri-h2174h moza binea raphah eleasah azel malchi-shua abinadab ish-bosheth pithon melech tarea alemeth azmaveth azrikam bocheru ishmael-h3458i sheariah obadiah-h5662j hanan | Is Saul’s line repeated?
The registers agree on the chain from Ner through Saul and Jonathan down to Asel. The keys for Joada and Jara coincide, as do those for Rapha and Raphaia. The six names at the end are the same. -/
theorem repeated (earlier later : List Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (a : earlier = [Catalog.«ner-father-kish»,Catalog.kish,Catalog.saul,Catalog.jonathan,
       Catalog.mephibosheth,Catalog.«micah-h4318h»,Catalog.«ahaz-h0271h»,Catalog.jehoaddah,
       Catalog.«zimri-h2174h»,Catalog.moza,Catalog.binea,Catalog.raphah,Catalog.eleasah,
       Catalog.azel])
    (b : later = [Catalog.«ner-father-kish»,Catalog.kish,Catalog.saul] ++ (sons Catalog.saul).take 1 ++
       [Catalog.mephibosheth,Catalog.«micah-h4318h»] ++ (sons Catalog.«micah-h4318h»).drop 3 ++
       [Catalog.jehoaddah] ++ (sons Catalog.jehoaddah).drop 2 ++ [Catalog.moza,Catalog.binea,Catalog.raphah,Catalog.eleasah,Catalog.azel])
    (s : sons Catalog.saul = [Catalog.jonathan,Catalog.«malchi-shua»,Catalog.abinadab,Catalog.«ish-bosheth»])
    (m : sons Catalog.«micah-h4318h» = [Catalog.pithon,Catalog.melech,Catalog.tarea,Catalog.«ahaz-h0271h»])
    (j : sons Catalog.jehoaddah = [Catalog.alemeth,Catalog.azmaveth,Catalog.«zimri-h2174h»])
    (z : sons Catalog.azel = [Catalog.azrikam,Catalog.bocheru,Catalog.«ishmael-h3458i»,Catalog.sheariah,
       Catalog.«obadiah-h5662j»,Catalog.hanan]) :
    earlier = later ∧ earlier.length = 14 ∧ later.Nodup ∧
    later[3]? = (sons Catalog.saul).head? ∧ later[6]? = (sons Catalog.«micah-h4318h»).getLast? ∧
    later[8]? = (sons Catalog.jehoaddah).getLast? ∧ later.getLast? = some Catalog.azel ∧
    (sons Catalog.saul ++ sons Catalog.azel).length = saulsSons.length + asel.length := by
  rw [a,b,s,m,j,z]
  decide

end Bible.OneChroniclesReturn

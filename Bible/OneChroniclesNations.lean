import Bible.Catalog

namespace Bible.OneChroniclesNations

-- From Adam to Noe and his sons (1:1–4).
def adamToNoe : List String :=
  ["Adam", "Seth", "Enos", "Cainan", "Malaleel", "Jared", "Henoc", "Mathusale", "Lamech", "Noe"]

-- From Sem to Abram (1:24–27).
def semToAbram : List String := ["Sem", "Arphaxad", "Sale", "Heber", "Phaleg", "Ragau", "Serug", "Nachor", "Thare", "Abram"]

-- The sons of Japheth, Cham and Sem as listed (1:5, 1:8, 1:17).
def japheth : List String := ["Gomer", "Magog", "Madai", "Javan", "Thubal", "Mosoch", "Thiras"]
def cham : List String := ["Chus", "Mesrai", "Phut", "Chanaan"]
def sem : List String := ["Elam", "Asur", "Arphaxad", "Lud", "Aram", "Hus", "Hul", "Gether", "Mosoch"]

-- The sons of Jectan (1:20–23).
def jectan : List String :=
  ["Elmodad", "Saleph", "Asarmoth", "Jare", "Adoram", "Usal", "Decla", "Hebal", "Abimael", "Saba", "Ophir", "Hevila", "Jobab"]

-- The sons of Ismahel (1:29–31).
def ismahel : List String :=
  ["Nabajoth", "Cedar", "Adbeel", "Mabsam", "Masma", "Duma", "Massa", "Hadad", "Thema", "Jetur", "Naphis", "Cedma"]

-- The kings of Edom in order (1:43–50).
def edomKings : List String := ["Bale", "Jobab", "Husam", "Adad son of Badad", "Semla", "Saul", "Balanan", "Adad"]

-- The dukes of Edom (1:51–54).
def edomDukes : List String :=
  ["Thamna", "Alva", "Jetheth", "Oolibama", "Ela", "Phinon", "Cenez", "Theman", "Mabsar", "Magdiel", "Hiram"]

-- The sons of Isai in order of birth (2:13–15).
def isai : List String := ["Eliab", "Abinadab", "Simmaa", "Nathanael", "Raddai", "Asom", "David"]

/-! 1Ch.1.1 1Ch.1.2 1Ch.1.3 1Ch.1.4 | adam seth enosh kenan mahalalel jared enoch methuselah lamech noah shem ham japheth | How many generations from Adam to Noe?
The first ten names end at Noe. Adding his three sons would count the first branching generation too. -/
theorem tenToNoe (line  :  List Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (chain : line = [Catalog.adam,Catalog.seth,Catalog.enosh,Catalog.kenan,Catalog.mahalalel,
       Catalog.jared,Catalog.enoch,Catalog.methuselah,Catalog.lamech,Catalog.noah])
    (branch : sons Catalog.noah = [Catalog.shem,Catalog.ham,Catalog.japheth]) :
    line.length = adamToNoe.length ∧ line.length = 10 ∧ line.getLast? = some Catalog.noah ∧
    (line ++ sons Catalog.noah).length = 13 ∧ (line ++ sons Catalog.noah).Nodup := by
  rw [chain,branch]
  decide

/-! 1Ch.1.5 1Ch.1.6 1Ch.1.7 | japheth gomer magog-h4031g madai javan tubal-h8422g meshech-h4902g tiras ashkenaz riphath togarmah elishah tarshish-h8659g kittim dodanim | How many sons had Japheth?
Seven sons are named. The two further groups under Gomer and Javan together have as many entries as their fathers’ whole generation. -/
theorem sevenOfJapheth (roll : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (j : roll Catalog.japheth = [.inl Catalog.gomer,.inl Catalog.«magog-h4031g»,.inl Catalog.madai,.inl Catalog.javan,
       .inl Catalog.«tubal-h8422g»,.inl Catalog.«meshech-h4902g»,.inl Catalog.tiras])
    (g : roll Catalog.gomer = [.inl Catalog.ashkenaz,.inl Catalog.riphath,.inl Catalog.togarmah])
    (v : roll Catalog.javan = [.inl Catalog.elishah,.inl Catalog.«tarshish-h8659g»,.inr Catalog.kittim,
       .inr Catalog.dodanim]) :
    (roll Catalog.japheth).length = japheth.length ∧ japheth.length = 7 ∧
    (roll Catalog.gomer ++ roll Catalog.javan).length = (roll Catalog.japheth).length ∧
    .inl Catalog.javan ∈ roll Catalog.japheth := by
  rw [j,g,v]
  decide

/-! 1Ch.1.8 1Ch.1.9 1Ch.1.10 | ham cush-h3568g egypt-h4714h put canaan-h3667g seba havilah-h2341h sabtah raamah sabteca sheba-h7614g dedan-h1719b nimrod | Who was mighty upon earth?
Chus heads the four names under Cham. Nemrod appears in a separate birth notice after the five names under Chus and two under Regma. -/
theorem nemrod (names : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (mighty : Talmud.Person → Prop)
    (h : names Catalog.ham = [Catalog.«cush-h3568g»,Catalog.«egypt-h4714h»,Catalog.put,Catalog.«canaan-h3667g»])
    (c : names Catalog.«cush-h3568g» = [Catalog.seba,Catalog.«havilah-h2341h»,Catalog.sabtah,Catalog.raamah,Catalog.sabteca])
    (r : names Catalog.raamah = [Catalog.«sheba-h7614g»,Catalog.«dedan-h1719b»])
    (birth : father Catalog.nimrod = Catalog.«cush-h3568g»)
    (deed : mighty Catalog.nimrod) :
    mighty Catalog.nimrod ∧ (names Catalog.ham).head? = some (father Catalog.nimrod) ∧
    (names Catalog.ham).length = cham.length ∧ Catalog.nimrod ∉ names (father Catalog.nimrod) ∧
    Catalog.raamah ∈ names (father Catalog.nimrod) ∧ (names Catalog.raamah).length = 2 := by
  rw [h,birth,c,r]
  exact ⟨deed,by decide⟩

/-! 1Ch.1.11 1Ch.1.12 1Ch.1.13 1Ch.1.14 1Ch.1.15 1Ch.1.16 | egypt-h4714h ludim anamim lehabim naphtuhim pathrusim casluhim philistine caphtorim canaan-h3667g sidon-h6721g heth jebusites amorites girgashite hivites arkites sinites arvadites zemarites hamathites | Whom did Chanaan beget?
Sidon heads eleven names. The two lists under Mesraim and Chanaan count people and groups together. The notice about the Philistines is embedded in the first list. -/
theorem chanaan (branches : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (m : branches Catalog.«egypt-h4714h» = [.inr Catalog.ludim,.inr Catalog.anamim,.inr Catalog.lehabim,.inr Catalog.naphtuhim,
       .inr Catalog.pathrusim,.inr Catalog.casluhim,.inl Catalog.philistine,
       .inr Catalog.caphtorim])
    (c : branches Catalog.«canaan-h3667g» = [.inl Catalog.«sidon-h6721g»,.inl Catalog.heth,.inr Catalog.jebusites,
       .inr Catalog.amorites,.inr Catalog.girgashite,.inr Catalog.hivites,.inr Catalog.arkites,
       .inr Catalog.sinites,.inr Catalog.arvadites,.inr Catalog.zemarites,
       .inr Catalog.hamathites]) :
    (branches Catalog.«canaan-h3667g»).head? = some (.inl Catalog.«sidon-h6721g») ∧
    (branches Catalog.«canaan-h3667g»).length = 11 ∧ .inl Catalog.philistine ∈ branches Catalog.«egypt-h4714h» ∧
    .inl Catalog.philistine ∉ branches Catalog.«canaan-h3667g» := by
  rw [m,c]
  decide

/-! 1Ch.1.17 1Ch.1.18 1Ch.1.19 | shem elam-h5867c asshur arpachshad lud aram uz-h5780g hul gether mash shelah eber peleg joktan | Why was Phaleg so named?
The nine names under Sem include Arphaxad. The line through Sale reaches Heber. The division in Phaleg’s days supplies the explanation of the first of Heber’s two names. -/
theorem phaleg (list : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (divisionInDays : Talmud.Person → Prop)
    (s : list Catalog.shem = [Catalog.«elam-h5867c»,Catalog.asshur,Catalog.arpachshad,Catalog.lud,Catalog.aram,
       Catalog.«uz-h5780g»,Catalog.hul,Catalog.gether,Catalog.mash])
    (a : father Catalog.shelah = Catalog.arpachshad)
    (e : father Catalog.eber = Catalog.shelah)
    (brothers : list Catalog.eber = [Catalog.peleg,Catalog.joktan])
    (reason : divisionInDays Catalog.peleg) :
    (list Catalog.shem).length = sem.length ∧ father (father Catalog.eber) ∈ list Catalog.shem ∧
    ∃ p, (list Catalog.eber).head? = some p ∧ divisionInDays p ∧ Catalog.joktan ∈ list Catalog.eber ∧ p ≠ Catalog.joktan := by
  rw [s,e,a,brothers]
  exact ⟨rfl,by decide,Catalog.peleg,rfl,reason,by decide⟩

/-! 1Ch.1.20 1Ch.1.21 1Ch.1.22 1Ch.1.23 | joktan almodad sheleph hazarmaveth jerah hadoram uzal diklah obal abimael sheba-h7614h ophir-h0211g havilah jobab-h3103g | How many sons had Jectan?
The four successive groups contain four, three, three and three sons. Ophir opens the last group. -/
theorem jectanThirteen (sons : Talmud.Person → List Talmud.Person)
    (h : sons Catalog.joktan = [Catalog.almodad,Catalog.sheleph,Catalog.hazarmaveth,Catalog.jerah,Catalog.hadoram,
       Catalog.uzal,Catalog.diklah,Catalog.obal,Catalog.abimael,Catalog.«sheba-h7614h»,
       Catalog.«ophir-h0211g»,Catalog.havilah,Catalog.«jobab-h3103g»]) :
    (sons Catalog.joktan).length = jectan.length ∧ jectan.length = 13 ∧
    (sons Catalog.joktan).Nodup ∧ (sons Catalog.joktan).drop 10 = [Catalog.«ophir-h0211g»,Catalog.havilah,Catalog.«jobab-h3103g»] := by
  rw [h]
  decide

/-! 1Ch.1.24 1Ch.1.25 1Ch.1.26 1Ch.1.27 | shem arpachshad shelah eber peleg reu serug nahor-h5152g terah abraham | How many from Sem to Abram?
The final name Abram is glossed as Abraham. The two spellings give one last generation. -/
theorem semTen (line : List Talmud.Person)
    (h : line = [Catalog.shem,Catalog.arpachshad,Catalog.shelah,Catalog.eber,Catalog.peleg,
       Catalog.reu,Catalog.serug,Catalog.«nahor-h5152g»,Catalog.terah,Catalog.abraham]) :
    line.length = semToAbram.length ∧ line.length = 10 ∧ line.Nodup ∧
    line.getLast? = some Catalog.abraham ∧ ¬ (line ++ [Catalog.abraham]).Nodup := by
  rw [h]
  decide

/-! 1Ch.1.28 1Ch.1.29 1Ch.1.30 1Ch.1.31 | abraham isaac ishmael nebaioth kedar adbeel mibsam mishma-h4927g dumah massa hadad-h2301 tema-h8485g jetur naphish kedemah | How many sons had Ismahel?
Isaac and Ismahel are listed together. Nabajoth is first among the twelve in the second branch. -/
theorem ismahelTwelve (sons : Talmud.Person → List Talmud.Person)
    (root : sons Catalog.abraham = [Catalog.isaac,Catalog.ishmael])
    (branch : sons Catalog.ishmael = [Catalog.nebaioth,Catalog.kedar,Catalog.adbeel,Catalog.mibsam,Catalog.«mishma-h4927g»,
       Catalog.dumah,Catalog.massa,Catalog.«hadad-h2301»,Catalog.«tema-h8485g»,Catalog.jetur,
       Catalog.naphish,Catalog.kedemah]) :
    (sons Catalog.abraham).getLast? = some Catalog.ishmael ∧ (sons Catalog.ishmael).head? = some Catalog.nebaioth ∧
    (sons Catalog.ishmael).length = ismahel.length ∧ ismahel.length = 12 ∧ (sons Catalog.ishmael).Nodup := by
  rw [root,branch]
  decide

/-! 1Ch.1.32 1Ch.1.33 | abraham keturah zimran jokshan medan midian-h4080g ishbak shuah sheba-h7614i dedan-h1719c asshurim letushim leummim ephah epher hanoch-h2585i abida eldaah | How many sons had Cetura?
Six sons of Abraham and Cetura are followed by two names under Jecsan and five under Madian. Douay also supplies three under Dadan in this verse. -/
theorem cetura (byMother : Talmud.Person → Talmud.Person → List Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (tribes : Talmud.Person → List Catalog.Entry)
    (root : byMother Catalog.abraham Catalog.keturah = [Catalog.zimran,Catalog.jokshan,Catalog.medan,Catalog.«midian-h4080g»,Catalog.ishbak,
       Catalog.shuah])
    (j : sons Catalog.jokshan = [Catalog.«sheba-h7614i»,Catalog.«dedan-h1719c»])
    (d : tribes Catalog.«dedan-h1719c» = [Catalog.asshurim,Catalog.letushim,Catalog.leummim])
    (m : sons Catalog.«midian-h4080g» = [Catalog.ephah,Catalog.epher,Catalog.«hanoch-h2585i»,Catalog.abida,Catalog.eldaah]) :
    (byMother Catalog.abraham Catalog.keturah).length = 6 ∧ Catalog.jokshan ∈ byMother Catalog.abraham Catalog.keturah ∧
    Catalog.«midian-h4080g» ∈ byMother Catalog.abraham Catalog.keturah ∧ (sons Catalog.jokshan ++ sons Catalog.«midian-h4080g»).length = 7 ∧
    Catalog.«dedan-h1719c» ∈ sons Catalog.jokshan ∧ (tribes Catalog.«dedan-h1719c»).length = 3 := by
  rw [root,j,m,d]
  decide

/-! 1Ch.1.34 1Ch.1.35 1Ch.1.36 1Ch.1.37 | isaac abraham esau israel eliphaz reuel jeush jalam korah-h7141g teman omar zepho gatam kenaz-h7073g amalek-h6002h nahath zerah-h2226g shammah mizzah a-wife-of-eliphaz timna | Who were the sons of Esau?
Esau and Israel stand together under Isaac. Five names follow Esau. Under Eliphaz, the last of six is Amalec by Thamna. The register gives four under Rahuel. The distinction between the unnamed mother in the index and Thamna is a premise of this reading. -/
theorem esau (children : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (a : father Catalog.isaac = Catalog.abraham)
    (i : children Catalog.isaac = [Catalog.esau,Catalog.israel])
    (e : children Catalog.esau = [Catalog.eliphaz,Catalog.reuel,Catalog.jeush,Catalog.jalam,Catalog.«korah-h7141g»])
    (l : children Catalog.eliphaz = [Catalog.teman,Catalog.omar,Catalog.zepho,Catalog.gatam,Catalog.«kenaz-h7073g»,
       Catalog.«amalek-h6002h»])
    (r : children Catalog.reuel = [Catalog.nahath,Catalog.«zerah-h2226g»,Catalog.shammah,Catalog.mizzah])
    (t : mother Catalog.teman = Catalog.«a-wife-of-eliphaz»)
    (n : mother Catalog.«amalek-h6002h» = Catalog.timna) :
    (father Catalog.isaac = Catalog.abraham ∧ Catalog.esau ∈ children Catalog.isaac ∧ Catalog.israel ∈ children Catalog.isaac) ∧
    (children Catalog.esau).length = 5 ∧ (children Catalog.esau).take 2 = [Catalog.eliphaz,Catalog.reuel] ∧
    (children Catalog.eliphaz ++ children Catalog.reuel).length = 10 ∧
    (children Catalog.eliphaz).getLast? = some Catalog.«amalek-h6002h» ∧ mother Catalog.teman ≠ mother Catalog.«amalek-h6002h» := by
  rw [i,a,e,l,r,t,n]
  decide

/-! 1Ch.1.38 1Ch.1.39 1Ch.1.40 1Ch.1.41 1Ch.1.42 | seir-h8165b lotan shobal zibeon ana-seir dishon ezer dishan hori hemam timna alvan manahath ebal shepho onam-h0208g aiah-h0345g anah dishon-h1787h hemdan eshban ithran-h3506g cheran bilhan zaavan akan uz-h5780i aran | Which names repeat in successive generations of Seir’s family?
The seven sons include Ana and Dison. The Ana following Aia, and his son Dison, have separate keys. The branch with four names follows the same allocation as the parallel list in Genesis 36. -/
theorem seir (sons : Talmud.Person → List Talmud.Person)
    (sister : Talmud.Person → Talmud.Person → Prop)
    (roll : sons Catalog.«seir-h8165b» = [Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.«ana-seir»,Catalog.dishon,
       Catalog.ezer,Catalog.dishan])
    (lot : sons Catalog.lotan = [Catalog.hori,Catalog.hemam])
    (sibling : sister Catalog.timna Catalog.lotan)
    (sobal : sons Catalog.shobal = [Catalog.alvan,Catalog.manahath,Catalog.ebal,Catalog.shepho,Catalog.«onam-h0208g»])
    (sebeon : sons Catalog.zibeon = [Catalog.«aiah-h0345g»,Catalog.anah])
    (son : sons Catalog.anah = [Catalog.«dishon-h1787h»])
    (dison : sons Catalog.dishon = [Catalog.hemdan,Catalog.eshban,Catalog.«ithran-h3506g»,Catalog.cheran])
    (eser : sons Catalog.ezer = [Catalog.bilhan,Catalog.zaavan,Catalog.akan])
    (disan : sons Catalog.dishan = [Catalog.«uz-h5780i»,Catalog.aran]) :
    (sons Catalog.«seir-h8165b»).length = 7 ∧ Catalog.anah ∉ sons Catalog.«seir-h8165b» ∧ Catalog.anah ∈ sons Catalog.zibeon ∧
    (sons Catalog.anah).head? = some Catalog.«dishon-h1787h» ∧ Catalog.«dishon-h1787h» ∉ sons Catalog.«seir-h8165b» ∧
    (∃ p ∈ sons Catalog.«seir-h8165b», sister Catalog.timna p) ∧
    ([Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.dishon,Catalog.ezer,
       Catalog.dishan].map (fun p => (sons p).length)) = [2,5,2,4,3,2] := by
  rw [roll,sebeon,son]
  refine ⟨by decide,by decide,by decide,rfl,by decide,⟨Catalog.lotan,by decide,sibling⟩,?_⟩
  simp only [List.map_cons,List.map_nil,lot,sobal,sebeon,dison,eser,disan]
  rfl

/-! 1Ch.1.43 1Ch.1.44 1Ch.1.45 1Ch.1.46 1Ch.1.47 1Ch.1.48 1Ch.1.49 1Ch.1.50 | edom israel bela-h1106g jobab husham hadad-h1908g samlah shaul baal-hanan hadad-h1908h beor-h1160g dinhabah zerah-h2226h bozrah teman bedad avith midian moab masrekah rehoboth euphrates achbor-h5907g pau mehetabel matred mezahab | How many kings reigned in Edom before Israel had a king?
Eight reigns are listed before a king in Israel. The two Adads are fourth and eighth, at Avith and Phau. Saul of Rohoboth by the river comes sixth. The river key follows the geographical index. -/
theorem eightKings (before : Catalog.Entry → Talmud.Person → List Talmud.Person)
    (seat : Talmud.Person → Catalog.Entry)
    (father ancestor : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Talmud.Person)
    (wife : Talmud.Person → Talmud.Person)
    (defeated : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (byRiver : Catalog.Entry → Catalog.Entry → Prop)
    (roll : before Catalog.edom Catalog.israel = [Catalog.«bela-h1106g»,Catalog.jobab,Catalog.husham,Catalog.«hadad-h1908g»,Catalog.samlah,
       Catalog.shaul,Catalog.«baal-hanan»,Catalog.«hadad-h1908h»])
    (first : father Catalog.«bela-h1106g» = Catalog.«beor-h1160g» ∧ seat Catalog.«bela-h1106g» = Catalog.dinhabah)
    (second : father Catalog.jobab = Catalog.«zerah-h2226h» ∧ seat Catalog.jobab = Catalog.bozrah)
    (third : origin Catalog.husham = Catalog.teman)
    (fourth : father Catalog.«hadad-h1908g» = Catalog.bedad ∧ seat Catalog.«hadad-h1908g» = Catalog.avith ∧ defeated Catalog.«hadad-h1908g» Catalog.midian Catalog.moab)
    (fifth : seat Catalog.samlah = Catalog.masrekah)
    (sixth : seat Catalog.shaul = Catalog.rehoboth ∧ byRiver Catalog.rehoboth Catalog.euphrates)
    (seventh : father Catalog.«baal-hanan» = Catalog.«achbor-h5907g»)
    (last : seat Catalog.«hadad-h1908h» = Catalog.pau ∧ wife Catalog.«hadad-h1908h» = Catalog.mehetabel)
    (descent : ancestor Catalog.mehetabel = Catalog.matred ∧ ancestor Catalog.matred = Catalog.mezahab) :
    let kings := before Catalog.edom Catalog.israel
    kings.length = edomKings.length ∧ kings.length = 8 ∧ kings.Nodup ∧
    kings[3]? = some Catalog.«hadad-h1908g» ∧ kings[7]? = some Catalog.«hadad-h1908h» ∧
    seat Catalog.«hadad-h1908g» ≠ seat Catalog.«hadad-h1908h» ∧ defeated Catalog.«hadad-h1908g» Catalog.midian Catalog.moab ∧
    kings[5]? = some Catalog.shaul ∧ byRiver (seat Catalog.shaul) Catalog.euphrates ∧
    ancestor (ancestor (wife Catalog.«hadad-h1908h»)) = Catalog.mezahab ∧
    [father Catalog.«bela-h1106g», father Catalog.jobab, origin Catalog.husham, father Catalog.«hadad-h1908g», father Catalog.«baal-hanan»].Nodup ∧
    [seat Catalog.«bela-h1106g»,seat Catalog.jobab,seat Catalog.samlah,seat Catalog.shaul].Nodup := by
  dsimp only
  rw [roll,first.1,first.2,second.1,second.2,third,fourth.1,fourth.2.1,fifth,sixth.1,seventh,last.1,last.2,descent.1,descent.2]
  exact ⟨by decide,rfl,by decide,rfl,rfl,by decide,fourth.2.2,rfl,sixth.2,rfl,by decide⟩

/-! 1Ch.1.51 1Ch.1.52 1Ch.1.53 1Ch.1.54 | edom hadad-h1908h timna alvah jetheth oholibamah elah-h0425g pinon kenaz-h7073g teman mibzar magdiel iram | What followed the kings of Edom?
The list after the last Adad gives eleven dukes. This is three more names than the preceding royal list. -/
theorem elevenDukes (dukesAfter : Catalog.Entry → Talmud.Person → List Talmud.Person)
    (d : dukesAfter Catalog.edom Catalog.«hadad-h1908h» = [Catalog.timna,Catalog.alvah,Catalog.jetheth,Catalog.oholibamah,Catalog.«elah-h0425g»,
       Catalog.pinon,Catalog.«kenaz-h7073g»,Catalog.teman,Catalog.mibzar,Catalog.magdiel,
       Catalog.iram]) :
    (dukesAfter Catalog.edom Catalog.«hadad-h1908h»).length = edomDukes.length ∧
    edomDukes.length = edomKings.length + 3 ∧ (dukesAfter Catalog.edom Catalog.«hadad-h1908h»).length = 11 ∧
    (dukesAfter Catalog.edom Catalog.«hadad-h1908h»).Nodup := by
  rw [d]
  decide

/-! 1Ch.2.1 1Ch.2.2 | israel reuben simeon levi judah issachar zebulun dan-h1835h joseph benjamin naphtali gad asher | How many sons of Israel?
The two lines give six names each. Together they contain twelve different sons, with Joseph before Benjamin. -/
theorem twelveSons (sons : Talmud.Person → List Talmud.Person)
    (r : sons Catalog.israel = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,
       Catalog.zebulun,Catalog.«dan-h1835h»,Catalog.joseph,Catalog.benjamin,Catalog.naphtali,
       Catalog.gad,Catalog.asher]) :
    (sons Catalog.israel).length = 12 ∧ (sons Catalog.israel).Nodup ∧
    ((sons Catalog.israel).take 6).length = ((sons Catalog.israel).drop 6).length ∧
    ((sons Catalog.israel).drop 7).take 2 = [Catalog.joseph,Catalog.benjamin] := by
  rw [r]
  decide

/-! 1Ch.2.3 1Ch.2.4 | shua canaan bath-shua judah er onan shelah-h7956 tamar-h8559g perez zerah | How many sons had Juda?
Three by the daughter of Sue and two by Thamar give five different sons. Her is first in the first group. -/
theorem judaFive (sons : Talmud.Person → Talmud.Person → List Talmud.Person)
    (daughter : Talmud.Person → Catalog.Entry → Talmud.Person)
    (a : daughter Catalog.shua Catalog.canaan = Catalog.«bath-shua»)
    (b : sons Catalog.judah Catalog.«bath-shua» = [Catalog.er,Catalog.onan,Catalog.«shelah-h7956»])
    (c : sons Catalog.judah Catalog.«tamar-h8559g» = [Catalog.perez,Catalog.zerah]) :
    let first := sons Catalog.judah (daughter Catalog.shua Catalog.canaan)
    let both := first ++ sons Catalog.judah Catalog.«tamar-h8559g»
    first.head? = some Catalog.er ∧ both.Nodup ∧ both.length = 5 ∧ both.drop 3 = [Catalog.perez,Catalog.zerah] := by
  rw [a,b,c]
  decide

/-! 1Ch.2.5 1Ch.2.6 1Ch.2.7 1Ch.2.8 | perez hezron hamul zerah zabdi ethan heman-h1968h calcol dara carmi-h3756h achan israel azariah-h5838i | Who troubled Israel?
Achar is named under Charmi as the one who troubled Israel. The first two lists give two sons to Phares and five to Zara. The following notice about Azarias belongs to Ethan’s branch. -/
theorem achar (sons : Talmud.Person → List Talmud.Person)
    (troubles : Talmud.Person → Talmud.Person → Prop)
    (a : sons Catalog.perez = [Catalog.hezron,Catalog.hamul])
    (b : sons Catalog.zerah = [Catalog.zabdi,Catalog.ethan,Catalog.«heman-h1968h»,Catalog.calcol,Catalog.dara])
    (c : sons Catalog.«carmi-h3756h» = [Catalog.achan])
    (d : troubles Catalog.achan Catalog.israel)
    (e : sons Catalog.ethan = [Catalog.«azariah-h5838i»]) :
    (sons Catalog.zerah).length = (sons Catalog.perez).length + 3 ∧ (sons Catalog.zerah).length = 5 ∧
    (∃ p ∈ sons Catalog.«carmi-h3756h», troubles p Catalog.israel) ∧
    (∃ p ∈ sons Catalog.zerah, Catalog.«azariah-h5838i» ∈ sons p) := by
  rw [b,a,c]
  exact ⟨rfl,rfl,⟨Catalog.achan,by decide,d⟩,⟨Catalog.ethan,by decide,by rw [e]; decide⟩⟩

/-! 1Ch.2.9 1Ch.2.10 1Ch.2.11 1Ch.2.12 | jerahmeel hezron ram caleb-h3612h a-wife-of-hezron amminadab nahshon judah salmon boaz obed jesse | How many father-to-child steps lead from Hesron to Isai along Ram’s branch?
Ram is one of three sons in the opening verse. The register indexes their unnamed mother. Counting from Isai gives two steps to Booz, four to Nahasson, prince of Juda, and seven to Hesron. -/
theorem toIsai (father mother : Talmud.Person → Talmud.Person)
    (prince : Talmud.Person → Talmud.Person)
    (brothers : father Catalog.jerahmeel = Catalog.hezron ∧ father Catalog.ram = Catalog.hezron ∧ father Catalog.«caleb-h3612h» = Catalog.hezron)
    (birth : mother Catalog.ram = Catalog.«a-wife-of-hezron»)
    (princes : father Catalog.amminadab = Catalog.ram ∧ father Catalog.nahshon = Catalog.amminadab ∧ prince Catalog.judah = Catalog.nahshon)
    (line : father Catalog.salmon = Catalog.nahshon ∧ father Catalog.boaz = Catalog.salmon)
    (last : father Catalog.obed = Catalog.boaz ∧ father Catalog.jesse = Catalog.obed) :
    let up := fun p => father (father p)
    up Catalog.jesse = Catalog.boaz ∧ up (up Catalog.jesse) = prince Catalog.judah ∧
    mother (up (up (up Catalog.jesse))) = Catalog.«a-wife-of-hezron» ∧
    father (up (up (up Catalog.jesse))) = Catalog.hezron ∧ father Catalog.jerahmeel = father Catalog.«caleb-h3612h» := by
  simp [brothers.1,brothers.2.1,brothers.2.2,birth,princes.1,princes.2.1,princes.2.2,line.1,line.2,last.1,last.2]

/-! 1Ch.2.13 1Ch.2.14 1Ch.2.15 | jesse eliab abinadab-h0041i shimeah nethanel-h5417h raddai ozem david | Which son of Isai was David?
David follows six named brothers. He is seventh in the order given here. -/
theorem davidSeventh (sons : Talmud.Person → List Talmud.Person)
    (list : sons Catalog.jesse = [Catalog.eliab,Catalog.«abinadab-h0041i»,Catalog.shimeah,Catalog.«nethanel-h5417h»,
       Catalog.raddai,Catalog.ozem,Catalog.david]) :
    (sons Catalog.jesse).length = isai.length ∧ (sons Catalog.jesse).drop 6 = [Catalog.david] ∧
    Catalog.david ∉ (sons Catalog.jesse).take 6 ∧ (sons Catalog.jesse).head? = some Catalog.eliab := by
  rw [list]
  decide

/-! 1Ch.2.16 1Ch.2.17 | zeruiah abishai joab asahel abigail-h0026h amasa jether ishmael | Who were the sons of Sarvia?
Abisai, Joab and Asael belong to Sarvia’s list. Amasa, son of Jether the Ismahelite, belongs to the family of her sister Abigail. -/
theorem sarvia (children : Talmud.Person → List Talmud.Person)
    (father people : Talmud.Person → Talmud.Person)
    (s : children Catalog.zeruiah = [Catalog.abishai,Catalog.joab,Catalog.asahel])
    (a : children Catalog.«abigail-h0026h» = [Catalog.amasa])
    (f : father Catalog.amasa = Catalog.jether)
    (i : people Catalog.jether = Catalog.ishmael) :
    (children Catalog.zeruiah).length = 3 ∧ Catalog.amasa ∉ children Catalog.zeruiah ∧
    ∃ p ∈ children Catalog.«abigail-h0026h», people (father p) = Catalog.ishmael := by
  rw [s,a]
  exact ⟨rfl,by decide,Catalog.amasa,by decide,by rw [f,i]⟩

/-! 1Ch.2.18 1Ch.2.19 1Ch.2.20 | caleb-h3612h azubah jerioth jesher shobab-h7727h ardon hezron hur ephrathah uri bezalel | From Caleb to Beseleel?
The register passes from Azuba and Jerioth to Ephrata and Hur. From Bezeleel it takes three paternal steps to Caleb and four to Hesron. -/
theorem beseleel (father mother : Talmud.Person → Talmud.Person)
    (household : Talmud.Person → List Talmud.Person)
    (former : household Catalog.«caleb-h3612h» = [Catalog.azubah,Catalog.jerioth,Catalog.jesher,Catalog.«shobab-h7727h»,Catalog.ardon])
    (a : father Catalog.«caleb-h3612h» = Catalog.hezron)
    (b : father Catalog.hur = Catalog.«caleb-h3612h» ∧ mother Catalog.hur = Catalog.ephrathah)
    (c : father Catalog.uri = Catalog.hur)
    (d : father Catalog.bezalel = Catalog.uri) :
    let grand := father (father Catalog.bezalel)
    father grand = Catalog.«caleb-h3612h» ∧ father (father grand) = Catalog.hezron ∧
    mother grand ∉ household Catalog.«caleb-h3612h» ∧ Catalog.azubah ∈ household Catalog.«caleb-h3612h» := by
  dsimp only
  rw [d,c,b.1,b.2,a,former]
  decide

/-! 1Ch.2.21 1Ch.2.22 1Ch.2.23 1Ch.2.24 | hezron daughter-of-machir machir gilead-h1568h segub jair gilead geshur syria havvoth-jair kenath caleb-h3612h ephrathah caleb-ephrathah ashhur abiah tekoa | How old was Hesron when he married Machir’s daughter?
Hesron married Machir’s daughter at sixty. Their son Segub was Jair’s father. Jair’s twenty-three cities and the notice of sixty with Canath are separate counts. The Hebrew place name in the final notice is indexed beside the two Douay names. The key for the daughter of Machir supplies a family role without assigning her a personal name. -/
theorem jair (age : Talmud.Person → Talmud.Person → Nat)
    (father mother : Talmud.Person → Talmud.Person)
    (cities : Talmud.Person → Catalog.Entry → Nat)
    (district : List Catalog.Entry → Nat)
    (atDeath : Talmud.Person → Talmud.Person → Catalog.Entry)
    (founder : Catalog.Entry → Talmud.Person)
    (a : age Catalog.hezron Catalog.«daughter-of-machir» = 60)
    (b : father Catalog.«daughter-of-machir» = Catalog.machir ∧ father Catalog.«gilead-h1568h» = Catalog.machir)
    (c : father Catalog.segub = Catalog.hezron ∧ mother Catalog.segub = Catalog.«daughter-of-machir»)
    (d : father Catalog.jair = Catalog.segub)
    (e : cities Catalog.jair Catalog.gilead = 23)
    (f : district [Catalog.geshur,Catalog.syria,Catalog.«havvoth-jair»,Catalog.kenath] = 60)
    (g : atDeath Catalog.«caleb-h3612h» Catalog.ephrathah = Catalog.«caleb-ephrathah»)
    (h : mother Catalog.ashhur = Catalog.abiah ∧ founder Catalog.tekoa = Catalog.ashhur) :
    age (father (father Catalog.jair)) (mother (father Catalog.jair)) = 60 ∧
    father (mother (father Catalog.jair)) = father Catalog.«gilead-h1568h» ∧
    district [Catalog.geshur,Catalog.syria,Catalog.«havvoth-jair»,Catalog.kenath] = cities Catalog.jair Catalog.gilead + 37 ∧
    mother (founder Catalog.tekoa) = Catalog.abiah ∧ atDeath Catalog.«caleb-h3612h» Catalog.ephrathah ≠ Catalog.tekoa := by
  rw [d,c.1,c.2,a,b.1,b.2,f,e,h.2,h.1,g]
  decide

/-! 1Ch.2.25 1Ch.2.26 1Ch.2.27 1Ch.2.28 1Ch.2.29 1Ch.2.30 1Ch.2.31 1Ch.2.32 1Ch.2.33 | jerahmeel hezron ram-h7410h bunah oren ozem-h0684h ahijah-h0281j onam a-wife-of-jerahmeel atarah maaz jamin-h3226h eker shammai jada nadab-h5070i abishur ahban molid abihail-h0032h seled appaim ishi sheshan ahlai-h0304g jether-h3500i jonathan-h3129g peleth zaza | Who were the sons of Jerameel?
Five sons appear in the opening list. Atara bears Onam, making six. In the later branches Saled and Jether die childless while Apphaim and Jonathan each continue a line. -/
theorem jerameel (sons : Talmud.Person → List Talmud.Person)
    (father mother : Talmud.Person → Talmud.Person)
    (start : father Catalog.jerahmeel = Catalog.hezron)
    (roll : sons Catalog.jerahmeel = [Catalog.«ram-h7410h»,Catalog.bunah,Catalog.oren,Catalog.«ozem-h0684h»,
       Catalog.«ahijah-h0281j»,Catalog.onam])
    (w : mother Catalog.«ram-h7410h» = Catalog.«a-wife-of-jerahmeel» ∧ mother Catalog.onam = Catalog.atarah)
    (a : sons Catalog.«ram-h7410h» = [Catalog.maaz,Catalog.«jamin-h3226h»,Catalog.eker])
    (b : sons Catalog.onam = [Catalog.shammai,Catalog.jada])
    (c : sons Catalog.shammai = [Catalog.«nadab-h5070i»,Catalog.abishur])
    (d : sons Catalog.abishur = [Catalog.ahban,Catalog.molid] ∧ mother Catalog.ahban = Catalog.«abihail-h0032h»)
    (e : sons Catalog.«nadab-h5070i» = [Catalog.seled,Catalog.appaim] ∧ sons Catalog.seled = [])
    (f : sons Catalog.appaim = [Catalog.ishi] ∧ sons Catalog.ishi = [Catalog.sheshan] ∧ father Catalog.«ahlai-h0304g» = Catalog.sheshan)
    (g : sons Catalog.jada = [Catalog.«jether-h3500i»,Catalog.«jonathan-h3129g»] ∧ sons Catalog.«jether-h3500i» = [])
    (h : sons Catalog.«jonathan-h3129g» = [Catalog.peleth,Catalog.zaza]) :
    (sons Catalog.jerahmeel).length = 6 ∧ (sons Catalog.jerahmeel).getLast? = some Catalog.onam ∧
    mother Catalog.«ram-h7410h» ≠ mother Catalog.onam ∧ father Catalog.jerahmeel ≠ mother Catalog.ahban ∧
    Catalog.shammai ∈ sons Catalog.onam ∧ Catalog.«nadab-h5070i» ∈ sons Catalog.shammai ∧ Catalog.appaim ∈ sons Catalog.«nadab-h5070i» ∧
    Catalog.ishi ∈ sons Catalog.appaim ∧ father Catalog.«ahlai-h0304g» ∈ sons Catalog.ishi ∧
    Catalog.«jonathan-h3129g» ∈ sons Catalog.jada ∧ sons Catalog.seled = sons Catalog.«jether-h3500i» ∧
    (sons Catalog.«ram-h7410h»).length = 3 ∧ (sons Catalog.abishur ++ sons Catalog.«jonathan-h3129g»).length = 4 := by
  rw [roll,w.1,w.2,start,d.2,b,c,e.1,f.1,f.2.2,f.2.1,g.1,e.2,g.2,a,d.1,h]
  decide

/-! 1Ch.2.34 1Ch.2.35 1Ch.2.36 1Ch.2.37 1Ch.2.38 1Ch.2.39 1Ch.2.40 1Ch.2.41 | sheshan egypt jarha attai nathan-h5416j zabad ephlal obed-h5744h jehu-h3058i azariah-h5838j helez-h2503h eleasah-h0501g sismai shallum-h7967i jekamiah elishama-h0476j | How did Sesan’s line continue?
Sesan had daughters. His Egyptian servant Jeraa married a daughter and the line runs from Ethei through thirteen names to Elisama. -/
theorem sesan (sons : Talmud.Person → List Talmud.Person)
    (servant : Talmud.Person → Catalog.Entry → Talmud.Person)
    (line : Talmud.Person → List Talmud.Person)
    (s : sons Catalog.sheshan = [])
    (j : servant Catalog.sheshan Catalog.egypt = Catalog.jarha)
    (chain : line Catalog.jarha = [Catalog.attai,Catalog.«nathan-h5416j»,Catalog.zabad,Catalog.ephlal,Catalog.«obed-h5744h»,
       Catalog.«jehu-h3058i»,Catalog.«azariah-h5838j»,Catalog.«helez-h2503h»,Catalog.«eleasah-h0501g»,
       Catalog.sismai,Catalog.«shallum-h7967i»,Catalog.jekamiah,Catalog.«elishama-h0476j»]) :
    let branch := line (servant Catalog.sheshan Catalog.egypt)
    Catalog.attai ∉ sons Catalog.sheshan ∧ branch.head? = some Catalog.attai ∧ branch.length = 13 ∧
    branch.Nodup ∧ branch.getLast? = some Catalog.«elishama-h0476j» := by
  rw [j,chain,s]
  decide

/-! 1Ch.2.42 1Ch.2.43 1Ch.2.44 1Ch.2.45 1Ch.2.46 1Ch.2.47 1Ch.2.48 1Ch.2.49 | jerahmeel caleb-h3612h achsah-h5915h ziph mesha hebron-h2275i mareshah-h4762i korah-h7141j tappuah-h8599a rekem shema jorkeam raham shammai-h8060h maon-h4584h beth-zur ephah-h5891h haran-h2771b moza-h4162g gazez gazez-h1495h jahdai regem jotham-h3147i geshan pelet-h6404g ephah-h5891i shaaph maacah-h4601l sheber tirhanah madmannah-h4089h shaaph-h8174h sheva machbenah gibea | Who was Caleb’s daughter?
Achsa is named as Caleb’s daughter. The two Gezez notices have different parent keys. They appear next to the six sons of Jahaddai and the two sons borne by Maacha. -/
theorem achsa (father brother : Talmud.Person → Talmud.Person)
    (founder : Catalog.Entry → Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (byMother : Talmud.Person → Talmud.Person → List Talmud.Person)
    (house : brother Catalog.jerahmeel = Catalog.«caleb-h3612h» ∧ father Catalog.«achsah-h5915h» = Catalog.«caleb-h3612h»)
    (a : founder Catalog.ziph = Catalog.mesha ∧ father Catalog.«hebron-h2275i» = Catalog.«mareshah-h4762i»)
    (b : sons Catalog.«hebron-h2275i» = [Catalog.«korah-h7141j»,Catalog.«tappuah-h8599a»,Catalog.rekem,Catalog.shema])
    (c : father Catalog.jorkeam = Catalog.raham ∧ father Catalog.raham = Catalog.shema)
    (d : father Catalog.«shammai-h8060h» = Catalog.rekem ∧ father Catalog.«maon-h4584h» = Catalog.«shammai-h8060h» ∧ founder Catalog.«beth-zur» = Catalog.«maon-h4584h»)
    (e : byMother Catalog.«caleb-h3612h» Catalog.«ephah-h5891h» = [Catalog.«haran-h2771b»,Catalog.«moza-h4162g»,Catalog.gazez])
    (f : father Catalog.«gazez-h1495h» = Catalog.«haran-h2771b» ∧ father Catalog.gazez = Catalog.«caleb-h3612h»)
    (g : sons Catalog.jahdai = [Catalog.regem,Catalog.«jotham-h3147i»,Catalog.geshan,Catalog.«pelet-h6404g»,
       Catalog.«ephah-h5891i»,Catalog.shaaph])
    (h : byMother Catalog.«caleb-h3612h» Catalog.«maacah-h4601l» = [Catalog.sheber,Catalog.tirhanah])
    (i : father Catalog.«madmannah-h4089h» = Catalog.«shaaph-h8174h» ∧ father Catalog.sheva = Catalog.«shaaph-h8174h»)
    (j : father Catalog.machbenah = Catalog.sheva ∧ father Catalog.gibea = Catalog.sheva) :
    father Catalog.«achsah-h5915h» = brother Catalog.jerahmeel ∧ father Catalog.gazez ≠ father Catalog.«gazez-h1495h» ∧
    father Catalog.«gazez-h1495h» ∈ byMother Catalog.«caleb-h3612h» Catalog.«ephah-h5891h» ∧ (sons Catalog.jahdai).length = 6 ∧
    (byMother Catalog.«caleb-h3612h» Catalog.«maacah-h4601l»).length = 2 ∧
    father (father Catalog.jorkeam) ∈ sons Catalog.«hebron-h2275i» ∧ father (father (founder Catalog.«beth-zur»)) ∈ sons Catalog.«hebron-h2275i» ∧
    founder Catalog.ziph ≠ father Catalog.«hebron-h2275i» ∧ father (father Catalog.machbenah) = father Catalog.«madmannah-h4089h» ∧
    father (father Catalog.gibea) = father Catalog.«madmannah-h4089h» := by
  rw [house.1,house.2,f.1,f.2,e,g,h,c.1,c.2,b,d.2.2,d.2.1,d.1,a.1,a.2,j.1,j.2,i.2,i.1]
  decide

/-! 1Ch.2.50 1Ch.2.51 1Ch.2.52 1Ch.2.53 1Ch.2.54 1Ch.2.55 | caleb-son-of-hur hur ephrathah kiriath-jearim shobal-h7732h bethlehem salma beth-gader hareph haroeh menuhoth ithrites puthites shumathites mishraites zorathites eshtaol netophah atroth-beth-joab jabez-h3258g tirathite shimeathite sucathite hammath-h2575b kenite rechab | Whose sons founded Cariathiarim and Bethlehem?
Douay begins with Caleb son of Hur, reversing the earlier pair. Sobal, Salma and Hariph head three different places. The groups in the last three verses include three families of scribes at Jabes. -/
theorem founders (father mother : Talmud.Person → Talmud.Person)
    (founder : Catalog.Entry → Talmud.Person)
    (namedUnder : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (scribes : Catalog.Entry → List Catalog.Entry)
    (kindred : Talmud.Person → Catalog.Entry)
    (heading : father Catalog.«caleb-son-of-hur» = Catalog.hur ∧ mother Catalog.hur = Catalog.ephrathah)
    (a : founder Catalog.«kiriath-jearim» = Catalog.«shobal-h7732h»)
    (b : founder Catalog.bethlehem = Catalog.salma)
    (c : founder Catalog.«beth-gader» = Catalog.hareph)
    (d : namedUnder Catalog.«shobal-h7732h» = [.inl Catalog.haroeh,.inr Catalog.menuhoth,.inr Catalog.ithrites,.inr Catalog.puthites,
       .inr Catalog.shumathites,.inr Catalog.mishraites,.inr Catalog.zorathites,
       .inr Catalog.eshtaol])
    (e : namedUnder Catalog.salma = [.inr Catalog.bethlehem,.inr Catalog.netophah,.inr Catalog.«atroth-beth-joab»,
       .inr Catalog.menuhoth,.inr Catalog.zorathites])
    (f : scribes Catalog.«jabez-h3258g» = [Catalog.tirathite,Catalog.shimeathite,Catalog.sucathite])
    (g : kindred Catalog.«hammath-h2575b» = Catalog.kenite ∧ father Catalog.rechab = Catalog.«hammath-h2575b») :
    mother (father Catalog.«caleb-son-of-hur») = Catalog.ephrathah ∧
    [founder Catalog.«kiriath-jearim»,founder Catalog.bethlehem,founder Catalog.«beth-gader»].Nodup ∧
    .inr Catalog.menuhoth ∈ namedUnder (founder Catalog.«kiriath-jearim») ∧ .inr Catalog.menuhoth ∈ namedUnder (founder Catalog.bethlehem) ∧
    (scribes Catalog.«jabez-h3258g»).length = 3 ∧ kindred (father Catalog.rechab) = Catalog.kenite := by
  rw [heading.1,heading.2,a,b,c,d,e,f,g.2,g.1]
  decide

end Bible.OneChroniclesNations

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

/-! 1Ch.1.1 1Ch.1.2 1Ch.1.3 1Ch.1.4 | adam enosh seth jared kenan mahalalel enoch lamech methuselah ham japheth noah shem | How many generations from Adam to Noe?
Ten names, and then the three sons Sem, Cham and Japheth. -/
theorem tenToNoe : adamToNoe.length = 10 ∧ adamToNoe.getLast? = some "Noe" := by decide

/-! 1Ch.1.5 1Ch.1.6 1Ch.1.7 | gomer japheth javan madai magog-h4031g meshech-h4902g tiras tubal-h8422g ashkenaz riphath togarmah dodanim elishah kittim tarshish-h8659g | How many sons had Japheth?
Seven: Gomer, Magog, Madai, Javan, Thubal, Mosoch and Thiras. -/
theorem sevenOfJapheth : japheth.length = 7 := by decide

/-! 1Ch.1.8 1Ch.1.9 1Ch.1.10 | canaan-h3667g cush-h3568g egypt-h4714h ham put dedan-h1719b havilah-h2341h raamah sabtah sabteca seba sheba-h7614g nimrod | Who was mighty upon earth?
Nemrod, son of Chus, the first of Cham’s four sons. -/
theorem nemrod : cham.length = 4 ∧ cham.head? = some "Chus" := by decide

/-! 1Ch.1.11 1Ch.1.12 1Ch.1.13 1Ch.1.14 1Ch.1.15 1Ch.1.16 | anamim egypt-h4714h lehabim ludim naphtuhim caphtorim casluhim pathrusim philistine canaan-h3667g heth sidon-h6721g amorites girgashite jebusites arkites hivites sinites arvadites hamathites zemarites | Whom did Chanaan beget?
Sidon his firstborn, and the Hethite, Jebusite, Amorrhite, Gergesite, Hevite, Aracite, Sinite, Aradian, Samarite and Hamathite. -/
theorem chanaan : ["Sidon", "Hethite", "Jebusite", "Amorrhite", "Gergesite", "Hevite", "Aracite", "Sinite", "Aradian", "Samarite", "Hamathite"].length = 11 := by decide

/-! 1Ch.1.17 1Ch.1.18 1Ch.1.19 | aram arpachshad asshur elam-h5867c gether hul lud mash shem uz-h5780g eber shelah joktan peleg | Why was Phaleg so named?
Because in his days the earth was divided. -/
theorem phaleg : sem.length = 9 ∧ "Mosoch" ∈ sem ∧ "Mosoch" ∈ japheth := by decide

/-! 1Ch.1.20 1Ch.1.21 1Ch.1.22 1Ch.1.23 | almodad hazarmaveth jerah joktan sheleph diklah hadoram uzal abimael obal sheba-h7614h havilah jobab-h3103g ophir-h0211g | How many sons had Jectan?
Thirteen. -/
theorem jectanThirteen : jectan.length = 13 ∧ jectan.Nodup := by decide

/-! 1Ch.1.24 1Ch.1.25 1Ch.1.26 1Ch.1.27 | arpachshad shelah shem eber peleg reu nahor-h5152g serug terah abraham | How many from Sem to Abram?
Ten names: “Abram, this is Abraham.” -/
theorem semTen : semToAbram.length = 10 ∧ semToAbram.head? = some "Sem" := by decide

/-! 1Ch.1.28 1Ch.1.29 1Ch.1.30 1Ch.1.31 | abraham isaac ishmael adbeel kedar mibsam nebaioth dumah hadad-h2301 massa mishma-h4927g tema-h8485g jetur kedemah naphish | How many sons had Ismahel?
Twelve, Nabajoth the firstborn. -/
theorem ismahelTwelve : ismahel.length = 12 ∧ ismahel.head? = some "Nabajoth" := by decide

/-! 1Ch.1.32 1Ch.1.33 | abraham dedan-h1719c ishbak jokshan keturah medan midian-h4080g sheba-h7614i shuah zimran abida eldaah ephah epher hanoch-h2585i | How many sons had Cetura?
Six: Zamran, Jecsan, Madan, Madian, Jesboc and Sue; and Madian had five. -/
theorem cetura : ["Zamran", "Jecsan", "Madan", "Madian", "Jesboc", "Sue"].length = 6 ∧ ["Epha", "Epher", "Henoch", "Abida", "Eldaa"].length = 5 := by decide

/-! 1Ch.1.34 1Ch.1.35 1Ch.1.36 1Ch.1.37 | abraham esau isaac israel eliphaz jalam jeush korah-h7141g reuel a-wife-of-eliphaz amalek gatam kenaz-h7073g omar teman timna zepho mizzah nahath shammah zerah-h2226g | Who were the sons of Esau?
Eliphaz, Rahuel, Jehus, Ihelom and Core; Amalec born of Thamna to Eliphaz. -/
theorem esau : ["Eliphaz", "Rahuel", "Jehus", "Ihelom", "Core"].length = 5 := by decide

/-! 1Ch.1.38 1Ch.1.39 1Ch.1.40 1Ch.1.41 1Ch.1.42 | seir-h8165b lotan shobal zibeon ana-seir dishon ezer dishan hori hemam alvan manahath ebal shepho onam-h0208g aiah-h0345g anah dishon-h1787h hemdan eshban ithran-h3506g cheran bilhan zaavan akan uz-h5780i aran timna | Which names repeat in successive generations of Seir’s family?
The register first names seven sons. It returns to Lotan, Sobal, Sebeon, Eser and Disan as heads of smaller lists. The Ana alongside Sebeon and the Ana who follows Aia are separate entries, as are the two occurrences of Dison in the two father lists. -/
theorem seir (sons : Talmud.Person → List Talmud.Person)
    (roll : sons Catalog.«seir-h8165b» = [Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.«ana-seir»,Catalog.dishon,Catalog.ezer,Catalog.dishan])
    (lot : sons Catalog.lotan = [Catalog.hori,Catalog.hemam])
    (sobal : sons Catalog.shobal = [Catalog.alvan,Catalog.manahath,Catalog.ebal,Catalog.shepho,Catalog.«onam-h0208g»])
    (sebeon : sons Catalog.zibeon = [Catalog.«aiah-h0345g»,Catalog.anah])
    (son : sons Catalog.anah = [Catalog.«dishon-h1787h»])
    (dison : sons Catalog.«dishon-h1787h» = [Catalog.hemdan,Catalog.eshban,Catalog.«ithran-h3506g»,Catalog.cheran])
    (eser : sons Catalog.ezer = [Catalog.bilhan,Catalog.zaavan,Catalog.akan])
    (disan : sons Catalog.dishan = [Catalog.«uz-h5780i»,Catalog.aran]) :
    (sons Catalog.«seir-h8165b»).length = 7 ∧ Catalog.anah ∉ sons Catalog.«seir-h8165b» ∧ Catalog.anah ∈ sons Catalog.zibeon ∧
     (sons Catalog.anah).head? = some Catalog.«dishon-h1787h» ∧ Catalog.«dishon-h1787h» ∉ sons Catalog.«seir-h8165b» ∧
     ([Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.«dishon-h1787h»,Catalog.ezer,Catalog.dishan].map (fun p => (sons p).length)) = [2,5,2,4,3,2] := by
  rw [roll,sebeon,son]
  refine ⟨by decide,by decide,by decide,rfl,by decide,?_⟩
  simp only [List.map_cons,List.map_nil,lot,sobal,sebeon,dison,eser,disan]
  rfl

/-! 1Ch.1.43 1Ch.1.44 1Ch.1.45 1Ch.1.46 1Ch.1.47 1Ch.1.48 1Ch.1.49 1Ch.1.50 | bela-h1106g beor-h1160g dinhabah edom israel bozrah jobab zerah-h2226h husham teman avith bedad hadad-h1908g midian moab masrekah samlah euphrates rehoboth shaul achbor-h5907g baal-hanan hadad-h1908h matred mehetabel mezahab pau | How many kings reigned in Edom before Israel had a king?
Eight, from Bale son of Beor to Adad of Phau. -/
theorem eightKings : edomKings.length = 8 ∧ edomKings.head? = some "Bale" := by decide

/-! 1Ch.1.51 1Ch.1.52 1Ch.1.53 1Ch.1.54 | alvah esau hadad-h1908h jetheth timna elah-h0425g oholibamah pinon kenaz-h7073g mibzar teman iram magdiel | What followed the kings of Edom?
Dukes instead of kings: eleven of them. -/
theorem elevenDukes : edomDukes.length = 11 := by decide

/-! 1Ch.2.1 1Ch.2.2 | israel issachar judah levi reuben simeon zebulun asher benjamin dan-h1835h gad joseph naphtali | How many sons of Israel?
Twelve: Ruben, Simeon, Levi, Juda, Issachar, Zabulon, Dan, Joseph, Benjamin, Nephtali, Gad and Aser. -/
theorem twelveSons : ["Ruben", "Simeon", "Levi", "Juda", "Issachar", "Zabulon", "Dan", "Joseph", "Benjamin", "Nephtali", "Gad", "Aser"].length = 12 := by decide

/-! 1Ch.2.3 1Ch.2.4 | bath-shua canaan er judah onan shelah-h7956 shua perez tamar-h8559g zerah | How many sons had Juda?
Five: Her, Onan and Sela of the Chanaanitess; Phares and Zara of Thamar. -/
theorem judaFive : 3 + 2 = 5 := by decide

/-! 1Ch.2.5 1Ch.2.6 1Ch.2.7 1Ch.2.8 | hamul hezron perez calcol dara ethan heman-h1968h zabdi zerah achan carmi-h3756h israel azariah-h5838i | Who troubled Israel?
Achar, by the theft of the anathema; Zare had five sons. -/
theorem achar : ["Zamri", "Ethan", "Eman", "Chalchal", "Dara"].length = 5 := by decide

/-! 1Ch.2.9 1Ch.2.10 1Ch.2.11 1Ch.2.12 | jerahmeel hezron ram caleb-h3612h amminadab nahshon salmon boaz obed jesse a-wife-of-hezron judah | How many father-to-child steps lead from Hesron to Isai along Ram’s branch?
Ram is one of three sons in the opening verse. Reading forward through Aminadab, Nahasson, Salma, Booz and Obed gives seven steps. The first of the two final steps makes Booz the grandfather of Isai. -/
theorem toIsai (father : Talmud.Person → Talmud.Person)
    (brothers : father Catalog.jerahmeel = Catalog.hezron ∧ father Catalog.ram = Catalog.hezron ∧ father Catalog.«caleb-h3612h» = Catalog.hezron)
    (princes : father Catalog.amminadab = Catalog.ram ∧ father Catalog.nahshon = Catalog.amminadab)
    (line : father Catalog.salmon = Catalog.nahshon ∧ father Catalog.boaz = Catalog.salmon)
    (last : father Catalog.obed = Catalog.boaz ∧ father Catalog.jesse = Catalog.obed) :
    let climb := fun p => father (father p)
  climb Catalog.jesse = Catalog.boaz ∧ father (climb (climb (climb Catalog.jesse))) = Catalog.hezron := by
  simp [brothers.2.1,princes.1,princes.2,line.1,line.2,last.1,last.2]

/-! 1Ch.2.13 1Ch.2.14 1Ch.2.15 | abinadab-h0041i eliab jesse shimeah nethanel-h5417h raddai david ozem | Which son of Isai was David?
The seventh. -/
theorem davidSeventh : isai.length = 7 ∧ isai.getLast? = some "David" := by decide

/-! 1Ch.2.16 1Ch.2.17 | abigail-h0026h abishai asahel joab zeruiah amasa ishmael jether | Who were the sons of Sarvia?
Abisai, Joab and Asael, three; Abigail bore Amasa. -/
theorem sarvia : ["Abisai", "Joab", "Asael"].length = 3 := by decide

/-! 1Ch.2.18 1Ch.2.19 1Ch.2.20 | ardon azubah caleb-h3612h hezron jerioth jesher shobab-h7727h ephrathah hur bezalel uri | From Caleb to Beseleel?
Caleb, Hur, Uri, Beseleel. -/
theorem beseleel : ["Caleb", "Hur", "Uri", "Bezeleel"].length = 4 := by decide

/-! 1Ch.2.21 1Ch.2.22 1Ch.2.23 1Ch.2.24 | daughter-of-machir gilead-h1568h hezron machir segub gilead jair aram geshur havvoth-jair kenath abiah ashhur caleb-h3612h caleb-ephrathah ephrathah tekoa | How old was Hesron when he married Machir’s daughter?
Sixty; Jair her grandson had twenty-three cities, and with the towns of Jair sixty. -/
theorem jair : 20 + 3 = 23 ∧ 60 = 6 * 10 := by decide

/-! 1Ch.2.25 1Ch.2.26 1Ch.2.27 1Ch.2.28 1Ch.2.29 1Ch.2.30 1Ch.2.31 1Ch.2.32 1Ch.2.33 | ahijah-h0281j bunah hezron jerahmeel oren ozem-h0684h ram-h7410h a-wife-of-jerahmeel atarah onam eker jamin-h3226h maaz abishur jada nadab-h5070i shammai abihail-h0032h ahban molid appaim seled ahlai-h0304g ishi sheshan jether-h3500i jonathan-h3129g peleth zaza | Who were the sons of Jerameel?
Ram the firstborn, Buna, Aram, Asom, Achia; and Onam by Atara. -/
theorem jerameel : ["Ram", "Buna", "Aram", "Asom", "Achia"].length = 5 := by decide

/-! 1Ch.2.34 1Ch.2.35 1Ch.2.36 1Ch.2.37 1Ch.2.38 1Ch.2.39 1Ch.2.40 1Ch.2.41 | egypt jarha sheshan attai nathan-h5416j zabad ephlal obed-h5744h azariah-h5838j jehu-h3058i eleasah-h0501g helez-h2503h shallum-h7967i sismai elishama-h0476j jekamiah | How did Sesan’s line continue?
He had no sons; he gave his daughter to his Egyptian servant Jeraa, and the line ran thirteen more names to Elisama. -/
theorem sesan : ["Ethei", "Nathan", "Zabad", "Ophlal", "Obed", "Jehu", "Azarias", "Helles", "Elasa", "Sisamoi", "Sellum", "Icamia", "Elisama"].length = 13 := by decide

/-! 1Ch.2.42 1Ch.2.43 1Ch.2.44 1Ch.2.45 1Ch.2.46 1Ch.2.47 1Ch.2.48 1Ch.2.49 | caleb-h3612h hebron-h2275i jerahmeel mareshah-h4762i mesha ziph korah-h7141j rekem shema tappuah-h8599a jorkeam raham shammai-h8060h beth-zur maon-h4584h ephah-h5891h gazez gazez-h1495h haran-h2771b moza-h4162g ephah-h5891i geshan jahdai jotham-h3147i pelet-h6404g regem shaaph maacah-h4601l sheber tirhanah achsah-h5915h gibea machbenah madmannah-h4089h shaaph-h8174h sheva | Who was Caleb’s daughter?
Achsa; Caleb’s concubines Epha and Maacha bore him sons. -/
theorem achsa : ["Epha", "Maacha"].length = 2 := by decide

/-! 1Ch.2.50 1Ch.2.51 1Ch.2.52 1Ch.2.53 1Ch.2.54 1Ch.2.55 | caleb-h3612h ephrathah hur kiriath-jearim shobal-h7732h beth-gader bethlehem hareph salma haroeh menuhoth eshtaol ithrites mishraites puthites shumathites zorathites atroth-beth-joab manahath netophah hammath-h2575b jabez-h3258g kenite rechab shimeathite sucathite tirathite | Whose sons founded Cariathiarim and Bethlehem?
Sobal the father of Cariathiarim, Salma the father of Bethlehem; the scribes of Jabes were Cinites. -/
theorem founders : ["Sobal", "Salma", "Hariph"].length = 3 := by decide

end Bible.OneChroniclesNations

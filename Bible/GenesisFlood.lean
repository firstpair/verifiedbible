import Bible.Catalog

namespace Bible.GenesisFlood

-- The table of nations in Genesis 10, counted under each son of Noe.
def japhethLine : List String :=
  ["Gomer", "Magog", "Madai", "Javan", "Thubal", "Mosoch", "Thiras",
   "Ascenez", "Riphath", "Thogorma", "Elisa", "Tharsis", "Cetthim", "Dodanim"]

def hamLine : List String :=
  ["Chus", "Mesraim", "Phuth", "Chanaan", "Saba", "Hevila", "Sabatha", "Regma", "Sabatacha", "Saba of Regma",
   "Dadan", "Nemrod", "Ludim", "Anamim", "Laabim", "Nephthuim", "Phetrusim", "Chasluim", "Caphtorim",
   "Sidon", "Hetheus", "Jebuseus", "Amorrheus", "Gergeseus", "Heveus", "Aracaeus", "Sinaeus", "Aradius",
   "Samaraeus", "Amathaeus"]

def shemLine : List String :=
  ["Elam", "Assur", "Arphaxad", "Lud", "Aram", "Us", "Hul", "Gether", "Mes", "Sale", "Heber", "Phaleg",
   "Jectan", "Elmodad", "Saleph", "Asarmoth", "Jare", "Aduram", "Uzal", "Decla", "Ebal", "Abimael", "Saba of Jectan",
   "Ophir", "Hevila of Jectan", "Jobab"]

-- From Sem to Thare: each father's age at his son's birth and his years after.
def shemAges : List (String × Nat × Nat) :=
  [("Arphaxad", 35, 403), ("Sale", 30, 403), ("Heber", 34, 430), ("Phaleg", 30, 209),
   ("Reu", 32, 207), ("Sarug", 30, 200), ("Nachor", 29, 119)]

/-! Gen.6.1 Gen.6.2 Gen.6.4 | nephilim | Do the choices and the mention of giants specify every family in the scene?
The text names a class of mighty men and reports choices of wives. Even a list with one named class present and every chosen person in the larger population need not account for every member of that population. The claim concerns the limits of these two conditions. -/
theorem ofAllWhichTheyChose (present : Catalog.Entry → Prop)
    (giants : present Catalog.nephilim) :
    present Catalog.nephilim ∧ ∃ eligible chosen : List Nat, chosen ≠ [] ∧ chosen ⊆ eligible ∧ ¬ eligible ⊆ chosen := by
  exact ⟨giants,[0,1],[0],by decide,by simp,fun h => (by decide : 1 ∉ ([0] : List Nat)) (h (by decide))⟩

/-! Gen.6.8 Gen.6.9 Gen.6.10 Gen.6.11 | noah shem ham japheth | How is Noe set apart?
Noe is singled out as just amid corruption. That suffices to defeat an unrestricted charge against every individual. The list of his sons identifies his household without assigning a verdict to each son. -/
theorem oneJust (just : Talmud.Person → Prop)
    (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.noah = [Catalog.shem,Catalog.ham,Catalog.japheth])
    (report : just Catalog.noah) :
    (sons Catalog.noah).Nodup ∧ Catalog.noah ∉ sons Catalog.noah ∧ ¬ ∀ p, ¬ just p := by
  rw [line]
  exact ⟨by decide,by decide,fun charge => charge _ report⟩

/-! Gen.1.28 Gen.9.1 | adam noah | What is the first blessing after the flood?
The commands to increase, multiply and fill the earth are repeated. The earlier blessing continues with further instructions. Compare exactly the first three imperatives and keep the two audiences separate. -/
theorem sameBlessing (charge : Talmud.Person → List String)
    (start : charge Catalog.adam = ["increase","multiply","fill","subdue","rule"])
    (renewal : charge Catalog.noah = ["increase","multiply","fill"]) :
    (charge Catalog.adam).take 3 = charge Catalog.noah ∧ charge Catalog.adam ≠ charge Catalog.noah ∧ Catalog.adam ≠ Catalog.noah := by
  rw [start,renewal]
  decide

/-! Gen.9.5 | noah | Of whom is blood required?
“At the hand of every beast will I require it, and at the hand of man.” Beast or man, the blood is required. -/
theorem bloodRequired (beast man : Bool) (h : beast = true ∨ man = true) : (beast || man) = true := by
  cases h with
  | inl b => rw [b]; rfl
  | inr m => rw [m]; cases beast <;> rfl

/-! Gen.9.18 Gen.9.19 Gen.9.20 Gen.9.21 Gen.9.22 Gen.10.1 Gen.10.32 | noah shem ham japheth canaan-h3667g | From whom was the earth overspread?
Noe’s three sons are identified before the account of the vineyard. Cham is also identified as father of Chanaan. The total of seventy uses the three lists below and excludes the three fathers themselves. -/
theorem fromThree (sons : Talmud.Person → List Talmud.Person)
    (house : sons Catalog.noah = [Catalog.shem,Catalog.ham,Catalog.japheth])
    (branch : Catalog.«canaan-h3667g» ∈ sons Catalog.ham) :
    (sons Catalog.noah).length = 3 ∧ (∃ p ∈ sons Catalog.noah, Catalog.«canaan-h3667g» ∈ sons p) ∧
    japhethLine.length + hamLine.length + shemLine.length = 70 := by
  rw [house]
  exact ⟨rfl,⟨Catalog.ham,by decide,branch⟩,by decide⟩

/-! Gen.9.18 Gen.9.23 Gen.9.24 Gen.9.25 Gen.9.26 Gen.9.27 | canaan-h3667g ham noah shem japheth | Who is blessed and who serves?
The speech of Noe twice places Chanaan in a subordinate role. Cham is named as his father. The inference concerns the wording of this speech and gives no rule for the treatment of later peoples. -/
theorem servantOfBoth (says : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.«canaan-h3667g» = Catalog.ham)
    (first : says Catalog.noah Catalog.«canaan-h3667g» Catalog.shem)
    (second : says Catalog.noah Catalog.«canaan-h3667g» Catalog.japheth) :
    father Catalog.«canaan-h3667g» ≠ Catalog.«canaan-h3667g» ∧ (∃ p q, p ≠ q ∧ says Catalog.noah Catalog.«canaan-h3667g» p ∧ says Catalog.noah Catalog.«canaan-h3667g» q) := by
  rw [line]
  exact ⟨by decide,⟨Catalog.shem,Catalog.japheth,by decide,first,second⟩⟩

/-! Gen.10.1 Gen.10.2 Gen.10.3 Gen.10.4 Gen.10.5 | japheth gomer magog-h4031g madai javan tubal-h8422g meshech-h4902g tiras ashkenaz riphath togarmah gentile elishah tarshish-h8659g kittim dodanim | How many are Japheth’s?
Seven sons of Japheth are followed by three of Gomer and four of Javan. Count the last two collective entries once apiece. The verse about the islands of the Gentiles describes the dispersion of these families. -/
theorem japhethFourteen (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.japheth = [Catalog.gomer,Catalog.«magog-h4031g»,Catalog.madai,Catalog.javan,Catalog.«tubal-h8422g»,Catalog.«meshech-h4902g»,Catalog.tiras])
    (branch : sons Catalog.gomer = [Catalog.ashkenaz,Catalog.riphath,Catalog.togarmah])
    (islands : Talmud.Person → Catalog.Entry → Prop)
    (spread : islands Catalog.javan Catalog.gentile) :
    let branch2 : List (Sum Talmud.Person Catalog.Entry) := [.inl Catalog.elishah,.inl Catalog.«tarshish-h8659g»,.inr Catalog.kittim,.inr Catalog.dodanim]
    let entries := ((sons Catalog.japheth ++ sons Catalog.gomer).map Sum.inl) ++ branch2
    entries.Nodup ∧ entries.length = japhethLine.length ∧ entries.length = 14 ∧
    Catalog.javan ∈ sons Catalog.japheth ∧ islands Catalog.javan Catalog.gentile := by
  rw [line,branch]
  exact ⟨by decide,by decide,by decide,by decide,spread⟩

/-! Gen.10.6 Gen.10.7 Gen.10.8 Gen.10.9 Gen.10.10 Gen.10.11 Gen.10.12 Gen.10.13 Gen.10.14 Gen.10.15 Gen.10.16 Gen.10.17 Gen.10.18 Gen.10.19 Gen.10.20 | ham cush-h3568g egypt-h4714h put canaan-h3667g seba havilah-h2341h sabtah raamah sabteca nimrod sheba-h7614g dedan-h1719b ludim anamim lehabim naphtuhim pathrusim casluhim caphtorim jebusites amorites girgashite hivites arkites sinites arvadites zemarites hamathites sidon-h6721g heth philistine | How many are Cham’s?
Count the four sons of Cham, five sons of Chus, two of Regma, Nemrod, seven of Mesraim and eleven of Chanaan. The Philistines in the parenthetical account of origin do not add an eighth son of Mesraim. Saba occurs twice with different fathers. -/
theorem hamThirty (sons : Talmud.Person → List Talmud.Person)
    (first : sons Catalog.ham = [Catalog.«cush-h3568g»,Catalog.«egypt-h4714h»,Catalog.put,Catalog.«canaan-h3667g»])
    (second : sons Catalog.«cush-h3568g» = [Catalog.seba,Catalog.«havilah-h2341h»,Catalog.sabtah,Catalog.raamah,Catalog.sabteca,Catalog.nimrod])
    (third : sons Catalog.raamah = [Catalog.«sheba-h7614g»,Catalog.«dedan-h1719b»]) :
    let egypt := [Catalog.ludim,Catalog.anamim,Catalog.lehabim,Catalog.naphtuhim,Catalog.pathrusim,Catalog.casluhim,Catalog.caphtorim]
    let coast := [Catalog.jebusites,Catalog.amorites,Catalog.girgashite,Catalog.hivites,Catalog.arkites,Catalog.sinites,Catalog.arvadites,Catalog.zemarites,Catalog.hamathites]
    let persons := sons Catalog.ham ++ sons Catalog.«cush-h3568g» ++ sons Catalog.raamah ++ [Catalog.«sidon-h6721g»,Catalog.heth]
    let peoples := egypt ++ coast
    persons.Nodup ∧ peoples.Nodup ∧ Catalog.philistine ∉ persons ∧ Catalog.seba ≠ Catalog.«sheba-h7614g» ∧
    persons.length + peoples.length = 30 ∧ hamLine.length = 30 := by
  rw [first,second,third]
  decide

/-! Gen.10.21 Gen.10.22 Gen.10.23 Gen.10.24 | shem arpachshad shelah eber | Why is Sem called father of the children of Heber?
Sem’s line runs through Arphaxad and Sale to Heber. The order of father and son is the same in the list of nations and the list giving ages. The third step reaches Heber. -/
theorem heberThird (son : Talmud.Person → Talmud.Person)
    (first : son Catalog.shem = Catalog.arpachshad)
    (next : son Catalog.arpachshad = Catalog.shelah)
    (last : son Catalog.shelah = Catalog.eber) :
    son (son (son Catalog.shem)) = Catalog.eber ∧ [Catalog.shem,Catalog.arpachshad,Catalog.shelah,Catalog.eber].Nodup ∧ shemLine[10]? = some "Heber" := by
  rw [first,next,last]
  decide

/-! Gen.10.21 Gen.10.22 Gen.10.23 Gen.10.24 Gen.10.25 Gen.10.26 Gen.10.27 Gen.10.28 Gen.10.29 Gen.10.30 Gen.10.31 | shem elam-h5867c asshur arpachshad lud aram uz-h5780g hul gether mash joktan mesha-h4852 sephar almodad sheleph hazarmaveth jerah hadoram uzal diklah obal abimael sheba-h7614h ophir-h0211g havilah jobab-h3103g shelah eber peleg | How many are Sem’s?
Five sons of Sem, four of Aram, Sale, Heber, Phaleg and Jectan and the thirteen sons of Jectan give twenty-six. Messa and Sephar are limits of habitation and do not enter the sum. -/
theorem shemTwentySix (sons : Talmud.Person → List Talmud.Person)
    (family : sons Catalog.shem = [Catalog.«elam-h5867c»,Catalog.asshur,Catalog.arpachshad,Catalog.lud,Catalog.aram])
    (aramSons : sons Catalog.aram = [Catalog.«uz-h5780g»,Catalog.hul,Catalog.gether,Catalog.mash])
    (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (limits : bounds Catalog.joktan = (Catalog.«mesha-h4852»,Catalog.sephar)) :
    let thirteen := [Catalog.almodad,Catalog.sheleph,Catalog.hazarmaveth,Catalog.jerah,Catalog.hadoram,Catalog.uzal,Catalog.diklah,Catalog.obal,Catalog.abimael,Catalog.«sheba-h7614h»,Catalog.«ophir-h0211g»,Catalog.havilah,Catalog.«jobab-h3103g»]
    let names := sons Catalog.shem ++ sons Catalog.aram ++ [Catalog.shelah,Catalog.eber,Catalog.peleg,Catalog.joktan] ++ thirteen
    thirteen.length = 13 ∧ names.length = shemLine.length ∧ names.length = 26 ∧ names.Nodup ∧
    (bounds Catalog.joktan).1 ≠ (bounds Catalog.joktan).2 := by
  rw [family,aramSons,limits]
  decide

/-! Gen.11.1 Gen.11.2 Gen.11.3 | babylon | What did one tongue allow?
The builders in the land of Sennaar use a single language. Model that premise as agreement of speech for any two builders. No converse about cooperation follows from equality of language alone. -/
theorem oneTongue (builds : Talmud.Person → Catalog.Entry → Prop)
    (tongue : Talmud.Person → Nat)
    (common : Nat)
    (one : ∀ x, builds x Catalog.babylon → tongue x = common) :
    ∀ a b, builds a Catalog.babylon → builds b Catalog.babylon → tongue a = tongue b := by
  exact fun a b ha hb => (one a ha).trans (one b hb).symm

/-! Gen.11.5 Gen.11.6 Gen.11.7 Gen.11.8 Gen.11.9 | adam babylon | What did confusion stop?
Douay calls the builders children of Adam. If continuing construction at Babel requires understanding one another, a breakdown of that understanding stops this task. -/
theorem ceased (descend : Talmud.Person → Talmud.Person → Prop)
    (understand : Talmud.Person → Talmud.Person → Prop)
    (build : Catalog.Entry → Prop)
    (work : ∀ a b, descend a Catalog.adam → descend b Catalog.adam → build Catalog.babylon → understand a b)
    (confused : ∃ a b, descend a Catalog.adam ∧ descend b Catalog.adam ∧ ¬ understand a b) :
    ¬ build Catalog.babylon := by
  obtain ⟨a,b,h,k,no⟩ := confused
  exact fun site => no (work _ _ h k site)

/-! Gen.11.10 Gen.11.11 Gen.11.12 Gen.11.13 Gen.11.14 Gen.11.15 Gen.11.16 Gen.11.17 Gen.11.18 Gen.11.19 Gen.11.20 Gen.11.21 Gen.11.22 Gen.11.23 Gen.11.24 Gen.11.25 | shem arpachshad shelah eber peleg reu serug nahor-h5152g terah | How long after the flood was Thare born?
The account begins two years after the flood with Sem and Arphaxad. Pair the seven birth ages with their fathers. Their sum counts from Arphaxad to Thare. This calculation follows the sequence given in Douay. -/
theorem thareBorn (birth : Talmud.Person → Talmud.Person → Nat)
    (start : birth Catalog.shem Catalog.arpachshad = 2) :
    let fathers := [Catalog.arpachshad,Catalog.shelah,Catalog.eber,Catalog.peleg,Catalog.reu,Catalog.serug,Catalog.«nahor-h5152g»]
    let sons := fathers.tail ++ [Catalog.terah]
    (fathers.zip sons).length = shemAges.length ∧ (fathers.zip sons).getLast? = some (Catalog.«nahor-h5152g»,Catalog.terah) ∧
    birth Catalog.shem Catalog.arpachshad + (shemAges.map (·.2.1)).sum = 222 := by
  rw [start]
  decide

/-! Gen.11.11 Gen.11.12 Gen.11.13 Gen.11.14 Gen.11.15 Gen.11.16 Gen.11.17 Gen.11.18 Gen.11.19 Gen.11.20 Gen.11.21 Gen.11.22 Gen.11.23 Gen.11.24 Gen.11.25 | eber peleg | Did the lives shorten after the flood?
Compare two particular lifetimes by adding the periods before and after the named birth. A decrease between these two entries does not require a decrease at every step. -/
theorem shortening (life : Talmud.Person → Nat)
    (a : life Catalog.eber = 34 + 430)
    (b : life Catalog.peleg = 30 + 209) :
    life Catalog.eber = 464 ∧ life Catalog.peleg = 239 ∧ life Catalog.eber - life Catalog.peleg = 225 := by
  omega

/-! Gen.11.26 Gen.11.27 Gen.11.28 Gen.11.29 Gen.11.30 | terah abraham nahor haran-h2039g lot milcah iscah sarah ur chaldea | Whom did Thare beget?
Abram, Nachor and Aran are sons of Thare. Aran’s children include Lot, Melcha and Jescha. Abram marries Sarai. In this list Nachor marries a daughter of his own brother. -/
theorem thareSons (offspring : Talmud.Person → List Talmud.Person)
    (married : Talmud.Person → Talmud.Person → Prop)
    (died : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (brothers : offspring Catalog.terah = [Catalog.abraham,Catalog.nahor,Catalog.«haran-h2039g»])
    (family : offspring Catalog.«haran-h2039g» = [Catalog.lot,Catalog.milcah,Catalog.iscah])
    (wives : married Catalog.abraham Catalog.sarah ∧ married Catalog.nahor Catalog.milcah)
    (loss : died Catalog.«haran-h2039g» Catalog.ur Catalog.chaldea) :
    married Catalog.abraham Catalog.sarah ∧ ∃ a ∈ offspring Catalog.terah, ∃ b ∈ offspring Catalog.terah, a ≠ b ∧
    died b Catalog.ur Catalog.chaldea ∧ ∃ child ∈ offspring b, married a child := by
  rw [brothers]
  exact ⟨wives.1,Catalog.nahor,by decide,Catalog.«haran-h2039g»,by decide,by decide,loss,Catalog.milcah,by rw [family]; decide,wives.2⟩

/-! Gen.11.26 Gen.11.31 Gen.11.32 | terah abraham lot sarah haran-h2039g ur canaan haran chaldea | Where did Thare die?
The party leaves Ur of the Chaldees for Chanaan but settles in Haran, where Thare dies. Distinguish Aran, the father of Lot, from Haran the settlement. The difference between 205 and 70 is an interval from the opening age of the list of sons. -/
theorem thareInHaran (travels : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (location : Catalog.Entry → Catalog.Entry)
    (party : travels Catalog.terah = [Catalog.abraham,Catalog.lot,Catalog.sarah])
    (line : father Catalog.lot = Catalog.«haran-h2039g»)
    (project : route Catalog.terah = (Catalog.ur,Catalog.canaan,Catalog.haran))
    (region : location Catalog.ur = Catalog.chaldea) :
    let trip := route Catalog.terah
    location trip.1 = Catalog.chaldea ∧ trip.2.1 ≠ trip.2.2 ∧ Catalog.lot ∈ travels Catalog.terah ∧ father Catalog.lot ∉ travels Catalog.terah ∧
    205 - 70 = 135 := by
  rw [project,party,line]
  exact ⟨region,by decide,by decide,by decide,by decide⟩

end Bible.GenesisFlood

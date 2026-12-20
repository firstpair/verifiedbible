import Bible.Catalog

namespace Bible.GenesisJacob

-- Jacob's children born in Haran, in order, with their mothers.
def born : List (String × String) :=
  [("Ruben", "Lia"), ("Simeon", "Lia"), ("Levi", "Lia"), ("Juda", "Lia"), ("Dan", "Bala"), ("Nephtali", "Bala"),
   ("Gad", "Zelpha"), ("Aser", "Zelpha"), ("Issachar", "Lia"), ("Zabulon", "Lia"), ("Dina", "Lia"), ("Joseph", "Rachel")]

def ismaelSons : List String :=
  ["Nabajoth", "Cedar", "Adbeel", "Mabsam", "Masma", "Duma", "Massa", "Hadar", "Thema", "Jethur", "Naphis", "Cedma"]

/-! Gen.25.1 Gen.25.2 Gen.25.3 Gen.25.4 Gen.25.5 Gen.25.6 | keturah zimran jokshan medan midian-h4080g ishbak shuah sheba-h7614i dedan-h1719c ephah epher hanoch-h2585i abida eldaah asshurim letushim leummim abraham isaac | How did Abraham divide his goods?
The six sons of Cetura are listed before the account of gifts. Abraham names Isaac as the recipient of his estate. Look one generation farther for the sons of Jecsan and Madian, and another for the peoples under Dadan. None of the six is Isaac. -/
theorem allToIsaac (sons : Talmud.Person → List Talmud.Person)
    (house : sons Catalog.keturah = [Catalog.zimran,Catalog.jokshan,Catalog.medan,Catalog.«midian-h4080g»,Catalog.ishbak,Catalog.shuah])
    (one : sons Catalog.jokshan = [Catalog.«sheba-h7614i»,Catalog.«dedan-h1719c»])
    (two : sons Catalog.«midian-h4080g» = [Catalog.ephah,Catalog.epher,Catalog.«hanoch-h2585i»,Catalog.abida,Catalog.eldaah])
    (tribes : Talmud.Person → List Catalog.Entry)
    (three : tribes Catalog.«dedan-h1719c» = [Catalog.asshurim,Catalog.letushim,Catalog.leummim])
    (heir : Talmud.Person → Talmud.Person)
    (gift : heir Catalog.abraham = Catalog.isaac) :
    (sons Catalog.keturah).length = 6 ∧ heir Catalog.abraham ∉ sons Catalog.keturah ∧
    Catalog.jokshan ∈ sons Catalog.keturah ∧ Catalog.«dedan-h1719c» ∈ sons Catalog.jokshan ∧ (tribes Catalog.«dedan-h1719c»).length = 3 ∧
    Catalog.«midian-h4080g» ∈ sons Catalog.keturah ∧ (sons Catalog.jokshan ++ sons Catalog.«midian-h4080g»).Nodup ∧ (sons Catalog.«midian-h4080g»).length = 5 := by
  rw [house,one,two,three,gift]
  decide

/-! Gen.25.12 Gen.25.13 Gen.25.14 Gen.25.15 Gen.25.16 Gen.25.17 Gen.25.18 | ishmael abraham hagar sarah egypt nebaioth kedar adbeel mibsam mishma-h4927g dumah massa hadad-h2301 tema-h8485g jetur naphish kedemah havilah-h2341j shur assyria | How many princes came from Ismael?
After identifying Agar the Egyptian as Sara’s maid, the text lists Ismael’s twelve sons in order, beginning with Nabajoth. Distinguish the two endpoints of the territory from the directions toward Egypt and Assyria. -/
theorem twelvePrinces (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (child : parents Catalog.ishmael = (Catalog.abraham,Catalog.hagar))
    (maid : Talmud.Person → Talmud.Person × Catalog.Entry)
    (origin : maid Catalog.hagar = (Catalog.sarah,Catalog.egypt))
    (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.ishmael = [Catalog.nebaioth,Catalog.kedar,Catalog.adbeel,Catalog.mibsam,Catalog.«mishma-h4927g»,Catalog.dumah,Catalog.massa,Catalog.«hadad-h2301»,Catalog.«tema-h8485g»,Catalog.jetur,Catalog.naphish,Catalog.kedemah])
    (limits : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (land : limits Catalog.ishmael = (Catalog.«havilah-h2341j»,Catalog.shur)) :
    maid (parents Catalog.ishmael).2 = (Catalog.sarah,Catalog.egypt) ∧ (sons Catalog.ishmael).Nodup ∧ (sons Catalog.ishmael).length = ismaelSons.length ∧ (sons Catalog.ishmael).length = 12 ∧ (sons Catalog.ishmael).head? = some Catalog.nebaioth ∧
    (limits Catalog.ishmael).2 ∉ [Catalog.egypt,Catalog.assyria] := by
  rw [child,line,land]
  exact ⟨origin,by decide,by decide,by decide,by decide,by decide⟩

/-! Gen.25.20 Gen.25.21 Gen.25.22 Gen.25.23 Gen.25.24 Gen.25.25 Gen.25.26 | rebekah esau israel isaac | What was told Rebecca?
The oracle to Rebecca gives the direction of service. Read it with the birth order in the following verses. The elder is Esau and the younger is Jacob. The age of Isaac at marriage and the birth age put twenty years between those reports. -/
theorem elderServes (twins : Talmud.Person → Talmud.Person × Talmud.Person)
    (birth : twins Catalog.rebekah = (Catalog.esau,Catalog.israel))
    (serves : Talmud.Person → Talmud.Person → Prop)
    (word : serves (twins Catalog.rebekah).1 (twins Catalog.rebekah).2)
    (ages : Talmud.Person → Nat × Nat)
    (years : ages Catalog.isaac = (40,60)) :
    serves Catalog.esau Catalog.israel ∧ (twins Catalog.rebekah).1 ≠ (twins Catalog.rebekah).2 ∧ (ages Catalog.isaac).2 - (ages Catalog.isaac).1 = 20 := by
  rw [birth] at word
  rw [birth,years]
  exact ⟨word,by decide,rfl⟩

/-! Gen.21.5 Gen.25.7 Gen.25.19 Gen.25.25 Gen.25.26 Gen.25.27 Gen.25.28 | abraham isaac esau rebekah israel | How old was Abraham when the twins were born?
Abraham is a hundred at Isaac’s birth, Isaac sixty at the birth of the twins, and Abraham dies at 175. Subtraction by the stated ages gives fifteen years. Isaac and Rebecca each favor a different twin. -/
theorem twinsFifteen (age : Talmud.Person → Nat)
    (first : age Catalog.abraham = 100)
    (second : age Catalog.isaac = 60)
    (favors : Talmud.Person → Talmud.Person)
    (a : favors Catalog.isaac = Catalog.esau)
    (b : favors Catalog.rebekah = Catalog.israel) :
    age Catalog.abraham + age Catalog.isaac = 160 ∧ 175 - (age Catalog.abraham + age Catalog.isaac) = 15 ∧ favors Catalog.isaac ≠ favors Catalog.rebekah := by
  rw [first,second,a,b]
  decide

/-! Gen.25.29 Gen.25.30 Gen.25.31 Gen.25.32 Gen.25.33 Gen.25.34 | esau israel | What did Esau sell?
Esau asks for the food Jacob has prepared. The oath and sale precede the meal. The birthright and the food move in opposite directions. -/
theorem birthright (transfers : Talmud.Person → Talmud.Person → String → Nat)
    (swears eats : Talmud.Person → Nat)
    (oath : swears Catalog.esau ≤ transfers Catalog.esau Catalog.israel "birthright")
    (before : transfers Catalog.esau Catalog.israel "birthright" < transfers Catalog.israel Catalog.esau "pottage")
    (after : transfers Catalog.israel Catalog.esau "pottage" ≤ eats Catalog.esau) :
    swears Catalog.esau < eats Catalog.esau ∧ transfers Catalog.esau Catalog.israel "birthright" ≠ transfers Catalog.israel Catalog.esau "pottage" := by
  omega

/-! Gen.26.1 Gen.26.2 Gen.26.3 Gen.26.4 Gen.26.5 Gen.26.6 | isaac gerar abimelech-h0040g philistia abraham egypt | Why is Isaac not to go to Egypt?
Isaac goes to Abimelech at Gerara and receives a warning against going down to Egypt. The promise explicitly refers back to Abraham. The specified destination meets the geographical restriction. -/
theorem stayInTheLand (goes : Talmud.Person → Catalog.Entry)
    (king : Catalog.Entry → Talmud.Person × Catalog.Entry)
    (promise : Talmud.Person → Talmud.Person)
    (arrive : goes Catalog.isaac = Catalog.gerar)
    (seat : king Catalog.gerar = (Catalog.«abimelech-h0040g»,Catalog.philistia))
    (word : promise Catalog.isaac = Catalog.abraham) :
    goes Catalog.isaac ≠ Catalog.egypt ∧ (king (goes Catalog.isaac)).1 = Catalog.«abimelech-h0040g» ∧ promise Catalog.isaac ≠ Catalog.isaac := by
  rw [arrive,seat,word]
  decide

/-! Gen.12.11 Gen.12.12 Gen.12.13 Gen.12.14 Gen.12.15 Gen.12.16 Gen.12.17 Gen.12.18 Gen.12.19 Gen.20.1 Gen.20.2 Gen.26.6 Gen.26.7 Gen.26.8 Gen.26.9 Gen.26.10 Gen.26.11 | abraham sarah pharaoh-h6547g abimelech-h0040g isaac rebekah gerar philistia | How does Isaac’s description of Rebecca compare with Abraham’s earlier answers?
Compare the three descriptions of a wife as a sister. The last two accounts both name Abimelech, but the couple changes. Reusing the royal key marks the shared name in these chapters without settling the king’s lifespan. -/
theorem secondTime (accounts : List (Talmud.Person × Talmud.Person × Talmud.Person))
    (rows : accounts = [(Catalog.abraham,Catalog.sarah,Catalog.«pharaoh-h6547g»),(Catalog.abraham,Catalog.sarah,Catalog.«abimelech-h0040g»),(Catalog.isaac,Catalog.rebekah,Catalog.«abimelech-h0040g»)])
    (place : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (seat : place Catalog.isaac = (Catalog.gerar,Catalog.philistia)) :
    accounts.Nodup ∧ ((accounts.map fun a => a.2.2).count Catalog.«abimelech-h0040g») = 2 ∧
    ((accounts.map Prod.fst).count Catalog.abraham) = 2 ∧ (place Catalog.isaac).1 ≠ (place Catalog.isaac).2 := by
  rw [rows,seat]
  decide

/-! Gen.26.12 Gen.26.13 Gen.26.14 | isaac philistia | How much did Isaac reap?
The account sets a hundredfold harvest beside the envy of the Philistines. For any positive amount sown, the increase above the seed is ninety-nine times that amount. -/
theorem hundredfold (seed crop : Talmud.Person → Nat)
    (positive : 0 < seed Catalog.isaac)
    (fruit : crop Catalog.isaac = 100 * seed Catalog.isaac)
    (envy : Catalog.Entry → Talmud.Person → Prop)
    (seen : envy Catalog.philistia Catalog.isaac) :
    envy Catalog.philistia Catalog.isaac ∧ crop Catalog.isaac > seed Catalog.isaac ∧ crop Catalog.isaac - seed Catalog.isaac = 99 * seed Catalog.isaac := by
  exact ⟨seen,by omega,by omega⟩

/-! Gen.26.16 Gen.26.26 Gen.26.27 | gerar abimelech-h0040g ahuzzath phicol isaac | Why does Isaac question Abimelech?
Isaac asks why the men from Gerara seek him after sending him away. Abimelech comes with Ochozath and Phicol. The king belongs both to the delegation and to those who earlier dismissed Isaac. -/
theorem whyCome (party : Catalog.Entry → List Talmud.Person)
    (visit : party Catalog.gerar = [Catalog.«abimelech-h0040g»,Catalog.ahuzzath,Catalog.phicol])
    (sent : Talmud.Person → Talmud.Person → Prop)
    (expel : sent Catalog.«abimelech-h0040g» Catalog.isaac) :
    (party Catalog.gerar).Nodup ∧ ∃ p ∈ party Catalog.gerar, sent p Catalog.isaac := by
  rw [visit]
  exact ⟨by decide,_,by decide,expel⟩

/-! Gen.25.20 Gen.26.34 Gen.26.35 Gen.36.2 | isaac esau judith adah beeri elon heth rebekah | When did Esau marry?
Isaac and Esau each marry at forty. The wives of Esau cause grief to Isaac and Rebecca. Follow the fathers Beeri and Elon to distinguish Judith and Basemath. The index uses the later name Ada for the daughter of Elon. -/
theorem fortyLikeIsaac (age : Talmud.Person → Nat)
    (first : age Catalog.isaac = 40)
    (second : age Catalog.esau = 40)
    (wives : Talmud.Person → List Talmud.Person)
    (line : wives Catalog.esau = [Catalog.judith,Catalog.adah])
    (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.judith = Catalog.beeri)
    (b : father Catalog.adah = Catalog.elon)
    (kin : Talmud.Person → Talmud.Person)
    (h : kin Catalog.beeri = Catalog.heth) :
    age Catalog.isaac = age Catalog.esau ∧ Catalog.rebekah ∉ wives Catalog.esau ∧ (wives Catalog.esau).map father = [Catalog.beeri,Catalog.elon] ∧ kin (father Catalog.judith) = Catalog.heth := by
  simp only [first,second,line,List.map,a,b,h]
  decide

/-! Gen.27.1 Gen.27.2 Gen.27.3 Gen.27.4 Gen.27.5 Gen.27.6 Gen.27.7 Gen.27.8 Gen.27.9 Gen.27.10 | esau isaac rebekah israel | What does Isaac ask Esau to do before the blessing?
Isaac tells Esau to hunt and bring a meal before the blessing. Rebecca hears this and tells Jacob. Distinguish the person directly addressed from the one who learns the order secondhand. -/
theorem meatThenBlessing (heard : Talmud.Person → Talmud.Person → Prop)
    (first : heard Catalog.esau Catalog.isaac)
    (other : heard Catalog.rebekah Catalog.isaac)
    (next : heard Catalog.israel Catalog.rebekah)
    (hunt meal bless : Talmud.Person → Nat)
    (plan : hunt Catalog.esau < meal Catalog.esau)
    (order : meal Catalog.esau < bless Catalog.esau) :
    heard Catalog.esau Catalog.isaac ∧ (∃ p, p ≠ Catalog.esau ∧ heard p Catalog.isaac ∧ heard Catalog.israel p) ∧ hunt Catalog.esau < bless Catalog.esau := by
  exact ⟨first,⟨_,by decide,other,next⟩,by omega⟩

/-! Gen.27.11 Gen.27.12 Gen.27.13 Gen.27.14 Gen.27.15 Gen.27.16 Gen.27.17 | esau israel rebekah | How did Jacob disguise himself?
Jacob objects that his brother is hairy and he is smooth. Rebecca’s covering makes the felt evidence compatible with Esau. The natural difference remains. -/
theorem hairyHands (hairy felt : Talmud.Person → Bool)
    (one : hairy Catalog.esau = true)
    (two : hairy Catalog.israel = false)
    (covers : Talmud.Person → Talmud.Person → Prop)
    (act : covers Catalog.rebekah Catalog.israel)
    (effect : covers Catalog.rebekah Catalog.israel → felt Catalog.israel = true) :
    felt Catalog.israel = hairy Catalog.esau ∧ felt Catalog.israel ≠ hairy Catalog.israel := by
  rw [effect act,one,two]
  decide

/-! Gen.27.18 Gen.27.19 Gen.27.20 Gen.27.21 Gen.27.22 Gen.27.23 Gen.27.24 Gen.27.25 Gen.27.26 | isaac israel esau | What did Isaac perceive?
Isaac recognizes the voice of Jacob and the hands of Esau. No one name answers both tests of identity in that judgment. -/
theorem voiceAndHands (voice hands : Talmud.Person → Talmud.Person)
    (a : voice Catalog.isaac = Catalog.israel)
    (b : hands Catalog.isaac = Catalog.esau) :
    ¬ ∃ p, voice Catalog.isaac = p ∧ hands Catalog.isaac = p := by
  rw [a,b]
  exact fun ⟨_,v,h⟩ => (by decide : Catalog.israel ≠ Catalog.esau) (v.trans h.symm)

/-! Gen.27.27 Gen.27.28 Gen.27.29 Gen.27.30 | isaac israel | What blessing did Jacob receive?
Separate the four material gifts in the blessing Isaac gives Jacob from the authority over brothers in the next verse. -/
theorem blessingParts (gifts : Talmud.Person → Talmud.Person → List String)
    (word : gifts Catalog.isaac Catalog.israel = ["dew","fatness","corn","wine","lordship"]) :
    (gifts Catalog.isaac Catalog.israel).length = 5 ∧ "lordship" ∉ (gifts Catalog.isaac Catalog.israel).take 4 ∧ (gifts Catalog.isaac Catalog.israel).drop 4 = ["lordship"] := by
  rw [word]
  decide

/-! Gen.27.30 Gen.27.31 Gen.27.32 Gen.27.33 Gen.27.34 Gen.27.35 Gen.27.36 Gen.27.37 Gen.27.38 Gen.27.39 Gen.27.40 | isaac israel esau | Is there a second blessing?
Esau comes in just after Jacob has gone out. Isaac has already spoken to Jacob. A second address to Esau therefore cannot be counted as the first address by changing the name of the recipient. -/
theorem secondBlessing (words : Talmud.Person → List Talmud.Person)
    (order : words Catalog.isaac = [Catalog.israel,Catalog.esau]) :
    (words Catalog.isaac).length = 2 ∧ (words Catalog.isaac).head? ≠ (words Catalog.isaac).getLast? ∧ Catalog.esau ∈ words Catalog.isaac := by
  rw [order]
  decide

/-! Gen.27.41 Gen.27.42 Gen.27.43 Gen.27.44 Gen.27.45 Gen.27.46 | rebekah israel esau isaac heth laban haran | Why is Jacob sent to Haran?
Rebecca reports Esau’s threat to Jacob and sends him to Laban in Haran. To Isaac she speaks of the daughters of Heth. These audiences can each hear a different reason for the same journey. -/
theorem sentAway (warns : Talmud.Person → Talmud.Person → Talmud.Person)
    (names : Talmud.Person → Talmud.Person → Talmud.Person)
    (threat : warns Catalog.rebekah Catalog.israel = Catalog.esau)
    (wives : names Catalog.rebekah Catalog.isaac = Catalog.heth)
    (go : Talmud.Person → Talmud.Person × Catalog.Entry)
    (exile : go Catalog.israel = (Catalog.laban,Catalog.haran)) :
    warns Catalog.rebekah Catalog.israel ≠ names Catalog.rebekah Catalog.isaac ∧ (go Catalog.israel).1 ∉ [warns Catalog.rebekah Catalog.israel,names Catalog.rebekah Catalog.isaac] := by
  rw [threat,wives,exile]
  decide

/-! Gen.25.20 Gen.28.1 Gen.28.2 Gen.28.3 Gen.28.4 Gen.28.5 | isaac israel laban paddan mesopotamia syria bethuel rebekah esau abraham canaan | Where is Jacob to take a wife?
Isaac sends Jacob to the house of Bathuel for a daughter of Laban, Rebecca’s brother. The account names Paddan, Mesopotamia and Syria. Trace the family connection and distinguish the stated destination from Chanaan. -/
theorem notOfCanaan (sends : Talmud.Person → Talmud.Person → Talmud.Person × Catalog.Entry)
    (order : sends Catalog.isaac Catalog.israel = (Catalog.laban,Catalog.paddan))
    (region : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (place : region Catalog.paddan = (Catalog.mesopotamia,Catalog.syria))
    (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.laban = Catalog.bethuel)
    (b : father Catalog.rebekah = Catalog.bethuel)
    (c : father Catalog.esau = Catalog.isaac)
    (d : father Catalog.isaac = Catalog.abraham) :
    let dest := sends Catalog.isaac Catalog.israel
    dest.2 ≠ Catalog.canaan ∧ (region dest.2).1 = Catalog.mesopotamia ∧ father dest.1 = father Catalog.rebekah ∧ father (father Catalog.esau) = Catalog.abraham := by
  rw [order]
  simp only [place,a,b,c,d]
  decide

/-! Gen.26.34 Gen.28.6 Gen.28.7 Gen.28.8 Gen.28.9 | esau judith adah mahalath ishmael nebaioth abraham israel paddan mesopotamia isaac canaan | What did Esau do?
Seeing that the daughters of Chanaan displease Isaac, Esau adds a wife from Ismael’s family. Maheleth and Nabajoth have the same father. The action adds a third entry to the two wives listed in chapter twenty-six. -/
theorem threeWives (wives : Talmud.Person → List Talmud.Person)
    (earlier : wives Catalog.esau = [Catalog.judith,Catalog.adah])
    (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.mahalath = Catalog.ishmael)
    (b : father Catalog.nebaioth = Catalog.ishmael)
    (c : father Catalog.ishmael = Catalog.abraham)
    (journey : Talmud.Person → Catalog.Entry)
    (way : journey Catalog.israel = Catalog.paddan)
    (region : Catalog.Entry → Catalog.Entry)
    (abroad : region Catalog.paddan = Catalog.mesopotamia)
    (objects : Talmud.Person → Catalog.Entry → Prop)
    (heard : objects Catalog.isaac Catalog.canaan) :
    objects Catalog.isaac Catalog.canaan ∧ region (journey Catalog.israel) ≠ Catalog.canaan ∧ father Catalog.mahalath = father Catalog.nebaioth ∧ father (father Catalog.mahalath) = Catalog.abraham ∧
    (wives Catalog.esau ++ [Catalog.mahalath]).Nodup ∧ (wives Catalog.esau ++ [Catalog.mahalath]).length = 3 := by
  rw [earlier,a,b,c,way,abroad]
  exact ⟨heard,by decide,rfl,rfl,by decide,rfl⟩

/-! Gen.28.10 Gen.28.11 Gen.28.12 Gen.28.13 Gen.28.14 Gen.28.15 Gen.28.16 Gen.28.17 Gen.28.18 Gen.28.19 Gen.28.20 Gen.28.21 Gen.28.22 | israel beersheba bethel haran abraham isaac | What did Jacob vow?
Jacob names the place Bethel on the journey from Bersabee to Haran. The vow concerns a tenth of what he receives. For gifts in whole units the remainder is less than another ten. -/
theorem vowedTithe (route : Talmud.Person → List Catalog.Entry)
    (road : route Catalog.israel = [Catalog.beersheba,Catalog.bethel,Catalog.haran])
    (invoked : List Talmud.Person)
    (promise : invoked = [Catalog.abraham,Catalog.isaac])
    (given : Nat)
    (give : Talmud.Person → Nat)
    (vow : give Catalog.israel = given / 10) :
    (route Catalog.israel)[1]? = some Catalog.bethel ∧ Catalog.israel ∉ invoked ∧ 10 * give Catalog.israel ≤ given ∧ given - 10 * give Catalog.israel < 10 := by
  rw [road,promise,vow]
  exact ⟨by decide,by decide,by omega,by omega⟩

/-! Gen.29.13 Gen.29.14 Gen.29.15 Gen.29.16 Gen.29.17 Gen.29.18 Gen.29.19 Gen.29.20 | laban leah rachel israel | How long did Jacob serve for Rachel?
Laban names two daughters in order of age. Jacob undertakes seven years of service for Rachel, the younger. The years seem few to him. A conversion to an exact number of days would require calendar assumptions. -/
theorem sevenYears (daughters : Talmud.Person → List Talmud.Person)
    (house : daughters Catalog.laban = [Catalog.leah,Catalog.rachel])
    (service : Talmud.Person → Talmud.Person × Nat)
    (terms : service Catalog.israel = (Catalog.rachel,7)) :
    (daughters Catalog.laban).getLast? = some (service Catalog.israel).1 ∧ (daughters Catalog.laban).head? ≠ some (service Catalog.israel).1 ∧ (service Catalog.israel).2 = 7 := by
  rw [house,terms]
  decide

/-! Gen.29.21 Gen.29.22 Gen.29.23 Gen.29.24 Gen.29.25 Gen.29.26 | israel rachel leah laban zilpah | What custom did Laban cite?
Laban gives Lia and sends Zelpha with her. In the morning Jacob discovers that the bride is the elder daughter. The identity of the maid follows the actual bride. -/
theorem elderFirst (agreed actual : Talmud.Person → Talmud.Person)
    (gift : Talmud.Person → Talmud.Person → Talmud.Person)
    (plan : agreed Catalog.israel = Catalog.rachel)
    (event : actual Catalog.israel = Catalog.leah)
    (servant : gift Catalog.laban Catalog.leah = Catalog.zilpah) :
    actual Catalog.israel ≠ agreed Catalog.israel ∧ gift Catalog.laban (actual Catalog.israel) = Catalog.zilpah := by
  rw [event,plan]
  exact ⟨by decide,servant⟩

/-! Gen.29.18 Gen.29.19 Gen.29.20 Gen.29.24 Gen.29.27 Gen.29.28 Gen.29.29 Gen.29.30 | israel leah rachel laban zilpah bilhah | How long did Jacob serve in all for the two wives?
After the bridal week Jacob receives Rachel and undertakes another seven years. The second service follows the marriage. Bala and Zelpha are assigned to different households. -/
theorem fourteen (work : Talmud.Person → Talmud.Person → Nat)
    (first : work Catalog.israel Catalog.leah = 7)
    (next : work Catalog.israel Catalog.rachel = 7)
    (gift : Talmud.Person → Talmud.Person → Talmud.Person)
    (one : gift Catalog.laban Catalog.leah = Catalog.zilpah)
    (two : gift Catalog.laban Catalog.rachel = Catalog.bilhah) :
    work Catalog.israel Catalog.leah + work Catalog.israel Catalog.rachel = 14 ∧ gift Catalog.laban Catalog.leah ≠ gift Catalog.laban Catalog.rachel := by
  rw [first,next,one,two]
  decide

/-! Gen.29.31 Gen.29.32 Gen.29.33 Gen.29.34 Gen.29.35 | leah reuben simeon levi judah rachel | Who were Lia’s first sons?
Lia bears Ruben, Simeon and Levi, then Juda. Rachel has no child in this part of the sequence. Compare the order and the mothers with the spellings used in the birth list. -/
theorem firstThree (children : Talmud.Person → List Talmud.Person)
    (first : children Catalog.leah = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah])
    (wait : children Catalog.rachel = []) :
    (children Catalog.leah).take 3 = [Catalog.reuben,Catalog.simeon,Catalog.levi] ∧ Catalog.judah ∉ (children Catalog.leah).take 3 ∧
    (children Catalog.leah).length = (born.take 4).length ∧ (children Catalog.rachel).length < (children Catalog.leah).length := by
  rw [first,wait]
  decide

/-! Gen.30.1 Gen.30.2 Gen.30.3 Gen.30.4 Gen.30.5 Gen.30.6 Gen.30.7 Gen.30.8 | rachel israel bilhah dan-h1835h naphtali | Whose sons were Dan and Nephtali?
Rachel gives Bala to Jacob. Bala bears the two sons and Rachel speaks when each is named. The interval from the fifth birth through the sixth corresponds to these two entries. -/
theorem balaSons (gives : Talmud.Person → Talmud.Person → Talmud.Person)
    (maid : gives Catalog.rachel Catalog.israel = Catalog.bilhah)
    (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.bilhah = [Catalog.«dan-h1835h»,Catalog.naphtali]) :
    sons (gives Catalog.rachel Catalog.israel) = [Catalog.«dan-h1835h»,Catalog.naphtali] ∧ (sons Catalog.bilhah).Nodup ∧
    (born.filter (·.2 = "Bala")) = (born.drop 4).take (sons Catalog.bilhah).length := by
  rw [maid,line]
  decide

/-! Gen.30.9 Gen.30.10 Gen.30.11 Gen.30.12 Gen.30.13 | leah israel zilpah gad asher | Whose sons were Gad and Aser?
Lia gives Zelpha to Jacob. The two sons borne by Zelpha come immediately after the pair borne by Bala. Trace both names in the birth order. -/
theorem zelphaSons (gives : Talmud.Person → Talmud.Person → Talmud.Person)
    (maid : gives Catalog.leah Catalog.israel = Catalog.zilpah)
    (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.zilpah = [Catalog.gad,Catalog.asher]) :
    (sons (gives Catalog.leah Catalog.israel)).getLast? = some Catalog.asher ∧ Catalog.gad ∈ sons Catalog.zilpah ∧
    (born.filter (·.2 = "Zelpha")) = (born.drop 6).take (sons Catalog.zilpah).length := by
  rw [maid,line]
  decide

/-! Gen.29.32 Gen.29.33 Gen.29.34 Gen.29.35 Gen.30.14 Gen.30.15 Gen.30.16 Gen.30.17 Gen.30.18 Gen.30.19 Gen.30.20 Gen.30.21 | leah reuben simeon levi judah issachar zebulun dinah rachel israel | How many children did Lia bear?
After Ruben brings the mandrakes, Rachel and Lia agree who will spend the night with Jacob. The two more sons and Dina bring Lia’s total to seven, six of them sons. -/
theorem liaSeven (first later : Talmud.Person → List Talmud.Person)
    (a : first Catalog.leah = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah])
    (b : later Catalog.leah = [Catalog.issachar,Catalog.zebulun,Catalog.dinah])
    (agreed : Talmud.Person → Talmud.Person → Talmud.Person)
    (night : agreed Catalog.rachel Catalog.israel = Catalog.leah) :
    let family := first Catalog.leah ++ later (agreed Catalog.rachel Catalog.israel)
    family.Nodup ∧ family.length = (born.filter (·.2 = "Lia")).length ∧ family.length = 7 ∧ (family.erase Catalog.dinah).length = 6 := by
  rw [night,a,b]
  decide

/-! Gen.29.32 Gen.29.33 Gen.29.34 Gen.29.35 Gen.30.6 Gen.30.7 Gen.30.8 Gen.30.11 Gen.30.12 Gen.30.13 Gen.30.18 Gen.30.19 Gen.30.20 Gen.30.21 Gen.30.22 Gen.30.23 Gen.30.24 Gen.30.25 Gen.30.26 Gen.35.17 Gen.35.18 | leah reuben simeon levi judah issachar zebulun bilhah dan-h1835h naphtali zilpah gad asher rachel joseph israel laban benjamin | How many sons were born in Haran?
Joseph is born to Rachel just before Jacob asks Laban to let him go home. Count sons by mother and leave Dina out of that subtotal. Benjamin will be born later. -/
theorem elevenSons (sons : Talmud.Person → List Talmud.Person)
    (a : sons Catalog.leah = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun])
    (b : sons Catalog.bilhah = [Catalog.«dan-h1835h»,Catalog.naphtali])
    (c : sons Catalog.zilpah = [Catalog.gad,Catalog.asher])
    (d : sons Catalog.rachel = [Catalog.joseph])
    (asks : Talmud.Person → Talmud.Person → Prop)
    (request : asks Catalog.israel Catalog.laban) :
    let men := sons Catalog.leah ++ sons Catalog.bilhah ++ sons Catalog.zilpah ++ sons Catalog.rachel
    asks Catalog.israel Catalog.laban ∧ men.Nodup ∧ men.length = 11 ∧ men.length = (born.filter (·.1 ≠ "Dina")).length ∧ Catalog.benjamin ∉ men := by
  rw [a,b,c,d]
  exact ⟨request,by decide,by decide,by decide,by decide⟩

/-! Gen.30.27 Gen.30.28 Gen.30.29 Gen.30.30 Gen.30.31 Gen.30.32 Gen.30.33 Gen.30.34 Gen.30.35 Gen.30.36 Gen.30.37 Gen.30.38 Gen.30.39 Gen.30.40 Gen.30.41 Gen.30.42 Gen.30.43 | israel laban | What wages did Jacob ask?
Jacob proposes keeping specified markings as wages. The flock is separated from Laban’s. For a given animal classify it by whether it meets the agreed marking rule. It cannot be assigned to both men under that rule. -/
theorem speckledWages (owner : Nat → Talmud.Person)
    (marked : Nat → Bool)
    (rule : ∀ a, owner a = if marked a then Catalog.israel else Catalog.laban)
    (a : Nat) :
    (owner a = Catalog.israel ↔ marked a = true) ∧ (owner a = Catalog.laban ↔ marked a = false) := by
  rw [rule a]
  cases marked a <;> decide

/-! Gen.31.1 Gen.31.2 Gen.31.3 Gen.31.4 Gen.31.5 Gen.31.6 Gen.31.7 Gen.31.8 Gen.31.9 | israel leah laban rachel | How often did Laban change the wages?
Jacob tells Rachel and Lia that Laban has changed his wages ten times. The daughters hear the same claim. If each change separates two successive terms, the first arrangement brings the count of terms to eleven. -/
theorem tenTimes (report : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (a : report Catalog.israel Catalog.leah Catalog.laban = 10)
    (b : report Catalog.israel Catalog.rachel Catalog.laban = report Catalog.israel Catalog.leah Catalog.laban) :
    report Catalog.israel Catalog.rachel Catalog.laban + 1 = 11 ∧ 1 < report Catalog.israel Catalog.leah Catalog.laban := by
  rw [b,a]
  decide

/-! Gen.31.10 Gen.31.11 Gen.31.12 Gen.31.13 Gen.31.14 Gen.31.15 Gen.31.16 | laban rachel leah israel bethel | What did Rachel and Lia answer?
Jacob recalls the command from the God of Bethel. Rachel and Lia ask what portion remains to them in their father’s house. Their answer about that house leaves open the possessions to be taken home. -/
theorem nothingLeft (left : Talmud.Person → Talmud.Person → Nat)
    (one : left Catalog.laban Catalog.rachel = 0)
    (two : left Catalog.laban Catalog.leah = 0)
    (vow : Talmud.Person → Catalog.Entry)
    (place : vow Catalog.israel = Catalog.bethel) :
    vow Catalog.israel = Catalog.bethel ∧ ¬ (0 < left Catalog.laban Catalog.leah ∨ 0 < left Catalog.laban Catalog.rachel) := by
  rw [place,one,two]
  decide

/-! Gen.31.17 Gen.31.18 Gen.31.19 Gen.31.20 Gen.31.21 Gen.31.22 Gen.31.23 Gen.31.24 | israel paddan euphrates gilead canaan isaac mesopotamia laban syria | How are the days counted in Laban’s pursuit?
Jacob crosses the river on his way from Paddan to Isaac in Chanaan. Laban learns of the departure on the third day and pursues for a journey of seven days to Galaad. With pursuit beginning on the day of the news, inclusive counting puts the seventh day on day nine. -/
theorem overtook (journey : Talmud.Person → List Catalog.Entry)
    (way : journey Catalog.israel = [Catalog.paddan,Catalog.euphrates,Catalog.gilead,Catalog.canaan])
    (home : Talmud.Person → Catalog.Entry)
    (father : home Catalog.isaac = Catalog.canaan)
    (district : Catalog.Entry → Catalog.Entry)
    (start : district Catalog.paddan = Catalog.mesopotamia)
    (origin : Talmud.Person → Catalog.Entry)
    (syrian : origin Catalog.laban = Catalog.syria)
    (arrival : Talmud.Person → Nat)
    (inclusive : arrival Catalog.laban - 3 + 1 = 7) :
    (journey Catalog.israel).getLast? = some (home Catalog.isaac) ∧ (journey Catalog.israel).take 3 = [Catalog.paddan,Catalog.euphrates,Catalog.gilead] ∧
    district Catalog.paddan = Catalog.mesopotamia ∧ origin Catalog.laban = Catalog.syria ∧ arrival Catalog.laban = 9 := by
  rw [way,father]
  exact ⟨rfl,rfl,start,syrian,by omega⟩

/-! Gen.31.19 Gen.31.25 Gen.31.26 Gen.31.27 Gen.31.28 Gen.31.29 Gen.31.30 Gen.31.31 Gen.31.32 Gen.31.33 Gen.31.34 Gen.31.35 | laban gilead israel leah bilhah zilpah rachel | Were the gods found?
At Galaad Laban searches Jacob’s tent, Lia’s, those of the two handmaids and Rachel’s. The two handmaids are listed here in the order in which they have children. Rachel has hidden the idols. A failed search even of her tent is compatible with her holding them. -/
theorem searched (search : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (order : search Catalog.laban Catalog.gilead = [Catalog.israel,Catalog.leah,Catalog.bilhah,Catalog.zilpah,Catalog.rachel])
    (found holds : Talmud.Person → Prop)
    (report : ∀ p ∈ search Catalog.laban Catalog.gilead, ¬ found p)
    (hidden : holds Catalog.rachel) :
    Catalog.rachel ∈ search Catalog.laban Catalog.gilead ∧ ¬ (∀ p ∈ search Catalog.laban Catalog.gilead, holds p → found p) := by
  have r : Catalog.rachel ∈ search Catalog.laban Catalog.gilead := by rw [order]; decide
  exact ⟨r,fun h => report _ r (h _ r hidden)⟩

/-! Gen.31.36 Gen.31.37 Gen.31.38 Gen.31.39 Gen.31.40 Gen.31.41 Gen.31.42 | israel laban abraham isaac | How long did Jacob serve?
Jacob summarizes service for Laban as fourteen years for the daughters and six for the flocks. He invokes the God of Abraham and the fear of Isaac. Given those first two amounts, a total of twenty fixes the duration of the last service. -/
theorem twentyYears (service : Talmud.Person → Talmud.Person → Nat)
    (years : service Catalog.israel Catalog.laban = 20)
    (fathers : Talmud.Person → List Talmud.Person)
    (word : fathers Catalog.israel = [Catalog.abraham,Catalog.isaac])
    (flocks : Nat) :
    (fathers Catalog.israel).Nodup ∧ (7 + 7 + flocks = service Catalog.israel Catalog.laban ↔ flocks = 6) := by
  rw [word,years]
  exact ⟨by decide,by omega⟩

/-! Gen.31.43 Gen.31.44 Gen.31.45 Gen.31.46 Gen.31.47 Gen.31.48 Gen.31.49 | laban israel gilead | What were the heap’s two names?
Laban and Jacob give the heap names in their own languages. The two expressions designate the same witness. The account associates the place with Galaad. -/
theorem twoNames (name : Talmud.Person → String)
    (one : name Catalog.laban = "Jegar Sahadutha")
    (two : name Catalog.israel = "Galaad")
    (site : String → Catalog.Entry)
    (a : site "Jegar Sahadutha" = Catalog.gilead)
    (b : site "Galaad" = Catalog.gilead) :
    name Catalog.laban ≠ name Catalog.israel ∧ site (name Catalog.laban) = site (name Catalog.israel) ∧ ¬ Function.Injective site := by
  rw [one,two]
  exact ⟨by decide,a.trans b.symm,fun h => (by decide : "Jegar Sahadutha" ≠ "Galaad") (h (a.trans b.symm))⟩

/-! Gen.31.50 Gen.31.51 Gen.31.52 Gen.31.53 Gen.31.54 Gen.31.55 | laban abraham nahor israel isaac | Who swore by whom?
Laban invokes Abraham and Nachor. Jacob swears by the fear of Isaac. The heap witnesses a reciprocal barrier to crossing for harm. The stated undertaking leaves a peaceful crossing open. -/
theorem neitherPasses (invokes : Talmud.Person → List Talmud.Person)
    (first : invokes Catalog.laban = [Catalog.abraham,Catalog.nahor])
    (second : invokes Catalog.israel = [Catalog.isaac])
    (cross harm : Talmud.Person → Talmud.Person → Prop)
    (pledge : ∀ p q, (p,q) ∈ [(Catalog.israel,Catalog.laban),(Catalog.laban,Catalog.israel)] → cross p q → ¬ harm p q) :
    Catalog.isaac ∉ invokes Catalog.laban ∧ Catalog.isaac ∈ invokes Catalog.israel ∧
    (harm Catalog.israel Catalog.laban → ¬ cross Catalog.israel Catalog.laban) ∧ (harm Catalog.laban Catalog.israel → ¬ cross Catalog.laban Catalog.israel) := by
  rw [first,second]
  exact ⟨by decide,by decide,fun h c => pledge _ _ (by decide) c h,fun h c => pledge _ _ (by decide) c h⟩

end Bible.GenesisJacob

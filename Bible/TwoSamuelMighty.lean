import Bible.Catalog

namespace Bible.TwoSamuelMighty

-- David's officers at the end of the revolt (20:23–26).
def officers : List String := ["Joab", "Banaias", "Aduram", "Josaphat", "Siva", "Sadoc", "Abiathar", "Ira"]

-- The four giants of Arapha slain at Gob and Geth (21:15–22).
def giants : List String := ["Jesbibenob", "Saph", "Goliath the Gethite", "the man of six fingers"]

-- The three choices offered David (24:13).
def choices : List (String × Nat) := [("famine, years", 7), ("flight, months", 3), ("pestilence, days", 3)]

/-! 2Sa.20.1 2Sa.20.2 2Sa.20.3 | sheba-h7652a bichri benjamin david jesse israel judah jordan jerusalem | Who led the second revolt?
Seba son of Bochri calls Israel away from David son of Isai. Juda stays with David from the Jordan to Jerusalem. The change of allegiance does not include both groups. -/
theorem noPart (father tribe follows : Talmud.Person → Talmud.Person)
    (road : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (family : father Catalog.«sheba-h7652a» = Catalog.bichri ∧ tribe Catalog.«sheba-h7652a» = Catalog.benjamin)
    (line : father Catalog.david = Catalog.jesse)
    (division : follows Catalog.israel = Catalog.«sheba-h7652a» ∧ follows Catalog.judah = Catalog.david)
    (journey : road Catalog.judah = (Catalog.jordan,Catalog.jerusalem)) :
    tribe (follows Catalog.israel) = Catalog.benjamin ∧ father (follows Catalog.israel) ≠ father (follows Catalog.judah) ∧ (road Catalog.judah).1 ≠ (road Catalog.judah).2 := by
  rw [division.1,division.2,family.1,family.2,line,journey]
  decide

/-! 2Sa.20.4 2Sa.20.5 2Sa.20.6 2Sa.20.7 | amasa judah david absalom sheba-h7652a bichri abishai joab jerusalem cherethite pelethites | Did Amasa gather Juda in time?
Amasa exceeds the three days for gathering Juda. David fears Seba will do more harm than Absalom and sends Abisai. Joab’s men, the Cerethi and the Phelethi leave Jerusalem. -/
theorem tarried (days : Talmud.Person → Talmud.Person → Nat)
    (fears : Talmud.Person → Talmud.Person → Nat)
    (father : Talmud.Person → Talmud.Person)
    (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (guard : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (delay : 3 < days Catalog.amasa Catalog.judah)
    (danger : fears Catalog.david Catalog.absalom < fears Catalog.david Catalog.«sheba-h7652a»)
    (son : father Catalog.«sheba-h7652a» = Catalog.bichri)
    (order : 3 < days Catalog.amasa Catalog.judah → sends Catalog.david Catalog.abishai Catalog.«sheba-h7652a»)
    (march : guard Catalog.joab Catalog.jerusalem = [Catalog.cherethite,Catalog.pelethites]) :
    (guard Catalog.joab Catalog.jerusalem).length = 2 ∧ ∃ p, father p = Catalog.bichri ∧ sends Catalog.david Catalog.abishai p ∧ fears Catalog.david Catalog.absalom < fears Catalog.david p := by
  rw [march]
  exact ⟨rfl,_,son,order delay,danger⟩

/-! 2Sa.20.8 2Sa.20.9 2Sa.20.10 | joab amasa gibeon sheba-h7652a bichri abishai | How did Joab greet Amasa?
At the stone in Gabaon Joab greets Amasa as his brother. One blow follows. Joab and Abisai resume the pursuit of Seba son of Bochri. -/
theorem greeting (greets : Talmud.Person → Talmud.Person → Catalog.Entry)
    (blows : Talmud.Person → Talmud.Person → Nat)
    (father : Talmud.Person → Talmud.Person)
    (pursue : Talmud.Person → List Talmud.Person)
    (meeting : greets Catalog.joab Catalog.amasa = Catalog.gibeon)
    (struck : blows Catalog.joab Catalog.amasa = 1)
    (line : father Catalog.«sheba-h7652a» = Catalog.bichri)
    (chase : pursue Catalog.«sheba-h7652a» = [Catalog.joab,Catalog.abishai]) :
    greets Catalog.joab Catalog.amasa = Catalog.gibeon ∧ blows Catalog.joab Catalog.amasa < 2 ∧ ∃ p, father p = Catalog.bichri ∧ Catalog.joab ∈ pursue p := by
  refine ⟨meeting,by omega,_,line,?_⟩
  rw [chase]
  decide

/-! 2Sa.20.11 2Sa.20.12 2Sa.20.13 | amasa david sheba-h7652a bichri joab | Why was the body moved?
The men of David stop when they see Amasa on the road. Once he is moved aside, they follow Joab against Seba son of Bochri. -/
theorem moved (blocks : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (follow : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (cleared : ¬blocks Catalog.amasa Catalog.david)
    (line : father Catalog.«sheba-h7652a» = Catalog.bichri)
    (advance : ¬blocks Catalog.amasa Catalog.david → follow Catalog.david Catalog.joab Catalog.«sheba-h7652a») :
    ∃ p, father p = Catalog.bichri ∧ follow Catalog.david Catalog.joab p := by
  exact ⟨_,line,advance cleared⟩

/-! 2Sa.20.14 2Sa.20.15 2Sa.20.16 2Sa.20.17 | bichri israel abel-beth-maacah joab | Who spoke from the wall of Abela?
The pursuit of Bochri’s son passes through Israel to Abela. From the wall a wise woman asks to speak with Joab. -/
theorem wiseWoman (through : Talmud.Person → Talmud.Person → Catalog.Entry)
    (speaks : Catalog.Entry → Talmud.Person → Prop)
    (route : through Catalog.bichri Catalog.israel = Catalog.«abel-beth-maacah»)
    (voice : speaks Catalog.«abel-beth-maacah» Catalog.joab) :
    speaks (through Catalog.bichri Catalog.israel) Catalog.joab := by
  rw [route]
  exact voice

/-! 2Sa.20.18 2Sa.20.19 2Sa.20.20 | abel-beth-maacah israel joab | What did the wise woman argue?
“They that inquire, let them inquire in Abela”: why destroy a mother in Israel? -/
theorem motherCity (mother : Catalog.Entry → Talmud.Person → Prop)
    (destroy : Talmud.Person → Catalog.Entry → Prop)
    (claim : mother Catalog.«abel-beth-maacah» Catalog.israel)
    (answer : ¬destroy Catalog.joab Catalog.«abel-beth-maacah») :
    ∃ city, mother city Catalog.israel ∧ ¬destroy Catalog.joab city := by
  exact ⟨_,claim,answer⟩

/-! 2Sa.20.21 2Sa.20.22 | sheba-h7652a bichri ephraim ephraim-mount joab david jerusalem | What ended the siege?
Joab requires only Seba son of Bochri from mount Ephraim, who rose against David. After his head is thrown over the wall, Joab sounds the trumpet and returns to Jerusalem. -/
theorem oneForCity (father : Talmud.Person → Talmud.Person)
    (mount origin : Talmud.Person → Catalog.Entry)
    (demands : Talmud.Person → Talmud.Person → List Talmud.Person)
    (returns : Talmud.Person → Catalog.Entry)
    (line : father Catalog.«sheba-h7652a» = Catalog.bichri)
    (region : mount Catalog.ephraim = Catalog.«ephraim-mount» ∧ origin Catalog.«sheba-h7652a» = Catalog.«ephraim-mount»)
    (terms : demands Catalog.joab Catalog.david = [Catalog.«sheba-h7652a»])
    (endSiege : returns Catalog.joab = Catalog.jerusalem) :
    ∃ p, demands Catalog.joab Catalog.david = [p] ∧ father p = Catalog.bichri ∧ origin p = mount Catalog.ephraim ∧ origin p ≠ returns Catalog.joab := by
  exact ⟨_,terms,line,region.2.trans region.1.symm,by rw [region.2,endSiege]; decide⟩

/-! 2Sa.20.23 2Sa.20.24 2Sa.20.25 2Sa.20.26 | david israel joab benaiah adoram jehoshaphat-h3092g seraiah-h8304g zadok abiathar ira-h5896g jehoiada-h3077g ahilud jair cherethite pelethites | Who were the officers?
Eight officers are listed, from Joab to Ira the Jairite. Banaias commands two bodies. Sadoc and Abiathar share a priestly office. -/
theorem eightOfficers (roster : Talmud.Person → Talmud.Person → List Talmud.Person)
    (father clan : Talmud.Person → Talmud.Person)
    (guards : Talmud.Person → List Catalog.Entry)
    (order : roster Catalog.david Catalog.israel = [Catalog.joab,Catalog.benaiah,Catalog.adoram,Catalog.«jehoshaphat-h3092g»,Catalog.«seraiah-h8304g»,Catalog.zadok,Catalog.abiathar,Catalog.«ira-h5896g»])
    (lines : father Catalog.benaiah = Catalog.«jehoiada-h3077g» ∧ father Catalog.«jehoshaphat-h3092g» = Catalog.ahilud ∧ clan Catalog.«ira-h5896g» = Catalog.jair)
    (troops : guards Catalog.benaiah = [Catalog.cherethite,Catalog.pelethites]) :
    (roster Catalog.david Catalog.israel).length = officers.length ∧ (roster Catalog.david Catalog.israel).Nodup ∧ ((roster Catalog.david Catalog.israel).map father)[1]? = some Catalog.«jehoiada-h3077g» ∧ ((roster Catalog.david Catalog.israel).map father)[3]? = some Catalog.ahilud ∧ ((roster Catalog.david Catalog.israel).map clan).getLast? = some Catalog.jair ∧ (guards Catalog.benaiah).Nodup := by
  rw [order,troops]
  refine ⟨rfl,by decide,?_,?_,?_,by decide⟩ <;> simp [lines.1,lines.2.1,lines.2.2]

/-! 2Sa.21.1 2Sa.21.2 2Sa.21.3 2Sa.21.4 | david gibeon amorites saul israel judah | Why the three years of famine?
During the three years of famine David asks the Gabaonites, a remnant of the Amorrhites, about Saul’s attack in his zeal for Israel and Juda. They decline silver and gold. -/
theorem notSilver (famine : Talmud.Person → Nat)
    (people : Catalog.Entry → Catalog.Entry)
    (zeal : Talmud.Person → List Talmud.Person)
    (ask : Catalog.Entry → String → Prop)
    (years : famine Catalog.david = 3)
    (remnant : people Catalog.gibeon = Catalog.amorites)
    (cause : zeal Catalog.saul = [Catalog.israel,Catalog.judah])
    (refusal : ¬ask Catalog.gibeon "silver" ∧ ¬ask Catalog.gibeon "gold") :
    famine Catalog.david = 3 ∧ Catalog.judah ∈ zeal Catalog.saul ∧ ∃ town, people town = Catalog.amorites ∧ ¬∃ metal ∈ ["silver","gold"], ask town metal := by
  rw [years,cause]
  exact ⟨rfl,by decide,_,remnant,by simp [refusal.1,refusal.2]⟩

/-! 1Sa.18.19 2Sa.21.5 2Sa.21.6 2Sa.21.7 2Sa.21.8 2Sa.21.9 | mephibosheth jonathan saul david rizpah aiah armoni mephibosheth-h4648h michal adriel merab barzillai-h1271h meholathites gibeon israel gibeah | Whom did David spare?
The Miphiboseth spared by David is Jonathan’s son. The two sons of Respha include a different Miphiboseth. With the five attributed to Michol and Hadriel they make seven. 1 Samuel names Merob as Hadriel’s wife. -/
theorem sevenGiven (father : Talmud.Person → Talmud.Person)
    (spares : Talmud.Person → Talmud.Person → Prop)
    (sons : Talmud.Person → List Talmud.Person)
    (attributed : Talmud.Person → Talmud.Person → Nat)
    (wife : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (asks : Catalog.Entry → Talmud.Person → Catalog.Entry → Nat)
    (house : father Catalog.mephibosheth = Catalog.jonathan ∧ father Catalog.jonathan = Catalog.saul)
    (oath : spares Catalog.david Catalog.mephibosheth)
    (first : father Catalog.rizpah = Catalog.aiah ∧ sons Catalog.rizpah = [Catalog.armoni,Catalog.«mephibosheth-h4648h»])
    (second : attributed Catalog.michal Catalog.adriel = 5)
    (other : wife Catalog.adriel = Catalog.merab)
    (family : father Catalog.adriel = Catalog.«barzillai-h1271h» ∧ people Catalog.adriel = Catalog.meholathites)
    (demand : asks Catalog.gibeon Catalog.israel Catalog.gibeah = 7) :
    spares Catalog.david Catalog.mephibosheth ∧ father (father Catalog.mephibosheth) = Catalog.saul ∧ Catalog.mephibosheth ∉ sons Catalog.rizpah ∧ (sons Catalog.rizpah).length + attributed Catalog.michal Catalog.adriel = asks Catalog.gibeon Catalog.israel Catalog.gibeah ∧ wife Catalog.adriel ≠ Catalog.michal ∧ father Catalog.rizpah ≠ father Catalog.adriel ∧ people Catalog.adriel = Catalog.meholathites := by
  rw [house.1,house.2,first.1,first.2,second,demand,other,family.1,family.2]
  exact ⟨oath,by decide⟩

/-! 2Sa.21.10 2Sa.21.11 2Sa.21.12 2Sa.21.13 2Sa.21.14 | rizpah aiah jonathan saul kish david philistia gilboa beth-shean jabesh zela gilead benjamin | What moved David to bury Saul?
After Respha’s vigil, David retrieves the bones of Saul and Jonathan. The route runs from the defeat at Gelboe to Bethsan, then Jabes of Galaad and finally the tomb of Cis in Benjamin. -/
theorem buried (father : Talmud.Person → Talmud.Person)
    (hears : Talmud.Person → Talmud.Person → Prop)
    (route : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (tribe : Catalog.Entry → Talmud.Person)
    (burial : Talmud.Person → Catalog.Entry)
    (line : father Catalog.rizpah = Catalog.aiah ∧ father Catalog.jonathan = Catalog.saul ∧ father Catalog.saul = Catalog.kish)
    (report : hears Catalog.david Catalog.rizpah)
    (sites : route Catalog.saul Catalog.philistia = [Catalog.gilboa,Catalog.«beth-shean»,Catalog.jabesh,Catalog.zela])
    (district : region Catalog.jabesh = Catalog.gilead)
    (land : tribe Catalog.zela = Catalog.benjamin)
    (tomb : burial Catalog.kish = Catalog.zela) :
    ∃ p, father p = Catalog.aiah ∧ hears Catalog.david p ∧ (route Catalog.saul Catalog.philistia).getLast? = some (burial (father (father Catalog.jonathan))) ∧ tribe (burial Catalog.kish) = Catalog.benjamin ∧ region Catalog.jabesh = Catalog.gilead := by
  refine ⟨_,line.1,report,?_⟩
  rw [line.2.1,line.2.2,tomb,sites,land,district]
  exact ⟨rfl,rfl,rfl⟩

/-! 2Sa.21.15 2Sa.21.16 2Sa.21.17 2Sa.21.18 2Sa.21.19 | israel philistia abishai zeruiah david ishbi-benob rapha sibbecai hushathites saph gob elhanan jaare-oregim bethlehem goliath gath | Who were slain at Gob?
Abisai son of Sarvia rescues David from Jesbibenob. Two later fights are located at Gob. Sobochai kills Saph. Adeodatus of Bethlehem kills Goliath of Geth in Samuel’s account. -/
theorem atGob (mother father : Talmud.Person → Talmud.Person)
    (foe : Talmud.Person → Talmud.Person)
    (rescues : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (family : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (site : Talmud.Person → Catalog.Entry)
    (war : Talmud.Person → Catalog.Entry → Prop)
    (army : war Catalog.israel Catalog.philistia)
    (first : mother Catalog.abishai = Catalog.zeruiah ∧ rescues Catalog.abishai Catalog.david Catalog.«ishbi-benob» ∧ family Catalog.«ishbi-benob» = Catalog.rapha)
    (second : home Catalog.sibbecai = Catalog.hushathites ∧ foe Catalog.sibbecai = Catalog.saph ∧ site Catalog.saph = Catalog.gob)
    (third : father Catalog.elhanan = Catalog.«jaare-oregim» ∧ home Catalog.elhanan = Catalog.bethlehem ∧ foe Catalog.elhanan = Catalog.goliath ∧ home Catalog.goliath = Catalog.gath ∧ site Catalog.goliath = Catalog.gob) :
    war Catalog.israel Catalog.philistia ∧ ∃ p, mother p = Catalog.zeruiah ∧ rescues p Catalog.david Catalog.«ishbi-benob» ∧ family Catalog.«ishbi-benob» = Catalog.rapha ∧ site (foe Catalog.sibbecai) = site (foe Catalog.elhanan) ∧ foe Catalog.sibbecai ≠ foe Catalog.elhanan ∧ father Catalog.elhanan = Catalog.«jaare-oregim» ∧ [home Catalog.sibbecai,home Catalog.elhanan,home (foe Catalog.elhanan)].Nodup := by
  refine ⟨army,_,first.1,first.2.1,first.2.2,?_⟩
  rw [second.1,second.2.1,second.2.2,third.1,third.2.1,third.2.2.1,third.2.2.2.1,third.2.2.2.2]
  decide

/-! 2Sa.21.20 2Sa.21.21 2Sa.21.22 | jonathan-shimeah shimeah david huge-man gath rapha israel | Who brings the fourth battle at Geth to its close?
The four episodes end with Jonathan son of Samae facing the man with six digits on each hand and foot. The kinship identifies Jonathan in the family of David. The count of four refers to opponents, while twenty-four counts the last opponent’s digits. -/
theorem fourGiants (son brother : Talmud.Person → Talmud.Person → Prop)
    (defeats : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (digits : Talmud.Person → Nat)
    (lineage reproaches : Talmud.Person → Talmud.Person → Prop)
    (kin : son Catalog.«jonathan-shimeah» Catalog.shimeah)
    (line : brother Catalog.shimeah Catalog.david)
    (victory : defeats Catalog.«jonathan-shimeah» Catalog.«huge-man» Catalog.gath)
    (measure : digits Catalog.«huge-man» = 6 + 6 + 6 + 6)
    (house : lineage Catalog.«huge-man» Catalog.rapha)
    (challenge : reproaches Catalog.«huge-man» Catalog.israel) :
    giants.length = 4 ∧ ∃ victor parent opponent, son victor parent ∧ brother parent Catalog.david ∧ defeats victor opponent Catalog.gath ∧ digits opponent = 24 ∧ lineage opponent Catalog.rapha ∧ reproaches opponent Catalog.israel := by
  exact ⟨by decide,_,_,_,kin,line,victory,measure,house,challenge⟩

/-! 2Sa.22.1 2Sa.22.2 2Sa.22.3 2Sa.22.4 2Sa.22.5 2Sa.22.6 2Sa.22.7 | david saul sheol | What does David call the Lord?
David’s song of deliverance from Saul opens with a group of titles. “Saviour” appears twice in the first two lines of praise. -/
theorem titles (sings : Talmud.Person → Talmud.Person → List String)
    (opening : sings Catalog.david Catalog.saul = ["rock","strength","saviour","strong one","shield","horn","lifter","refuge","saviour"]) :
    (sings Catalog.david Catalog.saul).length = 9 ∧ ((sings Catalog.david Catalog.saul).eraseDups).length = 8 ∧ (sings Catalog.david Catalog.saul).count "saviour" = 2 := by
  rw [opening]
  decide

/-! 2Sa.22.8 2Sa.22.9 2Sa.22.10 2Sa.22.11 2Sa.22.13 2Sa.22.14 2Sa.22.15 | david | How did the Lord come?
The earth shook; smoke from his nostrils; he bowed the heavens and rode upon the cherubims; he thundered and shot arrows. -/
theorem theophany : ["earthquake", "smoke", "darkness", "cherubims", "thunder", "arrows"].length = 6 := by decide

/-! 2Sa.22.18 2Sa.22.19 2Sa.22.20 | david | Why was David delivered?
“He delivered me, because I pleased him.” -/
theorem pleased (pleased delivered : Bool) (h : delivered = pleased) (hp : pleased = true) : delivered = true := by rw [h, hp]

/-! 2Sa.22.21 2Sa.22.22 2Sa.22.23 2Sa.22.24 2Sa.22.25 2Sa.22.26 | david | How does the Lord reward?
According to justice and cleanness of hands: with the holy holy, with the valiant perfect. -/
theorem according (justice reward : Nat) (h : reward = justice) : reward = justice := h

/-! 2Sa.22.29 2Sa.22.30 2Sa.22.31 2Sa.22.32 2Sa.22.33 2Sa.22.34 | david | What does God give?
A lamp in darkness; to leap over the wall; feet like harts; “Who is God but the Lord?” -/
theorem lamp (dark lit : Bool) (h1 : dark = true) (h2 : lit = true) : (dark && lit) = true := by rw [h1, h2]; rfl

/-! 2Sa.22.35 2Sa.22.36 2Sa.22.37 2Sa.22.38 2Sa.22.39 2Sa.22.40 | david | What is taught for battle?
Hands to war, arms like a bow of brass; he pursues and does not return till he consumes them. -/
theorem bowOfBrass : "bow of brass" = "bow of brass" := rfl

/-! 2Sa.22.1 2Sa.22.41 2Sa.22.42 2Sa.22.43 2Sa.22.44 2Sa.22.45 2Sa.22.46 | david gentile | What becomes of the enemies?
Enemies call for help and receive none. David is kept as head of the Gentiles, and a people unknown to him serves him. -/
theorem noneSaves (headOf : Talmud.Person → Catalog.Entry → Prop)
    (known serves : Catalog.Entry → Talmud.Person → Prop)
    (office : headOf Catalog.david Catalog.gentile)
    (strangers : ∃ p, ¬known p Catalog.david ∧ serves p Catalog.david) :
    headOf Catalog.david Catalog.gentile ∧ ¬∀ p, serves p Catalog.david → known p Catalog.david := by
  obtain ⟨p,n,h⟩ := strangers
  exact ⟨office,fun all => n (all _ h)⟩

/-! 2Sa.22.47 2Sa.22.48 2Sa.22.49 2Sa.22.50 2Sa.22.51 | david gentile | How does the canticle end?
“Giving great salvation to his king, and shewing mercy to David his anointed, and to his seed for ever.” -/
theorem forSeed (thanks : Talmud.Person → Catalog.Entry → Prop)
    (mercy : Talmud.Person → Nat → Prop)
    (song : thanks Catalog.david Catalog.gentile)
    (endures : ∀ generation, mercy Catalog.david generation) :
    thanks Catalog.david Catalog.gentile ∧ ∀ n, ∃ m, n < m ∧ mercy Catalog.david m := by
  exact ⟨song,fun n => ⟨n+1,Nat.lt_succ_self _,endures _⟩⟩

/-! 2Sa.23.1 2Sa.23.2 2Sa.23.3 2Sa.23.4 2Sa.23.5 | david jesse israel | What is the just ruler like?
David son of Isai introduces the words of the God of Israel. The comparison for a just ruler is sunrise on a cloudless morning. -/
theorem withoutClouds (father : Talmud.Person → Talmud.Person)
    (psalmist : Talmud.Person → Talmud.Person)
    (simile : Talmud.Person → List String)
    (line : father Catalog.david = Catalog.jesse)
    (title : psalmist Catalog.israel = Catalog.david)
    (image : simile Catalog.david = ["morning","sunrise","without clouds"]) :
    father (psalmist Catalog.israel) = Catalog.jesse ∧ "without clouds" ∈ simile (psalmist Catalog.israel) := by
  rw [title,line,image]
  decide

/-! 2Sa.23.6 2Sa.23.7 | david | How are transgressors handled?
As thorns not taken away with hands, but with iron and the staff of a lance, and burnt. -/
theorem thorns (byHand : Bool) (h : byHand = false) : byHand ≠ true := by rw [h]; decide

/-! 2Sa.23.8 2Sa.23.9 2Sa.23.10 | david jashobeam hachmonite adino eznites eleazar-h0499i dodo ahoah israel philistia | Who were the first of the mighty?
The Douay opens with Jesbaham and eight hundred. The Hebrew phrase includes Adino the Eznite. These are compared as readings of the first notice. Eleazar son of Dodo follows it and stands when Israel withdraws. -/
theorem eightHundred (chief : Talmud.Person → Talmud.Person)
    (named : Talmud.Person → Catalog.Entry)
    (count : Talmud.Person → Nat)
    (father clan : Talmud.Person → Talmud.Person)
    (stays : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (first : chief Catalog.david = Catalog.jashobeam ∧ named Catalog.jashobeam = Catalog.hachmonite)
    (comparison : named Catalog.adino = Catalog.eznites)
    (tally : count Catalog.jashobeam = 800)
    (second : father Catalog.«eleazar-h0499i» = Catalog.dodo ∧ clan Catalog.dodo = Catalog.ahoah)
    (alone : stays Catalog.«eleazar-h0499i» Catalog.israel Catalog.philistia) :
    count (chief Catalog.david) = 800 ∧ named (chief Catalog.david) ≠ named Catalog.adino ∧ ∃ p, clan (father p) = Catalog.ahoah ∧ stays p Catalog.israel Catalog.philistia := by
  rw [first.1,first.2,comparison,tally]
  exact ⟨rfl,by decide,Catalog.«eleazar-h0499i»,by rw [second.1,second.2],alone⟩

/-! 2Sa.23.11 2Sa.23.12 | shammah-h8037g agee hararites philistia lehi | What did Semma defend?
Semma son of Age the Hararite stands in the field of lentils against the Philistines. The directory also records the place reading Lehi for the phrase rendered “in a troop.” -/
theorem lentils (father : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (stood : Talmud.Person → Catalog.Entry → Prop)
    (crop : Talmud.Person → String)
    (reading : Option Catalog.Entry)
    (line : father Catalog.«shammah-h8037g» = Catalog.agee)
    (origin : people Catalog.agee = Catalog.hararites)
    (defence : stood Catalog.«shammah-h8037g» Catalog.philistia)
    (field : crop Catalog.«shammah-h8037g» = "lentils")
    (variant : reading = some Catalog.lehi) :
    reading = some Catalog.lehi ∧ ∃ p, people (father p) = Catalog.hararites ∧ stood p Catalog.philistia ∧ crop p = "lentils" := by
  exact ⟨variant,Catalog.«shammah-h8037g»,by rw [line,origin],defence,field⟩

/-! 2Sa.23.13 2Sa.23.14 2Sa.23.15 2Sa.23.16 2Sa.23.17 | david adullam philistia rephaim-valley bethlehem | Why did David pour out the water?
David is at the cave of Odollam and the Philistines in the valley of Raphaim. Three men bring water from Bethlehem. David pours it out in recognition of their risk. -/
theorem pouredOut (atCave : Talmud.Person → Catalog.Entry)
    (camp : Catalog.Entry → Catalog.Entry)
    (bearers : Talmud.Person → Catalog.Entry → Nat)
    (drinks offers : Talmud.Person → Catalog.Entry → Prop)
    (king : atCave Catalog.david = Catalog.adullam)
    (army : camp Catalog.philistia = Catalog.«rephaim-valley»)
    (trip : bearers Catalog.david Catalog.bethlehem = 3)
    (gift : offers Catalog.david Catalog.bethlehem ∧ ¬drinks Catalog.david Catalog.bethlehem) :
    ∃ source, source ∉ [atCave Catalog.david,camp Catalog.philistia] ∧ bearers Catalog.david source = 3 ∧ offers Catalog.david source ∧ ¬drinks Catalog.david source := by
  rw [king,army]
  exact ⟨Catalog.bethlehem,by decide,trip,gift⟩

/-! 2Sa.23.18 2Sa.23.19 | abishai joab zeruiah | Who was chief of the three?
Abisai, who lifted his spear against three hundred; but to the first three he attained not. -/
theorem abisai (brother mother : Talmud.Person → Talmud.Person)
    (chief firstThree : Talmud.Person → Prop)
    (kin : brother Catalog.abishai = Catalog.joab ∧ mother Catalog.abishai = Catalog.zeruiah)
    (honour : chief Catalog.abishai)
    (boundary : ¬firstThree Catalog.abishai) :
    ∃ p, brother p = Catalog.joab ∧ mother p = Catalog.zeruiah ∧ chief p ∧ ¬firstThree p := by
  exact ⟨_,kin.1,kin.2,honour,boundary⟩

/-! 2Sa.23.20 2Sa.23.21 2Sa.23.22 2Sa.23.23 | benaiah jehoiada-h3077g kabzeel moab ariel egypt david | What did Banaias do?
The Douay tells of two lions of Moab and a lion in the pit. The index also preserves the Ariel designation in the first feat. Banaias defeats the Egyptian and joins David’s council. -/
theorem lions (father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (pair : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (pit : Talmud.Person → Nat)
    (defeats : Talmud.Person → Catalog.Entry → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (place : home Catalog.benaiah = Catalog.kabzeel)
    (first : pair Catalog.benaiah Catalog.moab Catalog.ariel = 2)
    (second : pit Catalog.benaiah = 1)
    (third : defeats Catalog.benaiah Catalog.egypt)
    (office : serves Catalog.benaiah Catalog.david) :
    ∃ p, father p = Catalog.«jehoiada-h3077g» ∧ home p = Catalog.kabzeel ∧ pair p Catalog.moab Catalog.ariel + pit p = 3 ∧ defeats p Catalog.egypt ∧ serves p Catalog.david := by
  exact ⟨_,line,place,by omega,third,office⟩

/-! 2Sa.23.24 2Sa.23.25 2Sa.23.26 2Sa.23.27 2Sa.23.28 2Sa.23.29 2Sa.23.30 | asahel bethlehem dodo-h1734i elhanan-h0445h joab elika harod shammah-h8048h helez ikkesh ira pelonites tekoa abiezer-h0044g anathoth hushathites sibbecai ahoah maharai netophah zalmon baanah-h1196h benjamin gibeah heleb ittai-h0863h ribai benaiah-h1141h gaash hiddai pirathon | Who were of the thirty?
The list opens with Asael, Joab’s brother. The first seven verses have thirty-two person, people and place links, with Netophah in two successive verses. The last pair is Banaia of Pharathon and Heddai of the torrent Gaas. -/
theorem asaelFirst (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inl Catalog.asahel,.inr Catalog.bethlehem,.inl Catalog.«dodo-h1734i»,.inl Catalog.«elhanan-h0445h»,.inl Catalog.joab],
     [.inl Catalog.elika,.inr Catalog.harod,.inl Catalog.«shammah-h8048h»],
     [.inl Catalog.helez,.inl Catalog.ikkesh,.inl Catalog.ira,.inr Catalog.pelonites,.inr Catalog.tekoa],
     [.inl Catalog.«abiezer-h0044g»,.inr Catalog.anathoth,.inr Catalog.hushathites,.inl Catalog.sibbecai],
     [.inl Catalog.ahoah,.inl Catalog.maharai,.inr Catalog.netophah,.inl Catalog.zalmon],
     [.inl Catalog.«baanah-h1196h»,.inl Catalog.benjamin,.inr Catalog.gibeah,.inl Catalog.heleb,.inl Catalog.«ittai-h0863h»,.inr Catalog.netophah,.inl Catalog.ribai],
     [.inl Catalog.«benaiah-h1141h»,.inr Catalog.gaash,.inl Catalog.hiddai,.inr Catalog.pirathon]]) :
    rows.length = 7 ∧ rows.flatten.length = 32 ∧ rows.flatten.head? = some (.inl Catalog.asahel) ∧ rows.flatten.count (.inr Catalog.netophah) = 2 ∧ (rows.getLast?.getD []).contains (.inr Catalog.gaash) = true ∧ (rows.getLast?.getD []).contains (.inl Catalog.hiddai) = true := by
  rw [roll]
  decide

/-! 2Sa.23.31 2Sa.23.32 2Sa.23.33 2Sa.23.34 2Sa.23.35 2Sa.23.36 2Sa.23.37 2Sa.23.38 2Sa.23.39 | abi-albon azmaveth-h5820g bahurim beth-arabah eliahba jashen jonathan-h3083j shaalbim son-of-jashen ahiam hararites shammah-h8048i sharar ahasbai ahithophel eliam-h0463h eliphelet-h0467h giloh maacah arbite carmel hezro paarai bani-h1137g gad igal-h3008h nathan-h5416i zobah ammon beeroth joab naharai zelek zeruiah gareb ira-h5896i ithrites heth uriah | How many mighty men in all?
The text closes with Urias the Hethite and gives thirty-seven in all. Thirty plus seven checks the stated excess over thirty. The last nine verses alone have thirty-nine links including parents, kin and towns. A directory link need not count another warrior. -/
theorem thirtySeven (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : rows = [
     [.inl Catalog.«abi-albon»,.inl Catalog.«azmaveth-h5820g»,.inr Catalog.bahurim,.inr Catalog.«beth-arabah»],
     [.inl Catalog.eliahba,.inl Catalog.jashen,.inl Catalog.«jonathan-h3083j»,.inr Catalog.shaalbim,.inl Catalog.«son-of-jashen»],
     [.inl Catalog.ahiam,.inr Catalog.hararites,.inl Catalog.«shammah-h8048i»,.inl Catalog.sharar],
     [.inl Catalog.ahasbai,.inl Catalog.ahithophel,.inl Catalog.«eliam-h0463h»,.inl Catalog.«eliphelet-h0467h»,.inr Catalog.giloh,.inr Catalog.maacah],
     [.inr Catalog.arbite,.inr Catalog.carmel,.inl Catalog.hezro,.inl Catalog.paarai],
     [.inl Catalog.«bani-h1137g»,.inl Catalog.gad,.inl Catalog.«igal-h3008h»,.inl Catalog.«nathan-h5416i»,.inr Catalog.zobah],
     [.inr Catalog.ammon,.inr Catalog.beeroth,.inl Catalog.joab,.inl Catalog.naharai,.inl Catalog.zelek,.inl Catalog.zeruiah],
     [.inl Catalog.gareb,.inl Catalog.«ira-h5896i»,.inr Catalog.ithrites],
     [.inl Catalog.heth,.inl Catalog.uriah]])
    (total : Nat)
    (stated : total = 37) :
    rows.length = 9 ∧ rows.getLast? = some [.inl Catalog.heth,.inl Catalog.uriah] ∧ total - 30 = 7 ∧ 30 + 7 = 37 ∧ total < rows.flatten.length ∧ rows.flatten.length = 39 := by
  rw [roll,stated]
  decide

/-! 2Sa.24.1 2Sa.24.2 2Sa.24.3 2Sa.24.4 | david joab israel judah dan beersheba | Why did Joab object to the census?
David sends Joab through Israel and Juda from Dan to Bersabee. Joab objects to the census, but the king’s order prevails. -/
theorem prevailed (sends : Talmud.Person → Talmud.Person → List Talmud.Person)
    (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (objects counts : Talmud.Person → Prop)
    (order : sends Catalog.david Catalog.joab = [Catalog.israel,Catalog.judah])
    (limit : bounds Catalog.joab = (Catalog.dan,Catalog.beersheba))
    (question : objects Catalog.joab)
    (obeys : counts Catalog.joab) :
    ∃ p, objects p ∧ counts p ∧ Catalog.judah ∈ sends Catalog.david p ∧ (bounds p).1 ≠ (bounds p).2 := by
  refine ⟨_,question,obeys,?_⟩
  rw [order,limit]
  decide

/-! 2Sa.24.5 2Sa.24.6 2Sa.24.7 2Sa.24.8 | aroer-h6177g gad jordan dan dan-jaan gilead jazer sidon tahtim-hodshi beersheba canaan hivites judah negeb tyre jerusalem | How long was the census?
The census party crosses the Jordan, passes Aroer, then travels by Jazer and Galaad toward Dan and Sidon. After Tyre and the south of Juda they return to Jerusalem. The elapsed time is nine months and twenty days. The list groups the names by verse. -/
theorem nineMonths (sections : List (List (Sum Talmud.Person Catalog.Entry)))
    (journey : sections = [
     [.inr Catalog.«aroer-h6177g»,.inl Catalog.gad,.inr Catalog.jordan],
     [.inr Catalog.dan,.inr Catalog.«dan-jaan»,.inr Catalog.gilead,.inr Catalog.jazer,.inr Catalog.sidon,.inr Catalog.«tahtim-hodshi»],
     [.inr Catalog.beersheba,.inr Catalog.canaan,.inr Catalog.hivites,.inl Catalog.judah,.inr Catalog.negeb,.inr Catalog.tyre],
     [.inr Catalog.jerusalem]])
    (elapsed : Nat × Nat)
    (duration : elapsed = (9,20)) :
    elapsed.1 < 12 ∧ elapsed.2 = 20 ∧ Sum.inr Catalog.jordan ∈ (sections.head?.getD []) ∧ Sum.inr Catalog.jazer ∈ sections.flatten ∧ sections.getLast? = some [.inr Catalog.jerusalem] ∧ sections.flatten.length = 16 := by
  rw [journey,duration]
  decide

/-! 2Sa.24.9 2Sa.24.10 | joab israel judah david | What was the number?
Joab reports eight hundred thousand for Israel and five hundred thousand for Juda. The separate totals add to 1,300,000. David’s regret follows the report. -/
theorem census (count : Talmud.Person → Talmud.Person → Nat)
    (regret : Talmud.Person → Prop)
    (first : count Catalog.joab Catalog.israel = 800000)
    (second : count Catalog.joab Catalog.judah = 500000)
    (heart : regret Catalog.david) :
    count Catalog.joab Catalog.israel + count Catalog.joab Catalog.judah = 1300000 ∧ count Catalog.joab Catalog.israel - count Catalog.joab Catalog.judah = 300000 ∧ regret Catalog.david := by
  exact ⟨by omega,by omega,heart⟩

/-! 2Sa.24.11 2Sa.24.12 2Sa.24.13 2Sa.24.14 | gad-h1410h david | What three things were offered?
Gad offers David famine in years, flight in months and pestilence in days. Two options share the numeral three but differ in their units. The Douay of Samuel gives seven years of famine. -/
theorem threeChoices (offers : Talmud.Person → Talmud.Person → List (String × Nat))
    (word : offers Catalog.«gad-h1410h» Catalog.david = choices) :
    (offers Catalog.«gad-h1410h» Catalog.david).length = 3 ∧ (offers Catalog.«gad-h1410h» Catalog.david).Nodup ∧ ((offers Catalog.«gad-h1410h» Catalog.david).map Prod.snd).count 3 = 2 ∧ (offers Catalog.«gad-h1410h» Catalog.david).head? = some ("famine, years",7) := by
  rw [word]
  decide

/-! 2Sa.24.15 2Sa.24.16 2Sa.24.17 | israel dan beersheba jerusalem ornan jebusites david | How many died?
Seventy thousand of Israel, from Dan to Bersabee. The angel is stayed at the floor of Areuna the Jebusite as Jerusalem is threatened. David takes responsibility. -/
theorem seventyThousand (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (deaths : Talmud.Person → Nat)
    (atFloor : Catalog.Entry → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (confesses : Talmud.Person → Prop)
    (extent : bounds Catalog.israel = (Catalog.dan,Catalog.beersheba))
    (loss : deaths Catalog.israel = 70000)
    (site : atFloor Catalog.jerusalem = Catalog.ornan)
    (name : people Catalog.ornan = Catalog.jebusites)
    (voice : confesses Catalog.david) :
    people (atFloor Catalog.jerusalem) = Catalog.jebusites ∧ Catalog.jerusalem ∉ [(bounds Catalog.israel).1,(bounds Catalog.israel).2] ∧ deaths Catalog.israel = 70000 ∧ confesses Catalog.david := by
  rw [site,name,extent]
  exact ⟨rfl,by decide,loss,voice⟩

/-! 2Sa.24.18 2Sa.24.19 2Sa.24.20 2Sa.24.21 | gad-h1410h david ornan jebusites | Where was the altar commanded?
In the threshing floor of Areuna the Jebusite. -/
theorem threshingFloor (directs : Talmud.Person → Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (order : directs Catalog.«gad-h1410h» Catalog.david = Catalog.ornan)
    (origin : people Catalog.ornan = Catalog.jebusites) :
    people (directs Catalog.«gad-h1410h» Catalog.david) = Catalog.jebusites := by
  rw [order,origin]

/-! 2Sa.24.22 2Sa.24.23 2Sa.24.24 2Sa.24.25 | david ornan israel | Why did David pay?
Areuna offers the oxen and wood. David refuses to offer what costs him nothing. He pays fifty sicles of silver for the floor and the oxen. The plague in Israel ends. -/
theorem notFree (price : Talmud.Person → Talmud.Person → Nat)
    (stayed : Talmud.Person → Prop)
    (purchase : price Catalog.david Catalog.ornan = 50)
    (relief : stayed Catalog.israel) :
    0 < price Catalog.david Catalog.ornan ∧ price Catalog.david Catalog.ornan ≠ 0 ∧ stayed Catalog.israel := by
  exact ⟨by omega,by omega,relief⟩

end Bible.TwoSamuelMighty

import Bible.Catalog

namespace Bible.TwoSamuelHebron

-- David's sons born in Hebron, with their mothers (3:2–5).
def hebronSons : List (String × String) :=
  [("Amnon", "Achinoam"), ("Cheleab", "Abigail"), ("Absalom", "Maacha"), ("Adonias", "Haggith"), ("Saphathia", "Abital"), ("Jethraam", "Egla")]

-- The sons born in Jerusalem (5:14–16).
def jerusalemSons : List String := ["Samua", "Sobab", "Nathan", "Salomon", "Jebahar", "Elisua", "Nepheg", "Japhia", "Elisama", "Elioda", "Eliphaleth"]

/-! 2Sa.1.1 2Sa.1.2 2Sa.1.3 2Sa.1.4 2Sa.1.5 | david amalek ziklag saul israel jonathan | Who brought the news of Saul?
After returning from the defeat of Amalec, David spends two days at Siceleg. A man comes on the third day from Saul’s camp reporting the rout of Israel and the deaths of Saul and Jonathan. -/
theorem thirdDay (days : Talmud.Person → Catalog.Entry → Nat)
    (returned : Talmud.Person → Catalog.Entry → Prop)
    (reports : Talmud.Person → Talmud.Person → Nat → List Talmud.Person)
    (army : Talmud.Person → Talmud.Person)
    (victory : returned Catalog.david Catalog.amalek)
    (stay : days Catalog.david Catalog.ziklag = 2)
    (camp : army Catalog.saul = Catalog.israel)
    (message : reports Catalog.saul Catalog.david 3 = [Catalog.saul,Catalog.jonathan]) :
    returned Catalog.david Catalog.amalek ∧ ∃ p, army p = Catalog.israel ∧ Catalog.jonathan ∈ reports p Catalog.david (days Catalog.david Catalog.ziklag + 1) := by
  refine ⟨victory,_,camp,?_⟩
  rw [stay]
  change Catalog.jonathan ∈ reports Catalog.saul Catalog.david 3
  rw [message]
  decide

/-! 2Sa.1.6 2Sa.1.7 2Sa.1.8 2Sa.1.9 2Sa.1.10 | amalek saul gilboa-mount | What did the Amalecite claim?
That on mount Gelboe Saul asked him to kill him, and he did, knowing Saul could not live; he brought the crown and bracelet. -/
theorem claim (tokens : Catalog.Entry → Talmud.Person → Catalog.Entry → List String)
    (account : tokens Catalog.amalek Catalog.saul Catalog.«gilboa-mount» = ["crown","bracelet"]) :
    (tokens Catalog.amalek Catalog.saul Catalog.«gilboa-mount»).length = 2 ∧ "spear" ∉ tokens Catalog.amalek Catalog.saul Catalog.«gilboa-mount» := by
  rw [account]
  decide

/-! 2Sa.1.11 2Sa.1.12 | david saul jonathan israel | How did David mourn?
David and his men rend their garments, mourn, weep and fast until evening. They mourn for Saul and Jonathan as well as the people of Israel. -/
theorem fourActs (mourns : Talmud.Person → List Talmud.Person)
    (acts : Talmud.Person → List String)
    (names : mourns Catalog.david = [Catalog.saul,Catalog.jonathan,Catalog.israel])
    (grief : acts Catalog.david = ["rend","mourn","weep","fast"]) :
    (acts Catalog.david).length = 4 ∧ Catalog.saul ∈ mourns Catalog.david ∧ Catalog.jonathan ∈ mourns Catalog.david ∧ Catalog.israel ∈ mourns Catalog.david := by
  rw [grief,names]
  decide

/-! 2Sa.1.13 2Sa.1.14 2Sa.1.15 2Sa.1.16 | amalek david | Why was the Amalecite killed?
David takes the Amalecite’s words as testimony against him. The inference concerns the judgment on that testimony and does not resolve the difference from the account of Saul’s death in 1 Samuel. -/
theorem ownMouth (report : Catalog.Entry → Talmud.Person → Prop)
    (condemns : Talmud.Person → Catalog.Entry → Prop)
    (claim : report Catalog.amalek Catalog.david)
    (judgment : ∀ e, report e Catalog.david → condemns Catalog.david e) :
    ∃ e, report e Catalog.david ∧ condemns Catalog.david e := by
  exact ⟨_,claim,judgment _ claim⟩

/-! 2Sa.1.17 2Sa.1.18 2Sa.1.19 2Sa.1.20 | david judah israel saul jonathan philistia gath ashkelon | What must not be told in Geth?
David teaches Juda the bow and laments for Saul and Jonathan. The song about Israel forbids publication in the Philistine cities Geth and Ascalon. -/
theorem tellItNot (teaches : Talmud.Person → Talmud.Person → Prop)
    (laments : Talmud.Person → Talmud.Person → List Talmud.Person)
    (silence : Catalog.Entry → List Catalog.Entry)
    (bow : teaches Catalog.david Catalog.judah)
    (song : laments Catalog.david Catalog.israel = [Catalog.saul,Catalog.jonathan])
    (cities : silence Catalog.philistia = [Catalog.gath,Catalog.ashkelon]) :
    teaches Catalog.david Catalog.judah ∧ (laments Catalog.david Catalog.israel).length = (silence Catalog.philistia).length ∧ (silence Catalog.philistia).Nodup := by
  rw [song,cities]
  exact ⟨bow,rfl,by decide⟩

/-! 2Sa.1.21 2Sa.1.22 2Sa.1.23 2Sa.1.24 | gilboa saul jonathan israel | What does David curse?
The mountains of Gelboe are denied dew and rain in the lament. Saul and Jonathan are praised together and the daughters of Israel are called to mourn Saul. -/
theorem notDivided (denied : Catalog.Entry → String → Prop)
    (together : Talmud.Person → Talmud.Person → Prop)
    (mourn : Talmud.Person → Talmud.Person → Prop)
    (curse : denied Catalog.gilboa "dew" ∧ denied Catalog.gilboa "rain")
    (pair : together Catalog.saul Catalog.jonathan)
    (call : mourn Catalog.israel Catalog.saul) :
    (∀ w ∈ ["dew","rain"], denied Catalog.gilboa w) ∧ ∃ p, together p Catalog.jonathan ∧ mourn Catalog.israel p := by
  exact ⟨by simp [curse.1,curse.2],_,pair,call⟩

/-! 2Sa.1.19 2Sa.1.25 2Sa.1.26 2Sa.1.27 | jonathan | How often is the refrain sung?
The refrain about the fallen is heard in verses 19, 25 and 27. Jonathan is named at the second occurrence. -/
theorem threeRefrains (refrains : List Nat)
    (names : Nat → Talmud.Person → Prop)
    (lines : refrains = [19,25,27])
    (middle : names 25 Catalog.jonathan) :
    refrains.length = 3 ∧ ∃ v, refrains[1]? = some v ∧ names v Catalog.jonathan := by
  rw [lines]
  exact ⟨rfl,25,rfl,middle⟩

/-! 2Sa.2.1 2Sa.2.2 2Sa.2.3 2Sa.2.4 | judah david hebron ahinoam abigail jezreel-h3157g nabal carmel jabesh gilead saul | Where was David anointed?
David brings Achinoam of Jezrahel and Abigail, Nabal’s widow of Carmel, to Hebron. There Juda anoints him. He is told that the men of Jabes Galaad buried Saul. -/
theorem hebron (anoint : Talmud.Person → Talmud.Person → Catalog.Entry)
    (wives : Talmud.Person → List Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (widow : Talmud.Person → Talmud.Person)
    (buried : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (place : anoint Catalog.judah Catalog.david = Catalog.hebron)
    (house : wives Catalog.david = [Catalog.ahinoam,Catalog.abigail])
    (first : home Catalog.ahinoam = Catalog.«jezreel-h3157g»)
    (second : widow Catalog.nabal = Catalog.abigail ∧ home Catalog.nabal = Catalog.carmel)
    (report : buried Catalog.jabesh Catalog.gilead Catalog.saul) :
    widow Catalog.nabal ∈ wives Catalog.david ∧ anoint Catalog.judah Catalog.david ∉ [home Catalog.ahinoam,home Catalog.nabal] ∧ buried Catalog.jabesh Catalog.gilead Catalog.saul := by
  rw [second.1,second.2,first,house,place]
  exact ⟨by decide,by decide,report⟩

/-! 2Sa.2.5 2Sa.2.6 2Sa.2.7 | jabesh gilead saul judah david | How did David thank Jabes?
“Blessed be you to the Lord, who have shewn this mercy.” -/
theorem mercy (city : Catalog.Entry → Catalog.Entry)
    (buries : Catalog.Entry → Talmud.Person → Prop)
    (thanks : Talmud.Person → Catalog.Entry → Prop)
    (king : Talmud.Person → Talmud.Person)
    (place : city Catalog.jabesh = Catalog.gilead)
    (care : buries Catalog.jabesh Catalog.saul)
    (office : king Catalog.judah = Catalog.david)
    (message : ∀ t, buries t Catalog.saul → thanks Catalog.david t) :
    ∃ t, city t = Catalog.gilead ∧ thanks (king Catalog.judah) t := by
  rw [office]
  exact ⟨_,place,message _ care⟩

/-! 2Sa.2.8 2Sa.2.9 2Sa.2.10 2Sa.2.11 | abner ner ish-bosheth saul mahanaim gilead ashurites-saul geshur jezreel ephraim benjamin israel david judah hebron | How long did each reign?
Abner brings Isboseth to Manaim. The Douay names Gessuri where the Hebrew lists the Ashurites. Two years for Isboseth and seven years six months at Hebron for David differ by sixty-six months. Their starting dates need not coincide. -/
theorem twoReigns (father : Talmud.Person → Talmud.Person)
    (leads : Talmud.Person → Talmud.Person → Catalog.Entry)
    (list : Bool → List (Sum Talmud.Person Catalog.Entry))
    (months : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (families : father Catalog.abner = Catalog.ner ∧ father Catalog.«ish-bosheth» = Catalog.saul)
    (capital : leads Catalog.abner Catalog.«ish-bosheth» = Catalog.mahanaim)
    (roll : ∀ he, list he = [.inr Catalog.gilead,.inr (if he then Catalog.«ashurites-saul» else Catalog.geshur),.inr Catalog.jezreel,.inl Catalog.ephraim,.inl Catalog.benjamin,.inl Catalog.israel])
    (north : months Catalog.«ish-bosheth» Catalog.israel Catalog.mahanaim = 2 * 12)
    (south : months Catalog.david Catalog.judah Catalog.hebron = 7 * 12 + 6) :
    father Catalog.abner ≠ father Catalog.«ish-bosheth» ∧ (list true).drop 2 = (list false).drop 2 ∧ list true ≠ list false ∧ months Catalog.david Catalog.judah Catalog.hebron - months Catalog.«ish-bosheth» Catalog.israel (leads Catalog.abner Catalog.«ish-bosheth») = 66 := by
  rw [families.1,families.2,roll,roll,capital,north,south]
  decide

/-! 2Sa.2.12 2Sa.2.13 2Sa.2.14 2Sa.2.15 2Sa.2.16 2Sa.2.17 | abner ner joab zeruiah ish-bosheth saul mahanaim gibeon helkath-hazzurim israel benjamin david | How did the battle at Gabaon begin?
Abner comes from Manaim and meets Joab by the pool at Gabaon. Twelve of Benjamin for Isboseth meet twelve of David’s servants. Their fall gives the field its name. -/
theorem twelveAndTwelve (father mother : Talmud.Person → Talmud.Person)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (field : Catalog.Entry → Catalog.Entry)
    (commands : Talmud.Person → Talmud.Person)
    (side : Talmud.Person → Talmud.Person → Nat)
    (house : father Catalog.abner = Catalog.ner ∧ mother Catalog.joab = Catalog.zeruiah ∧ father Catalog.«ish-bosheth» = Catalog.saul)
    (trip : route Catalog.abner = (Catalog.mahanaim,Catalog.gibeon))
    (site : field Catalog.gibeon = Catalog.«helkath-hazzurim»)
    (leader : commands Catalog.israel = Catalog.abner)
    (first : side Catalog.benjamin Catalog.«ish-bosheth» = 12)
    (second : side Catalog.joab Catalog.david = 12) :
    father (commands Catalog.israel) = Catalog.ner ∧ field (route (commands Catalog.israel)).2 = Catalog.«helkath-hazzurim» ∧ ∃ prince captain, father prince = Catalog.saul ∧ mother captain = Catalog.zeruiah ∧ side Catalog.benjamin prince + side captain Catalog.david = 24 := by
  rw [leader,trip]
  exact ⟨house.1,site,_,_,house.2.2,house.2.1,by omega⟩

/-! 2Sa.2.18 2Sa.2.19 2Sa.2.20 2Sa.2.21 2Sa.2.22 2Sa.2.23 | zeruiah joab abishai asahel abner | Who were the sons of Sarvia?
Joab, Abisai and Asael, who was swift as a roe; Abner warned him twice. -/
theorem threeSons (sons : Talmud.Person → List Talmud.Person)
    (chases : Talmud.Person → Talmud.Person → Prop)
    (family : sons Catalog.zeruiah = [Catalog.joab,Catalog.abishai,Catalog.asahel])
    (speed : chases Catalog.asahel Catalog.abner) :
    (sons Catalog.zeruiah).Nodup ∧ ∃ p, (sons Catalog.zeruiah).getLast? = some p ∧ chases p Catalog.abner := by
  rw [family]
  exact ⟨by decide,Catalog.asahel,rfl,speed⟩

/-! 2Sa.2.24 2Sa.2.25 2Sa.2.26 2Sa.2.27 2Sa.2.28 | joab abner ammah abishai giah gibeon benjamin israel | Why did Joab stop?
Joab and Abisai pursue Abner as far as the hill opposite the way to Gabaon. Benjamin rallies behind Abner. At the trumpet the pursuit of Israel ends. -/
theorem stood (pursue : Talmud.Person → Talmud.Person → Catalog.Entry)
    (road : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (behindLeader : Talmud.Person → Talmud.Person → Prop)
    (halt : Talmud.Person → Talmud.Person → Prop)
    (chase : pursue Catalog.joab Catalog.abner = Catalog.ammah ∧ pursue Catalog.abishai Catalog.abner = Catalog.ammah)
    (place : road Catalog.ammah = (Catalog.giah,Catalog.gibeon))
    (rally : behindLeader Catalog.benjamin Catalog.abner)
    (signal : halt Catalog.joab Catalog.israel) :
    road (pursue Catalog.abishai Catalog.abner) = road (pursue Catalog.joab Catalog.abner) ∧ (road (pursue Catalog.joab Catalog.abner)).2 = Catalog.gibeon ∧ behindLeader Catalog.benjamin Catalog.abner ∧ halt Catalog.joab Catalog.israel := by
  rw [chase.1,chase.2,place]
  exact ⟨rfl,rfl,rally,signal⟩

/-! 2Sa.2.30 2Sa.2.31 2Sa.2.32 | david asahel benjamin abner bethlehem joab hebron | What were the losses?
Nineteen of David’s men are missing besides Asael. The servants of David kill 360 of Benjamin and Abner’s men. Joab returns to Hebron after the burial at Bethlehem. -/
theorem losses (missing : Talmud.Person → Talmud.Person → Nat)
    (loss : Talmud.Person → Talmud.Person → Nat)
    (tomb home : Talmud.Person → Catalog.Entry)
    (first : missing Catalog.david Catalog.asahel = 19)
    (second : loss Catalog.benjamin Catalog.abner = 360)
    (places : tomb Catalog.asahel = Catalog.bethlehem ∧ home Catalog.joab = Catalog.hebron) :
    missing Catalog.david Catalog.asahel + 1 = 20 ∧ loss Catalog.benjamin Catalog.abner = 18 * (missing Catalog.david Catalog.asahel + 1) ∧ tomb Catalog.asahel ≠ home Catalog.joab := by
  rw [first,second,places.1,places.2]
  decide

/-! 2Sa.3.1 2Sa.3.2 2Sa.3.3 2Sa.3.4 2Sa.3.5 | david saul hebron amnon ahinoam chileab abigail absalom maacah-h4601i adonijah haggith shephatiah-h8203g abital ithream eglah jezreel-h3157g nabal carmel talmai geshur | Who were David’s sons in Hebron?
Six sons of six mothers. The third, Absalom, is the son of Maacha and grandson of Tholmai of Gessur. The roll belongs to Hebron during the struggle between the houses of David and Saul. -/
theorem sixSons (atWar : Talmud.Person → Talmud.Person → Prop)
    (roll : Talmud.Person → Catalog.Entry → List (Talmud.Person × Talmud.Person))
    (home : Talmud.Person → Catalog.Entry)
    (former father : Talmud.Person → Talmud.Person)
    (conflict : atWar Catalog.david Catalog.saul)
    (births : roll Catalog.david Catalog.hebron = [(Catalog.amnon,Catalog.ahinoam),(Catalog.chileab,Catalog.abigail),(Catalog.absalom,Catalog.«maacah-h4601i»),(Catalog.adonijah,Catalog.haggith),(Catalog.«shephatiah-h8203g»,Catalog.abital),(Catalog.ithream,Catalog.eglah)])
    (one : home Catalog.ahinoam = Catalog.«jezreel-h3157g»)
    (two : former Catalog.abigail = Catalog.nabal ∧ home Catalog.nabal = Catalog.carmel)
    (three : father Catalog.«maacah-h4601i» = Catalog.talmai ∧ home Catalog.talmai = Catalog.geshur) :
    atWar Catalog.david Catalog.saul ∧ (roll Catalog.david Catalog.hebron).length = hebronSons.length ∧ ((roll Catalog.david Catalog.hebron).map Prod.fst).Nodup ∧ ((roll Catalog.david Catalog.hebron).map Prod.snd).Nodup ∧ (roll Catalog.david Catalog.hebron)[2]? = some (Catalog.absalom,Catalog.«maacah-h4601i») ∧ [home Catalog.ahinoam,home (former Catalog.abigail),home (father Catalog.«maacah-h4601i»)].Nodup := by
  rw [births,one,two.1,two.2,three.1,three.2]
  exact ⟨conflict,by decide⟩

/-! 2Sa.3.6 2Sa.3.7 2Sa.3.8 2Sa.3.9 2Sa.3.10 | abner ner rizpah aiah ish-bosheth saul david israel judah dan beersheba | Why did Abner turn?
Isboseth charges Abner over Respha, daughter of Aia and concubine of Saul. Abner pledges to transfer the kingdom to David over Israel and Juda, from Dan to Bersabee. -/
theorem respha (father : Talmud.Person → Talmud.Person)
    (charges : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (transfer : Talmud.Person → Talmud.Person → Talmud.Person → List Talmud.Person)
    (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (line : father Catalog.abner = Catalog.ner ∧ father Catalog.rizpah = Catalog.aiah)
    (charge : charges Catalog.«ish-bosheth» Catalog.abner Catalog.rizpah)
    (promise : transfer Catalog.abner Catalog.saul Catalog.david = [Catalog.israel,Catalog.judah])
    (extent : bounds Catalog.david = (Catalog.dan,Catalog.beersheba)) :
    ∃ p q, charges Catalog.«ish-bosheth» p q ∧ father p = Catalog.ner ∧ father q = Catalog.aiah ∧ Catalog.judah ∈ transfer p Catalog.saul Catalog.david ∧ (bounds Catalog.david).1 ≠ (bounds Catalog.david).2 := by
  refine ⟨_,_,charge,line.1,line.2,?_⟩
  rw [promise,extent]
  decide

/-! 2Sa.3.11 2Sa.3.12 2Sa.3.13 2Sa.3.14 | abner david israel michal saul philistia ish-bosheth | What did David require?
In the negotiations over Israel, David makes the return of Michol, Saul’s daughter, a condition of seeing Abner. He also sends to Isboseth for her and recalls the price paid for her. -/
theorem condition (talk : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (bring : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (price : Talmud.Person → Catalog.Entry → Nat)
    (request : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (terms : talk Catalog.abner Catalog.david Catalog.israel → bring Catalog.abner Catalog.michal)
    (family : father Catalog.michal = Catalog.saul)
    (payment : price Catalog.michal Catalog.philistia = 100)
    (demand : request Catalog.david Catalog.«ish-bosheth» Catalog.michal) :
    talk Catalog.abner Catalog.david Catalog.israel → ∃ p, father p = Catalog.saul ∧ price p Catalog.philistia = 100 ∧ request Catalog.david Catalog.«ish-bosheth» p ∧ bring Catalog.abner p := by
  exact fun h => ⟨_,family,payment,demand,terms h⟩

/-! 2Sa.3.14 2Sa.3.15 2Sa.3.16 | ish-bosheth michal palti laish abner bahurim | From whom was Michol taken?
Isboseth takes Michol from Phaltiel son of Lais. Phaltiel follows as far as Bahurim and turns back at Abner’s command. -/
theorem phaltiel (takesFrom : Talmud.Person → Talmud.Person → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (stop : Talmud.Person → Talmud.Person → Catalog.Entry)
    (husband : takesFrom Catalog.«ish-bosheth» Catalog.michal = Catalog.palti)
    (son : father Catalog.palti = Catalog.laish)
    (command : stop Catalog.abner Catalog.palti = Catalog.bahurim) :
    father (takesFrom Catalog.«ish-bosheth» Catalog.michal) = Catalog.laish ∧ stop Catalog.abner (takesFrom Catalog.«ish-bosheth» Catalog.michal) = Catalog.bahurim := by
  rw [husband,son,command]
  exact ⟨rfl,rfl⟩

/-! 2Sa.3.17 2Sa.3.18 2Sa.3.19 2Sa.3.20 2Sa.3.21 | abner israel benjamin david philistia hebron | With how many did Abner come?
Abner recalls deliverance from the Philistines to the elders of Israel and consults Benjamin. He comes to David at Hebron with twenty men, giving twenty-one including Abner. -/
theorem twenty (speaks : Talmud.Person → Talmud.Person → Prop)
    (delivers : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (attendants : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (council : speaks Catalog.abner Catalog.israel ∧ speaks Catalog.abner Catalog.benjamin)
    (promise : delivers Catalog.david Catalog.israel Catalog.philistia)
    (visit : attendants Catalog.abner Catalog.david Catalog.hebron = 20) :
    ∃ p, speaks p Catalog.israel ∧ speaks p Catalog.benjamin ∧ delivers Catalog.david Catalog.israel Catalog.philistia ∧ 1 + attendants p Catalog.david Catalog.hebron = 21 := by
  exact ⟨_,council.1,council.2,promise,by omega⟩

/-! 2Sa.3.22 2Sa.3.23 2Sa.3.24 2Sa.3.25 | abner ner david hebron joab | What did Joab accuse?
“He came … that he might deceive thee, and to know thy going out and thy coming in.” -/
theorem deceive (father : Talmud.Person → Talmud.Person)
    (received : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (accuses : Talmud.Person → Talmud.Person → Prop)
    (son : father Catalog.abner = Catalog.ner)
    (court : received Catalog.david Catalog.abner Catalog.hebron)
    (charge : accuses Catalog.joab Catalog.abner) :
    ∃ p, father p = Catalog.ner ∧ received Catalog.david p Catalog.hebron ∧ accuses Catalog.joab p := by
  exact ⟨_,son,court,charge⟩

/-! 2Sa.3.26 2Sa.3.27 2Sa.3.28 2Sa.3.29 | abner ner joab sirah hebron david asahel | Was David guilty of Abner’s blood?
Joab calls Abner son of Ner back from the cistern of Sira to Hebron to avenge Asael. David has no knowledge of that recall and declares his innocence. -/
theorem innocent (father : Talmud.Person → Talmud.Person)
    (summons : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (knows : Talmud.Person → Talmud.Person → Prop)
    (avenges : Talmud.Person → Talmud.Person → Prop)
    (son : father Catalog.abner = Catalog.ner)
    (returning : summons Catalog.joab Catalog.abner = (Catalog.sirah,Catalog.hebron))
    (unaware : ¬knows Catalog.david Catalog.abner)
    (motive : avenges Catalog.joab Catalog.asahel) :
    avenges Catalog.joab Catalog.asahel ∧ ∃ p, father p = Catalog.ner ∧ (summons Catalog.joab p).2 = Catalog.hebron ∧ ¬knows Catalog.david p := by
  exact ⟨motive,_,son,by rw [returning],unaware⟩

/-! 2Sa.3.30 2Sa.3.31 2Sa.3.32 2Sa.3.33 | joab asahel abishai abner gibeon hebron david | Why did Joab and Abisai kill Abner?
Because he had killed their brother Asael at Gabaon. David wept: “Not as cowards are wont to die.” -/
theorem avenged (avenges : Talmud.Person → Talmud.Person → Prop)
    (struck : Talmud.Person → Talmud.Person → Catalog.Entry)
    (buried : Talmud.Person → Catalog.Entry)
    (mourns : Talmud.Person → Talmud.Person → Prop)
    (brothers : avenges Catalog.joab Catalog.asahel ∧ avenges Catalog.abishai Catalog.asahel)
    (cause : struck Catalog.abner Catalog.asahel = Catalog.gibeon)
    (grave : buried Catalog.abner = Catalog.hebron)
    (lament : mourns Catalog.david Catalog.abner) :
    avenges Catalog.joab Catalog.asahel ∧ avenges Catalog.abishai Catalog.asahel ∧ mourns Catalog.david Catalog.abner ∧ struck Catalog.abner Catalog.asahel ≠ buried Catalog.abner := by
  rw [cause,grave]
  exact ⟨brothers.1,brothers.2,lament,by decide⟩

/-! 2Sa.3.34 2Sa.3.35 2Sa.3.36 2Sa.3.37 2Sa.3.38 2Sa.3.39 | abner ner israel david zeruiah | What did the people understand?
David refuses food until sunset. Israel understands that the killing of Abner son of Ner was no order of the king. David speaks of his weakness before the sons of Sarvia. -/
theorem notKing (father : Talmud.Person → Talmud.Person)
    (orders : Talmud.Person → Talmud.Person → Prop)
    (persuaded : Talmud.Person → Prop)
    (sonsTooStrong : Talmud.Person → Talmud.Person → Prop)
    (relation : father Catalog.abner = Catalog.ner)
    (people : persuaded Catalog.israel)
    (conclusion : persuaded Catalog.israel → ¬orders Catalog.david Catalog.abner)
    (sons : sonsTooStrong Catalog.zeruiah Catalog.david) :
    sonsTooStrong Catalog.zeruiah Catalog.david ∧ ∃ p, father p = Catalog.ner ∧ ¬orders Catalog.david p := by
  exact ⟨sons,_,relation,conclusion people⟩

/-! 2Sa.4.1 2Sa.4.2 2Sa.4.3 | abner hebron israel ish-bosheth saul baanah rechab-h7394g rimmon beeroth benjamin gittaim | Who were the captains?
News of Abner’s death at Hebron reaches Isboseth son of Saul and troubles Israel. His captains are the two sons of Remmon of Beroth in Benjamin. The Berothites have fled to Gethaim. -/
theorem twoCaptains (death : Talmud.Person → Catalog.Entry)
    (alarm : Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (captains : Talmud.Person → List Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (tribe : Catalog.Entry → Talmud.Person)
    (move : Catalog.Entry → Catalog.Entry)
    (news : death Catalog.abner = Catalog.hebron ∧ alarm Catalog.israel)
    (son : father Catalog.«ish-bosheth» = Catalog.saul)
    (pair : captains Catalog.«ish-bosheth» = [Catalog.baanah,Catalog.«rechab-h7394g»])
    (brothers : father Catalog.baanah = Catalog.rimmon ∧ father Catalog.«rechab-h7394g» = Catalog.rimmon)
    (origin : town Catalog.rimmon = Catalog.beeroth ∧ tribe Catalog.beeroth = Catalog.benjamin)
    (flight : move Catalog.beeroth = Catalog.gittaim) :
    alarm Catalog.israel ∧ ∃ p, father p = Catalog.saul ∧ ((captains p).map father).eraseDups = [Catalog.rimmon] ∧ tribe (town Catalog.rimmon) = Catalog.benjamin ∧ move (town Catalog.rimmon) ≠ death Catalog.abner := by
  refine ⟨news.2,_,son,?_⟩
  rw [pair,origin.1,origin.2,flight,news.1]
  simp [brothers.1,brothers.2]
  decide

/-! 2Sa.4.4 | mephibosheth jonathan jezreel saul | How was Miphiboseth lamed?
Jonathan’s son was five when news of Saul and Jonathan came from Jezrahel. His nurse fled in haste and he fell. -/
theorem fiveYears (father : Talmud.Person → Talmud.Person)
    (age : Talmud.Person → Catalog.Entry → Nat)
    (news : Catalog.Entry → List Talmud.Person)
    (line : father Catalog.mephibosheth = Catalog.jonathan)
    (child : age Catalog.mephibosheth Catalog.jezreel = 5)
    (message : news Catalog.jezreel = [Catalog.saul,Catalog.jonathan]) :
    age Catalog.mephibosheth Catalog.jezreel < 6 ∧ father Catalog.mephibosheth ∈ news Catalog.jezreel ∧ Catalog.mephibosheth ∉ news Catalog.jezreel := by
  rw [child,line,message]
  decide

/-! 2Sa.4.5 2Sa.4.6 2Sa.4.7 2Sa.4.8 | rimmon baanah rechab-h7394g beeroth ish-bosheth saul david arabah hebron | What did Rechab and Baana bring?
Baana and Rechab, sons of Remmon of Beroth, strike Isboseth while he rests at noon. They cross the plain by night and bring the head of Saul’s son to David at Hebron. -/
theorem atNoon (sons : Talmud.Person → List Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (journey : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (pair : sons Catalog.rimmon = [Catalog.baanah,Catalog.«rechab-h7394g»])
    (origin : city Catalog.rimmon = Catalog.beeroth)
    (line : father Catalog.«ish-bosheth» = Catalog.saul)
    (trip : journey Catalog.«ish-bosheth» Catalog.david = (Catalog.arabah,Catalog.hebron)) :
    (sons Catalog.rimmon).length = 2 ∧ ∃ p, father p = Catalog.saul ∧ (journey p Catalog.david).2 ≠ city Catalog.rimmon := by
  rw [pair,origin]
  exact ⟨rfl,_,line,by rw [trip]; decide⟩

/-! 2Sa.4.9 2Sa.4.10 2Sa.4.11 2Sa.4.12 | rimmon baanah rechab-h7394g beeroth saul ziklag david ish-bosheth abner hebron | How did David answer?
David compares the two sons of Remmon of Beroth with the messenger who reported Saul’s death at Siceleg. The brothers are put to death and the head of Isboseth buried in Abner’s tomb at Hebron. -/
theorem sameJudgment (sons : Talmud.Person → List Talmud.Person)
    (city tomb : Talmud.Person → Catalog.Entry)
    (news : Talmud.Person → Catalog.Entry)
    (sentenced : Talmud.Person → Talmud.Person → Prop)
    (captains : sons Catalog.rimmon = [Catalog.baanah,Catalog.«rechab-h7394g»])
    (origin : city Catalog.rimmon = Catalog.beeroth)
    (former : news Catalog.saul = Catalog.ziklag)
    (order : ∀ p ∈ sons Catalog.rimmon, sentenced Catalog.david p)
    (burial : tomb Catalog.«ish-bosheth» = tomb Catalog.abner ∧ tomb Catalog.abner = Catalog.hebron) :
    sentenced Catalog.david Catalog.baanah ∧ sentenced Catalog.david Catalog.«rechab-h7394g» ∧ tomb Catalog.«ish-bosheth» ∉ [news Catalog.saul,city Catalog.rimmon] := by
  rw [captains] at order
  rw [burial.1,burial.2,former,origin]
  exact ⟨order _ (by decide),order _ (by decide),by decide⟩

/-! 2Sa.5.1 2Sa.5.2 2Sa.5.3 | david israel saul hebron | What did the tribes say?
“We are thy bone and thy flesh”; the ancients anointed David king over Israel. -/
theorem boneAndFlesh (leads : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (anoints : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (underSaul : leads Catalog.david Catalog.israel Catalog.saul)
    (elders : anoints Catalog.israel Catalog.david Catalog.hebron) :
    ∃ p, leads p Catalog.israel Catalog.saul ∧ anoints Catalog.israel p Catalog.hebron := by
  exact ⟨_,underSaul,elders⟩

/-! 2Sa.5.4 2Sa.5.5 | david judah hebron israel jerusalem | How long did David reign?
David begins at thirty. The stated total is forty years. The separate terms, seven years and six months in Hebron and thirty-three years in Jerusalem, add to forty years and six months. Counting completed years yields forty. -/
theorem fortyYears (age years : Talmud.Person → Nat)
    (months : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (start : age Catalog.david = 30)
    (total : years Catalog.david = 40)
    (first : months Catalog.david Catalog.judah Catalog.hebron = 7 * 12 + 6)
    (second : months Catalog.david Catalog.israel Catalog.jerusalem = 33 * 12) :
    (months Catalog.david Catalog.judah Catalog.hebron + months Catalog.david Catalog.israel Catalog.jerusalem) / 12 = years Catalog.david ∧ months Catalog.david Catalog.judah Catalog.hebron + months Catalog.david Catalog.israel Catalog.jerusalem = years Catalog.david * 12 + 6 ∧ age Catalog.david + years Catalog.david = 70 := by
  omega

/-! 2Sa.5.6 2Sa.5.7 2Sa.5.8 2Sa.5.9 2Sa.5.10 | david jebusites jerusalem millo | What did David call the castle?
David takes the stronghold of Sion in Jerusalem from the Jebusites and builds around it from Mello. -/
theorem cityOfDavid (takes : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (startsAt : Talmud.Person → Catalog.Entry)
    (stronghold : takes Catalog.david Catalog.jebusites = Catalog.jerusalem)
    (wall : startsAt Catalog.david = Catalog.millo) :
    startsAt Catalog.david ≠ takes Catalog.david Catalog.jebusites := by
  rw [stronghold,wall]
  decide

/-! 2Sa.5.11 2Sa.5.12 | hiram tyre david israel | What did Hiram send?
Hiram of Tyre sends messengers, cedar, carpenters and masons. David recognizes the establishment of his reign over Israel. -/
theorem hiram (city : Talmud.Person → Catalog.Entry)
    (gifts : Talmud.Person → Talmud.Person → List String)
    (reigns : Talmud.Person → Talmud.Person → Prop)
    (sender : city Catalog.hiram = Catalog.tyre)
    (work : gifts Catalog.hiram Catalog.david = ["messengers","cedar","carpenters","masons"])
    (king : reigns Catalog.david Catalog.israel) :
    ∃ p, city p = Catalog.tyre ∧ (gifts p Catalog.david).length = 4 ∧ reigns Catalog.david Catalog.israel := by
  exact ⟨_,sender,by rw [work]; rfl,king⟩

/-! 2Sa.5.13 2Sa.5.14 2Sa.5.15 2Sa.5.16 | david hebron jerusalem jerusalem-wives shammua shobab nathan-h5416g solomon ibhar elishua nepheg japhia elishama-h0476h eliada eliphelet | How many sons were born in Jerusalem?
David takes additional wives after leaving Hebron. Eleven sons are named in Jerusalem. Nathan and Solomon occur consecutively, and Japhia is eighth in both verse divisions. -/
theorem eleven (leaves : Talmud.Person → Catalog.Entry)
    (house : Talmud.Person → Catalog.Entry → Talmud.Person)
    (births : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (old : leaves Catalog.david = Catalog.hebron)
    (wives : house Catalog.david Catalog.jerusalem = Catalog.«jerusalem-wives»)
    (roll : births Catalog.david Catalog.jerusalem = [Catalog.shammua,Catalog.shobab,Catalog.«nathan-h5416g»,Catalog.solomon,Catalog.ibhar,Catalog.elishua,Catalog.nepheg,Catalog.japhia,Catalog.«elishama-h0476h»,Catalog.eliada,Catalog.eliphelet]) :
    leaves Catalog.david ≠ Catalog.jerusalem ∧ house Catalog.david Catalog.jerusalem = Catalog.«jerusalem-wives» ∧ (births Catalog.david Catalog.jerusalem).length = jerusalemSons.length ∧ (births Catalog.david Catalog.jerusalem).Nodup ∧ ((births Catalog.david Catalog.jerusalem).drop 2).take 2 = [Catalog.«nathan-h5416g»,Catalog.solomon] ∧ (births Catalog.david Catalog.jerusalem)[7]? = some Catalog.japhia := by
  rw [old,wives,roll]
  decide

/-! 2Sa.5.17 2Sa.5.18 2Sa.5.19 2Sa.5.20 | israel david philistia rephaim-valley baal-perazim | What did David ask?
After David’s anointing over Israel the Philistines spread out in the valley of Raphaim. The first answer is to go up. David compares the breakthrough at Baal Pharisim to water breaking through. -/
theorem goUp (king : Talmud.Person → Talmud.Person)
    (enemy : Catalog.Entry → Catalog.Entry)
    (attack : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (office : king Catalog.israel = Catalog.david)
    (camp : enemy Catalog.philistia = Catalog.«rephaim-valley»)
    (victory : attack Catalog.david Catalog.philistia = Catalog.«baal-perazim») :
    attack (king Catalog.israel) Catalog.philistia ≠ enemy Catalog.philistia := by
  rw [office,victory,camp]
  decide

/-! 2Sa.5.21 2Sa.5.22 2Sa.5.23 2Sa.5.24 2Sa.5.25 | philistia rephaim-valley david geba gezer | What was the second sign?
The second encounter in the valley of Raphaim calls for a turn behind the Philistines and a wait for the sound in the treetops. The pursuit is from Gabaa to Gezer. -/
theorem pearTrees (camp : Catalog.Entry → Catalog.Entry)
    (hears goes : Talmud.Person → Nat)
    (route : Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (enemy : camp Catalog.philistia = Catalog.«rephaim-valley»)
    (signal : hears Catalog.david ≤ goes Catalog.david)
    (chase : route Catalog.david Catalog.philistia = (Catalog.geba,Catalog.gezer)) :
    ¬goes Catalog.david < hears Catalog.david ∧ (route Catalog.david Catalog.philistia).1 ≠ (route Catalog.david Catalog.philistia).2 ∧ camp Catalog.philistia ≠ Catalog.gezer := by
  rw [enemy,chase]
  exact ⟨by omega,by decide,by decide⟩

end Bible.TwoSamuelHebron

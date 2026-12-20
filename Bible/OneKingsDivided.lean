import Bible.Catalog

namespace Bible.OneKingsDivided

-- Solomon’s gold throne: six steps, two lions at the arms and twelve on the steps (10:19–20).
def throneLions : Nat := 2 + 2 * 6

-- Solomon’s adversaries (11:14–26).
def adversaries : List String := ["Adad the Edomite", "Razon son of Eliada", "Jeroboam son of Nabat"]

/-! 1Ki.9.1 1Ki.9.2 1Ki.9.3 1Ki.9.4 1Ki.9.5 | solomon gibeon david israel | When did the Lord appear the second time?
The second appearance takes place after the two houses are finished. The first is identified by Gabaon. The promise about the throne of Israel again depends on Solomon following David’s example. -/
theorem secondTime (first : Talmud.Person → Catalog.Entry)
    (finished second : Talmud.Person → Nat)
    (walks : Talmud.Person → Talmud.Person → Prop)
    (throne : Talmud.Person → Talmud.Person → Prop)
    (earlier : first Catalog.solomon = Catalog.gibeon)
    (later : finished Catalog.solomon < second Catalog.solomon)
    (promise : walks Catalog.solomon Catalog.david → throne Catalog.solomon Catalog.israel) :
    first Catalog.solomon = Catalog.gibeon ∧ finished Catalog.solomon ≠ second Catalog.solomon ∧ (¬ throne Catalog.solomon Catalog.israel → ¬ walks Catalog.solomon Catalog.david) := by
  grind

/-! 1Ki.9.6 1Ki.9.7 1Ki.9.8 1Ki.9.9 | israel egypt | What if Israel turns away?
The warning makes the loss of land and the fate of the house consequences of turning to other gods. The explanation to passersby recalls the departure from Egypt. -/
theorem byword (origin : Talmud.Person → Catalog.Entry)
    (turns dispossessed byword : Talmud.Person → Prop)
    (exodus : origin Catalog.israel = Catalog.egypt)
    (warning : turns Catalog.israel → dispossessed Catalog.israel ∧ byword Catalog.israel) :
    origin Catalog.israel = Catalog.egypt ∧ (turns Catalog.israel → byword Catalog.israel) ∧ (¬ dispossessed Catalog.israel → ¬ turns Catalog.israel) := by
  grind

/-! 1Ki.9.10 1Ki.9.11 1Ki.9.12 1Ki.9.13 1Ki.9.14 | tyre hiram solomon galilee cabul | What did Hiram think of the twenty towns?
Hiram of Tyre calls the district Chabul and dislikes the towns Solomon gave him in Galilee. The 120 talents sent by Hiram and the twenty towns give a ratio of six to one. No sale price is specified. -/
theorem chabul (cities : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (gold : Talmud.Person → Talmud.Person → Nat)
    (king : Catalog.Entry → Talmud.Person)
    (names : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (liked : Talmud.Person → Catalog.Entry → Prop)
    (tyrian : king Catalog.tyre = Catalog.hiram)
    (gift : cities Catalog.solomon Catalog.hiram Catalog.galilee = 20)
    (reply : names Catalog.hiram Catalog.galilee = Catalog.cabul ∧ ¬ liked Catalog.hiram Catalog.cabul)
    (amount : gold Catalog.hiram Catalog.solomon = 120) :
    ¬ liked (king Catalog.tyre) (names Catalog.hiram Catalog.galilee) ∧ gold Catalog.hiram Catalog.solomon = 6 * cities Catalog.solomon (king Catalog.tyre) Catalog.galilee := by
  rw [tyrian,reply.1,amount,gift]
  exact ⟨reply.2,rfl⟩

/-! 1Ki.9.15 1Ki.9.16 1Ki.9.17 1Ki.9.18 1Ki.9.19 | egypt pharaoh-h6547k gezer canaan daughter-of-pharaoh solomon millo jerusalem hazor megiddo beth-horon-lower baalath tadmor lebanon | What did Solomon build?
The notice of Gazer interrupts the building list with a change of agent. Pharao of Egypt captured it from the Chanaanites and gave it to his daughter. Solomon then built it. The list includes lower Beth-horon and Palmira. -/
theorem cities (king : Catalog.Entry → Talmud.Person)
    (gift : Talmud.Person → Talmud.Person → Catalog.Entry)
    (captured : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (works : Talmud.Person → List Catalog.Entry)
    (pharaoh : king Catalog.egypt = Catalog.«pharaoh-h6547k»)
    (war : captured Catalog.«pharaoh-h6547k» Catalog.gezer Catalog.canaan)
    (dowry : gift Catalog.«pharaoh-h6547k» Catalog.«daughter-of-pharaoh» = Catalog.gezer)
    (list : works Catalog.solomon = [Catalog.millo,Catalog.jerusalem,Catalog.hazor,Catalog.megiddo,Catalog.gezer,Catalog.«beth-horon-lower»,Catalog.baalath,Catalog.tadmor,Catalog.lebanon]) :
    ∃ town ∈ works Catalog.solomon, captured (king Catalog.egypt) town Catalog.canaan ∧ gift (king Catalog.egypt) Catalog.«daughter-of-pharaoh» = town ∧ town ≠ Catalog.«beth-horon-lower» := by
  rw [pharaoh,list]
  exact ⟨Catalog.gezer,by decide,war,dowry,by decide⟩

/-! 1Ki.9.20 1Ki.9.21 1Ki.9.22 1Ki.9.23 | solomon amorites heth perizzites hivites jebusites israel | Whom did Solomon make bondmen?
Solomon assigns forced service to the remaining peoples listed in the passage. Israelites are distinguished from these bondmen. The count of 550 concerns chief officers over the works. -/
theorem officers (peoples : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (bonds : Talmud.Person → Talmud.Person → Prop)
    (chiefs : Talmud.Person → Nat)
    (remnant : peoples Catalog.solomon = [.inr Catalog.amorites,.inl Catalog.heth,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites])
    (free : ¬ bonds Catalog.solomon Catalog.israel)
    (total : chiefs Catalog.solomon = 550) :
    (peoples Catalog.solomon).length = 5 ∧ Sum.inl Catalog.israel ∉ peoples Catalog.solomon ∧ ¬ bonds Catalog.solomon Catalog.israel ∧ chiefs Catalog.solomon > 500 := by
  rw [remnant,total]
  exact ⟨rfl,by decide,free,by decide⟩

/-! 1Ki.9.24 1Ki.9.25 1Ki.9.26 1Ki.9.27 1Ki.9.28 | daughter-of-pharaoh pharaoh-h6547k david solomon millo ezion-geber elath red-sea edom hiram ophir | How much gold from Ophir?
Pharao’s daughter moves from David’s city before the work on Mello. The fleet is built at Asiongaber near Ailath, on the Red Sea in Edom. Hiram’s sailors accompany Solomon’s men to Ophir. Kings gives the return in gold as 420 talents. -/
theorem ophir (father : Talmud.Person → Talmud.Person)
    (moveFrom : Talmud.Person → Talmud.Person)
    (thenBuild : Talmud.Person → Catalog.Entry)
    (base : Talmud.Person → Catalog.Entry)
    (coast : Catalog.Entry → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (cargo : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (wife : father Catalog.«daughter-of-pharaoh» = Catalog.«pharaoh-h6547k» ∧ moveFrom Catalog.«daughter-of-pharaoh» = Catalog.david)
    (after : thenBuild Catalog.solomon = Catalog.millo)
    (port : base Catalog.solomon = Catalog.«ezion-geber»)
    (whereBuilt : coast Catalog.«ezion-geber» = (Catalog.elath,Catalog.«red-sea»,Catalog.edom))
    (voyage : cargo Catalog.hiram Catalog.solomon Catalog.ophir = 420) :
    (∃ p, father p = Catalog.«pharaoh-h6547k» ∧ moveFrom p = Catalog.david) ∧ thenBuild Catalog.solomon = Catalog.millo ∧ coast (base Catalog.solomon) = (Catalog.elath,Catalog.«red-sea»,Catalog.edom) ∧ cargo Catalog.hiram Catalog.solomon Catalog.ophir = 400 + 20 := by
  rw [port,whereBuilt,voyage]
  exact ⟨⟨_,wife⟩,after,rfl,rfl⟩

/-! 1Ki.10.1 1Ki.10.2 1Ki.10.3 1Ki.10.4 1Ki.10.5 | queen-of-sheba sheba jerusalem solomon | Was any question hidden?
The queen from Saba arrives at Jerusalem with questions for Solomon. The assertion that he answered them all rules out even one unanswered question from that visit. -/
theorem nothingHidden (home arrives : Talmud.Person → Catalog.Entry)
    (asks answers : Talmud.Person → Nat → Prop)
    (journey : home Catalog.«queen-of-sheba» = Catalog.sheba ∧ arrives Catalog.«queen-of-sheba» = Catalog.jerusalem)
    (all : ∀ q, asks Catalog.«queen-of-sheba» q → answers Catalog.solomon q) :
    home Catalog.«queen-of-sheba» ≠ arrives Catalog.«queen-of-sheba» ∧ ¬ ∃ q, asks Catalog.«queen-of-sheba» q ∧ ¬ answers Catalog.solomon q := by
  rw [journey.1,journey.2]
  exact ⟨by decide,fun ⟨q,h,k⟩ => k (all q h)⟩

/-! 1Ki.10.6 1Ki.10.7 1Ki.10.8 1Ki.10.9 | solomon israel | Was the report true?
In the queen’s comparison, even half was not told her. Treating the two quantities on one scale gives a strict inequality. She connects the king’s appointment in Israel with judgment and justice. -/
theorem half (report seen : Nat)
    (less : 2 * report < seen)
    (appointed : Talmud.Person → Talmud.Person → Prop)
    (doesJustice : Talmud.Person → Prop)
    (king : appointed Catalog.solomon Catalog.israel)
    (purpose : ∀ p, appointed p Catalog.israel → doesJustice p) :
    report < seen ∧ doesJustice Catalog.solomon := by
  exact ⟨by omega,purpose _ king⟩

/-! 1Ki.9.14 1Ki.10.10 1Ki.10.11 1Ki.10.12 1Ki.10.13 | queen-of-sheba sheba solomon hiram ophir | What did the queen give?
The queen of Saba and Hiram both give Solomon 120 talents in separate notices. The intervening account of Hiram’s ships brings wood and precious stones from Ophir. The equal gifts do not identify the cargo as the queen’s. -/
theorem gift (gold : Talmud.Person → Talmud.Person → Nat)
    (fromLand : Talmud.Person → Catalog.Entry)
    (wood : Talmud.Person → Catalog.Entry → Prop)
    (queen : fromLand Catalog.«queen-of-sheba» = Catalog.sheba ∧ gold Catalog.«queen-of-sheba» Catalog.solomon = 120)
    (tyre : gold Catalog.hiram Catalog.solomon = 120)
    (ships : wood Catalog.hiram Catalog.ophir) :
    fromLand Catalog.«queen-of-sheba» = Catalog.sheba ∧ wood Catalog.hiram Catalog.ophir ∧ gold Catalog.«queen-of-sheba» Catalog.solomon = gold Catalog.hiram Catalog.solomon ∧ Catalog.«queen-of-sheba» ≠ Catalog.hiram := by
  rw [queen.2,tyre]
  exact ⟨queen.1,ships,rfl,by decide⟩

/-! 1Ki.10.14 1Ki.10.15 1Ki.10.16 1Ki.10.17 | solomon house-of-the-forest arabia | How much gold each year?
The stated annual weight is 666 talents, apart from the listed revenues. Two hundred shields at 600 sicles each require 120,000 sicles. The three hundred targets use a different unit and are kept in the House of the Forest. -/
theorem sixSixSix (annual : Talmud.Person → Nat)
    (extra : Catalog.Entry → Nat)
    (gear : Talmud.Person → Nat × Nat)
    (kept : Talmud.Person → Catalog.Entry)
    (total : annual Catalog.solomon = 666)
    (shields : gear Catalog.solomon = (200,600))
    (store : kept Catalog.solomon = Catalog.«house-of-the-forest») :
    666 ≤ annual Catalog.solomon + extra Catalog.arabia ∧ (gear Catalog.solomon).1 * (gear Catalog.solomon).2 = 120000 ∧ kept Catalog.solomon = Catalog.«house-of-the-forest» := by
  rw [total,shields]
  exact ⟨Nat.le_add_right _ _,rfl,store⟩

/-! 1Ki.10.18 1Ki.10.19 1Ki.10.20 1Ki.10.21 | solomon house-of-the-forest | How many lions on the throne?
The throne has a lion at each arm and a pair at each of six steps. The vessels in the House of the Forest are described separately. -/
theorem lions (steps arms : Talmud.Person → Nat)
    (ofGold : Catalog.Entry → Prop)
    (stairs : steps Catalog.solomon = 6)
    (beside : arms Catalog.solomon = 2)
    (vessels : ofGold Catalog.«house-of-the-forest») :
    arms Catalog.solomon + 2 * steps Catalog.solomon = throneLions ∧ throneLions = 14 ∧ ofGold Catalog.«house-of-the-forest» := by
  rw [stairs,beside]
  exact ⟨rfl,rfl,vessels⟩

/-! 1Ki.10.22 1Ki.10.23 1Ki.10.24 1Ki.10.25 | solomon hiram tarshish | What did the navy of Tharsis bring?
The ships of Solomon and Hiram return on a three-year rhythm with five classes of cargo. Two complete intervals give six years. The annual gifts in the following verses have a different frequency. -/
theorem threeYears (period : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (cargo : Catalog.Entry → List String)
    (cycle : period Catalog.solomon Catalog.hiram Catalog.tarshish = 3)
    (list : cargo Catalog.tarshish = ["gold","silver","ivory","apes","peacocks"]) :
    2 * period Catalog.solomon Catalog.hiram Catalog.tarshish = 6 ∧ (cargo Catalog.tarshish).length = 5 ∧ (cargo Catalog.tarshish).Nodup ∧ "ivory" ∈ cargo Catalog.tarshish := by
  rw [cycle,list]
  decide

/-! 1Ki.10.26 1Ki.10.27 1Ki.10.28 1Ki.10.29 | solomon jerusalem shephelah egypt kue heth syria | How many chariots and horsemen?
The king has 1,400 chariots and twelve thousand horsemen. The horses come from Egypt and Coa. The quoted price of a four-horse chariot equals four individual horse prices. The comparison also names the Hethites and Syria. -/
theorem chariots (host : Talmud.Person → Nat × Nat)
    (stationed : Talmud.Person → Catalog.Entry → Prop)
    (wood : Catalog.Entry → Prop)
    (trade : Talmud.Person → List Catalog.Entry)
    (prices : Catalog.Entry → Nat × Nat)
    (sellers : Talmud.Person × Catalog.Entry)
    (capital : stationed Catalog.solomon Catalog.jerusalem)
    (army : host Catalog.solomon = (1400,12000))
    (plain : wood Catalog.shephelah)
    (source : trade Catalog.solomon = [Catalog.egypt,Catalog.kue])
    (price : prices Catalog.egypt = (600,150))
    (markets : sellers = (Catalog.heth,Catalog.syria)) :
    stationed Catalog.solomon Catalog.jerusalem ∧ wood Catalog.shephelah ∧ sellers = (Catalog.heth,Catalog.syria) ∧ (host Catalog.solomon).1 < (host Catalog.solomon).2 ∧ (∃ place ∈ trade Catalog.solomon, (prices place).1 = 4 * (prices place).2) := by
  rw [army,source]
  exact ⟨capital,plain,markets,by decide,⟨Catalog.egypt,by decide,by rw [price]; rfl⟩⟩

/-! 1Ki.11.1 1Ki.11.2 1Ki.11.3 1Ki.11.4 1Ki.11.5 1Ki.11.6 1Ki.11.7 1Ki.11.8 | solomon daughter-of-pharaoh pharaoh-h6547k israel moab ammon edom sidon heth david jerusalem | How many wives?
Seven hundred wives and three hundred concubines give a thousand in the two stated groups. The list of origins distinguishes Pharao’s daughter and five other peoples. David provides the standard of fidelity in the comparison. -/
theorem wives (counts : Talmud.Person → Nat × Nat)
    (father : Talmud.Person → Talmud.Person)
    (peoples : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (walksLike : Talmud.Person → Talmud.Person → Prop)
    (hill : Talmud.Person → Catalog.Entry → Prop)
    (figures : counts Catalog.solomon = (700,300))
    (line : father Catalog.«daughter-of-pharaoh» = Catalog.«pharaoh-h6547k»)
    (origins : peoples Catalog.israel = [.inr Catalog.moab,.inr Catalog.ammon,.inr Catalog.edom,.inr Catalog.sidon,.inl Catalog.heth])
    (comparison : ¬ walksLike Catalog.solomon Catalog.david)
    (site : hill Catalog.solomon Catalog.jerusalem) :
    (counts Catalog.solomon).1 + (counts Catalog.solomon).2 = 1000 ∧ (peoples Catalog.israel).Nodup ∧ Sum.inl (father Catalog.«daughter-of-pharaoh») ∉ peoples Catalog.israel ∧ ¬ walksLike Catalog.solomon Catalog.david ∧ hill Catalog.solomon Catalog.jerusalem := by
  rw [figures,origins,line]
  exact ⟨rfl,by decide,by decide,comparison,site⟩

/-! 1Ki.11.9 1Ki.11.10 1Ki.11.11 1Ki.11.12 1Ki.11.13 | solomon israel david jerusalem | Why was the rending delayed?
The judgment is announced to Solomon in Israel. For David’s sake the loss is deferred to the son’s reign. One tribe is reserved for the sake of David and Jerusalem. -/
theorem oneTribe (loss : Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person)
    (reserved : Talmud.Person → Catalog.Entry → Nat)
    (delay : ¬ loss Catalog.solomon Catalog.israel ∧ loss (son Catalog.solomon) Catalog.israel)
    (lamp : reserved Catalog.david Catalog.jerusalem = 1) :
    son Catalog.solomon ≠ Catalog.solomon ∧ 0 < reserved Catalog.david Catalog.jerusalem := by
  grind

/-! 1Ki.11.14 1Ki.11.15 1Ki.11.16 1Ki.11.17 1Ki.11.18 1Ki.11.19 1Ki.11.20 1Ki.11.21 1Ki.11.22 | david joab israel edom solomon hadad midian paran egypt pharaoh-h6547k tahpenes sister-of-tahpenes father-of-tahpenes genubath | Who was the first adversary?
Adad escapes Edom in the time of David and Joab. The route runs through Madian and Pharan to Egypt. Pharao gives him the sister of Taphnes. She bears Genubath, whom the queen brings up. The common father in the family index is unnamed in the account. -/
theorem firstAdversary (campaign : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (firstFoe : Talmud.Person → Talmud.Person)
    (route : Talmud.Person → List Catalog.Entry)
    (king : Catalog.Entry → Talmud.Person)
    (father mother wife raises : Talmud.Person → Talmud.Person)
    (war : campaign Catalog.david Catalog.joab Catalog.israel = Catalog.edom)
    (against : firstFoe Catalog.solomon = Catalog.hadad)
    (escape : route Catalog.hadad = [Catalog.edom,Catalog.midian,Catalog.paran,Catalog.egypt])
    (host : king Catalog.egypt = Catalog.«pharaoh-h6547k»)
    (marriages : wife Catalog.«pharaoh-h6547k» = Catalog.tahpenes ∧ wife Catalog.hadad = Catalog.«sister-of-tahpenes»)
    (line : father Catalog.tahpenes = Catalog.«father-of-tahpenes» ∧ father Catalog.«sister-of-tahpenes» = Catalog.«father-of-tahpenes»)
    (boy : mother Catalog.genubath = Catalog.«sister-of-tahpenes» ∧ raises Catalog.genubath = Catalog.tahpenes) :
    (route (firstFoe Catalog.solomon)).head? = some (campaign Catalog.david Catalog.joab Catalog.israel) ∧ (route Catalog.hadad).getLast? = some Catalog.egypt ∧ mother Catalog.genubath = wife Catalog.hadad ∧ raises Catalog.genubath = wife (king Catalog.egypt) ∧ mother Catalog.genubath ≠ raises Catalog.genubath ∧ father (mother Catalog.genubath) = father (raises Catalog.genubath) := by
  rw [against,escape,war,host,marriages.1,marriages.2,boy.1,boy.2,line.1,line.2]
  decide

/-! 1Ki.11.23 1Ki.11.24 1Ki.11.25 | rezon eliada-h0450h hadadezer zobah david damascus syria israel solomon hadad | Who reigned in Damascus?
Razon son of Eliada escapes Adarezer of Soba. After the fighting with David he establishes himself at Damascus. He and Adad appear as two adversaries of Israel during Solomon’s reign. -/
theorem razon (father served : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (fought : Talmud.Person → Catalog.Entry → Prop)
    (seat : Talmud.Person → Catalog.Entry)
    (foe : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (flight : father Catalog.rezon = Catalog.«eliada-h0450h» ∧ served Catalog.rezon = Catalog.hadadezer)
    (origin : king Catalog.zobah = Catalog.hadadezer)
    (war : fought Catalog.david Catalog.zobah)
    (reign : seat Catalog.rezon = Catalog.damascus ∧ king Catalog.syria = Catalog.rezon)
    (both : foe Catalog.rezon Catalog.israel Catalog.solomon ∧ foe Catalog.hadad Catalog.israel Catalog.solomon) :
    fought Catalog.david Catalog.zobah ∧ served (king Catalog.syria) = king Catalog.zobah ∧ father (king Catalog.syria) = Catalog.«eliada-h0450h» ∧ seat (king Catalog.syria) = Catalog.damascus ∧ (∃ p q, p ≠ q ∧ foe p Catalog.israel Catalog.solomon ∧ foe q Catalog.israel Catalog.solomon) := by
  rw [reign.2,origin]
  exact ⟨war,flight.2,flight.1,reign.1,⟨Catalog.rezon,Catalog.hadad,by decide,both⟩⟩

/-! 1Ki.11.26 1Ki.11.27 1Ki.11.28 | jeroboam nebat zeruah zeredah ephraim solomon millo david joseph | Why was Jeroboam raised?
Solomon notices the diligence of Jeroboam son of Nabat, of Sareda in Ephraim. The building at Mello in David’s city sets the scene for his appointment over the levy of the house of Joseph. -/
theorem valiant (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry × Talmud.Person)
    (builds : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (diligent : Talmud.Person → Prop)
    (appoints : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (birth : parents Catalog.jeroboam = (Catalog.nebat,Catalog.zeruah))
    (town : origin Catalog.jeroboam = (Catalog.zeredah,Catalog.ephraim))
    (work : builds Catalog.solomon Catalog.millo Catalog.david)
    (observed : diligent Catalog.jeroboam)
    (reason : diligent Catalog.jeroboam → appoints Catalog.solomon Catalog.jeroboam Catalog.joseph) :
    builds Catalog.solomon Catalog.millo Catalog.david ∧ (∃ p, parents p = (Catalog.nebat,Catalog.zeruah) ∧ origin p = (Catalog.zeredah,Catalog.ephraim) ∧ appoints Catalog.solomon p Catalog.joseph) := by
  exact ⟨work,_,birth,town,reason observed⟩

/-! 1Ki.11.29 1Ki.11.30 1Ki.11.31 1Ki.11.32 | ahijah shiloh jeroboam jerusalem solomon israel david | Into how many pieces was the garment torn?
Ahias of Silo meets Jeroboam outside Jerusalem and tears the garment into twelve pieces. Ten are offered to Jeroboam. Two pieces remain. The accompanying speech expressly reserves one tribe for David’s sake. The text does not assign every piece by name. -/
theorem garment (fromTown : Talmud.Person → Catalog.Entry)
    (meets : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (pieces : Talmud.Person → Nat)
    (given : Talmud.Person → Talmud.Person → Nat)
    (kept : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (prophet : fromTown Catalog.ahijah = Catalog.shiloh)
    (meeting : meets Catalog.ahijah Catalog.jeroboam Catalog.jerusalem)
    (tear : pieces Catalog.ahijah = 12)
    (takeTen : given Catalog.ahijah Catalog.jeroboam = 10)
    (promise : kept Catalog.solomon Catalog.israel Catalog.david = 1) :
    fromTown Catalog.ahijah = Catalog.shiloh ∧ meets Catalog.ahijah Catalog.jeroboam Catalog.jerusalem ∧ pieces Catalog.ahijah - given Catalog.ahijah Catalog.jeroboam = 2 ∧ kept Catalog.solomon Catalog.israel Catalog.david < pieces Catalog.ahijah - given Catalog.ahijah Catalog.jeroboam := by
  grind

/-! 1Ki.11.33 1Ki.11.34 1Ki.11.35 1Ki.11.36 1Ki.11.37 | sidon ashtoreth moab chemosh ammon molech israel david jerusalem | Why keep a lamp in Jerusalem?
The three cults are identified by Sidon, Moab and Ammon. The promise preserves a lamp for David at Jerusalem. The ten tribes granted out of Israel and the one expressly retained give eleven expressly counted tribes. -/
theorem lamp (idols : Catalog.Entry → Catalog.Entry)
    (given : Talmud.Person → Nat)
    (reserve : Talmud.Person → Catalog.Entry → Nat)
    (named : idols Catalog.sidon = Catalog.ashtoreth ∧ idols Catalog.moab = Catalog.chemosh ∧ idols Catalog.ammon = Catalog.molech)
    (ten : given Catalog.israel = 10)
    (lamp : reserve Catalog.david Catalog.jerusalem = 1) :
    ([Catalog.sidon,Catalog.moab,Catalog.ammon].map idols).Nodup ∧ given Catalog.israel + reserve Catalog.david Catalog.jerusalem = 11 := by
  simp only [List.map_cons,List.map_nil,named.1,named.2.1,named.2.2,ten,lamp]
  decide

/-! 1Ki.11.38 1Ki.11.39 1Ki.11.40 | solomon jeroboam egypt shishak david israel | Where did Jeroboam flee?
Solomon seeks Jeroboam’s life. Jeroboam stays with Sesac in Egypt until Solomon dies. The affliction of David’s line in Israel is explicitly limited in duration. -/
theorem notForEver (host : Talmud.Person → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (seeks : Talmud.Person → Talmud.Person → Prop)
    (ends dies : Talmud.Person → Nat)
    (forever : Talmud.Person → Talmud.Person → Prop)
    (danger : seeks Catalog.solomon Catalog.jeroboam)
    (place : rules Catalog.egypt = Catalog.shishak ∧ host Catalog.jeroboam = Catalog.shishak)
    (term : ends Catalog.jeroboam = dies Catalog.solomon)
    (limit : ¬ forever Catalog.david Catalog.israel) :
    ∃ p, seeks Catalog.solomon p ∧ host p = rules Catalog.egypt ∧ ends p = dies Catalog.solomon ∧ ¬ forever Catalog.david Catalog.israel := by
  exact ⟨_,danger,place.2.trans place.1.symm,term,limit⟩

/-! 1Ki.2.11 1Ki.11.41 1Ki.11.42 1Ki.11.43 | solomon israel jerusalem david hebron rehoboam | How long did Solomon reign?
Solomon reigns forty years over Israel in Jerusalem. His stated total equals the sum of the seven and thirty-three years stated for David. Roboam succeeds him. -/
theorem fortyAgain (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (nextKing : Talmud.Person → Talmud.Person)
    (reign : years Catalog.solomon Catalog.israel Catalog.jerusalem = 40)
    (earlier : years Catalog.david Catalog.israel Catalog.hebron = 7 ∧ years Catalog.david Catalog.israel Catalog.jerusalem = 33)
    (heir : nextKing Catalog.solomon = Catalog.rehoboam) :
    years Catalog.solomon Catalog.israel Catalog.jerusalem = years Catalog.david Catalog.israel Catalog.hebron + years Catalog.david Catalog.israel Catalog.jerusalem ∧ nextKing Catalog.solomon = Catalog.rehoboam := by
  grind

/-! 1Ki.12.1 1Ki.12.2 1Ki.12.3 1Ki.12.4 1Ki.12.5 | israel shechem jeroboam egypt nebat rehoboam solomon | What did Israel ask at Sichem?
Israel gathers at Sichem. Jeroboam son of Nabat returns from Egypt. The request to Roboam is for a yoke lighter than Solomon’s, with service offered on that condition. -/
theorem lighter (meeting : Talmud.Person → Catalog.Entry)
    (origin : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (load : Talmud.Person → Nat)
    (requested : Nat)
    (assemble : meeting Catalog.israel = Catalog.shechem)
    (returns : origin Catalog.jeroboam = Catalog.egypt ∧ father Catalog.jeroboam = Catalog.nebat)
    (newKing : father Catalog.rehoboam = Catalog.solomon)
    (lighter : requested < load Catalog.solomon) :
    (∃ p, father p = Catalog.nebat ∧ origin p ≠ meeting Catalog.israel) ∧ requested < load (father Catalog.rehoboam) := by
  rw [newKing,assemble]
  exact ⟨⟨_,returns.2,by rw [returns.1]; decide⟩,lighter⟩

/-! 1Ki.12.6 1Ki.12.7 1Ki.12.8 1Ki.12.9 1Ki.12.10 1Ki.12.11 | solomon rehoboam | What did the young men counsel?
The young men advise Roboam to increase the burden his father Solomon imposed. Their comparison of a little finger with a back expresses the opposite of the petition. -/
theorem littleFinger (load : Talmud.Person → Nat)
    (wanted : Nat)
    (request : wanted < load Catalog.solomon)
    (counsel : load Catalog.solomon < load Catalog.rehoboam) :
    wanted < load Catalog.rehoboam ∧ load Catalog.rehoboam ≠ wanted := by
  omega

/-! 1Ki.12.12 1Ki.12.13 1Ki.12.14 1Ki.12.15 | ahijah shiloh jeroboam nebat rehoboam | Why did the king not condescend?
The king’s refusal on the third day is presented as the fulfillment of the word of Ahias of Silo to Jeroboam son of Nabat. -/
theorem fulfilled (father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (spoken : Talmud.Person → Talmud.Person → Prop)
    (refused : Talmud.Person → Prop)
    (fulfills : Talmud.Person → Talmud.Person → Prop)
    (prophet : home Catalog.ahijah = Catalog.shiloh)
    (hears : father Catalog.jeroboam = Catalog.nebat ∧ spoken Catalog.ahijah Catalog.jeroboam)
    (reply : refused Catalog.rehoboam)
    (reading : ∀ p, spoken Catalog.ahijah p → refused Catalog.rehoboam → fulfills Catalog.rehoboam p) :
    ∃ p q, father p = Catalog.nebat ∧ home q = Catalog.shiloh ∧ spoken q p ∧ fulfills Catalog.rehoboam p := by
  exact ⟨_,_,hears.1,prophet,hears.2,reading _ hears.2 reply⟩

/-! 1Ki.12.16 1Ki.12.17 1Ki.12.18 1Ki.12.19 1Ki.12.20 | david jesse judah tribe-judah israel jeroboam rehoboam adoram jerusalem | What did Israel answer?
Israel asks what portion it has in David, son of Isai. Jeroboam becomes king of Israel. Roboam retains the tribe of Juda and flees to Jerusalem after the stoning of Aduram. -/
theorem toTents (father king : Talmud.Person → Talmud.Person)
    (tribe toCity : Talmud.Person → Catalog.Entry)
    (stoned : Talmud.Person → Prop)
    (son : father Catalog.david = Catalog.jesse)
    (people : tribe Catalog.judah = Catalog.«tribe-judah»)
    (north : king Catalog.israel = Catalog.jeroboam)
    (south : king Catalog.judah = Catalog.rehoboam)
    (crisis : stoned Catalog.adoram ∧ toCity Catalog.rehoboam = Catalog.jerusalem) :
    father Catalog.david = Catalog.jesse ∧ stoned Catalog.adoram ∧ king Catalog.israel ≠ king Catalog.judah ∧ tribe Catalog.judah = Catalog.«tribe-judah» ∧ toCity (king Catalog.judah) = Catalog.jerusalem := by
  rw [north,south]
  exact ⟨son,crisis.1,by decide,people,crisis.2⟩

/-! 1Ki.12.21 1Ki.12.22 1Ki.12.23 1Ki.12.24 | rehoboam solomon benjamin tribe-benjamin jerusalem judah shemaiah israel | Why was the war called off?
Roboam son of Solomon gathers 180,000 men at Jerusalem from Juda and Benjamin. Semeias forbids war against Israel. The force returns home, so mobilization alone does not imply a battle. -/
theorem turnedBack (father : Talmud.Person → Talmud.Person)
    (mustering : Talmud.Person → Catalog.Entry → Talmud.Person → Catalog.Entry → Nat)
    (tribe : Talmud.Person → Catalog.Entry)
    (orders : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (fights : Talmud.Person → Talmud.Person → Prop)
    (son : father Catalog.rehoboam = Catalog.solomon)
    (clan : tribe Catalog.benjamin = Catalog.«tribe-benjamin»)
    (army : mustering Catalog.rehoboam Catalog.jerusalem Catalog.judah Catalog.«tribe-benjamin» = 180000)
    (word : orders Catalog.shemaiah Catalog.rehoboam Catalog.israel)
    (obey : ∀ p, orders Catalog.shemaiah p Catalog.israel → ¬ fights p Catalog.israel) :
    ∃ p, father p = Catalog.solomon ∧ 0 < mustering p Catalog.jerusalem Catalog.judah (tribe Catalog.benjamin) ∧ ¬ fights p Catalog.israel := by
  refine ⟨_,son,?_,obey _ word⟩
  rw [clan,army]
  decide

/-! 1Ki.12.25 1Ki.12.26 1Ki.12.27 | jeroboam shechem peniel ephraim-mount ephraim judah rehoboam david jerusalem | What did Jeroboam fear?
Jeroboam builds Sichem in Mount Ephraim and then Phanuel. He fears that worship at Jerusalem will turn the people back to Roboam, king of Juda, and the house of David. This is his forecast. -/
theorem feared (towns : Talmud.Person → List Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (mount : Talmud.Person → Catalog.Entry)
    (king : Talmud.Person → Talmud.Person)
    (house : Talmud.Person → Talmud.Person)
    (fears : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (works : towns Catalog.jeroboam = [Catalog.shechem,Catalog.peniel])
    (whereAt : region Catalog.shechem = Catalog.«ephraim-mount» ∧ mount Catalog.ephraim = Catalog.«ephraim-mount»)
    (line : king Catalog.judah = Catalog.rehoboam ∧ house Catalog.rehoboam = Catalog.david)
    (fear : fears Catalog.jeroboam Catalog.jerusalem Catalog.rehoboam) :
    (∃ town ∈ towns Catalog.jeroboam, region town = mount Catalog.ephraim) ∧ house (king Catalog.judah) = Catalog.david ∧ fears Catalog.jeroboam Catalog.jerusalem (king Catalog.judah) := by
  rw [works,line.1]
  exact ⟨⟨Catalog.shechem,by decide,whereAt.1.trans whereAt.2.symm⟩,line.2,fear⟩

/-! 1Ki.12.28 1Ki.12.29 1Ki.12.30 1Ki.12.31 1Ki.12.32 1Ki.12.33 | jeroboam bethel dan israel egypt levi judah jerusalem | When was Jeroboam’s feast?
Jeroboam diverts the journey to Jerusalem, invoking the departure from Egypt. He sets one calf at Bethel and the other at Dan. His priests are outside Levi. The feast for Israel follows the example of Juda, with the day fixed at the fifteenth of the eighth month. -/
theorem eighthMonth (sites : Talmud.Person → List Catalog.Entry)
    (recalls : Talmud.Person → Catalog.Entry → Prop)
    (priestFrom : Talmud.Person → Talmud.Person → Prop)
    (model : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Nat × Nat)
    (pair : sites Catalog.jeroboam = [Catalog.bethel,Catalog.dan])
    (exodus : recalls Catalog.israel Catalog.egypt)
    (others : ¬ priestFrom Catalog.jeroboam Catalog.levi)
    (imitation : model Catalog.israel = Catalog.judah)
    (appointed : date Catalog.israel = (8,15)) :
    (sites Catalog.jeroboam).Nodup ∧ Catalog.jerusalem ∉ sites Catalog.jeroboam ∧ recalls Catalog.israel Catalog.egypt ∧ ¬ priestFrom Catalog.jeroboam Catalog.levi ∧ model Catalog.israel = Catalog.judah ∧ (date Catalog.israel).1 ≠ 7 ∧ (date Catalog.israel).2 = 15 := by
  rw [pair,appointed]
  exact ⟨by decide,by decide,exodus,others,imitation,by decide,rfl⟩

end Bible.OneKingsDivided

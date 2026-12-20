import Bible.Catalog

namespace Bible.TwoKingsSamaria

-- The last kings of Israel and their reigns as given (15:8–17:1): (king, years or months, unit).
def lastKings : List (String × Nat × String) :=
  [("Zacharias", 6, "months"), ("Sellum", 1, "month"), ("Manahem", 10, "years"),
   ("Phaceia", 2, "years"), ("Phacee", 20, "years"), ("Osee", 9, "years")]

-- Kings slain by conspiracy among these (15:10–30).
def slainByConspiracy : List String := ["Zacharias", "Sellum", "Phaceia", "Phacee"]

-- The gods each transplanted people made (17:30–31).
def transplantedGods : List (String × String) :=
  [("Babylon", "Sochothbenoth"), ("Cutha", "Nergel"), ("Emath", "Asima"),
   ("the Hevites", "Nebahaz"), ("the Hevites", "Tharthac"), ("Sepharvaim", "Adramelech"), ("Sepharvaim", "Anamelech")]

/-! 2Ki.11.21 2Ki.12.1 2Ki.12.2 2Ki.12.3 | joash zibiah beersheba jehu jerusalem jehoiada | How long did Joas reign?
Joas begins at seven years of age in the seventh year of Jehu. The equal numbers refer to separate clocks. He reigns forty years in Jerusalem. His mother is Sebia of Bersabee and Joiada instructs him. -/
theorem joas (mother : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (age : Talmud.Person → Nat)
    (date : Talmud.Person → Talmud.Person → Nat)
    (reign : Talmud.Person → Catalog.Entry → Nat)
    (teaches : Talmud.Person → Talmud.Person → Prop)
    (birth : mother Catalog.joash = Catalog.zibiah ∧ home Catalog.zibiah = Catalog.beersheba)
    (start : age Catalog.joash = 7 ∧ date Catalog.joash Catalog.jehu = 7)
    (span : reign Catalog.joash Catalog.jerusalem = 40)
    (guide : teaches Catalog.jehoiada Catalog.joash) :
    home (mother Catalog.joash) = Catalog.beersheba ∧ age Catalog.joash = date Catalog.joash Catalog.jehu ∧ age Catalog.joash + reign Catalog.joash Catalog.jerusalem = 47 ∧ teaches Catalog.jehoiada Catalog.joash := by
  rw [birth.1,start.1,start.2,span]
  exact ⟨birth.2,rfl,rfl,guide⟩

/-! 2Ki.12.4 2Ki.12.5 2Ki.12.6 2Ki.12.7 2Ki.12.8 | joash jehoiada | Why were the priests forbidden the money?
At the twenty-third year Joas calls Joiada and the priests to account. The absence of repairs under the existing arrangement leads to a change in the collection of funds. -/
theorem notRepaired (calls : Talmud.Person → Talmud.Person → Nat)
    (repaired continues : Nat → Prop)
    (meeting : calls Catalog.joash Catalog.jehoiada = 23)
    (delay : ¬ repaired 23)
    (change : ¬ repaired 23 → ¬ continues 23) :
    ¬ repaired (calls Catalog.joash Catalog.jehoiada) ∧ ¬ continues (calls Catalog.joash Catalog.jehoiada) := by
  rw [meeting]
  exact ⟨delay,change delay⟩

/-! 2Ki.12.9 2Ki.12.10 2Ki.12.11 2Ki.12.12 2Ki.12.13 2Ki.12.14 | jehoiada | How was the money gathered?
Joiada sets a chest with a hole by the altar. The proceeds go to those repairing the temple. The text excludes the purchase of silver bowls and similar vessels from these receipts. -/
theorem chest (setBy : Talmud.Person → String)
    (paid : Talmud.Person → String → Prop)
    (place : setBy Catalog.jehoiada = "altar")
    (work : paid Catalog.jehoiada "repairs")
    (exclude : ¬ paid Catalog.jehoiada "silver bowls") :
    setBy Catalog.jehoiada = "altar" ∧ ¬ ∀ use, paid Catalog.jehoiada "repairs" → paid Catalog.jehoiada use := by
  exact ⟨place,fun all => exclude (all _ work)⟩

/-! 2Ki.12.15 2Ki.12.16 |  | What money was kept for the priests?
Money for trespass and sin belongs to the priests. This limits the scope of the account of repair funds. -/
theorem priests (priestFund repairFund : String → Prop)
    (reserved : ∀ k ∈ ["trespass","sin"], priestFund k)
    (separate : ∀ k, priestFund k → ¬ repairFund k) :
    ¬ repairFund "trespass" ∧ ¬ repairFund "sin" := by
  exact ⟨separate _ (reserved _ (by simp)),separate _ (reserved _ (by simp))⟩

/-! 2Ki.12.17 2Ki.12.18 2Ki.12.19 2Ki.12.20 2Ki.12.21 | syria hazael gath jerusalem joash judah jehoshaphat jehoram ahaziah beth-millo silla jozacar jehozabad shimeath shomer-h7763g husband-of-shimeath david amaziah | How did Joas buy off Hazael, and how did he die?
Joas sends Hazael his own offerings and the dedicated goods of three previous kings of Juda. Hazael withdraws from Jerusalem after taking Geth. Joas later dies at Mello in the descent of Sella. Josachar and Jozabad are named. The husband of Semaath is a family-index link only. -/
theorem slainBy (king : Catalog.Entry → Talmud.Person)
    (took leftTown : Talmud.Person → Catalog.Entry)
    (fromKings : Talmud.Person → Talmud.Person → List Talmud.Person)
    (died : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (parent : Talmud.Person → Talmud.Person)
    (couple : Talmud.Person → Talmud.Person)
    (killers : Talmud.Person → List Talmud.Person)
    (burial successor : Talmud.Person → Talmud.Person)
    (war : king Catalog.syria = Catalog.hazael ∧ took Catalog.hazael = Catalog.gath ∧ leftTown Catalog.hazael = Catalog.jerusalem)
    (dedicated : fromKings Catalog.joash Catalog.judah = [Catalog.jehoshaphat,Catalog.jehoram,Catalog.ahaziah])
    (place : died Catalog.joash = (Catalog.«beth-millo»,Catalog.silla))
    (two : killers Catalog.joash = [Catalog.jozacar,Catalog.jehozabad])
    (families : parent Catalog.jozacar = Catalog.shimeath ∧ parent Catalog.jehozabad = Catalog.«shomer-h7763g»)
    (indexOnly : couple Catalog.shimeath = Catalog.«husband-of-shimeath»)
    (endLife : burial Catalog.joash = Catalog.david ∧ successor Catalog.joash = Catalog.amaziah) :
    took (king Catalog.syria) ≠ leftTown (king Catalog.syria) ∧ (fromKings Catalog.joash Catalog.judah).length = 3 ∧ (died Catalog.joash).1 ≠ leftTown Catalog.hazael ∧ (killers Catalog.joash).map parent = [Catalog.shimeath,Catalog.«shomer-h7763g»] ∧ couple (parent Catalog.jozacar) ∉ killers Catalog.joash ∧ burial Catalog.joash = Catalog.david ∧ successor Catalog.joash = Catalog.amaziah := by
  rw [war.1,war.2.1,war.2.2,dedicated,place,two,families.1,indexOnly]
  exact ⟨by decide,rfl,by decide,by simp [families.1,families.2],by decide,endLife⟩

/-! 2Ki.13.1 2Ki.13.2 2Ki.13.3 2Ki.13.4 2Ki.13.5 2Ki.13.6 2Ki.13.7 2Ki.13.8 2Ki.13.9 | jehoahaz jehu israel judah joash ahaziah syria hazael ben-hadad-h1130i jeroboam nebat samaria joash-h3101j | What was left to Joachaz?
Joachaz son of Jehu reigns in Israel while Joas son of Ochozias reigns in Juda. Hazael and his son Benadad oppress Israel. The remnant has 10,050 men in two categories and ten chariots. The successor in Samaria is a different Joas. -/
theorem asDust (father king : Talmud.Person → Talmud.Person)
    (nextKing : Talmud.Person → Catalog.Entry → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (way : Talmud.Person → Talmud.Person)
    (strength : Talmud.Person → Nat × Nat × Nat)
    (line : father Catalog.jehoahaz = Catalog.jehu ∧ king Catalog.israel = Catalog.jehoahaz)
    (south : king Catalog.judah = Catalog.joash ∧ father Catalog.joash = Catalog.ahaziah)
    (enemy : rules Catalog.syria = Catalog.hazael ∧ father Catalog.«ben-hadad-h1130i» = Catalog.hazael)
    (pattern : way Catalog.jehoahaz = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (army : strength Catalog.jehoahaz = (50,10,10000))
    (heir : nextKing Catalog.jehoahaz Catalog.samaria = Catalog.«joash-h3101j») :
    let s := strength (king Catalog.israel)
  s.1 + s.2.2 = 10050 ∧ s.2.1 = 10 ∧ father (king Catalog.israel) = Catalog.jehu ∧ father (king Catalog.judah) = Catalog.ahaziah ∧ father (way Catalog.jehoahaz) = Catalog.nebat ∧ father Catalog.«ben-hadad-h1130i» = rules Catalog.syria ∧ nextKing (king Catalog.israel) Catalog.samaria ≠ king Catalog.judah := by
  rw [line.2,army,south.1,pattern.1,enemy.1,heir]
  exact ⟨rfl,rfl,line.1,south.2,pattern.2,enemy.2,by decide⟩

/-! 2Ki.13.10 2Ki.13.11 2Ki.13.12 2Ki.13.13 | joash-h3101j joash judah israel samaria jehoahaz jeroboam nebat amaziah jeroboam-h3379h | How long did Joas of Israel reign?
Joas son of Joachaz reigns sixteen years in Samaria. The opening date is given by Joas of Juda. The earlier Jeroboam son of Nabat supplies the comparison of conduct and a later Jeroboam succeeds the king. -/
theorem sixteen (father way successor : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (fought : Talmud.Person → Talmud.Person → Prop)
    (start : date Catalog.«joash-h3101j» Catalog.joash Catalog.judah = 37)
    (span : years Catalog.«joash-h3101j» Catalog.israel Catalog.samaria = 16)
    (line : father Catalog.«joash-h3101j» = Catalog.jehoahaz)
    (exampleOf : way Catalog.«joash-h3101j» = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (war : fought Catalog.«joash-h3101j» Catalog.amaziah)
    (heir : successor Catalog.«joash-h3101j» = Catalog.«jeroboam-h3379h») :
    ∃ p, father p = Catalog.jehoahaz ∧ p ≠ Catalog.joash ∧ date p Catalog.joash Catalog.judah = 37 ∧ years p Catalog.israel Catalog.samaria = 16 ∧ fought p Catalog.amaziah ∧ father (way p) = Catalog.nebat ∧ way p ≠ successor p := by
  exact ⟨_,line,by decide,start,span,war,by rw [exampleOf.1,exampleOf.2],by rw [exampleOf.1,heir]; decide⟩

/-! 2Ki.13.14 2Ki.13.15 2Ki.13.16 2Ki.13.17 2Ki.13.18 2Ki.13.19 | israel joash-h3101j elisha syria aphek-h0663i | Why was the victory limited?
Eliseus links the arrow to victory over Syria at Aphec. The king of Israel strikes three times and stops. Every alternative count mentioned in the rebuke exceeds three. -/
theorem threeTimes (king : Talmud.Person → Talmud.Person)
    (promises : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (strikes : Talmud.Person → Nat)
    (who : king Catalog.israel = Catalog.«joash-h3101j»)
    (whereAt : promises Catalog.elisha Catalog.syria = Catalog.«aphek-h0663i»)
    (stopped : strikes Catalog.«joash-h3101j» = 3) :
    promises Catalog.elisha Catalog.syria = Catalog.«aphek-h0663i» ∧ ∀ n ∈ [5,6,7], strikes (king Catalog.israel) < n := by
  rw [who,stopped]
  exact ⟨whereAt,by decide⟩

/-! 2Ki.13.20 2Ki.13.21 | moab elisha | What happened in Eliseus’ sepulchre?
The arrival of a Moabite band interrupts a burial. The man touches the bones of Eliseus and stands up alive. The report of this case supplies no universal rule about contact with bones. -/
theorem bones (raid : Catalog.Entry → Prop)
    (touches : Nat → Talmud.Person → Prop)
    (stands : Nat → Prop)
    (man : Nat)
    (danger : raid Catalog.moab)
    (contact : touches man Catalog.elisha)
    (life : stands man) :
    raid Catalog.moab ∧ ¬ (∀ p, touches p Catalog.elisha → ¬ stands p) := by
  exact ⟨danger,fun rule => rule _ contact life⟩

/-! 2Ki.13.18 2Ki.13.19 2Ki.13.22 2Ki.13.23 2Ki.13.24 2Ki.13.25 | syria hazael israel joash-h3101j jehoahaz ben-hadad-h1130i abraham isaac | How many times did Joas beat Benadad?
Hazael oppresses Israel under Joachaz. The covenant names Abraham, Isaac and Jacob. The two opposing sons are Joas and Benadad. Three victories match the three strokes. -/
theorem thriceBeaten (father : Talmud.Person → Talmud.Person)
    (enemy : Catalog.Entry → Talmud.Person)
    (oppresses : Talmud.Person → Talmud.Person → Prop)
    (covenant : List Talmud.Person)
    (victories : Talmud.Person → Talmud.Person → Nat)
    (syria : enemy Catalog.syria = Catalog.hazael ∧ oppresses Catalog.hazael Catalog.israel)
    (line : father Catalog.«joash-h3101j» = Catalog.jehoahaz ∧ father Catalog.«ben-hadad-h1130i» = Catalog.hazael)
    (promise : covenant = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (result : victories Catalog.«joash-h3101j» Catalog.«ben-hadad-h1130i» = 3) :
    oppresses (enemy Catalog.syria) Catalog.israel ∧ covenant.Nodup ∧ ∃ p q, father p = Catalog.jehoahaz ∧ father q = enemy Catalog.syria ∧ victories p q = 3 := by
  rw [syria.1,promise]
  exact ⟨syria.2,by decide,_,_,line.1,line.2,result⟩

/-! Deu.24.16 2Ki.14.1 2Ki.14.2 2Ki.14.3 2Ki.14.4 2Ki.14.5 2Ki.14.6 | amaziah joash jehoaddan judah israel joash-h3101j jehoahaz jerusalem moses david | Whom did Amasias spare?
Amasias son of Joas of Juda spares the children under the law of Moses. Joas of Israel, whose second year dates the accession, has another father. Amasias follows his own father’s example, short of David’s. -/
theorem ownSin (father mother king model : Talmud.Person → Talmud.Person)
    (year : Talmud.Person → Talmud.Person → Nat)
    (age : Talmud.Person → Nat)
    (duration : Talmud.Person → Catalog.Entry → Nat)
    (punish : Nat → Prop)
    (guilty : Nat → Prop)
    (rule : Talmud.Person → Prop)
    (child : Nat)
    (line : father Catalog.amaziah = Catalog.joash ∧ mother Catalog.amaziah = Catalog.jehoaddan)
    (crowns : king Catalog.judah = Catalog.amaziah ∧ king Catalog.israel = Catalog.«joash-h3101j»)
    (sync : father Catalog.«joash-h3101j» = Catalog.jehoahaz ∧ year Catalog.amaziah Catalog.«joash-h3101j» = 2)
    (span : age Catalog.amaziah = 25 ∧ duration Catalog.amaziah Catalog.jerusalem = 29)
    (standard : model Catalog.amaziah = Catalog.joash)
    (law : rule Catalog.moses)
    (content : rule Catalog.moses → ∀ p, punish p → guilty p)
    (innocent : ¬ guilty child) :
    ¬ punish child ∧ model (king Catalog.judah) = father Catalog.amaziah ∧ model Catalog.amaziah ≠ Catalog.david ∧ model Catalog.amaziah ≠ king Catalog.israel ∧ father (king Catalog.israel) = Catalog.jehoahaz ∧ year (king Catalog.judah) (king Catalog.israel) = 2 ∧ mother (king Catalog.judah) = Catalog.jehoaddan ∧ age Catalog.amaziah + duration Catalog.amaziah Catalog.jerusalem = 54 := by
  rw [crowns.1,crowns.2,standard,line.1,span.1,span.2]
  exact ⟨fun h => innocent (content law child h),rfl,by decide,by decide,sync.1,sync.2,line.2,rfl⟩

/-! 2Ki.14.7 2Ki.14.8 2Ki.14.9 2Ki.14.10 | israel joash-h3101j judah amaziah jehoahaz jehu edom salt-valley sela lebanon | What was Joas’ fable?
Amasias defeats ten thousand in the Valley of Salt and renames the captured rock Jectehel. Joas of Israel answers his challenge with two plants of Libanus. The beasts trample the thistle that sought a marriage with the cedar’s daughter. -/
theorem thistle (king father : Talmud.Person → Talmud.Person)
    (slain : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (newName : Talmud.Person → Catalog.Entry → String)
    (reply : Talmud.Person → Talmud.Person → Catalog.Entry → String × String)
    (trampled : String)
    (crowns : king Catalog.israel = Catalog.«joash-h3101j» ∧ king Catalog.judah = Catalog.amaziah)
    (ancestry : father Catalog.«joash-h3101j» = Catalog.jehoahaz ∧ father Catalog.jehoahaz = Catalog.jehu)
    (win : slain Catalog.amaziah Catalog.edom Catalog.«salt-valley» = 10000)
    (nameChange : newName Catalog.amaziah Catalog.sela = "Jectehel")
    (fable : reply Catalog.«joash-h3101j» Catalog.amaziah Catalog.lebanon = ("thistle","cedar"))
    (endOfFable : trampled = "thistle") :
    let plants := reply (king Catalog.israel) (king Catalog.judah) Catalog.lebanon
  father (father (king Catalog.israel)) = Catalog.jehu ∧ slain (king Catalog.judah) Catalog.edom Catalog.«salt-valley» = 10000 ∧ newName (king Catalog.judah) Catalog.sela = "Jectehel" ∧ plants.1 = trampled ∧ plants.2 ≠ trampled := by
  rw [crowns.1,crowns.2,ancestry.1,ancestry.2,fable,endOfFable]
  exact ⟨rfl,win,nameChange,rfl,by decide⟩

/-! 2Ki.14.11 2Ki.14.12 2Ki.14.13 2Ki.14.14 2Ki.14.15 2Ki.14.16 | israel joash-h3101j judah amaziah joash ahaziah beth-shemesh jerusalem ephraim-gate corner-gate samaria jeroboam-h3379h | How much wall was broken?
The victor at Bethsames differs from his captive’s father, though both are named Joas. He breaks four hundred cubits between the two gates in Jerusalem and returns to Samaria. Jeroboam succeeds him. -/
theorem fourHundred (king father heir : Talmud.Person → Talmud.Person)
    (captured : Talmud.Person → Talmud.Person → Catalog.Entry)
    (wall : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Nat)
    (returns : Talmud.Person → Catalog.Entry)
    (crowns : king Catalog.israel = Catalog.«joash-h3101j» ∧ king Catalog.judah = Catalog.amaziah)
    (line : father Catalog.amaziah = Catalog.joash ∧ father Catalog.joash = Catalog.ahaziah)
    (battle : captured Catalog.«joash-h3101j» Catalog.amaziah = Catalog.«beth-shemesh»)
    (damage : wall Catalog.«joash-h3101j» Catalog.jerusalem Catalog.«ephraim-gate» Catalog.«corner-gate» = 400)
    (home : returns Catalog.«joash-h3101j» = Catalog.samaria ∧ heir Catalog.«joash-h3101j» = Catalog.«jeroboam-h3379h») :
    king Catalog.israel ≠ father (king Catalog.judah) ∧ father (father (king Catalog.judah)) = Catalog.ahaziah ∧ captured (king Catalog.israel) (king Catalog.judah) ≠ returns (king Catalog.israel) ∧ wall (king Catalog.israel) Catalog.jerusalem Catalog.«ephraim-gate» Catalog.«corner-gate» = 400 ∧ heir (king Catalog.israel) = Catalog.«jeroboam-h3379h» := by
  rw [crowns.1,crowns.2,line.1,battle,home.1]
  exact ⟨by decide,line.2,by decide,damage,home.2⟩

/-! 2Ki.14.17 2Ki.14.18 2Ki.14.19 2Ki.14.20 2Ki.14.21 2Ki.14.22 | amaziah joash joash-h3101j jehoahaz judah israel lachish jerusalem david uzziah elath | How long did Amasias outlive Joas?
Amasias survives Joas of Israel by fifteen years. He dies at Lachis and is buried with his fathers at Jerusalem. His sixteen-year-old successor restores Elath to Juda. -/
theorem fifteen (father king successor : Talmud.Person → Talmud.Person)
    (endYear age : Talmud.Person → Nat)
    (death : Talmud.Person → Catalog.Entry)
    (burial : Talmud.Person → Catalog.Entry × Talmud.Person)
    (restores : Talmud.Person → Catalog.Entry → Talmud.Person)
    (line : father Catalog.amaziah = Catalog.joash ∧ father Catalog.«joash-h3101j» = Catalog.jehoahaz)
    (crowns : king Catalog.judah = Catalog.amaziah ∧ king Catalog.israel = Catalog.«joash-h3101j»)
    (gap : endYear Catalog.amaziah = endYear Catalog.«joash-h3101j» + 15)
    (places : death Catalog.amaziah = Catalog.lachish ∧ burial Catalog.amaziah = (Catalog.jerusalem,Catalog.david))
    (later : successor Catalog.amaziah = Catalog.uzziah ∧ age Catalog.uzziah = 16)
    (coast : restores Catalog.uzziah Catalog.elath = Catalog.judah) :
    father (king Catalog.judah) ≠ father (king Catalog.israel) ∧ endYear (king Catalog.judah) - endYear (king Catalog.israel) = 15 ∧ death Catalog.amaziah ≠ (burial Catalog.amaziah).1 ∧ (burial Catalog.amaziah).2 = Catalog.david ∧ age (successor Catalog.amaziah) = 16 ∧ restores (successor Catalog.amaziah) Catalog.elath = Catalog.judah := by
  rw [crowns.1,crowns.2,line.1,line.2,gap,places.1,places.2,later.1]
  exact ⟨by decide,by omega,by decide,rfl,later.2,coast⟩

/-! 2Ki.14.23 2Ki.14.24 2Ki.14.25 2Ki.14.26 2Ki.14.27 Jon.1.1 | judah amaziah israel jeroboam-h3379h joash joash-h3101j samaria jeroboam nebat jonah amittai gath-hepher hamath salt-sea | How long did Jeroboam reign?
The forty-one years at Samaria belong to the son of Joas. His conduct is compared with Jeroboam son of Nabat. The border he restores, from Emath to the sea of the wilderness, matches the prediction of Jonas son of Amathi from Gethhepher. -/
theorem jeroboamTwo (king father way : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Nat)
    (span : Talmud.Person → Catalog.Entry → Nat)
    (restored predicted : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (home : Talmud.Person → Catalog.Entry)
    (crowns : king Catalog.judah = Catalog.amaziah ∧ king Catalog.israel = Catalog.«jeroboam-h3379h»)
    (families : father Catalog.amaziah = Catalog.joash ∧ father Catalog.«jeroboam-h3379h» = Catalog.«joash-h3101j»)
    (opening : date Catalog.«jeroboam-h3379h» Catalog.amaziah = 15 ∧ span Catalog.«jeroboam-h3379h» Catalog.samaria = 41)
    (conduct : way Catalog.«jeroboam-h3379h» = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (prophet : father Catalog.jonah = Catalog.amittai ∧ home Catalog.jonah = Catalog.«gath-hepher»)
    (oracle : predicted Catalog.jonah = (Catalog.hamath,Catalog.«salt-sea»))
    (event : restored Catalog.«jeroboam-h3379h» = (Catalog.hamath,Catalog.«salt-sea»)) :
    father (king Catalog.israel) ≠ father (king Catalog.judah) ∧ date (king Catalog.israel) (king Catalog.judah) = 15 ∧ span (king Catalog.israel) Catalog.samaria = 41 ∧ father (way (king Catalog.israel)) = Catalog.nebat ∧ way (king Catalog.israel) ≠ king Catalog.israel ∧ ∃ p, father p = Catalog.amittai ∧ home p = Catalog.«gath-hepher» ∧ predicted p = restored (king Catalog.israel) := by
  rw [crowns.1,crowns.2,families.1,families.2,conduct.1]
  exact ⟨by decide,opening.1,opening.2,conduct.2,by decide,_,prophet.1,prophet.2,oracle.trans event.symm⟩

/-! 2Ki.14.28 2Ki.14.29 | jeroboam-h3379h israel damascus hamath judah zechariah-h2148p | Who succeeded Jeroboam?
The closing notice pairs Damascus and Emath. The successor to Jeroboam of Israel is his son Zacharias. The wording about Juda is kept as a reference in the notice. -/
theorem zacharias (annals : Talmud.Person → Talmud.Person → List Catalog.Entry × Talmud.Person)
    (father successor : Talmud.Person → Talmud.Person)
    (cities : annals Catalog.«jeroboam-h3379h» Catalog.israel = ([Catalog.damascus,Catalog.hamath],Catalog.judah))
    (son : father Catalog.«zechariah-h2148p» = Catalog.«jeroboam-h3379h»)
    (nextOne : successor Catalog.«jeroboam-h3379h» = Catalog.«zechariah-h2148p») :
    let a := annals Catalog.«jeroboam-h3379h» Catalog.israel
  a.1.Nodup ∧ a.1.length = 2 ∧ a.2 ≠ Catalog.israel ∧ father (successor Catalog.«jeroboam-h3379h») = Catalog.«jeroboam-h3379h» := by
  rw [cities,nextOne]
  exact ⟨by decide,rfl,by decide,son⟩

/-! 2Ki.15.1 2Ki.15.2 2Ki.15.3 2Ki.15.4 2Ki.15.5 2Ki.15.6 2Ki.15.7 | israel jeroboam-h3379h judah uzziah amaziah jecoliah jerusalem jotham david | What befell Azarias?
Azarias begins at sixteen and reigns fifty-two years in Jerusalem. During his leprosy he lives apart and his son Joatham judges the people. The regnal notice and the exercise of judgment can therefore identify different men. -/
theorem azarias (king father mother judge : Talmud.Person → Talmud.Person)
    (age : Talmud.Person → Nat)
    (span : Talmud.Person → Catalog.Entry → Nat)
    (date : Talmud.Person → Talmud.Person → Nat)
    (apart : Talmud.Person → Prop)
    (burial : Talmud.Person → Talmud.Person)
    (crowns : king Catalog.israel = Catalog.«jeroboam-h3379h» ∧ king Catalog.judah = Catalog.uzziah)
    (sync : date Catalog.uzziah Catalog.«jeroboam-h3379h» = 27)
    (line : father Catalog.uzziah = Catalog.amaziah ∧ mother Catalog.uzziah = Catalog.jecoliah)
    (spanAge : age Catalog.uzziah = 16 ∧ span Catalog.uzziah Catalog.jerusalem = 52)
    (illness : apart Catalog.uzziah ∧ judge Catalog.judah = Catalog.jotham)
    (child : father Catalog.jotham = Catalog.uzziah)
    (place : burial Catalog.uzziah = Catalog.david) :
    date (king Catalog.judah) (king Catalog.israel) = 27 ∧ age (king Catalog.judah) + span (king Catalog.judah) Catalog.jerusalem = 68 ∧ apart (king Catalog.judah) ∧ judge Catalog.judah ≠ king Catalog.judah ∧ father (judge Catalog.judah) = king Catalog.judah ∧ father (king Catalog.judah) = Catalog.amaziah ∧ mother (king Catalog.judah) = Catalog.jecoliah ∧ burial (king Catalog.judah) = Catalog.david := by
  rw [crowns.1,crowns.2,spanAge.1,spanAge.2,illness.2]
  exact ⟨sync,rfl,illness.1,by decide,child,line.1,line.2,place⟩

/-! 2Ki.10.30 2Ki.13.1 2Ki.13.9 2Ki.14.23 2Ki.15.8 2Ki.15.9 2Ki.15.10 2Ki.15.11 2Ki.15.12 | jehoahaz jehu joash-h3101j jeroboam-h3379h zechariah-h2148p uzziah judah israel samaria jeroboam nebat shallum-h7967g jabesh-h3003h | Was the word to Jehu fulfilled?
Four successive father links lead from Zacharias back to Jehu. The son of Jeroboam rules six months and is struck publicly by Sellum. The repeated comparison with Jeroboam son of Nabat concerns another man. -/
theorem fourth (father pattern killer : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (months : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (first : father Catalog.jehoahaz = Catalog.jehu)
    (second : father Catalog.«joash-h3101j» = Catalog.jehoahaz)
    (third : father Catalog.«jeroboam-h3379h» = Catalog.«joash-h3101j»)
    (fourthSon : father Catalog.«zechariah-h2148p» = Catalog.«jeroboam-h3379h»)
    (start : date Catalog.«zechariah-h2148p» Catalog.uzziah Catalog.judah = 38)
    (span : months Catalog.«zechariah-h2148p» Catalog.israel Catalog.samaria = 6)
    (way : pattern Catalog.«zechariah-h2148p» = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (plot : killer Catalog.«zechariah-h2148p» = Catalog.«shallum-h7967g» ∧ father Catalog.«shallum-h7967g» = Catalog.«jabesh-h3003h») :
    let p := Catalog.«zechariah-h2148p»
  father (father (father (father p))) = Catalog.jehu ∧ father p ≠ pattern p ∧ father (pattern p) = Catalog.nebat ∧ father (killer p) = Catalog.«jabesh-h3003h» ∧ date p Catalog.uzziah Catalog.judah = 38 ∧ lastKings.head? = some ("Zacharias",months p Catalog.israel Catalog.samaria,"months") := by
  dsimp only
  rw [fourthSon,third,second,first,way.1,way.2,plot.1,plot.2,span]
  exact ⟨rfl,by decide,rfl,rfl,start,rfl⟩

/-! 2Ki.15.13 2Ki.15.14 2Ki.15.15 2Ki.15.16 | shallum-h7967g jabesh-h3003h menahem gadi uzziah judah samaria israel tirzah tiphsah-h8607h | How long did Sellum reign?
Sellum son of Jabes lasts one month. Manahem son of Gadi comes from Thersa to Samaria, kills him and reigns in his place. Thapsa is a separate place in the ensuing attack. -/
theorem sellum (king father killer : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (months : Talmud.Person → Catalog.Entry → Nat)
    (journey : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (assault : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (line : father Catalog.«shallum-h7967g» = Catalog.«jabesh-h3003h» ∧ father Catalog.menahem = Catalog.gadi)
    (start : date Catalog.«shallum-h7967g» Catalog.uzziah Catalog.judah = 39)
    (term : months Catalog.«shallum-h7967g» Catalog.samaria = 1)
    (plot : killer Catalog.«shallum-h7967g» = Catalog.menahem ∧ king Catalog.israel = Catalog.menahem)
    (route : journey Catalog.menahem = (Catalog.tirzah,Catalog.samaria))
    (war : assault Catalog.menahem Catalog.tirzah = Catalog.«tiphsah-h8607h») :
    father (king Catalog.israel) ≠ father Catalog.«shallum-h7967g» ∧ king Catalog.israel = killer Catalog.«shallum-h7967g» ∧ date Catalog.«shallum-h7967g» Catalog.uzziah Catalog.judah = 39 ∧ months Catalog.«shallum-h7967g» (journey (king Catalog.israel)).2 = 1 ∧ assault (king Catalog.israel) (journey Catalog.menahem).1 ≠ (journey Catalog.menahem).2 := by
  rw [plot.2,plot.1,line.1,line.2,route]
  exact ⟨by decide,rfl,start,term,by rw [show (Catalog.tirzah,Catalog.samaria).1 = Catalog.tirzah from rfl,war]; decide⟩

/-! 2Ki.15.17 2Ki.15.18 2Ki.15.19 2Ki.15.20 2Ki.15.21 2Ki.15.22 | menahem gadi pekahiah uzziah judah israel samaria jeroboam nebat assyria tiglath-pileser | What did Manahem pay Phul?
The thousand talents paid to Phul and the fifty sicles per rich man are two different amounts. If each talent counts as three thousand sicles and the levy supplied the whole payment, exactly sixty thousand contributions were needed. Phul is indexed with Theglathphalasar. -/
theorem phul (father pattern heir : Talmud.Person → Talmud.Person)
    (enemy : Catalog.Entry → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (talents : Talmud.Person → Talmud.Person → Nat)
    (unit share contributors : Nat)
    (line : father Catalog.menahem = Catalog.gadi ∧ heir Catalog.menahem = Catalog.pekahiah)
    (time : date Catalog.menahem Catalog.uzziah Catalog.judah = 39 ∧ years Catalog.menahem Catalog.israel Catalog.samaria = 10)
    (way : pattern Catalog.menahem = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (recipient : enemy Catalog.assyria = Catalog.«tiglath-pileser»)
    (payment : talents Catalog.menahem Catalog.«tiglath-pileser» = 1000)
    (scale : unit = 3000 ∧ share = 50)
    (total : contributors * share = talents Catalog.menahem (enemy Catalog.assyria) * unit) :
    contributors = 60000 ∧ father Catalog.menahem = Catalog.gadi ∧ heir Catalog.menahem = Catalog.pekahiah ∧ date Catalog.menahem Catalog.uzziah Catalog.judah = 39 ∧ years Catalog.menahem Catalog.israel Catalog.samaria = 10 ∧ father (pattern Catalog.menahem) = Catalog.nebat := by
  rw [recipient,payment,scale.1,scale.2] at total
  rw [way.1]
  exact ⟨by omega,line.1,line.2,time.1,time.2,way.2⟩

/-! 2Ki.15.23 2Ki.15.24 2Ki.15.25 2Ki.15.26 | pekahiah menahem pekah remaliah uzziah judah israel samaria jeroboam nebat argob-h0709h arieh gileadites | Who slew Phaceia?
Phaceia son of Manahem reigns two years. Phacee son of Romelia attacks him at the palace in Samaria. Argob and Arie occur together there. The fifty men from Galaad are counted separately. -/
theorem phaceia (father pattern captain killer : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (pair : Catalog.Entry → List Talmud.Person)
    (support : Talmud.Person → Catalog.Entry → Nat)
    (line : father Catalog.pekahiah = Catalog.menahem ∧ father Catalog.pekah = Catalog.remaliah)
    (opening : date Catalog.pekahiah Catalog.uzziah Catalog.judah = 50 ∧ years Catalog.pekahiah Catalog.israel Catalog.samaria = 2)
    (way : pattern Catalog.pekahiah = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (plot : captain Catalog.pekahiah = Catalog.pekah ∧ killer Catalog.pekahiah = Catalog.pekah)
    (scene : pair Catalog.samaria = [Catalog.«argob-h0709h»,Catalog.arieh])
    (men : support Catalog.pekah Catalog.gileadites = 50) :
    killer Catalog.pekahiah = captain Catalog.pekahiah ∧ father (killer Catalog.pekahiah) ≠ father Catalog.pekahiah ∧ father (pattern Catalog.pekahiah) = Catalog.nebat ∧ date Catalog.pekahiah Catalog.uzziah Catalog.judah + years Catalog.pekahiah Catalog.israel Catalog.samaria = 52 ∧ (pair Catalog.samaria).Nodup ∧ support (captain Catalog.pekahiah) Catalog.gileadites = 50 := by
  rw [plot.1,plot.2,line.1,line.2,way.1,opening.1,opening.2,scene]
  exact ⟨rfl,by decide,way.2,rfl,by decide,men⟩

/-! 2Ki.15.2 2Ki.15.27 2Ki.15.28 2Ki.15.29 2Ki.15.30 2Ki.15.31 | pekah remaliah hoshea elah-h0425i jotham uzziah israel samaria judah jerusalem jeroboam nebat assyria tiglath-pileser ijon abel-beth-maacah janoah-h3239a kedesh hazor gilead galilee naphtali | Who conspired against Phacee?
The Assyrian king takes seven named places or regions and the land of Nephthali. Osee, son of Ela, kills Phacee. His father differs from Phacee’s father and from the father of Joatham, whose twentieth year dates the coup. -/
theorem slain (father pattern killer : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Nat)
    (regnal : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (king : Catalog.Entry → Talmud.Person)
    (places : Talmud.Person → List Catalog.Entry)
    (exiles : Talmud.Person → Talmud.Person → Prop)
    (birth : father Catalog.pekah = Catalog.remaliah ∧ father Catalog.hoshea = Catalog.«elah-h0425i» ∧ father Catalog.jotham = Catalog.uzziah)
    (dates : date Catalog.pekah Catalog.uzziah = 52 ∧ regnal Catalog.pekah Catalog.israel Catalog.samaria = 20 ∧ date Catalog.hoshea Catalog.jotham = 20)
    (realm : regnal Catalog.uzziah Catalog.judah Catalog.jerusalem = 52)
    (way : pattern Catalog.pekah = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (north : king Catalog.assyria = Catalog.«tiglath-pileser»)
    (losses : places Catalog.«tiglath-pileser» = [Catalog.ijon,Catalog.«abel-beth-maacah»,Catalog.«janoah-h3239a»,Catalog.kedesh,Catalog.hazor,Catalog.gilead,Catalog.galilee])
    (exile : exiles Catalog.«tiglath-pileser» Catalog.naphtali)
    (plot : killer Catalog.pekah = Catalog.hoshea) :
    date Catalog.pekah Catalog.uzziah = regnal Catalog.uzziah Catalog.judah Catalog.jerusalem ∧ date (killer Catalog.pekah) Catalog.jotham = regnal Catalog.pekah Catalog.israel Catalog.samaria ∧ [father (killer Catalog.pekah),father Catalog.pekah,father Catalog.jotham].Nodup ∧ father (pattern Catalog.pekah) = Catalog.nebat ∧ (places (king Catalog.assyria)).length = 7 ∧ (places (king Catalog.assyria)).Nodup ∧ exiles (king Catalog.assyria) Catalog.naphtali := by
  rw [plot,dates.1,dates.2.1,dates.2.2,realm,birth.1,birth.2.1,birth.2.2,way.1,north,losses]
  exact ⟨rfl,rfl,by decide,way.2,rfl,by decide,exile⟩

/-! 2Ki.15.32 2Ki.15.33 2Ki.15.34 2Ki.15.35 2Ki.15.36 2Ki.15.37 2Ki.15.38 | israel pekah judah jotham syria rezin remaliah uzziah jerusha zadok-h6659h jerusalem david ahaz | What did Joatham build?
Joatham builds the upper gate and leaves the high places. Rasin and Phacee are the pair sent against Juda. The latter’s second year dates Joatham’s accession. -/
theorem joatham (king father mother burial heir : Talmud.Person → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Nat)
    (span : Talmud.Person → Catalog.Entry → Nat × Nat)
    (builds removes : Talmud.Person → String → Prop)
    (threats : Talmud.Person → List Talmud.Person)
    (crowns : king Catalog.israel = Catalog.pekah ∧ king Catalog.judah = Catalog.jotham ∧ rules Catalog.syria = Catalog.rezin)
    (line : father Catalog.pekah = Catalog.remaliah ∧ father Catalog.jotham = Catalog.uzziah)
    (maternal : mother Catalog.jotham = Catalog.jerusha ∧ father Catalog.jerusha = Catalog.«zadok-h6659h»)
    (start : date Catalog.jotham Catalog.pekah = 2 ∧ span Catalog.jotham Catalog.jerusalem = (25,16))
    (works : builds Catalog.jotham "upper gate" ∧ ¬ removes Catalog.jotham "high places")
    (enemies : threats Catalog.judah = [Catalog.rezin,Catalog.pekah])
    (endOfReign : burial Catalog.jotham = Catalog.david ∧ heir Catalog.jotham = Catalog.ahaz) :
    let years := span (king Catalog.judah) Catalog.jerusalem
  date (king Catalog.judah) (king Catalog.israel) = 2 ∧ years.1 + years.2 = 41 ∧ threats Catalog.judah = [rules Catalog.syria,king Catalog.israel] ∧ father (king Catalog.judah) ≠ father (king Catalog.israel) ∧ father (mother Catalog.jotham) = Catalog.«zadok-h6659h» ∧ builds (king Catalog.judah) "upper gate" ∧ ¬ removes (king Catalog.judah) "high places" ∧ burial Catalog.jotham = Catalog.david ∧ heir Catalog.jotham = Catalog.ahaz := by
  rw [crowns.1,crowns.2.1,crowns.2.2,line.1,line.2,maternal.1,start.2]
  exact ⟨start.1,rfl,enemies,by decide,maternal.2,works.1,works.2,endOfReign⟩

/-! 2Ki.16.1 2Ki.16.2 2Ki.16.3 2Ki.16.4 2Ki.16.5 2Ki.16.6 | judah ahaz israel pekah syria rezin jotham remaliah jerusalem david elath edom | What did Achaz do?
Achaz makes his son pass through fire. The kings of Syria and Israel attack Jerusalem without taking it. At Elath, Rasin expels the men of Juda. The Douay reading distinguishes the kingdom to which the port is restored from the Edomites who settle there. -/
theorem achaz (father king : Talmud.Person → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (like passes : Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person)
    (besiege takeTown : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (expels : Talmud.Person → Catalog.Entry → Talmud.Person)
    (restores settles : Catalog.Entry → Catalog.Entry)
    (crowns : king Catalog.judah = Catalog.ahaz ∧ king Catalog.israel = Catalog.pekah ∧ rules Catalog.syria = Catalog.rezin)
    (line : father Catalog.ahaz = Catalog.jotham ∧ father Catalog.pekah = Catalog.remaliah)
    (span : date Catalog.ahaz Catalog.pekah = 17 ∧ years Catalog.ahaz Catalog.jerusalem = 16)
    (conduct : ¬ like Catalog.ahaz Catalog.david ∧ father son = Catalog.ahaz ∧ passes Catalog.ahaz son)
    (attack : besiege Catalog.rezin Catalog.pekah Catalog.jerusalem ∧ ¬ takeTown Catalog.rezin Catalog.pekah Catalog.jerusalem)
    (harbour : expels Catalog.rezin Catalog.elath = Catalog.judah ∧ restores Catalog.elath = Catalog.syria ∧ settles Catalog.elath = Catalog.edom) :
    father (king Catalog.judah) ≠ father (king Catalog.israel) ∧ date Catalog.ahaz (king Catalog.israel) = years Catalog.ahaz Catalog.jerusalem + 1 ∧ ¬ like Catalog.ahaz Catalog.david ∧ (∃ s, father s = Catalog.ahaz ∧ passes Catalog.ahaz s) ∧ besiege (rules Catalog.syria) (king Catalog.israel) Catalog.jerusalem ∧ ¬ takeTown (rules Catalog.syria) (king Catalog.israel) Catalog.jerusalem ∧ expels (rules Catalog.syria) Catalog.elath = Catalog.judah ∧ restores Catalog.elath ≠ settles Catalog.elath := by
  rw [crowns.1,crowns.2.1,crowns.2.2,line.1,line.2,span.1,span.2,harbour.2.1,harbour.2.2]
  exact ⟨by decide,rfl,conduct.1,⟨_,conduct.2⟩,attack.1,attack.2,harbour.1,by decide⟩

/-! 2Ki.16.7 2Ki.16.8 2Ki.16.9 | assyria tiglath-pileser syria rezin ahaz israel damascus kir-h7024b | What did Achaz send Theglathphalasar?
Achaz sends silver and gold to the king he calls his master and father, asking help against Syria and Israel. The receiver captures Damascus, deports the inhabitants and kills Rasin. The destination is Cyrene in Douay and Kir in Hebrew. -/
theorem servant (king : Catalog.Entry → Talmud.Person)
    (plea : Talmud.Person → Talmud.Person → Catalog.Entry × Talmud.Person)
    (gift : Talmud.Person → Talmud.Person → List String)
    (deports : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (kills : Talmud.Person → Talmud.Person → Prop)
    (kings : king Catalog.assyria = Catalog.«tiglath-pileser» ∧ king Catalog.syria = Catalog.rezin)
    (request : plea Catalog.ahaz Catalog.«tiglath-pileser» = (Catalog.syria,Catalog.israel))
    (payment : gift Catalog.ahaz Catalog.«tiglath-pileser» = ["silver","gold"])
    (result : deports Catalog.«tiglath-pileser» Catalog.damascus = Catalog.«kir-h7024b» ∧ kills Catalog.«tiglath-pileser» Catalog.rezin) :
    let ally := king Catalog.assyria
  (gift Catalog.ahaz ally).Nodup ∧ (gift Catalog.ahaz ally).length = 2 ∧ (plea Catalog.ahaz ally).2 = Catalog.israel ∧ kills ally (king (plea Catalog.ahaz ally).1) ∧ deports ally Catalog.damascus ≠ Catalog.damascus := by
  rw [kings.1]
  dsimp only
  rw [payment,request,result.1]
  exact ⟨by decide,rfl,rfl,by simpa only [kings.2] using result.2,by decide⟩

/-! 2Ki.16.10 2Ki.16.11 2Ki.16.12 2Ki.16.13 2Ki.16.14 2Ki.16.15 2Ki.16.16 | assyria tiglath-pileser ahaz damascus uriah-h0223g | What altar did Urias build?
Achaz meets the king of Assyria at Damascus. Urias builds to the pattern Achaz sends. The great altar receives the offerings and the older bronze altar is moved north. -/
theorem altarMoved (ruler : Catalog.Entry → Talmud.Person)
    (met : Talmud.Person → Talmud.Person → Catalog.Entry)
    (pattern : Talmud.Person → Catalog.Entry → Nat)
    (sent built : Talmud.Person → Talmud.Person → Nat)
    (useFor moved : String → String)
    (king : ruler Catalog.assyria = Catalog.«tiglath-pileser»)
    (visit : met Catalog.ahaz Catalog.«tiglath-pileser» = Catalog.damascus)
    (copy : sent Catalog.ahaz Catalog.«uriah-h0223g» = pattern Catalog.ahaz Catalog.damascus)
    (work : built Catalog.«uriah-h0223g» Catalog.ahaz = sent Catalog.ahaz Catalog.«uriah-h0223g»)
    (altar : useFor "morning" = "great" ∧ moved "north" = "bronze") :
    built Catalog.«uriah-h0223g» Catalog.ahaz = pattern Catalog.ahaz (met Catalog.ahaz (ruler Catalog.assyria)) ∧ useFor "morning" ≠ moved "north" := by
  rw [king,visit,work,copy,altar.1,altar.2]
  exact ⟨rfl,by decide⟩

/-! 2Ki.16.17 2Ki.16.18 2Ki.16.19 2Ki.16.20 | ahaz musach-temple assyria judah hezekiah david | What did Achaz cut off?
Achaz removes the bases and laver. The sea changes supports, from bronze oxen to stone. The Musach and the royal entry are mentioned in connection with the king of Assyria. Ezechias succeeds Achaz. -/
theorem cutOff (support : Talmud.Person → String × String)
    (changes : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (king successor burial : Talmud.Person → Talmud.Person)
    (sea : support Catalog.ahaz = ("bronze oxen","stone"))
    (sabbath : changes Catalog.ahaz Catalog.«musach-temple» Catalog.assyria)
    (line : king Catalog.judah = Catalog.ahaz ∧ successor Catalog.ahaz = Catalog.hezekiah ∧ burial Catalog.ahaz = Catalog.david) :
    (support (king Catalog.judah)).1 ≠ (support (king Catalog.judah)).2 ∧ changes (king Catalog.judah) Catalog.«musach-temple» Catalog.assyria ∧ successor (king Catalog.judah) = Catalog.hezekiah ∧ burial (king Catalog.judah) = Catalog.david := by
  rw [line.1,sea]
  exact ⟨by decide,sabbath,line.2⟩

/-! 2Ki.17.1 2Ki.17.2 2Ki.17.3 2Ki.17.4 2Ki.17.5 2Ki.17.6 | judah ahaz israel hoshea elah-h0425i assyria shalmaneser egypt so samaria halah habor gozan media | How long was Samaria besieged?
In Osee’s ninth year Samaria falls after three years under siege. Counting inclusively gives years seven through nine. Osee had paid Salmanasar and appealed to Sua of Egypt. The exile notice distinguishes Hala, Habor, Gozan and the cities of the Medes. -/
theorem siege (king father : Talmud.Person → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (outreach pays : Talmud.Person → Talmud.Person)
    (starts : Talmud.Person → Talmud.Person → Nat)
    (duration fallen : Catalog.Entry → Talmud.Person → Nat)
    (exiles : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (first : Nat)
    (crowns : king Catalog.judah = Catalog.ahaz ∧ king Catalog.israel = Catalog.hoshea)
    (line : father Catalog.hoshea = Catalog.«elah-h0425i» ∧ starts Catalog.hoshea Catalog.ahaz = 12)
    (kings : rules Catalog.assyria = Catalog.shalmaneser ∧ rules Catalog.egypt = Catalog.so)
    (dealings : pays Catalog.hoshea = Catalog.shalmaneser ∧ outreach Catalog.hoshea = Catalog.so)
    (siegeYears : duration Catalog.samaria Catalog.hoshea = 3 ∧ fallen Catalog.samaria Catalog.hoshea = 9)
    (inclusive : first + duration Catalog.samaria Catalog.hoshea = fallen Catalog.samaria Catalog.hoshea + 1)
    (migration : exiles Catalog.israel Catalog.assyria = [Catalog.halah,Catalog.habor,Catalog.gozan,Catalog.media]) :
    first = 7 ∧ starts (king Catalog.israel) (king Catalog.judah) = 12 ∧ father (king Catalog.israel) = Catalog.«elah-h0425i» ∧ pays (king Catalog.israel) = rules Catalog.assyria ∧ outreach Catalog.hoshea = rules Catalog.egypt ∧ pays Catalog.hoshea ≠ outreach Catalog.hoshea ∧ (exiles Catalog.israel Catalog.assyria).Nodup ∧ (lastKings.getLast?).map (·.2.1) = some (fallen Catalog.samaria Catalog.hoshea) := by
  rw [siegeYears.1,siegeYears.2] at inclusive
  rw [crowns.1,crowns.2,kings.1,kings.2,dealings.1,dealings.2,migration,siegeYears.2]
  exact ⟨by omega,line.2,line.1,rfl,rfl,by decide,by decide,rfl⟩

/-! 2Ki.17.7 2Ki.17.8 2Ki.17.9 2Ki.17.10 2Ki.17.11 2Ki.17.12 | israel egypt pharaoh | Why was Israel removed?
Deliverance from Pharaoh in Egypt and the later service of forbidden objects are both attributed to the same people. The first fact alone does not imply continued fidelity. -/
theorem nations (broughtOut : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (serves : Talmud.Person → Nat → Prop)
    (forbidden : Nat → Prop)
    (exodus : broughtOut Catalog.israel Catalog.egypt Catalog.pharaoh)
    (acts : ∃ x, forbidden x ∧ serves Catalog.israel x) :
    ¬ (∀ p, broughtOut p Catalog.egypt Catalog.pharaoh → ∀ x, forbidden x → ¬ serves p x) := by
  obtain ⟨x,h,k⟩ := acts
  exact fun rule => rule _ exodus x h k

/-! 2Ki.17.13 2Ki.17.14 2Ki.17.15 2Ki.17.16 2Ki.17.17 | israel judah | Were they warned?
The warning to return is addressed to both Israel and Juda. Israel’s refusal shows why receipt of a warning cannot stand for obedience. -/
theorem warned (warnedByProphets returns : Talmud.Person → Prop)
    (call : warnedByProphets Catalog.israel ∧ warnedByProphets Catalog.judah)
    (refusal : ¬ returns Catalog.israel) :
    warnedByProphets Catalog.judah ∧ ¬ (∀ p, warnedByProphets p → returns p) := by
  exact ⟨call.2,fun rule => refusal (rule _ call.1)⟩

/-! 2Ki.17.18 2Ki.17.19 2Ki.17.20 2Ki.17.21 2Ki.17.22 2Ki.17.23 | israel david jeroboam nebat assyria tribe-judah judah | Who was left?
The division from the house of David, the rule of Jeroboam son of Nabat and exile to Assyria precede the assessment of the remnant. The tribe left in place is itself charged with disobedience. -/
theorem onlyJuda (separated : Talmud.Person → Talmud.Person → Prop)
    (king father : Talmud.Person → Talmud.Person)
    (exile : Talmud.Person → Catalog.Entry)
    (left : List Catalog.Entry)
    (tribe : Talmud.Person → Catalog.Entry)
    (obeys : Talmud.Person → Prop)
    (split : separated Catalog.israel Catalog.david)
    (rule : king Catalog.israel = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (removed : exile Catalog.israel = Catalog.assyria)
    (remnant : left = [Catalog.«tribe-judah»] ∧ tribe Catalog.judah = Catalog.«tribe-judah»)
    (fault : ¬ obeys Catalog.judah) :
    separated Catalog.israel Catalog.david ∧ father (king Catalog.israel) = Catalog.nebat ∧ exile Catalog.israel = Catalog.assyria ∧ left = [tribe Catalog.judah] ∧ ¬ (∀ p, tribe p ∈ left → obeys p) := by
  rw [rule.1,remnant.1,remnant.2]
  refine ⟨split,rule.2,removed,rfl,fun h => fault (h _ ?_)⟩
  simp [remnant.2]

/-! 2Ki.17.24 2Ki.17.25 2Ki.17.26 2Ki.17.27 2Ki.17.28 | assyria samaria israel babylon cuthah ivvah hamath sepharvaim bethel | Why were lions sent?
The Assyrian resettlement lists five places of origin. After the lions, one of the priests deported from Samaria returns to teach. His residence is Bethel. -/
theorem onePriest (sources : Catalog.Entry → Catalog.Entry → Talmud.Person → List Catalog.Entry)
    (deported lives : Nat → Catalog.Entry)
    (teaches : Nat → Prop)
    (priests : List Nat)
    (p : Nat)
    (settlers : sources Catalog.assyria Catalog.samaria Catalog.israel = [Catalog.babylon,Catalog.cuthah,Catalog.ivvah,Catalog.hamath,Catalog.sepharvaim])
    (returned : priests = [p])
    (task : deported p = Catalog.samaria ∧ lives p = Catalog.bethel ∧ teaches p) :
    let towns := sources Catalog.assyria Catalog.samaria Catalog.israel
  towns.Nodup ∧ towns.length = 5 ∧ priests.length = 1 ∧ ∀ q ∈ priests, teaches q ∧ lives q ≠ deported q ∧ lives q ∉ towns := by
  rw [settlers,returned]
  refine ⟨by decide,rfl,rfl,?_⟩
  intro q h
  have same : q = p := by simpa using h
  rw [same,task.1,task.2.1]
  exact ⟨task.2.2,by decide,by decide⟩

/-! 2Ki.17.29 2Ki.17.30 2Ki.17.31 2Ki.17.32 2Ki.17.33 | samaria babylon cuthah hamath ivvah sepharvaim adrammelech-h0152g anammelech | What gods did the nations make?
The first three peoples have one name each, the last two have two apiece. The final pair are the gods of Sepharvaim. The last verse describes service to their own gods alongside worship of the Lord. -/
theorem sevenGods (counts : Catalog.Entry → Catalog.Entry → Nat)
    (gods : Catalog.Entry → List Talmud.Person)
    (single : counts Catalog.samaria Catalog.babylon = 1 ∧ counts Catalog.samaria Catalog.cuthah = 1 ∧ counts Catalog.samaria Catalog.hamath = 1)
    (double : counts Catalog.samaria Catalog.ivvah = 2)
    (pair : gods Catalog.sepharvaim = [Catalog.«adrammelech-h0152g»,Catalog.anammelech])
    (lastCount : counts Catalog.samaria Catalog.sepharvaim = (gods Catalog.sepharvaim).length) :
    let origins := [Catalog.babylon,Catalog.cuthah,Catalog.hamath,Catalog.ivvah,Catalog.sepharvaim]
  (origins.map (counts Catalog.samaria)).sum = transplantedGods.length ∧ transplantedGods.length = 7 ∧ (gods Catalog.sepharvaim).Nodup ∧ counts Catalog.samaria Catalog.sepharvaim = counts Catalog.samaria Catalog.ivvah := by
  rw [lastCount,pair,double]
  simp [single.1,single.2.1,single.2.2,double,lastCount,pair,transplantedGods] <;> decide

/-! 2Ki.17.34 2Ki.17.35 2Ki.17.36 2Ki.17.37 2Ki.17.38 2Ki.17.39 2Ki.17.40 2Ki.17.41 | israel egypt | Did they fear the Lord?
The command given to Israel after deliverance from Egypt excludes service of other gods. The reported worship in the final verse coexists with service of idols. Distinguishing outward practice from exclusive obedience lets the two descriptions stand together. -/
theorem both (delivered : Talmud.Person → Catalog.Entry → Prop)
    (exclusive : Talmud.Person → Prop)
    (outward idols keepsLaw : Prop)
    (event : delivered Catalog.israel Catalog.egypt)
    (command : delivered Catalog.israel Catalog.egypt → exclusive Catalog.israel)
    (meaning : exclusive Catalog.israel → keepsLaw → ¬ idols)
    (practice : outward ∧ idols) :
    outward ∧ ¬ keepsLaw ∧ ¬ (outward → keepsLaw) := by
  have h : ¬ keepsLaw := fun k => meaning (command event) k practice.2
  exact ⟨practice.1,h,fun f => h (f practice.1)⟩

end Bible.TwoKingsSamaria

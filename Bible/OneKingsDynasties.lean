import Bible.Catalog

namespace Bible.OneKingsDynasties

-- Reigns in years as the chapters give them: (king, realm, years).
def reigns : List (String × String × Nat) :=
  [("Jeroboam", "Israel", 22), ("Roboam", "Juda", 17), ("Abiam", "Juda", 3), ("Asa", "Juda", 41),
   ("Nadab", "Israel", 2), ("Baasa", "Israel", 24), ("Ela", "Israel", 2), ("Amri", "Israel", 12)]

-- Houses cut off root and branch (15:29, 16:11).
def housesCutOff : List String := ["Jeroboam", "Baasa"]

/-! 1Ki.13.1 1Ki.13.2 1Ki.13.3 | judah jeroboam bethel josiah david | What did the man of God cry against the altar?
The man from Juda names a future son of David, Josias. Jeroboam stands at the altar at Bethel. The sign concerns that altar. The predicted king and the king present are different. -/
theorem josias (fromLand : Talmud.Person)
    (altar : Talmud.Person → Catalog.Entry)
    (predicts : Catalog.Entry → Talmud.Person)
    (house : Talmud.Person → Talmud.Person)
    (source : fromLand = Catalog.judah)
    (whereAt : altar Catalog.jeroboam = Catalog.bethel)
    (name : predicts Catalog.bethel = Catalog.josiah)
    (son : house Catalog.josiah = Catalog.david) :
    fromLand = Catalog.judah ∧ house (predicts (altar Catalog.jeroboam)) = Catalog.david ∧ predicts (altar Catalog.jeroboam) ≠ Catalog.jeroboam := by
  rw [whereAt,name,son]
  exact ⟨source,rfl,by decide⟩

/-! 1Ki.13.4 1Ki.13.5 1Ki.13.6 | jeroboam bethel | What happened to Jeroboam’s hand?
At Bethel, Jeroboam’s hand cannot be drawn back. After the prayer it returns to its former condition. The account distinguishes the two times. -/
theorem hand (canDraw : Talmud.Person → Catalog.Entry → Bool → Prop)
    (before : ¬ canDraw Catalog.jeroboam Catalog.bethel false)
    (after : canDraw Catalog.jeroboam Catalog.bethel true) :
    ¬ ∀ t u, canDraw Catalog.jeroboam Catalog.bethel t → canDraw Catalog.jeroboam Catalog.bethel u := by
  exact fun all => before (all _ _ after)

/-! 1Ki.13.7 1Ki.13.8 1Ki.13.9 1Ki.13.10 | bethel | What was the man of God forbidden?
The man must abstain from bread and water at Bethel and leave by a different way. A change of route alone would satisfy only one of these instructions. -/
theorem forbidden (forbidden : Catalog.Entry → List String)
    (order : forbidden Catalog.bethel = ["eat bread","drink water","return the same way"]) :
    (forbidden Catalog.bethel).length = 3 ∧ "drink water" ∈ (forbidden Catalog.bethel).erase "return the same way" := by
  rw [order]
  decide

/-! 1Ki.13.11 1Ki.13.12 1Ki.13.13 1Ki.13.14 1Ki.13.15 1Ki.13.16 1Ki.13.17 1Ki.13.18 1Ki.13.19 | bethel judah | How was he deceived?
The older prophet of Bethel reports a message for the man of Juda. The narrative calls it a lie. A reported instruction may therefore lack authority. -/
theorem deceived (reported valid : Catalog.Entry → Talmud.Person → Prop)
    (story : reported Catalog.bethel Catalog.judah)
    (falsehood : ¬ valid Catalog.bethel Catalog.judah) :
    ¬ ∀ place people, reported place people → valid place people := by
  exact fun h => falsehood (h _ _ story)

/-! 1Ki.13.20 1Ki.13.21 1Ki.13.22 1Ki.13.23 1Ki.13.24 1Ki.13.25 1Ki.13.28 | judah | What did the lion do?
The lion kills the man from Juda and stands by his body. The burial account expressly says that it ate neither the body nor the ass. -/
theorem lionStood (visitor : Talmud.Person → Nat)
    (kills eats : Nat → Prop)
    (dead : kills (visitor Catalog.judah))
    (intact : ¬ eats (visitor Catalog.judah)) :
    ¬ (∀ p, kills p → eats p) := by
  exact fun always => intact (always _ dead)

/-! 1Ki.13.26 1Ki.13.27 1Ki.13.28 1Ki.13.29 1Ki.13.30 1Ki.13.31 1Ki.13.32 | bethel samaria | Where was the old prophet to be buried?
The burial request places the old prophet’s bones beside the visitor’s. The warning is extended from Bethel to the high places in the cities of Samaria. -/
theorem beside (warned : List Catalog.Entry)
    (beside : Bool → Bool → Prop)
    (request : beside true false)
    (scope : warned = [Catalog.bethel,Catalog.samaria]) :
    beside true false ∧ Catalog.samaria ∈ warned ∧ (warned.erase Catalog.bethel).length = 1 := by
  rw [scope]
  exact ⟨request,by decide,rfl⟩

/-! 1Ki.13.33 1Ki.13.34 | jeroboam | Whom did Jeroboam make priests?
Jeroboam appoints those willing to be priests of the high places. The implication from willingness to appointment gives no converse about all priests. -/
theorem whosoever (willing : Nat → Prop)
    (appointed : Talmud.Person → Nat → Prop)
    (policy : ∀ i, willing i → appointed Catalog.jeroboam i) :
    ¬ ∃ i, willing i ∧ ¬ appointed Catalog.jeroboam i := by
  exact fun ⟨i,h,k⟩ => k (policy i h)

/-! 1Ki.14.1 1Ki.14.2 1Ki.14.3 1Ki.14.4 1Ki.14.5 1Ki.14.6 | abijah-h0029h jeroboam ahijah shiloh | Was the disguise of any use?
Jeroboam’s wife travels in disguise to Ahias of Silo about their son Abia. Though the prophet cannot see her, he identifies her on arrival. The disguise fails without an appeal to sight. -/
theorem disguise (father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (seesWife knowsWife : Talmud.Person → Talmud.Person → Prop)
    (child : father Catalog.«abijah-h0029h» = Catalog.jeroboam)
    (place : home Catalog.ahijah = Catalog.shiloh)
    (blind : ¬ seesWife Catalog.ahijah Catalog.jeroboam)
    (greeting : knowsWife Catalog.ahijah Catalog.jeroboam) :
    ∃ p, home p = Catalog.shiloh ∧ knowsWife p (father Catalog.«abijah-h0029h») ∧ ¬ seesWife p (father Catalog.«abijah-h0029h») := by
  rw [child]
  exact ⟨_,place,greeting,blind⟩

/-! 1Ki.14.7 1Ki.14.8 1Ki.14.9 1Ki.14.10 1Ki.14.11 | jeroboam israel david | What was spoken to the house of Jeroboam?
The speech recalls Jeroboam’s elevation over Israel, contrasts his conduct with David’s, and announces the removal of his house. This is a warning about his line, distinct from a count of the people of Israel. -/
theorem sweptAway (raised : Talmud.Person → Talmud.Person → Prop)
    (likeKing : Talmud.Person → Talmud.Person → Prop)
    (survivors : Talmud.Person → Nat)
    (called : raised Catalog.jeroboam Catalog.israel)
    (unlike : ¬ likeKing Catalog.jeroboam Catalog.david)
    (sentence : survivors Catalog.jeroboam = 0) :
    ∃ p, raised p Catalog.israel ∧ ¬ likeKing p Catalog.david ∧ ¬ 0 < survivors p := by
  exact ⟨_,called,unlike,by omega⟩

/-! 1Ki.14.1 1Ki.14.12 1Ki.14.13 1Ki.14.14 1Ki.14.15 1Ki.14.16 | jeroboam abijah-h0029h israel euphrates | Why would the child alone be buried?
Abia is the exception in Jeroboam’s house with respect to burial. The separate warning about Israel compares its shaking with a reed in water and announces scattering beyond the river. -/
theorem goodThing (family : Talmud.Person → Talmud.Person → Prop)
    (buried : Talmud.Person → Prop)
    (beyond : Talmud.Person → Catalog.Entry → Prop)
    (son : family Catalog.jeroboam Catalog.«abijah-h0029h»)
    (only : ∀ p, family Catalog.jeroboam p → (buried p ↔ p = Catalog.«abijah-h0029h»))
    (exile : beyond Catalog.israel Catalog.euphrates) :
    buried Catalog.«abijah-h0029h» ∧ (∀ p, family Catalog.jeroboam p → buried p → p = Catalog.«abijah-h0029h») ∧ beyond Catalog.israel Catalog.euphrates := by
  exact ⟨(only _ son).mpr rfl,fun p h => (only p h).mp,exile⟩

/-! 1Ki.14.17 1Ki.14.18 1Ki.14.19 1Ki.14.20 | ahijah tirzah jeroboam israel nadab-h5070h | How long did Jeroboam reign?
The child dies at Thersa as Ahias predicted. Jeroboam’s reported reign over Israel is twenty-two years and Nadab succeeds him. -/
theorem jeroboam (years : Talmud.Person → Talmud.Person → Nat)
    (nextKing : Talmud.Person → Talmud.Person)
    (prediction : Talmud.Person → Catalog.Entry → Prop)
    (death : prediction Catalog.ahijah Catalog.tirzah)
    (reign : years Catalog.jeroboam Catalog.israel = 22)
    (heir : nextKing Catalog.jeroboam = Catalog.«nadab-h5070h») :
    prediction Catalog.ahijah Catalog.tirzah ∧ reigns.head? = some ("Jeroboam","Israel",years Catalog.jeroboam Catalog.israel) ∧ nextKing Catalog.jeroboam ≠ Catalog.jeroboam := by
  rw [reign,heir]
  exact ⟨death,rfl,by decide⟩

/-! 1Ki.14.21 1Ki.14.22 1Ki.14.23 1Ki.14.24 | rehoboam solomon naamah ammon judah jerusalem israel | How old was Roboam?
Roboam son of Solomon is forty-one at accession and reigns seventeen years in Jerusalem. Their sum is fifty-eight. These integer year counts alone do not give an exact age in days. His mother is Naama the Ammonitess. -/
theorem roboam (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (age : Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (chosen : Catalog.Entry → Talmud.Person → Prop)
    (birth : parents Catalog.rehoboam = (Catalog.solomon,Catalog.naamah))
    (nation : people Catalog.naamah = Catalog.ammon)
    (start : age Catalog.rehoboam = 41)
    (reign : years Catalog.rehoboam Catalog.judah Catalog.jerusalem = 17)
    (city : chosen Catalog.jerusalem Catalog.israel) :
    people (parents Catalog.rehoboam).2 = Catalog.ammon ∧ chosen Catalog.jerusalem Catalog.israel ∧ age Catalog.rehoboam + years Catalog.rehoboam Catalog.judah Catalog.jerusalem = 58 := by
  rw [birth,start,reign]
  exact ⟨nation,city,rfl⟩

/-! 1Ki.14.25 1Ki.14.26 1Ki.14.27 1Ki.14.28 | egypt shishak jerusalem solomon rehoboam | What replaced the gold shields?
Sesac of Egypt takes Solomon’s shields from Jerusalem. Roboam replaces them in the guard’s service with shields of brass. The material changes even though the function continues. -/
theorem brass (king : Catalog.Entry → Talmud.Person)
    (takes : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (material : Talmud.Person → String)
    (enemy : king Catalog.egypt = Catalog.shishak)
    (loss : takes Catalog.shishak Catalog.jerusalem Catalog.solomon)
    (old : material Catalog.solomon = "gold")
    (new : material Catalog.rehoboam = "brass") :
    takes (king Catalog.egypt) Catalog.jerusalem Catalog.solomon ∧ material Catalog.solomon ≠ material Catalog.rehoboam := by
  rw [enemy,old,new]
  exact ⟨loss,by decide⟩

/-! 1Ki.14.29 1Ki.14.30 1Ki.14.31 | rehoboam jeroboam judah abijah naamah ammon david | Was there peace between the kings?
The notice of war concerns Roboam and Jeroboam. The succession notice moves to Abiam of Juda. Roboam’s mother is again identified as Naama the Ammonitess. -/
theorem always (war : Talmud.Person → Talmud.Person → Prop)
    (nextKing : Talmud.Person → Talmud.Person → Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (people city : Talmud.Person → Catalog.Entry)
    (strife : war Catalog.rehoboam Catalog.jeroboam)
    (heir : nextKing Catalog.judah Catalog.rehoboam = Catalog.abijah)
    (line : mother Catalog.rehoboam = Catalog.naamah ∧ people Catalog.naamah = Catalog.ammon)
    (burial : city Catalog.rehoboam = city Catalog.david) :
    war Catalog.rehoboam Catalog.jeroboam ∧ nextKing Catalog.judah Catalog.rehoboam ≠ Catalog.jeroboam ∧ people (mother Catalog.rehoboam) = Catalog.ammon ∧ city Catalog.rehoboam = city Catalog.david := by
  rw [heir,line.1]
  exact ⟨strife,by decide,line.2,burial⟩

/-! 1Ki.15.1 1Ki.15.2 1Ki.15.3 1Ki.15.4 1Ki.15.5 1Ki.15.6 1Ki.15.7 1Ki.15.8 | abijah rehoboam maacah-h4601k absalom jeroboam nebat judah jerusalem asa david uriah heth | How long did Abiam reign?
Abiam succeeds Roboam in Juda and reigns three years in Jerusalem. The notice names Maacha daughter of Abessalom and dates the accession by Jeroboam son of Nabat. The comparison with David expressly excepts the matter of Urias the Hethite. -/
theorem abiam (father mother nextKing : Talmud.Person → Talmud.Person)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (exception : Talmud.Person → Talmud.Person)
    (ofHouse : Talmud.Person → Talmud.Person)
    (parents : father Catalog.abijah = Catalog.rehoboam ∧ mother Catalog.abijah = Catalog.«maacah-h4601k»)
    (line : father Catalog.«maacah-h4601k» = Catalog.absalom ∧ father Catalog.jeroboam = Catalog.nebat)
    (reign : years Catalog.abijah Catalog.judah Catalog.jerusalem = 3)
    (son : nextKing Catalog.abijah = Catalog.asa)
    (limit : exception Catalog.david = Catalog.uriah ∧ ofHouse Catalog.uriah = Catalog.heth) :
    father (mother Catalog.abijah) = Catalog.absalom ∧ father Catalog.abijah ≠ father Catalog.jeroboam ∧ (reigns.find? (·.1 = "Abiam")).map (·.2.2) = some (years Catalog.abijah Catalog.judah Catalog.jerusalem) ∧ ofHouse (exception Catalog.david) = Catalog.heth ∧ nextKing Catalog.abijah = Catalog.asa := by
  rw [parents.2,parents.1,line.1,line.2,reign,limit.1]
  exact ⟨rfl,by decide,by decide,limit.2,son⟩

/-! 1Ki.15.9 1Ki.15.10 1Ki.15.11 1Ki.15.12 1Ki.15.13 1Ki.15.14 1Ki.15.15 | asa jeroboam israel judah jerusalem david maacah-h4601k absalom kidron | What did Asa remove?
Asa begins in the twentieth year of Jeroboam of Israel and reigns forty-one years in Jerusalem. The account praises his conduct like David’s. He removes Maacha from office and burns the image by Cedron. -/
theorem asaRemoved (acc : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (father : Talmud.Person → Talmud.Person)
    (likeKing removes : Talmud.Person → Talmud.Person → Prop)
    (burnedAt : Talmud.Person → Catalog.Entry)
    (start : acc Catalog.asa Catalog.jeroboam Catalog.israel = 20)
    (span : years Catalog.asa Catalog.judah Catalog.jerusalem = 41)
    (standard : likeKing Catalog.asa Catalog.david)
    (line : father Catalog.«maacah-h4601k» = Catalog.absalom)
    (dismiss : removes Catalog.asa Catalog.«maacah-h4601k»)
    (fire : burnedAt Catalog.asa = Catalog.kidron) :
    years Catalog.asa Catalog.judah Catalog.jerusalem = 2 * acc Catalog.asa Catalog.jeroboam Catalog.israel + 1 ∧ likeKing Catalog.asa Catalog.david ∧ (∃ p, father p = Catalog.absalom ∧ removes Catalog.asa p) ∧ burnedAt Catalog.asa = Catalog.kidron := by
  rw [start,span]
  exact ⟨rfl,standard,⟨_,line,dismiss⟩,fire⟩

/-! 1Ki.15.16 1Ki.15.17 1Ki.15.18 1Ki.15.19 1Ki.15.20 1Ki.15.21 | judah asa israel baasha syria damascus ben-hadad tabrimmon hezion ijon dan abel-beth-maacah chinnereth naphtali ramah tirzah | Why did Baasa leave off building Rama?
Benadad of Damascus responds to Asa of Juda. Strikes on the northern towns of Israel interrupt Baasa’s work at Rama. Baasa returns to Thersa. The two paternal links in Asa’s letter run through Tabremon to Hezion. -/
theorem leftOff (king father : Talmud.Person → Talmud.Person)
    (inSyria : Catalog.Entry → Catalog.Entry → Talmud.Person)
    (strikes : Talmud.Person → List Catalog.Entry)
    (region : Catalog.Entry → Talmud.Person)
    (leaves : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (two : king Catalog.judah = Catalog.asa ∧ king Catalog.israel = Catalog.baasha)
    (court : inSyria Catalog.syria Catalog.damascus = Catalog.«ben-hadad»)
    (line : father Catalog.«ben-hadad» = Catalog.tabrimmon ∧ father Catalog.tabrimmon = Catalog.hezion)
    (attack : strikes Catalog.«ben-hadad» = [Catalog.ijon,Catalog.dan,Catalog.«abel-beth-maacah»,Catalog.chinnereth])
    (land : region Catalog.chinnereth = Catalog.naphtali)
    (stopped : leaves Catalog.baasha = (Catalog.ramah,Catalog.tirzah)) :
    king Catalog.judah ≠ king Catalog.israel ∧ father (father (inSyria Catalog.syria Catalog.damascus)) = Catalog.hezion ∧ (∃ p ∈ strikes Catalog.«ben-hadad», region p = Catalog.naphtali) ∧ leaves (king Catalog.israel) = (Catalog.ramah,Catalog.tirzah) := by
  rw [two.1,two.2,court,line.1,line.2,attack]
  exact ⟨by decide,rfl,⟨Catalog.chinnereth,by decide,land⟩,stopped⟩

/-! 1Ki.15.22 1Ki.15.23 1Ki.15.24 | baasha ramah asa judah geba mizpah benjamin david jehoshaphat | What did Asa build with Rama’s stones?
Asa calls all Juda to remove stones and timber from the works of Baasa at Rama. The two new destinations are Gabaa of Benjamin and Maspha. Josaphat succeeds Asa after his burial in David’s city. -/
theorem rebuilt (built : Talmud.Person → Catalog.Entry)
    (reuse : Talmud.Person → Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (ofTribe : Catalog.Entry → Talmud.Person)
    (nextKing : Talmud.Person → Talmud.Person)
    (burial : Talmud.Person → Talmud.Person)
    (site : built Catalog.baasha = Catalog.ramah)
    (order : reuse Catalog.asa Catalog.judah Catalog.ramah = [Catalog.geba,Catalog.mizpah])
    (land : ofTribe Catalog.geba = Catalog.benjamin)
    (close : burial Catalog.asa = Catalog.david ∧ nextKing Catalog.asa = Catalog.jehoshaphat) :
    let towns := reuse Catalog.asa Catalog.judah (built Catalog.baasha)
  towns.length = 2 ∧ (∃ p ∈ towns, ofTribe p = Catalog.benjamin) ∧ Catalog.ramah ∉ towns ∧ burial Catalog.asa = Catalog.david ∧ nextKing Catalog.asa = Catalog.jehoshaphat := by
  rw [site,order]
  exact ⟨rfl,⟨Catalog.geba,by decide,land⟩,by decide,close⟩

/-! 1Ki.15.25 1Ki.15.26 1Ki.15.27 1Ki.15.28 1Ki.15.29 1Ki.15.30 1Ki.15.31 | judah asa israel nadab-h5070h jeroboam gibbethon philistia baasha ahijah-h0281i issachar ahijah shiloh | Did any of Jeroboam’s house remain?
Nadab son of Jeroboam falls at Gebbethon in Philistine territory. Baasa’s father Ahias of Issachar and the prophet Ahias of Silo have distinct roles. The account understands the destruction of Jeroboam’s house as fulfillment of the prophecy. -/
theorem noneLeft (father tribe king : Talmud.Person → Talmud.Person)
    (land : Catalog.Entry → Catalog.Entry)
    (place : Talmud.Person → Catalog.Entry)
    (survivors : Talmud.Person → Nat)
    (kings : king Catalog.judah = Catalog.asa ∧ king Catalog.israel = Catalog.«nadab-h5070h»)
    (line : father Catalog.«nadab-h5070h» = Catalog.jeroboam)
    (death : place Catalog.«nadab-h5070h» = Catalog.gibbethon ∧ land Catalog.gibbethon = Catalog.philistia)
    (slayer : father Catalog.baasha = Catalog.«ahijah-h0281i» ∧ tribe Catalog.«ahijah-h0281i» = Catalog.issachar)
    (prophet : place Catalog.ahijah = Catalog.shiloh)
    (house : survivors Catalog.jeroboam = 0) :
    king Catalog.judah ≠ king Catalog.israel ∧ land (place (king Catalog.israel)) = Catalog.philistia ∧ tribe (father Catalog.baasha) = Catalog.issachar ∧ father Catalog.baasha ≠ Catalog.ahijah ∧ place Catalog.ahijah = Catalog.shiloh ∧ survivors (father (king Catalog.israel)) = 0 := by
  rw [kings.1,kings.2,death.1,slayer.1,line]
  exact ⟨by decide,death.2,slayer.2,by decide,prophet,house⟩

/-! 1Ki.15.32 1Ki.15.33 1Ki.15.34 | baasha ahijah-h0281i judah asa israel tirzah jeroboam | How long did Baasa reign?
Baasa son of Ahias reigns over Israel at Thersa for twenty-four years during Asa’s reign in Juda. Although he cut off Jeroboam’s house, he continues in Jeroboam’s way. -/
theorem baasa (father king : Talmud.Person → Talmud.Person)
    (time : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (follows war : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.baasha = Catalog.«ahijah-h0281i»)
    (south : king Catalog.judah = Catalog.asa)
    (conflict : war Catalog.asa Catalog.baasha)
    (years : time Catalog.baasha Catalog.israel Catalog.tirzah = 24)
    (way : follows Catalog.baasha Catalog.jeroboam) :
    ∃ p, father p = Catalog.«ahijah-h0281i» ∧ war (king Catalog.judah) p ∧ follows p Catalog.jeroboam ∧ (reigns.find? (·.1 = "Baasa")).map (·.2.2) = some (time p Catalog.israel Catalog.tirzah) := by
  rw [south]
  exact ⟨_,line,conflict,way,by rw [years]; decide⟩

/-! 1Ki.16.1 1Ki.16.2 1Ki.16.3 1Ki.16.4 1Ki.16.5 1Ki.16.6 1Ki.16.7 | jehu-h3058g hanani baasha jeroboam nebat israel tirzah elah | What did Jehu son of Hanani say to Baasa?
Jehu son of Hanani announces the same fate for the line of Baasa as for that of Jeroboam son of Nabat. Ela nevertheless succeeds his father at Thersa. The prediction concerns the later end of the line. -/
theorem likeJeroboam (father : Talmud.Person → Talmud.Person)
    (word : Talmud.Person → Talmud.Person → Prop)
    (endOf : Talmud.Person → Nat)
    (successor : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person)
    (prophet : father Catalog.«jehu-h3058g» = Catalog.hanani ∧ word Catalog.«jehu-h3058g» Catalog.baasha)
    (line : father Catalog.jeroboam = Catalog.nebat)
    (threat : endOf Catalog.baasha = endOf Catalog.jeroboam)
    (heir : successor Catalog.baasha Catalog.israel Catalog.tirzah = Catalog.elah) :
    (∃ p, father p = Catalog.hanani ∧ word p Catalog.baasha) ∧ (∃ k, father k = Catalog.nebat ∧ endOf k = endOf Catalog.baasha) ∧ successor Catalog.baasha Catalog.israel Catalog.tirzah ≠ Catalog.jeroboam := by
  rw [heir]
  exact ⟨⟨_,prophet⟩,⟨_,line,threat.symm⟩,by decide⟩

/-! 1Ki.16.8 1Ki.16.9 1Ki.16.10 1Ki.16.11 1Ki.16.12 1Ki.16.13 1Ki.16.14 | elah baasha zimri tirzah arza asa judah israel jehu-h3058g | Where was Ela slain?
Zambri kills Ela son of Baasa at Arsa’s house in Thersa. The reign is counted as two years, with accession and death in successive regnal years of Asa. The destruction recalls Jehu’s warning. -/
theorem ela (father : Talmud.Person → Talmud.Person)
    (attack : Talmud.Person → Talmud.Person → Catalog.Entry × Talmud.Person)
    (dates : Talmud.Person → Talmud.Person → Talmud.Person → Nat × Nat)
    (prophecy : Talmud.Person → Talmud.Person → Prop)
    (king : Talmud.Person → Talmud.Person)
    (line : father Catalog.elah = Catalog.baasha)
    (place : attack Catalog.zimri Catalog.elah = (Catalog.tirzah,Catalog.arza))
    (whenAt : dates Catalog.asa Catalog.judah Catalog.elah = (26,27))
    (who : king Catalog.israel = Catalog.elah)
    (word : prophecy Catalog.«jehu-h3058g» Catalog.baasha) :
    let y := dates Catalog.asa Catalog.judah (king Catalog.israel)
  y.2 - y.1 + 1 = 2 ∧ attack Catalog.zimri (king Catalog.israel) = (Catalog.tirzah,Catalog.arza) ∧ prophecy Catalog.«jehu-h3058g» (father (king Catalog.israel)) := by
  rw [who,whenAt,line]
  exact ⟨rfl,place,word⟩

/-! 1Ki.16.15 1Ki.16.16 1Ki.16.17 1Ki.16.18 1Ki.16.19 1Ki.16.20 | asa judah zimri tirzah israel gibbethon omri philistia jeroboam | How long did Zambri reign?
In Asa’s twenty-seventh year Zambri’s reign at Thersa lasts a week. The army of Israel at the Philistine town of Gebbethon makes Amri king. The indictment recalls Jeroboam. -/
theorem sevenDays (year : Talmud.Person → Talmud.Person → Nat)
    (days : Talmud.Person → Catalog.Entry → Nat)
    (elects : Talmud.Person → Catalog.Entry → Talmud.Person)
    (land : Catalog.Entry → Catalog.Entry)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (date : year Catalog.asa Catalog.judah = 27)
    (span : days Catalog.zimri Catalog.tirzah = 7)
    (camp : elects Catalog.israel Catalog.gibbethon = Catalog.omri ∧ land Catalog.gibbethon = Catalog.philistia)
    (way : follows Catalog.zimri Catalog.jeroboam) :
    year Catalog.asa Catalog.judah = 27 ∧ days Catalog.zimri Catalog.tirzah = 7 ∧ (∃ town, land town = Catalog.philistia ∧ elects Catalog.israel town ≠ Catalog.zimri) ∧ follows Catalog.zimri Catalog.jeroboam := by
  exact ⟨date,span,⟨_,camp.2,by rw [camp.1]; decide⟩,way⟩

/-! 1Ki.16.21 1Ki.16.22 1Ki.16.23 1Ki.16.24 | tibni ginath omri judah asa israel tirzah shemer-h8106a samaria | What did Amri pay for Samaria?
Amri prevails over Thebni son of Gineth. Of his twelve years over Israel six are at Thersa. He buys the hill of Samaria from Semer for two talents of silver. -/
theorem samaria (father king : Talmud.Person → Talmud.Person)
    (prevails : Talmud.Person → Talmud.Person → Prop)
    (years : Talmud.Person → Talmud.Person → Nat)
    (localTime : Talmud.Person → Catalog.Entry → Nat)
    (cost : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (competitor : father Catalog.tibni = Catalog.ginath ∧ prevails Catalog.omri Catalog.tibni)
    (date : king Catalog.judah = Catalog.asa)
    (whole : years Catalog.omri Catalog.israel = 12)
    (first : localTime Catalog.omri Catalog.tirzah = 6)
    (paid : cost Catalog.omri Catalog.«shemer-h8106a» Catalog.samaria = 2) :
    (∃ p, father p = Catalog.ginath ∧ prevails Catalog.omri p) ∧ king Catalog.judah ≠ Catalog.omri ∧ years Catalog.omri Catalog.israel - localTime Catalog.omri Catalog.tirzah = 6 ∧ cost Catalog.omri Catalog.«shemer-h8106a» Catalog.samaria = 2 := by
  rw [date,whole,first]
  exact ⟨⟨_,competitor⟩,by decide,rfl,paid⟩

/-! 1Ki.16.25 1Ki.16.26 1Ki.16.27 1Ki.16.28 | jeroboam omri israel nebat samaria ahab | How wicked was Amri?
Amri is compared with all his predecessors in Israel. This includes Jeroboam son of Nabat. Achab follows Amri in Samaria, so the comparison does not rely on a judgment about his successor. -/
theorem worse (father : Talmud.Person → Talmud.Person)
    (prior : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (worse : Talmud.Person → Talmud.Person → Prop)
    (nextKing : Talmud.Person → Catalog.Entry → Talmud.Person)
    (earlier : prior Catalog.jeroboam Catalog.omri Catalog.israel)
    (line : father Catalog.jeroboam = Catalog.nebat)
    (all : ∀ p, prior p Catalog.omri Catalog.israel → worse Catalog.omri p)
    (after : nextKing Catalog.omri Catalog.samaria = Catalog.ahab) :
    ∃ p, father p = Catalog.nebat ∧ worse Catalog.omri p ∧ p ≠ nextKing Catalog.omri Catalog.samaria := by
  rw [after]
  exact ⟨_,line,all _ earlier,by decide⟩

/-! 1Ki.16.29 1Ki.16.30 1Ki.16.31 1Ki.16.32 1Ki.16.33 | ahab omri jeroboam nebat jezebel ethbaal sidon asa judah israel samaria | Whom did Achab marry?
Achab, son of Amri, succeeds in Israel in Asa’s thirty-eighth year in Juda. His marriage to Jezabel connects him with Ethbaal of Sidon. The passage also names Jeroboam son of Nabat and the cult of Baal in Samaria. -/
theorem jezabel (father wife : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (line : father Catalog.ahab = Catalog.omri ∧ father Catalog.jeroboam = Catalog.nebat)
    (marriage : wife Catalog.ahab = Catalog.jezebel ∧ father Catalog.jezebel = Catalog.ethbaal)
    (sidon : king Catalog.sidon = Catalog.ethbaal)
    (start : date Catalog.ahab Catalog.asa Catalog.judah = 38)
    (span : years Catalog.ahab Catalog.israel Catalog.samaria = 22) :
    father (wife Catalog.ahab) = king Catalog.sidon ∧ father Catalog.ahab ≠ father Catalog.jeroboam ∧ (date Catalog.ahab Catalog.asa Catalog.judah,years Catalog.ahab Catalog.israel Catalog.samaria) = (38,22) := by
  rw [marriage.1,marriage.2,sidon,line.1,line.2,start,span]
  decide

/-! Jos.6.26 1Ki.16.34 | hiel bethel jericho joshua nun abiram-h0048h segub-h7687g | What did the rebuilding of Jericho cost?
Hiel from Bethel lays the foundations of Jericho at the cost of his firstborn Abiram and sets its gates at the cost of his youngest son Segub. Both ordered roles correspond to the warning of Josue son of Nun. -/
theorem jericho (home town : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (atWork : Talmud.Person → Bool → Talmud.Person)
    (sons : Talmud.Person → Talmud.Person × Talmud.Person)
    (warning : Talmud.Person → Catalog.Entry → Bool → String)
    (origin : home Catalog.hiel = Catalog.bethel ∧ town Catalog.hiel = Catalog.jericho)
    (prophet : father Catalog.joshua = Catalog.nun)
    (roles : warning Catalog.joshua Catalog.jericho false = "firstborn" ∧ warning Catalog.joshua Catalog.jericho true = "youngest")
    (line : sons Catalog.hiel = (Catalog.«abiram-h0048h»,Catalog.«segub-h7687g»))
    (cost : atWork Catalog.hiel false = Catalog.«abiram-h0048h» ∧ atWork Catalog.hiel true = Catalog.«segub-h7687g») :
    home Catalog.hiel ≠ town Catalog.hiel ∧ father Catalog.joshua = Catalog.nun ∧ (∀ gate, atWork Catalog.hiel gate = if warning Catalog.joshua (town Catalog.hiel) gate = "firstborn" then (sons Catalog.hiel).1 else (sons Catalog.hiel).2) ∧ atWork Catalog.hiel false ≠ atWork Catalog.hiel true := by
  rw [origin.1,origin.2,line,cost.1,cost.2]
  refine ⟨by decide,prophet,?_,by decide⟩
  intro gate
  cases gate <;> simp [roles.1,roles.2,cost.1,cost.2]

end Bible.OneKingsDynasties

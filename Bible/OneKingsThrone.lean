import Bible.Catalog

namespace Bible.OneKingsThrone

-- Those who sided with Adonias, and those who did not (1:7–8).
def withAdonias : List String := ["Joab", "Abiathar"]
def notWithAdonias : List String := ["Sadoc", "Banaias", "Nathan", "Semei", "Rei"]

-- The twelve governors, one for each month (4:8–19).
def governors : List String :=
  ["Benhur", "Bendecar", "Benhesed", "Benabinadab", "Bana", "Bengaber",
   "Ahinadab", "Achimaas", "Baana", "Josaphat", "Semei", "Gaber"]

/-! 1Ki.1.1 1Ki.1.2 1Ki.1.3 1Ki.1.4 | israel abishag shunammites david | Did the king know Abisag?
The search in Israel finds Abisag the Sunamitess. She serves David. Her service is compatible with the explicit denial that he knew her. -/
theorem knewNot (found : Talmud.Person → Talmud.Person)
    (fromPeople : Talmud.Person → Catalog.Entry)
    (serves knew : Talmud.Person → Talmud.Person → Prop)
    (search : found Catalog.israel = Catalog.abishag)
    (origin : fromPeople Catalog.abishag = Catalog.shunammites)
    (work : serves Catalog.abishag Catalog.david)
    (limit : ¬ knew Catalog.david Catalog.abishag) :
    fromPeople (found Catalog.israel) = Catalog.shunammites ∧ serves (found Catalog.israel) Catalog.david ∧ ¬ knew Catalog.david (found Catalog.israel) := by
  grind

/-! 1Ki.1.5 1Ki.1.6 1Ki.1.7 1Ki.1.8 | adonijah haggith absalom joab zeruiah benaiah jehoiada-h3077g abiathar zadok nathan shimei-h8096i rei david | Who went with Adonias?
Adonias, son of Haggith, follows Absalom in birth order. Joab son of Sarvia and Abiathar give support. Five named men of David withhold it, including Banaias son of Joiada. -/
theorem sides (mother after father : Talmud.Person → Talmud.Person)
    (side : Talmud.Person → Bool → List Talmud.Person)
    (birth : mother Catalog.adonijah = Catalog.haggith ∧ after Catalog.absalom = Catalog.adonijah)
    (kin : mother Catalog.joab = Catalog.zeruiah ∧ father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (yes : side Catalog.adonijah true = [Catalog.joab,Catalog.abiathar])
    (no : side Catalog.adonijah false = [Catalog.zadok,Catalog.benaiah,Catalog.nathan,Catalog.«shimei-h8096i»,Catalog.rei])
    (king : father Catalog.adonijah = Catalog.david) :
    mother (after Catalog.absalom) = Catalog.haggith ∧ father (after Catalog.absalom) = Catalog.david ∧ (side Catalog.adonijah true).length = withAdonias.length ∧ (side Catalog.adonijah false).length = notWithAdonias.length ∧ (∀ x ∈ side Catalog.adonijah true, x ∉ side Catalog.adonijah false) ∧ (∃ p ∈ side Catalog.adonijah true, mother p = Catalog.zeruiah) ∧ (∃ p ∈ side Catalog.adonijah false, father p = Catalog.«jehoiada-h3077g») := by
  rw [birth.2,birth.1,king,yes,no]
  exact ⟨rfl,rfl,rfl,rfl,by decide,⟨Catalog.joab,by decide,kin.1⟩,⟨Catalog.benaiah,by decide,kin.2⟩⟩

/-! 1Ki.1.9 1Ki.1.10 | adonijah zoheleth en-rogel judah solomon nathan benaiah | Whom did Adonias leave out?
The feast is by Zoheleth near Rogel. The invitation to the royal sons has an explicit exception in Solomon. Nathan and Banaias are also absent from the invitation. -/
theorem leftOut (stone : Talmud.Person → Catalog.Entry)
    (near : Catalog.Entry → Catalog.Entry)
    (invited : Talmud.Person → Talmud.Person → Prop)
    (royal : Talmud.Person → Prop)
    (site : stone Catalog.adonijah = Catalog.zoheleth)
    (spring : near Catalog.zoheleth = Catalog.«en-rogel»)
    (men : invited Catalog.adonijah Catalog.judah)
    (son : royal Catalog.solomon)
    (exceptions : ¬ invited Catalog.adonijah Catalog.nathan ∧ ¬ invited Catalog.adonijah Catalog.benaiah ∧ ¬ invited Catalog.adonijah Catalog.solomon) :
    near (stone Catalog.adonijah) = Catalog.«en-rogel» ∧ invited Catalog.adonijah Catalog.judah ∧ ¬ (∀ p, royal p → invited Catalog.adonijah p) ∧ ¬ invited Catalog.adonijah Catalog.nathan ∧ ¬ invited Catalog.adonijah Catalog.benaiah := by
  grind

/-! 1Ki.1.11 1Ki.1.12 1Ki.1.13 1Ki.1.14 | adonijah haggith solomon bathsheba nathan david | What was Nathan’s plan?
Nathan tells Bethsabee that Adonias son of Haggith reigns. She is to remind David of the oath about Solomon. Nathan will follow and confirm her words. -/
theorem twoWitnesses (mother : Talmud.Person → Talmud.Person)
    (plan : Talmud.Person → Talmud.Person → List Talmud.Person)
    (claim : mother Catalog.adonijah = Catalog.haggith)
    (heir : mother Catalog.solomon = Catalog.bathsheba)
    (order : plan Catalog.nathan Catalog.david = [Catalog.bathsheba,Catalog.nathan]) :
    plan Catalog.nathan Catalog.david = [mother Catalog.solomon,Catalog.nathan] ∧ some (mother Catalog.adonijah) ≠ (plan Catalog.nathan Catalog.david).head? := by
  rw [order,claim,heir]
  decide

/-! 1Ki.1.15 1Ki.1.16 1Ki.1.17 1Ki.1.18 1Ki.1.19 1Ki.1.20 1Ki.1.21 | abishag shunammites adonijah abiathar joab israel david bathsheba solomon | What did Bethsabee fear?
Abisag serves the king. Bethsabee fears for herself and Solomon if David dies with the succession unresolved. She describes an invitation that includes Abiathar and Joab but excludes Solomon. -/
theorem offenders (people : Talmud.Person → Catalog.Entry)
    (atFeast : Talmud.Person → List Talmud.Person)
    (awaits : Talmud.Person → Talmud.Person)
    (danger : Talmud.Person → Prop)
    (maid : people Catalog.abishag = Catalog.shunammites)
    (invited : atFeast Catalog.adonijah = [Catalog.abiathar,Catalog.joab])
    (decision : awaits Catalog.israel = Catalog.david)
    (unresolved : Prop)
    (fear : ∀ p, p ∈ [Catalog.bathsheba,Catalog.solomon] → unresolved → danger p) :
    people Catalog.abishag = Catalog.shunammites ∧ Catalog.solomon ∉ atFeast Catalog.adonijah ∧ awaits Catalog.israel = Catalog.david ∧ (unresolved → danger Catalog.bathsheba ∧ danger Catalog.solomon) := by
  rw [invited]
  exact ⟨maid,by decide,decision,fun h => ⟨fear _ (by simp) h,fear _ (by simp) h⟩⟩

/-! 1Ki.1.22 1Ki.1.23 1Ki.1.24 1Ki.1.25 1Ki.1.26 1Ki.1.27 | abiathar adonijah benaiah jehoiada-h3077g zadok nathan solomon | How did Nathan put the question?
Nathan contrasts Abiathar’s invitation with the omission of Sadoc, Banaias, himself and Solomon. Membership in the priesthood alone does not predict the invitation. -/
theorem question (guest priest : Talmud.Person → Prop)
    (byWhom father : Talmud.Person → Talmud.Person)
    (host : byWhom Catalog.abiathar = Catalog.adonijah)
    (line : father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (included : guest Catalog.abiathar)
    (two : priest Catalog.abiathar ∧ priest Catalog.zadok)
    (excluded : ∀ p ∈ [Catalog.nathan,Catalog.zadok,Catalog.benaiah,Catalog.solomon], ¬ guest p) :
    (∃ p, priest p ∧ guest p ∧ byWhom p = Catalog.adonijah) ∧ (∃ p, priest p ∧ ¬ guest p) ∧ (∃ p, father p = Catalog.«jehoiada-h3077g» ∧ ¬ guest p) := by
  exact ⟨⟨_,two.1,included,host⟩,⟨_,two.2,excluded _ (by simp)⟩,⟨_,line,excluded _ (by simp)⟩⟩

/-! 1Ki.1.28 1Ki.1.29 1Ki.1.30 1Ki.1.31 | david bathsheba israel solomon | What did David swear again?
David renews to Bethsabee his oath that Solomon will reign after him. He says he will act that very day. -/
theorem swornAgain (oath : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person)
    (today : Talmud.Person → Talmud.Person)
    (swore : oath Catalog.david Catalog.bathsheba Catalog.israel = Catalog.solomon)
    (renews : today Catalog.david = oath Catalog.david Catalog.bathsheba Catalog.israel) :
    today Catalog.david = Catalog.solomon := by
  grind

/-! 1Ki.1.32 1Ki.1.33 1Ki.1.34 1Ki.1.35 1Ki.1.36 1Ki.1.37 | david zadok nathan benaiah solomon gihon-spring jehoiada-h3077g israel judah | Where was Solomon anointed?
David calls Sadoc, Nathan and Banaias. He gives the first two the task of anointing Solomon at Gihon. The appointment concerns both Israel and Juda. -/
theorem anointers (call : Talmud.Person → List Talmud.Person)
    (anoint : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (overPeople : Talmud.Person → List Talmud.Person)
    (orders : call Catalog.david = [Catalog.zadok,Catalog.nathan,Catalog.benaiah])
    (office : anoint Catalog.solomon Catalog.«gihon-spring» = [Catalog.zadok,Catalog.nathan])
    (son : father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (scope : overPeople Catalog.solomon = [Catalog.israel,Catalog.judah]) :
    (anoint Catalog.solomon Catalog.«gihon-spring») = (call Catalog.david).take 2 ∧ (∃ p ∈ call Catalog.david, father p = Catalog.«jehoiada-h3077g» ∧ p ∉ anoint Catalog.solomon Catalog.«gihon-spring») ∧ (overPeople Catalog.solomon).Nodup := by
  rw [office,orders,scope]
  exact ⟨rfl,⟨Catalog.benaiah,by decide,son,by decide⟩,by decide⟩

/-! 1Ki.1.38 1Ki.1.39 1Ki.1.40 | solomon gihon-spring david zadok nathan benaiah cherethite pelethites jehoiada-h3077g | Who escorted Solomon, and when did the cry go up?
Solomon rides David’s mule down to Gihon with Sadoc, Nathan, Banaias, the Cerethi and the Phelethi. Sadoc takes the horn of oil. The cry follows the anointing. -/
theorem rang (down : Talmud.Person → Catalog.Entry)
    (mount : Talmud.Person → Talmud.Person)
    (escort : Talmud.Person → List Talmud.Person × List Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (anoint shout : Talmud.Person → Nat)
    (way : down Catalog.solomon = Catalog.«gihon-spring» ∧ mount Catalog.solomon = Catalog.david)
    (company : escort Catalog.solomon = ([Catalog.zadok,Catalog.nathan,Catalog.benaiah],[Catalog.cherethite,Catalog.pelethites]))
    (son : father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (joy : anoint Catalog.solomon < shout Catalog.solomon) :
    down Catalog.solomon = Catalog.«gihon-spring» ∧ mount Catalog.solomon = Catalog.david ∧ Catalog.«jehoiada-h3077g» ∈ (escort Catalog.solomon).1.map father ∧ (escort Catalog.solomon).2.length = 2 ∧ shout Catalog.solomon ≠ anoint Catalog.solomon := by
  rw [company]
  exact ⟨way.1,way.2,by simp [son],rfl,Ne.symm (Nat.ne_of_lt joy)⟩

/-! 1Ki.1.41 1Ki.1.42 1Ki.1.43 1Ki.1.44 1Ki.1.45 1Ki.1.46 1Ki.1.47 1Ki.1.48 | joab jonathan-h3083i abiathar benaiah jehoiada-h3077g adonijah solomon david zadok nathan cherethite pelethites gihon-spring israel | What did Jonathan report?
Joab hears a trumpet. Jonathan son of Abiathar tells Adonias that David has had Solomon anointed at Gihon and seated on the throne. The report names the same escort. -/
theorem appointed (father : Talmud.Person → Talmud.Person)
    (tells : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (hears : Talmud.Person → Prop)
    (sent : Talmud.Person → List Talmud.Person × List Catalog.Entry)
    (anointed : Talmud.Person → Catalog.Entry)
    (king : Talmud.Person → Talmud.Person)
    (noise : hears Catalog.joab)
    (line : father Catalog.«jonathan-h3083i» = Catalog.abiathar ∧ father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (news : tells Catalog.«jonathan-h3083i» Catalog.adonijah Catalog.solomon)
    (escort : sent Catalog.david = ([Catalog.zadok,Catalog.nathan,Catalog.benaiah],[Catalog.cherethite,Catalog.pelethites]))
    (oil : anointed Catalog.solomon = Catalog.«gihon-spring»)
    (seat : king Catalog.israel = Catalog.solomon) :
    hears Catalog.joab ∧ (∃ p, father p = Catalog.abiathar ∧ tells p Catalog.adonijah (king Catalog.israel)) ∧ anointed (king Catalog.israel) = Catalog.«gihon-spring» ∧ (∃ p ∈ (sent Catalog.david).1, father p = Catalog.«jehoiada-h3077g») ∧ (sent Catalog.david).2.length = 2 := by
  rw [seat,escort]
  exact ⟨noise,⟨_,line.1,news⟩,oil,⟨Catalog.benaiah,by decide,line.2⟩,rfl⟩

/-! 1Ki.1.49 1Ki.1.50 1Ki.1.51 1Ki.1.52 1Ki.1.53 | solomon adonijah | What was Adonias promised?
Solomon gives two conditional outcomes. Under the first condition no hair of Adonias falls. A positive loss would rule out that condition. -/
theorem goodMan (worthy : Talmud.Person → Prop)
    (lost : Talmud.Person → Nat)
    (orders : Talmud.Person → Talmud.Person → Prop)
    (promise : orders Catalog.solomon Catalog.adonijah)
    (rule : ∀ p, orders Catalog.solomon p → worthy p → lost p = 0) :
     (worthy Catalog.adonijah → lost Catalog.adonijah = 0) ∧ (0 < lost Catalog.adonijah → ¬ worthy Catalog.adonijah) := by
  grind

/-! 1Ki.2.1 1Ki.2.2 1Ki.2.3 1Ki.2.4 | david solomon moses israel | What was David’s charge?
David charges Solomon to keep the law of Moses. The promise about the throne of Israel is conditional on David’s sons walking faithfully. The command to Solomon alone cannot discharge the condition for every son. -/
theorem wayOfAllFlesh (charges : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (sons : Talmud.Person → Talmud.Person → Prop)
    (faithful : Talmud.Person → Prop)
    (continues : Talmud.Person → Talmud.Person → Prop)
    (duty : charges Catalog.david Catalog.solomon Catalog.moses)
    (promise : (∀ p, sons Catalog.david p → faithful p) → continues Catalog.david Catalog.israel) :
    charges Catalog.david Catalog.solomon Catalog.moses ∧ (¬ continues Catalog.david Catalog.israel → ∃ p, sons Catalog.david p ∧ ¬ faithful p) := by
  refine ⟨duty,fun lost => ?_⟩
  apply Classical.byContradiction
  intro none
  apply lost
  apply promise
  intro p hp
  exact Classical.byContradiction fun h => none ⟨p,hp,h⟩

/-! 1Ki.2.5 1Ki.2.6 1Ki.2.7 1Ki.2.8 1Ki.2.9 | joab zeruiah israel abner amasa ner jether barzillai gileadites absalom shimei gera bahurim benjamin mahanaim jordan | Whom did David name to Solomon?
Joab son of Sarvia killed two captains. David contrasts the treatment of the sons of Berzellai, who helped him when he fled from Absalom, with the case of Semei. He distinguishes the curse on the way to the camp from the oath at the Jordan. -/
theorem three (parent : Talmud.Person → Talmud.Person)
    (victims : Talmud.Person → Talmud.Person → List Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (helpInFlightFrom : Talmud.Person → Talmud.Person → Prop)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (land : Talmud.Person → Catalog.Entry × Talmud.Person)
    (deeds : parent Catalog.joab = Catalog.zeruiah ∧ victims Catalog.joab Catalog.israel = [Catalog.abner,Catalog.amasa])
    (captains : parent Catalog.abner = Catalog.ner ∧ parent Catalog.amasa = Catalog.jether)
    (friend : people Catalog.barzillai = Catalog.gileadites ∧ helpInFlightFrom Catalog.barzillai Catalog.absalom)
    (enemy : parent Catalog.shimei = Catalog.gera ∧ land Catalog.shimei = (Catalog.bahurim,Catalog.benjamin))
    (journey : route Catalog.shimei = (Catalog.mahanaim,Catalog.jordan)) :
    (∃ p, parent p = Catalog.zeruiah ∧ (victims p Catalog.israel).map parent = [Catalog.ner,Catalog.jether]) ∧ (∃ p, people p = Catalog.gileadites ∧ helpInFlightFrom p Catalog.absalom) ∧ (∃ p, parent p = Catalog.gera ∧ land p = (Catalog.bahurim,Catalog.benjamin) ∧ (route p).1 ≠ (route p).2) := by
  refine ⟨⟨Catalog.joab,deeds.1,?_⟩,⟨_,friend⟩,⟨_,enemy.1,enemy.2,?_⟩⟩
  · simp [deeds.2,captains.1,captains.2]
  · rw [journey]
    decide

/-! 1Ki.2.10 1Ki.2.11 1Ki.2.12 | david hebron jerusalem israel solomon | How long did David reign?
David’s seven years in Hebron and thirty-three in Jerusalem give the stated forty years over Israel. Solomon succeeds him. -/
theorem forty (years : Talmud.Person → Catalog.Entry → Nat)
    (nextKing : Talmud.Person → Talmud.Person → Talmud.Person)
    (part : years Catalog.david Catalog.hebron = 7 ∧ years Catalog.david Catalog.jerusalem = 33)
    (seat : nextKing Catalog.israel Catalog.david = Catalog.solomon) :
    years Catalog.david Catalog.hebron + years Catalog.david Catalog.jerusalem = 40 ∧ years Catalog.david Catalog.hebron < years Catalog.david Catalog.jerusalem ∧ nextKing Catalog.israel Catalog.david = Catalog.solomon := by
  grind

/-! 1Ki.2.13 1Ki.2.14 1Ki.2.15 1Ki.2.16 1Ki.2.17 1Ki.2.18 | adonijah haggith israel solomon bathsheba abishag shunammites | What did Adonias ask?
Adonias, son of Haggith, acknowledges that the kingdom has passed to Solomon. He asks Bethsabee to request Abisag the Sunamitess for him. -/
theorem onePetition (mother king : Talmud.Person → Talmud.Person)
    (request : Talmud.Person → Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (son : mother Catalog.adonijah = Catalog.haggith)
    (kingdom : king Catalog.israel = Catalog.solomon)
    (asked : request Catalog.adonijah Catalog.bathsheba = Catalog.abishag)
    (maid : origin Catalog.abishag = Catalog.shunammites) :
    ∃ p, mother p = Catalog.haggith ∧ p ≠ king Catalog.israel ∧ origin (request p Catalog.bathsheba) = Catalog.shunammites := by
  refine ⟨_,son,?_,?_⟩
  · rw [kingdom]
    decide
  · rw [asked,maid]

/-! 1Ki.2.19 1Ki.2.20 1Ki.2.21 1Ki.2.22 1Ki.2.23 1Ki.2.24 1Ki.2.25 | bathsheba adonijah abishag shunammites abiathar joab zeruiah david solomon benaiah jehoiada-h3077g | Why was the small petition refused?
Bethsabee calls the petition small. Solomon treats the request about Abisag as a claim on David’s kingdom by Adonias and his party, including Abiathar and Joab. He sends Banaias to execute the sentence. -/
theorem refused (mother father : Talmud.Person → Talmud.Person)
    (request : Talmud.Person → Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (party : Talmud.Person → List Talmud.Person)
    (claim : Talmud.Person → Talmud.Person → Prop)
    (sends : Talmud.Person → Talmud.Person → Talmud.Person)
    (asked : request Catalog.bathsheba Catalog.adonijah = Catalog.abishag)
    (maid : origin Catalog.abishag = Catalog.shunammites)
    (court : party Catalog.adonijah = [Catalog.abiathar,Catalog.joab] ∧ mother Catalog.joab = Catalog.zeruiah)
    (reading : request Catalog.bathsheba Catalog.adonijah = Catalog.abishag → claim Catalog.adonijah Catalog.david)
    (order : sends Catalog.solomon Catalog.adonijah = Catalog.benaiah)
    (line : father Catalog.benaiah = Catalog.«jehoiada-h3077g») :
    origin (request Catalog.bathsheba Catalog.adonijah) = Catalog.shunammites ∧ claim Catalog.adonijah Catalog.david ∧ (∃ p ∈ party Catalog.adonijah, mother p = Catalog.zeruiah) ∧ father (sends Catalog.solomon Catalog.adonijah) = Catalog.«jehoiada-h3077g» := by
  rw [asked,court.1,order]
  exact ⟨maid,reading asked,⟨Catalog.joab,by decide,court.2⟩,line⟩

/-! 1Ki.2.26 1Ki.2.27 | abiathar david solomon anathoth eli shiloh unnamed-1 unnamed-2 unnamed-3 unnamed-4 | Why was Abiathar spared?
Abiathar carried the ark before David. Solomon spares his life and removes him from the priesthood, sending him to Anathoth. The notice about Heli in Silo gives no count of the intervening generations. The four links appear only in the accompanying family index. -/
theorem spared (carried : Talmud.Person → Talmud.Person → Prop)
    (removed sparedLife : Talmud.Person → Talmud.Person → Prop)
    (toTown : Talmud.Person → Catalog.Entry)
    (spoken : Talmud.Person → Catalog.Entry → Prop)
    (service : carried Catalog.abiathar Catalog.david)
    (reason : ∀ p, carried p Catalog.david → sparedLife Catalog.solomon p)
    (dismissal : removed Catalog.solomon Catalog.abiathar ∧ toTown Catalog.abiathar = Catalog.anathoth)
    (oracle : spoken Catalog.eli Catalog.shiloh)
    (genealogy : List Talmud.Person)
    (indexOnly : genealogy = [Catalog.«unnamed-1»,Catalog.«unnamed-2»,Catalog.«unnamed-3»,Catalog.«unnamed-4»]) :
    (∃ p, sparedLife Catalog.solomon p ∧ removed Catalog.solomon p ∧ toTown p = Catalog.anathoth) ∧ spoken Catalog.eli Catalog.shiloh ∧ Catalog.eli ∉ genealogy := by
  rw [indexOnly]
  exact ⟨⟨_,reason _ service,dismissal⟩,oracle,by decide⟩

/-! 1Ki.2.28 1Ki.2.29 1Ki.2.30 1Ki.2.31 1Ki.2.32 1Ki.2.33 1Ki.2.34 1Ki.2.35 | solomon joab benaiah jehoiada-h3077g abiathar zadok israel abner judah amasa ner jether adonijah absalom david | Who replaced Joab and Abiathar?
Solomon gives Joab’s command to Banaias, and Abiathar’s priestly office to Sadoc. The two captains killed by Joab served Israel and Juda respectively. The account of Joab’s earlier allegiance names Solomon in Douay and Absalom in Hebrew. -/
theorem replaced (nextOfficer : Talmud.Person → Talmud.Person → Talmud.Person)
    (father captain : Talmud.Person → Talmud.Person)
    (followed : Talmud.Person → Talmud.Person → Prop)
    (other : Bool → Talmud.Person)
    (army : nextOfficer Catalog.solomon Catalog.joab = Catalog.benaiah ∧ father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (priest : nextOfficer Catalog.solomon Catalog.abiathar = Catalog.zadok)
    (chiefs : captain Catalog.israel = Catalog.abner ∧ captain Catalog.judah = Catalog.amasa)
    (lines : father Catalog.abner = Catalog.ner ∧ father Catalog.amasa = Catalog.jether)
    (sides : followed Catalog.joab Catalog.adonijah ∧ other false = Catalog.solomon ∧ other true = Catalog.absalom)
    (unknownTo : Talmud.Person → Prop)
    (innocent : unknownTo Catalog.david) :
    father (nextOfficer Catalog.solomon Catalog.joab) = Catalog.«jehoiada-h3077g» ∧ nextOfficer Catalog.solomon Catalog.abiathar ≠ nextOfficer Catalog.solomon Catalog.joab ∧ [captain Catalog.israel,captain Catalog.judah].map father = [Catalog.ner,Catalog.jether] ∧ unknownTo Catalog.david ∧ followed Catalog.joab Catalog.adonijah ∧ other false ≠ other true := by
  rw [army.1,army.2,priest,chiefs.1,chiefs.2,sides.2.1,sides.2.2]
  exact ⟨rfl,by decide,by simp [lines.1,lines.2],innocent,sides.1,by decide⟩

/-! 1Ki.2.36 1Ki.2.37 1Ki.2.38 | solomon shimei jerusalem kidron | What bound Semei?
Solomon orders Semei to stay in Jerusalem and warns expressly about crossing Cedron. The geographical warning alone does not establish the converse that any other departure is permitted. -/
theorem bound (resides : Talmud.Person → Catalog.Entry → Prop)
    (crosses : Talmud.Person → Catalog.Entry → Prop)
    (dies : Talmud.Person → Prop)
    (orders : Talmud.Person → Talmud.Person → Prop)
    (ban : orders Catalog.solomon Catalog.shimei)
    (warning : ∀ p, orders Catalog.solomon p → ¬ resides p Catalog.jerusalem → crosses p Catalog.kidron → dies p) :
    ¬ dies Catalog.shimei → (resides Catalog.shimei Catalog.jerusalem ∨ ¬ crosses Catalog.shimei Catalog.kidron) := by
  grind

/-! 1Ki.2.39 1Ki.2.40 1Ki.2.41 1Ki.2.42 1Ki.2.43 1Ki.2.44 1Ki.2.45 1Ki.2.46 | shimei jerusalem gath achish maoch david solomon benaiah jehoiada-h3077g | When did Semei break his word?
After three years Semei goes to Geth for two servants. Solomon invokes the order against leaving Jerusalem. The journey establishes a departure without requiring a reconstruction of a crossing of Cedron. Banaias carries out the order. -/
theorem threeYears (road : Talmud.Person → List Catalog.Entry)
    (king : Catalog.Entry → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (years men : Talmud.Person → Nat)
    (seat : Talmud.Person → Talmud.Person)
    (officer : Talmud.Person → Talmud.Person)
    (delay : years Catalog.shimei = 3 ∧ men Catalog.shimei = 2)
    (way : road Catalog.shimei = [Catalog.jerusalem,Catalog.gath,Catalog.jerusalem])
    (refuge : king Catalog.gath = Catalog.achish ∧ father Catalog.achish = Catalog.maoch)
    (order : seat Catalog.david = Catalog.solomon ∧ officer Catalog.solomon = Catalog.benaiah ∧ father Catalog.benaiah = Catalog.«jehoiada-h3077g») :
    years Catalog.shimei * 12 = 36 ∧ men Catalog.shimei = 2 ∧ (∃ town ∈ road Catalog.shimei, town ≠ Catalog.jerusalem ∧ father (king town) = Catalog.maoch) ∧ father (officer (seat Catalog.david)) = Catalog.«jehoiada-h3077g» := by
  rw [delay.1,way,order.1,order.2.1]
  exact ⟨rfl,delay.2,⟨Catalog.gath,by decide,by decide,by rw [refuge.1,refuge.2]⟩,order.2.2⟩

/-! 1Ki.3.1 1Ki.3.2 1Ki.3.3 1Ki.3.4 | egypt pharaoh-h6547k daughter-of-pharaoh david jerusalem solomon gibeon | How many victims at Gabaon?
Solomon brings Pharao’s daughter to the city of David while he builds in Jerusalem. The thousand offerings are at Gabaon, a different locality. -/
theorem thousand (king : Catalog.Entry → Talmud.Person)
    (daughter : Talmud.Person → Talmud.Person)
    (lodges : Talmud.Person → Catalog.Entry)
    (city : Talmud.Person → Catalog.Entry)
    (offers : Talmud.Person → Catalog.Entry → Nat)
    (egypt : king Catalog.egypt = Catalog.«pharaoh-h6547k»)
    (marriage : daughter Catalog.«pharaoh-h6547k» = Catalog.«daughter-of-pharaoh»)
    (stay : lodges Catalog.«daughter-of-pharaoh» = city Catalog.david)
    (capital : city Catalog.david = Catalog.jerusalem)
    (gifts : offers Catalog.solomon Catalog.gibeon = 1000) :
    lodges (daughter (king Catalog.egypt)) ≠ Catalog.gibeon ∧ 0 < offers Catalog.solomon Catalog.gibeon := by
  rw [egypt,marriage,stay,capital,gifts]
  decide

/-! 1Ki.3.5 1Ki.3.6 1Ki.3.7 1Ki.3.8 1Ki.3.9 | solomon gibeon david | What did Solomon ask?
At Gabaon Solomon recalls succeeding David. He asks for discernment in judgment. His request neither names long life nor riches. -/
theorem understandingHeart (dream : Talmud.Person → Catalog.Entry)
    (nextKing : Talmud.Person → Talmud.Person)
    (asked : Talmud.Person → List String)
    (whereSeen : dream Catalog.solomon = Catalog.gibeon)
    (after : nextKing Catalog.david = Catalog.solomon)
    (choice : asked Catalog.solomon = ["understanding heart"]) :
    dream (nextKing Catalog.david) = Catalog.gibeon ∧ "understanding heart" ∈ asked (nextKing Catalog.david) ∧ "riches" ∉ asked Catalog.solomon ∧ "long life" ∉ asked Catalog.solomon := by
  rw [after,whereSeen,choice]
  decide

/-! 1Ki.3.10 1Ki.3.11 1Ki.3.12 1Ki.3.13 1Ki.3.14 1Ki.3.15 | solomon david jerusalem | What was given beyond the request?
Wisdom, riches and glory are granted. Riches and glory exceed the request. The additional promise of long life has a condition about walking as David walked. -/
theorem beyond (asked given : Talmud.Person → List String)
    (walks : Talmud.Person → Talmud.Person → Prop)
    (longLife : Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry)
    (choice : asked Catalog.solomon = ["wisdom"])
    (gifts : given Catalog.solomon = ["wisdom","riches","glory"])
    (condition : walks Catalog.solomon Catalog.david → longLife Catalog.solomon)
    (home : returns Catalog.solomon = Catalog.jerusalem) :
    returns Catalog.solomon = Catalog.jerusalem ∧ (given Catalog.solomon).drop (asked Catalog.solomon).length = ["riches","glory"] ∧ (¬ longLife Catalog.solomon → ¬ walks Catalog.solomon Catalog.david) := by
  rw [gifts,choice]
  exact ⟨home,rfl,mt condition⟩

/-! 1Ki.3.16 1Ki.3.17 1Ki.3.18 1Ki.3.19 1Ki.3.20 1Ki.3.21 1Ki.3.22 |  | What did the two women claim?
Both women claim the living child. On those claims alone the predicate holds of two different speakers, so it cannot identify a unique mother. -/
theorem bothClaim (claim : Bool → String)
    (first : claim true = "living")
    (second : claim false = "living") :
    claim true = claim false ∧ ¬ (∀ a b, claim a = "living" → claim b = "living" → a = b) := by
  exact ⟨first.trans second.symm,fun h => by have := h true false first second; contradiction⟩

/-! 1Ki.3.23 1Ki.3.24 1Ki.3.25 1Ki.3.26 1Ki.3.27 1Ki.3.28 | solomon israel | How was the true mother found?
The women give opposite answers to the proposed division. Under the king’s criterion, willingness to surrender the child alive singles out exactly one claimant. Israel hears the judgment. -/
theorem trueMother (keepsAlive : Bool → Bool)
    (awards : Talmud.Person → Bool → Prop)
    (heard : Talmud.Person → Talmud.Person → Prop)
    (answer : keepsAlive true = true ∧ keepsAlive false = false)
    (rule : ∀ w, awards Catalog.solomon w ↔ keepsAlive w = true)
    (report : heard Catalog.israel Catalog.solomon) :
    heard Catalog.israel Catalog.solomon ∧ (∀ w, awards Catalog.solomon w ↔ w = true) := by
  refine ⟨report,fun w => ?_⟩
  rw [rule]
  cases w <;> simp [answer.1,answer.2]

/-! 1Ki.4.1 1Ki.4.2 1Ki.4.3 1Ki.4.4 1Ki.4.5 1Ki.4.6 | solomon israel azariah-h5838g elihoreph ahijah-h0281g jehoshaphat-h3092g benaiah zadok abiathar azariah-h5838h zabud ahishar adoram nathan seraiah-h8304g ahilud jehoiada-h3077g abda | Who were Solomon’s princes?
The two scribes are sons of Sisa. The recorder and the army commander have other fathers. Two distinct men are called Azarias. The roster also includes Sadoc and Abiathar, Zabud, Ahisar and Adoniram. -/
theorem princes (court : Talmud.Person → Talmud.Person → List Talmud.Person)
    (sonOf : Talmud.Person → Talmud.Person → Prop)
    (roster : court Catalog.solomon Catalog.israel = [Catalog.«azariah-h5838g»,Catalog.elihoreph,Catalog.«ahijah-h0281g»,Catalog.«jehoshaphat-h3092g»,Catalog.benaiah,Catalog.zadok,Catalog.abiathar,Catalog.«azariah-h5838h»,Catalog.zabud,Catalog.ahishar,Catalog.adoram])
    (a : sonOf Catalog.«azariah-h5838g» Catalog.zadok ∧ sonOf Catalog.«azariah-h5838h» Catalog.nathan)
    (scribes : sonOf Catalog.elihoreph Catalog.«seraiah-h8304g» ∧ sonOf Catalog.«ahijah-h0281g» Catalog.«seraiah-h8304g»)
    (officers : sonOf Catalog.«jehoshaphat-h3092g» Catalog.ahilud ∧ sonOf Catalog.benaiah Catalog.«jehoiada-h3077g»)
    (last : sonOf Catalog.zabud Catalog.nathan ∧ sonOf Catalog.adoram Catalog.abda) :
    (court Catalog.solomon Catalog.israel).length = 11 ∧ (court Catalog.solomon Catalog.israel).Nodup ∧ (∃ p q, p ≠ q ∧ sonOf p Catalog.zadok ∧ sonOf q Catalog.nathan) ∧ (∀ p ∈ ((court Catalog.solomon Catalog.israel).drop 1).take 2, sonOf p Catalog.«seraiah-h8304g») ∧ (∃ p ∈ court Catalog.solomon Catalog.israel, sonOf p Catalog.ahilud) ∧ (∃ p ∈ court Catalog.solomon Catalog.israel, sonOf p Catalog.«jehoiada-h3077g») ∧ (∃ p ∈ court Catalog.solomon Catalog.israel, sonOf p Catalog.abda) := by
  rw [roster]
  refine ⟨rfl,by decide,⟨Catalog.«azariah-h5838g»,Catalog.«azariah-h5838h»,by decide,a.1,a.2⟩,?_,⟨Catalog.«jehoshaphat-h3092g»,by decide,officers.1⟩,⟨Catalog.benaiah,by decide,officers.2⟩,⟨Catalog.adoram,by decide,last.2⟩⟩
  simp [scribes.1,scribes.2]

/-! 1Ki.4.7 1Ki.4.8 1Ki.4.9 1Ki.4.10 1Ki.4.11 1Ki.4.12 1Ki.4.13 1Ki.4.14 1Ki.4.15 1Ki.4.16 1Ki.4.17 1Ki.4.18 1Ki.4.19 | solomon israel ben-hur ben-deker ben-hesed ben-abinadab baana ben-geber ahinadab ahimaaz-h0290i baana-h1195h jehoshaphat-h3092h shimei-h8096i geber | How many governors?
The twelve governors of Israel each provision Solomon for one month. The two bearers of Bana or Baana and the two sons-in-law have distinct entries. In verse 14 the seventh officer is Ahinadab, son of Addo. -/
theorem twelveGovernors (roll : Talmud.Person → Talmud.Person → List Talmud.Person)
    (months : Talmud.Person → Nat)
    (districts : roll Catalog.solomon Catalog.israel = [Catalog.«ben-hur»,Catalog.«ben-deker»,Catalog.«ben-hesed»,Catalog.«ben-abinadab»,Catalog.baana,Catalog.«ben-geber»,Catalog.ahinadab,Catalog.«ahimaaz-h0290i»,Catalog.«baana-h1195h»,Catalog.«jehoshaphat-h3092h»,Catalog.«shimei-h8096i»,Catalog.geber])
    (one : ∀ p ∈ roll Catalog.solomon Catalog.israel, months p = 1) :
    (roll Catalog.solomon Catalog.israel).length = governors.length ∧ (roll Catalog.solomon Catalog.israel).Nodup ∧ ((roll Catalog.solomon Catalog.israel).map months).sum = 12 ∧ (roll Catalog.solomon Catalog.israel)[6]? = some Catalog.ahinadab := by
  have sum : ∀ l : List Talmud.Person, (∀ p ∈ l, months p = 1) → (l.map months).sum = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      intro allOne
      have tail := ih (fun q hq => allOne q (List.mem_cons_of_mem _ hq))
      simp [allOne p (by simp),tail,Nat.add_comm]
  rw [sum _ one,districts]
  decide

/-! 1Ki.4.20 1Ki.4.21 1Ki.4.22 1Ki.4.23 | judah israel solomon euphrates philistia egypt | What was the daily provision?
Israel and Juda are described as numerous. Solomon’s dominion reaches from the river to the Philistines and the border of Egypt. The daily provision has ninety measures of flour and meal, and thirty oxen in two categories, besides a hundred rams. -/
theorem provision (people : List Talmud.Person)
    (limits : Talmud.Person → List Catalog.Entry)
    (daily : Talmud.Person → Nat × Nat × Nat × Nat × Nat)
    (peopleNamed : people = [Catalog.judah,Catalog.israel])
    (extent : limits Catalog.solomon = [Catalog.euphrates,Catalog.philistia,Catalog.egypt])
    (food : daily Catalog.solomon = (30,60,10,20,100)) :
    people.Nodup ∧ Catalog.egypt ∈ limits Catalog.solomon ∧ (daily Catalog.solomon).1 + (daily Catalog.solomon).2.1 = 90 ∧ (daily Catalog.solomon).2.2.1 + (daily Catalog.solomon).2.2.2.1 = 30 ∧ (daily Catalog.solomon).2.2.2.2 = 100 := by
  rw [peopleNamed,extent,food]
  decide

/-! 1Ki.4.24 1Ki.4.25 1Ki.4.26 1Ki.4.27 1Ki.4.28 | euphrates tiphsah gaza israel dan beersheba judah solomon | How many horses?
The span of dominion beyond the river and the span of security in Israel and Juda have different endpoints. The forty thousand stalls are compared to the twelve thousand saddle horses without adding stalls to animals. -/
theorem horses (span : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (safe : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (stalls saddle : Talmud.Person → Nat)
    (river : span Catalog.euphrates = (Catalog.tiphsah,Catalog.gaza))
    (north : safe Catalog.israel = (Catalog.dan,Catalog.beersheba))
    (south : safe Catalog.judah = safe Catalog.israel)
    (recorded : stalls Catalog.solomon = 40000 ∧ saddle Catalog.solomon = 12000) :
    safe Catalog.judah = (Catalog.dan,Catalog.beersheba) ∧ safe Catalog.judah ≠ span Catalog.euphrates ∧ 3 * saddle Catalog.solomon < stalls Catalog.solomon ∧ stalls Catalog.solomon < 4 * saddle Catalog.solomon := by
  rw [south,north,river,recorded.1,recorded.2]
  decide

/-! 1Ki.4.29 1Ki.4.30 1Ki.4.31 1Ki.4.32 1Ki.4.33 1Ki.4.34 | solomon people-of-east egypt ethan-h0387g ezrahites heman-h1968g calcol-h3633g darda mahol lebanon | How great was Solomon’s wisdom?
Solomon’s wisdom is compared to the East, to Egypt and to four named men. His three thousand parables outnumber his thousand and five poems by 1,995. The botanical span begins with the cedar of Libanus. -/
theorem poems (wiser : Talmud.Person → Catalog.Entry → Prop)
    (peers : Talmud.Person → List Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (sons : Talmud.Person → List Talmud.Person)
    (parables poems : Talmud.Person → Nat)
    (cedar : Talmud.Person → Catalog.Entry)
    (lands : wiser Catalog.solomon Catalog.«people-of-east» ∧ wiser Catalog.solomon Catalog.egypt)
    (line : people Catalog.«ethan-h0387g» = Catalog.ezrahites)
    (list : peers Catalog.solomon = [Catalog.«ethan-h0387g»,Catalog.«heman-h1968g»,Catalog.«calcol-h3633g»,Catalog.darda])
    (pair : sons Catalog.mahol = [Catalog.«calcol-h3633g»,Catalog.darda])
    (works : parables Catalog.solomon = 3000 ∧ poems Catalog.solomon = 1005)
    (tree : cedar Catalog.solomon = Catalog.lebanon) :
    (∀ p ∈ [Catalog.«people-of-east»,Catalog.egypt], wiser Catalog.solomon p) ∧ (∃ p ∈ peers Catalog.solomon, people p = Catalog.ezrahites) ∧ (peers Catalog.solomon).drop 2 = sons Catalog.mahol ∧ parables Catalog.solomon = poems Catalog.solomon + 1995 ∧ cedar Catalog.solomon = Catalog.lebanon := by
  rw [list,pair,works.1,works.2]
  exact ⟨by simp [lands.1,lands.2],⟨Catalog.«ethan-h0387g»,by decide,line⟩,rfl,rfl,tree⟩

end Bible.OneKingsThrone

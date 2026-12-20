import Bible.Catalog

namespace Bible.TwoSamuelAbsalom

-- The two counsels given to Absalom (16:21–17:13).
def achitophelMen : Nat := 12000

-- The three commands of David's army (18:2).
def commanders : List String := ["Joab", "Abisai", "Ethai"]

/-! 2Sa.15.1 2Sa.15.2 2Sa.15.3 2Sa.15.4 2Sa.15.5 2Sa.15.6 | absalom israel | How did Absalom steal the hearts of Israel?
Absalom stands by the gate, hears the cause of each man of Israel and wishes aloud to be their judge. Gaining their allegiance and receiving a judicial appointment are different claims. -/
theorem stoleHearts (wins : Talmud.Person → Talmud.Person → Prop)
    (gate : wins Catalog.absalom Catalog.israel) :
    ∃ office : Talmud.Person → Talmud.Person → Prop, wins Catalog.absalom Catalog.israel ∧ ¬office Catalog.absalom Catalog.israel := by
  exact ⟨fun _ _ => False,gate,id⟩

/-! 2Sa.15.7 2Sa.15.8 2Sa.15.9 2Sa.15.10 2Sa.15.11 | absalom david geshur syria israel hebron jerusalem | What was the signal?
Absalom tells David of a vow in Gessur of Syria. He sends Israel a signal to proclaim him at Hebron. The two hundred from Jerusalem go without knowing his purpose. -/
theorem twoHundred (vow : Talmud.Person → Talmud.Person → Catalog.Entry)
    (country : Catalog.Entry → Catalog.Entry)
    (proclaim : Talmud.Person → Talmud.Person → Catalog.Entry)
    (party aware : Talmud.Person → Catalog.Entry → Nat)
    (story : vow Catalog.absalom Catalog.david = Catalog.geshur)
    (place : country Catalog.geshur = Catalog.syria)
    (signal : proclaim Catalog.israel Catalog.absalom = Catalog.hebron)
    (invited : party Catalog.absalom Catalog.jerusalem = 200)
    (innocent : aware Catalog.absalom Catalog.jerusalem = 0) :
    country (vow Catalog.absalom Catalog.david) = Catalog.syria ∧ proclaim Catalog.israel Catalog.absalom ≠ Catalog.jerusalem ∧ party Catalog.absalom Catalog.jerusalem - aware Catalog.absalom Catalog.jerusalem = 200 := by
  rw [story,place,signal,invited,innocent]
  decide

/-! 2Sa.15.12 2Sa.15.13 2Sa.15.14 | absalom ahithophel giloh israel david jerusalem | What did David do on hearing?
Absalom calls Achitophel from Gilo. The report that Israel follows Absalom prompts David to order departure from Jerusalem. -/
theorem flee (summons : Talmud.Person → Talmud.Person → Catalog.Entry)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (leaves : Talmud.Person → Catalog.Entry → Prop)
    (call : summons Catalog.absalom Catalog.ahithophel = Catalog.giloh)
    (news : follows Catalog.israel Catalog.absalom)
    (order : follows Catalog.israel Catalog.absalom → leaves Catalog.david Catalog.jerusalem) :
    summons Catalog.absalom Catalog.ahithophel ≠ Catalog.jerusalem ∧ leaves Catalog.david Catalog.jerusalem := by
  rw [call]
  exact ⟨by decide,order news⟩

/-! 2Sa.15.15 2Sa.15.16 2Sa.15.17 2Sa.15.18 | israel beth-merhak cherethite pelethites gath | Whom did David leave behind?
Ten women stay to keep the house. Israel halts at the place described as the distant house. The procession includes the Cerethi, Phelethi and six hundred men from Geth. -/
theorem tenWomen (left : Nat)
    (halt : Talmud.Person → Catalog.Entry)
    (bands : List Catalog.Entry)
    (men : Catalog.Entry → Nat)
    (home : left = 10)
    (stop : halt Catalog.israel = Catalog.«beth-merhak»)
    (guard : bands = [Catalog.cherethite,Catalog.pelethites,Catalog.gath])
    (count : men Catalog.gath = 600) :
    halt Catalog.israel ∉ bands ∧ (bands.getLast? = some Catalog.gath) ∧ men Catalog.gath - left = 590 := by
  rw [home,stop,guard,count]
  decide

/-! 2Sa.15.19 2Sa.15.20 2Sa.15.21 2Sa.15.22 | ittai gath david | What did Ethai answer?
“In what place soever thou shalt be, my lord king, either in death, or in life, there will thy servant be.” -/
theorem deathOrLife (origin : Talmud.Person → Catalog.Entry)
    (follows : Talmud.Person → Talmud.Person → Bool → Prop)
    (fromGath : origin Catalog.ittai = Catalog.gath)
    (vow : ∀ living, follows Catalog.ittai Catalog.david living) :
    ∃ p, origin p = Catalog.gath ∧ follows p Catalog.david true ∧ follows p Catalog.david false := by
  exact ⟨_,fromGath,vow _,vow _⟩

/-! 2Sa.15.24 2Sa.15.25 2Sa.15.26 | zadok levites abiathar david | Why did David send back the ark?
“If I shall find grace … he will bring me again”; if not, “let him do that which is good before him.” -/
theorem sendBack (grace : Bool) : (if grace then "return" else "submit") = "return" ↔ grace = true := by cases grace <;> decide

/-! 2Sa.15.27 2Sa.15.28 2Sa.15.29 | ahimaaz zadok jerusalem jonathan-h3083i abiathar | Who would carry word?
Sadoc and Abiathar return to Jerusalem. Their sons are to carry information. Achimaas is the son of Sadoc, Jonathan the son of Abiathar. -/
theorem twoRunners (father : Talmud.Person → Talmud.Person)
    (returnTo : Talmud.Person → Catalog.Entry)
    (first : father Catalog.ahimaaz = Catalog.zadok ∧ returnTo Catalog.zadok = Catalog.jerusalem)
    (second : father Catalog.«jonathan-h3083i» = Catalog.abiathar ∧ returnTo Catalog.abiathar = Catalog.jerusalem) :
    father Catalog.ahimaaz ≠ father Catalog.«jonathan-h3083i» ∧ returnTo (father Catalog.ahimaaz) = returnTo (father Catalog.«jonathan-h3083i») := by
  rw [first.1,second.1,first.2,second.2]
  decide

/-! 2Sa.15.30 2Sa.15.31 2Sa.15.32 | david olives-mount ahithophel absalom hushai archites | What did David pray?
David climbs Olivet. On hearing that Achitophel has joined Absalom he asks that his counsel be frustrated. Chusai the Arachite meets him at the summit. -/
theorem infatuate (climbs : Talmud.Person → Catalog.Entry)
    (joins : Talmud.Person → Talmud.Person → Prop)
    (meets : Talmud.Person → Talmud.Person → Catalog.Entry)
    (people : Talmud.Person → Catalog.Entry)
    (ascent : climbs Catalog.david = Catalog.«olives-mount»)
    (news : joins Catalog.ahithophel Catalog.absalom)
    (friend : meets Catalog.david Catalog.hushai = Catalog.«olives-mount»)
    (origin : people Catalog.hushai = Catalog.archites) :
    joins Catalog.ahithophel Catalog.absalom ∧ ∃ p, people p = Catalog.archites ∧ meets Catalog.david p = climbs Catalog.david ∧ p ≠ Catalog.ahithophel := by
  exact ⟨news,_,origin,friend.trans ascent.symm,by decide⟩

/-! 2Sa.15.33 2Sa.15.34 2Sa.15.35 2Sa.15.36 2Sa.15.37 | david hushai jerusalem ahithophel absalom zadok ahimaaz abiathar jonathan-h3083i | Why send Chusai back?
David sends Chusai back to Jerusalem to counter Achitophel’s advice to Absalom. Sadoc and Abiathar have two sons ready to relay news to David. -/
theorem moreUseful (send : Talmud.Person → Talmud.Person → Catalog.Entry)
    (counters : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person)
    (order : send Catalog.david Catalog.hushai = Catalog.jerusalem)
    (purpose : counters Catalog.hushai Catalog.ahithophel Catalog.absalom)
    (pair : son Catalog.zadok = Catalog.ahimaaz ∧ son Catalog.abiathar = Catalog.«jonathan-h3083i») :
    ∃ friend, send Catalog.david friend = Catalog.jerusalem ∧ counters friend Catalog.ahithophel Catalog.absalom ∧ friend ∉ [son Catalog.zadok,son Catalog.abiathar] := by
  refine ⟨_,order,purpose,?_⟩
  rw [pair.1,pair.2]
  decide

/-! 2Sa.16.1 2Sa.16.2 2Sa.16.3 2Sa.16.4 2Sa.19.24 2Sa.19.25 2Sa.19.26 2Sa.19.27 | ziba david mephibosheth jerusalem israel | What did Siba claim?
Siba tells David that Miphiboseth is staying in Jerusalem in hope of the kingdom of Israel. This records the allegation. Miphiboseth later disputes Siba’s account. -/
theorem sibaClaim (alleges : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (disputes : Talmud.Person → Talmud.Person → Prop)
    (word : alleges Catalog.ziba Catalog.david Catalog.mephibosheth Catalog.jerusalem Catalog.israel)
    (reply : disputes Catalog.mephibosheth Catalog.ziba) :
    ∃ witness target, alleges witness Catalog.david target Catalog.jerusalem Catalog.israel ∧ disputes target witness := by
  exact ⟨_,_,word,reply⟩

/-! 2Sa.16.5 2Sa.16.6 2Sa.16.7 2Sa.16.8 | shimei gera david bahurim saul absalom | How did Semei curse?
At Bahurim Semei son of Gera curses David. He speaks of the house of Saul and of the kingdom passing to Absalom. -/
theorem stones (father : Talmud.Person → Talmud.Person)
    (curses : Talmud.Person → Talmud.Person → Catalog.Entry)
    (names : Talmud.Person → List Talmud.Person)
    (line : father Catalog.shimei = Catalog.gera)
    (place : curses Catalog.shimei Catalog.david = Catalog.bahurim)
    (claim : names Catalog.shimei = [Catalog.saul,Catalog.absalom]) :
    ∃ p, father p = Catalog.gera ∧ curses p Catalog.david = Catalog.bahurim ∧ Catalog.david ∉ names p ∧ Catalog.saul ∈ names p ∧ Catalog.absalom ∈ names p := by
  refine ⟨_,line,place,?_⟩
  rw [claim]
  decide

/-! 2Sa.16.9 2Sa.16.10 2Sa.16.11 2Sa.16.12 | abishai zeruiah david benjamin | Why did David let Semei curse?
Abisai son of Sarvia asks to silence the Benjamite. David refuses the proposal and leaves open the possibility of good in return for the curse. -/
theorem letHimCurse (mother : Talmud.Person → Talmud.Person)
    (requests : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (permits : Talmud.Person → Talmud.Person → Prop)
    (family : mother Catalog.abishai = Catalog.zeruiah)
    (proposal : requests Catalog.abishai Catalog.david Catalog.benjamin)
    (answer : ¬permits Catalog.david Catalog.abishai) :
    ∃ p, mother p = Catalog.zeruiah ∧ requests p Catalog.david Catalog.benjamin ∧ ¬permits Catalog.david p := by
  exact ⟨_,family,proposal,answer⟩

/-! 2Sa.16.13 2Sa.16.14 | shimei david | How did Semei follow?
By the hill’s side over against him, cursing and throwing stones and casting earth. -/
theorem threeActs (acts : Talmud.Person → Talmud.Person → List String)
    (road : acts Catalog.shimei Catalog.david = ["curse","throw stones","cast earth"]) :
    (acts Catalog.shimei Catalog.david).Nodup ∧ (acts Catalog.shimei Catalog.david).length = 3 := by
  rw [road]
  decide

/-! 2Sa.16.15 2Sa.16.16 2Sa.16.17 2Sa.16.18 2Sa.16.19 | absalom jerusalem ahithophel hushai archites israel david | How did Chusai answer Absalom?
Chusai the Arachite speaks to Absalom after the entry into Jerusalem. He invokes Israel’s choice and compares his proposed service with his service to David. -/
theorem whomServe (arrive : Talmud.Person → Catalog.Entry)
    (people : Talmud.Person → Catalog.Entry)
    (names : Talmud.Person → Talmud.Person → List Talmud.Person)
    (entry : arrive Catalog.absalom = Catalog.jerusalem ∧ arrive Catalog.ahithophel = Catalog.jerusalem)
    (origin : people Catalog.hushai = Catalog.archites)
    (reply : names Catalog.hushai Catalog.israel = [Catalog.david,Catalog.absalom]) :
    arrive Catalog.absalom = arrive Catalog.ahithophel ∧ ∃ p, people p = Catalog.archites ∧ Catalog.absalom ∈ names p Catalog.israel ∧ Catalog.david ∈ names p Catalog.israel := by
  refine ⟨entry.1.trans entry.2.symm,_,origin,?_⟩
  rw [reply]
  decide

/-! 2Sa.16.20 2Sa.16.21 2Sa.16.22 2Sa.16.23 | david ahithophel absalom israel | What was Achitophel’s counsel?
Achitophel’s advice to Absalom concerns the women left by David. The act takes place in sight of Israel. The account describes the high standing of the counsellor with both kings. -/
theorem asGod (trusts : Talmud.Person → Talmud.Person → Prop)
    (witness : Talmud.Person → Talmud.Person → Prop)
    (esteem : trusts Catalog.david Catalog.ahithophel ∧ trusts Catalog.absalom Catalog.ahithophel)
    (seen : witness Catalog.israel Catalog.absalom) :
    witness Catalog.israel Catalog.absalom ∧ ∃ p, ∀ k ∈ [Catalog.david,Catalog.absalom], trusts k p := by
  exact ⟨seen,Catalog.ahithophel,by simp [esteem.1,esteem.2]⟩

/-! 2Sa.17.1 2Sa.17.2 2Sa.17.3 2Sa.17.4 | ahithophel absalom david israel | What did Achitophel propose?
Achitophel proposes a force of twelve thousand for Absalom. The plan singles out David and expects the rest of Israel to return. -/
theorem oneMan (men : Talmud.Person → Talmud.Person → Nat)
    (targets : Talmud.Person → List Talmud.Person)
    (returns : Talmud.Person → Talmud.Person → Prop)
    (force : men Catalog.ahithophel Catalog.absalom = achitophelMen)
    (one : targets Catalog.ahithophel = [Catalog.david])
    (purpose : returns Catalog.israel Catalog.absalom) :
    returns Catalog.israel Catalog.absalom ∧ men Catalog.ahithophel Catalog.absalom - (targets Catalog.ahithophel).length = 11999 := by
  rw [force,one]
  exact ⟨purpose,rfl⟩

/-! 2Sa.17.5 2Sa.17.6 2Sa.17.7 2Sa.17.8 2Sa.17.9 2Sa.17.10 | hushai archites absalom ahithophel israel | Why did Chusai call the counsel not good?
Chusai the Arachite warns Absalom that even the brave in Israel could lose heart at the first report of a defeat. He challenges Achitophel’s plan on that ground. -/
theorem bear (people : Talmud.Person → Catalog.Entry)
    (argues : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (loss : Prop)
    (fear : Talmud.Person → Prop)
    (origin : people Catalog.hushai = Catalog.archites)
    (answer : argues Catalog.hushai Catalog.absalom Catalog.ahithophel)
    (warning : loss → fear Catalog.israel) :
    ∃ p, people p = Catalog.archites ∧ argues p Catalog.absalom Catalog.ahithophel ∧ (¬fear Catalog.israel → ¬loss) := by
  exact ⟨_,origin,answer,fun n l => n (warning l)⟩

/-! 2Sa.17.11 2Sa.17.12 2Sa.17.13 2Sa.17.14 | israel dan beersheba absalom hushai archites ahithophel | Whose counsel prevailed?
The proposal to gather all Israel from Dan to Bersabee wins Absalom’s approval. Chusai’s advice displaces Achitophel’s. -/
theorem defeated (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (choice : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (muster : bounds Catalog.israel = (Catalog.dan,Catalog.beersheba))
    (decision : choice Catalog.absalom = Catalog.hushai)
    (archite : people Catalog.hushai = Catalog.archites) :
    (bounds Catalog.israel).1 ≠ (bounds Catalog.israel).2 ∧ people (choice Catalog.absalom) = Catalog.archites ∧ choice Catalog.absalom ≠ Catalog.ahithophel := by
  rw [muster,decision,archite]
  decide

/-! 2Sa.17.15 2Sa.17.16 | ahithophel absalom israel hushai zadok abiathar david | What did Chusai send?
Chusai reports the counsel given to Absalom and the elders of Israel. Sadoc and Abiathar must warn David to pass over without delay. Achitophel’s earlier plan accordingly remains a danger in the warning. -/
theorem passOver (counsel : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (informs : Talmud.Person → Talmud.Person → Prop)
    (warn : Talmud.Person → Talmud.Person → Prop)
    (plan : counsel Catalog.ahithophel Catalog.absalom Catalog.israel)
    (priests : informs Catalog.hushai Catalog.zadok ∧ informs Catalog.hushai Catalog.abiathar)
    (orders : ∀ p, informs Catalog.hushai p → warn p Catalog.david) :
    counsel Catalog.ahithophel Catalog.absalom Catalog.israel ∧ ∀ p ∈ [Catalog.zadok,Catalog.abiathar], warn p Catalog.david := by
  exact ⟨plan,by simp [orders _ priests.1,orders _ priests.2]⟩

/-! 2Sa.17.23 | ahithophel | What did Achitophel do?
When Achitophel sees that his counsel has been rejected, he returns home and puts his house in order before his death. -/
theorem notFollowed (rejected home death : Talmud.Person → Nat)
    (first : rejected Catalog.ahithophel < home Catalog.ahithophel)
    (last : home Catalog.ahithophel < death Catalog.ahithophel) :
    rejected Catalog.ahithophel < death Catalog.ahithophel := by
  omega

/-! 2Sa.17.25 2Sa.17.26 2Sa.17.27 2Sa.17.28 2Sa.17.29 | absalom amasa gilead david mahanaim shobi machir-h4353h barzillai nahash-h5176j rabbah ammon ammiel lo-debar gileadites rogelim joab | Who led Absalom’s army?
Absalom appoints Amasa in place of Joab and camps in Galaad. Three providers bring supplies to David at Manaim. Their origins are Rabbath of Ammon, Lodabar and Rogelim. Berzellai is the Galaadite. -/
theorem threeProviders (commander : Talmud.Person → Talmud.Person)
    (camp : Talmud.Person → Catalog.Entry)
    (bring : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (city : Catalog.Entry → Catalog.Entry)
    (people : Talmud.Person → Catalog.Entry)
    (choice : commander Catalog.absalom = Catalog.amasa)
    (field : camp Catalog.absalom = Catalog.gilead)
    (party : bring Catalog.david Catalog.mahanaim = [Catalog.shobi,Catalog.«machir-h4353h»,Catalog.barzillai])
    (first : father Catalog.shobi = Catalog.«nahash-h5176j» ∧ origin Catalog.shobi = Catalog.rabbah ∧ city Catalog.ammon = Catalog.rabbah)
    (second : father Catalog.«machir-h4353h» = Catalog.ammiel ∧ origin Catalog.«machir-h4353h» = Catalog.«lo-debar»)
    (third : people Catalog.barzillai = Catalog.gileadites ∧ origin Catalog.barzillai = Catalog.rogelim) :
    commander Catalog.absalom ≠ Catalog.joab ∧ camp Catalog.absalom ≠ Catalog.mahanaim ∧ (bring Catalog.david Catalog.mahanaim).map origin = [city Catalog.ammon,Catalog.«lo-debar»,Catalog.rogelim] ∧ father Catalog.shobi ≠ father Catalog.«machir-h4353h» ∧ people Catalog.barzillai = Catalog.gileadites := by
  rw [choice,field,party,first.1,second.1,third.1,first.2.2]
  exact ⟨by decide,by decide,by simp [first.2.1,second.2,third.2],by decide,rfl⟩

/-! 2Sa.18.1 2Sa.18.2 2Sa.18.3 2Sa.18.4 | david joab abishai ittai zeruiah gath | How was the army divided?
David’s three divisions are led by Joab, Abisai son of Sarvia, and Ethai of Geth. The people value the king himself as ten thousand. -/
theorem thirds (officers : Talmud.Person → List Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (worth : Talmud.Person → Nat)
    (leaders : officers Catalog.david = [Catalog.joab,Catalog.abishai,Catalog.ittai])
    (family : mother Catalog.abishai = Catalog.zeruiah)
    (place : home Catalog.ittai = Catalog.gath)
    (estimate : worth Catalog.david = 10000) :
    (officers Catalog.david).length = commanders.length ∧ (officers Catalog.david).Nodup ∧ ∃ p ∈ officers Catalog.david, mother p = Catalog.zeruiah ∧ ∃ q ∈ officers Catalog.david, home q = Catalog.gath ∧ p ≠ q ∧ worth Catalog.david = 10000 := by
  rw [leaders]
  exact ⟨rfl,by decide,Catalog.abishai,by decide,family,Catalog.ittai,by decide,place,by decide,estimate⟩

/-! 2Sa.18.5 2Sa.18.6 2Sa.18.7 2Sa.18.8 | david absalom joab abishai ittai israel forest-ephraim | What did the forest do?
David orders Joab, Abisai and Ethai to spare Absalom. Twenty thousand of Israel fall. If forest and sword account for that total without overlap, the larger loss in the forest exceeds ten thousand. -/
theorem forest (spare : Talmud.Person → Talmud.Person → List Talmud.Person)
    (loss : Talmud.Person → Catalog.Entry → Nat)
    (woods sword : Nat)
    (order : spare Catalog.david Catalog.absalom = [Catalog.joab,Catalog.abishai,Catalog.ittai])
    (reported : loss Catalog.israel Catalog.«forest-ephraim» = 20000)
    (split : woods + sword = loss Catalog.israel Catalog.«forest-ephraim»)
    (more : sword < woods) :
    (spare Catalog.david Catalog.absalom).Nodup ∧ 10000 < woods ∧ sword < 10000 := by
  rw [order]
  exact ⟨by decide,by omega,by omega⟩

/-! 2Sa.18.5 2Sa.18.9 2Sa.18.10 2Sa.18.11 2Sa.18.12 2Sa.18.13 2Sa.18.14 2Sa.18.15 | david joab abishai ittai absalom | What would the man not do?
The man recalls the order heard by Joab, Abisai and Ethai and refuses even a thousand pieces of silver. Joab uses three lances. Ten of his armourbearers then strike Absalom. -/
theorem threeLances (heard : Talmud.Person → List Talmud.Person)
    (lances followers : Talmud.Person → Talmud.Person → Nat)
    (order : heard Catalog.david = [Catalog.joab,Catalog.abishai,Catalog.ittai])
    (attack : lances Catalog.joab Catalog.absalom = 3)
    (men : followers Catalog.joab Catalog.absalom = 10) :
    Catalog.joab ∈ heard Catalog.david ∧ lances Catalog.joab Catalog.absalom < followers Catalog.joab Catalog.absalom := by
  rw [order]
  exact ⟨by decide,by omega⟩

/-! 2Sa.18.16 2Sa.18.17 2Sa.18.18 | joab israel absalom king-s-valley | What remained of Absalom?
Joab halts the pursuit and Israel flees. The heap of stones over the pit and Absalom’s own pillar in the king’s valley are two memorials with different origins. -/
theorem pillar (stops : Talmud.Person → Talmud.Person → Prop)
    (pillar : Talmud.Person → Catalog.Entry)
    (erected buried : Talmud.Person → Nat)
    (trumpet : stops Catalog.joab Catalog.israel)
    (site : pillar Catalog.absalom = Catalog.«king-s-valley»)
    (lifetime : erected Catalog.absalom < buried Catalog.absalom) :
    stops Catalog.joab Catalog.israel ∧ ∃ p, pillar p = Catalog.«king-s-valley» ∧ erected p ≠ buried p := by
  exact ⟨trumpet,_,site,Nat.ne_of_lt lifetime⟩

/-! 2Sa.18.19 2Sa.18.20 2Sa.18.21 2Sa.18.22 | ahimaaz zadok cushite-runner cush joab | Who ran first?
Joab sends the Cushite. Achimaas son of Sadoc asks again and runs after him. The runner called Chusai in the Douay has his own record. -/
theorem twoRan (father : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (sent : Talmud.Person → Talmud.Person → Nat)
    (son : father Catalog.ahimaaz = Catalog.zadok)
    (country : origin Catalog.«cushite-runner» = Catalog.cush)
    (order : sent Catalog.joab Catalog.«cushite-runner» < sent Catalog.joab Catalog.ahimaaz) :
    ∃ p q, origin p = Catalog.cush ∧ father q = Catalog.zadok ∧ sent Catalog.joab p < sent Catalog.joab q ∧ p ≠ q := by
  exact ⟨Catalog.«cushite-runner»,Catalog.ahimaaz,country,son,order,by decide⟩

/-! 2Sa.18.24 2Sa.18.25 2Sa.18.26 2Sa.18.27 | david ahimaaz zadok | How did the watchman know Achimaas?
By the running of the foremost: “He is a good man.” -/
theorem byRunning (father : Talmud.Person → Talmud.Person)
    (firstSeenBy : Talmud.Person → Talmud.Person)
    (recognition : firstSeenBy Catalog.david = Catalog.ahimaaz)
    (son : father Catalog.ahimaaz = Catalog.zadok) :
    father (firstSeenBy Catalog.david) = Catalog.zadok := by
  rw [recognition,son]

/-! 2Sa.18.28 2Sa.18.29 2Sa.18.30 | joab ahimaaz absalom | What did Achimaas say of Absalom?
Achimaas tells the king of victory but gives no answer about Absalom’s fate. Joab had already explained why that news was unwelcome. -/
theorem knewNothing (sends : Talmud.Person → Talmud.Person → Prop)
    (victory : Talmud.Person → Prop)
    (reports : Talmud.Person → Talmud.Person → Prop)
    (order : sends Catalog.joab Catalog.ahimaaz)
    (news : victory Catalog.ahimaaz)
    (silence : ¬reports Catalog.ahimaaz Catalog.absalom) :
    ∃ p, sends Catalog.joab p ∧ victory p ∧ ¬reports p Catalog.absalom := by
  exact ⟨_,order,news,silence⟩

/-! 2Sa.18.31 2Sa.18.32 2Sa.18.33 | cushite-runner cush absalom | How did David mourn?
The Cushite’s answer to the question about Absalom prompts the king’s lament for his son. -/
theorem forThee (people : Talmud.Person → Catalog.Entry)
    (answers : Talmud.Person → Talmud.Person → Prop)
    (mourned : Talmud.Person → Prop)
    (messenger : people Catalog.«cushite-runner» = Catalog.cush)
    (news : answers Catalog.«cushite-runner» Catalog.absalom)
    (grief : answers Catalog.«cushite-runner» Catalog.absalom → mourned Catalog.absalom) :
    ∃ p, people p = Catalog.cush ∧ answers p Catalog.absalom ∧ mourned Catalog.absalom := by
  exact ⟨_,messenger,news,grief news⟩

/-! 2Sa.19.1 2Sa.19.2 2Sa.19.3 2Sa.19.4 2Sa.19.5 2Sa.19.6 | joab absalom | How was the victory turned?
Victory turns to mourning for Absalom. Joab hears the king’s lament and reproaches him for shaming the men who saved him. -/
theorem turned (hears : Talmud.Person → Talmud.Person → Prop)
    (reproach : Talmud.Person → Prop)
    (message : hears Catalog.joab Catalog.absalom)
    (rebuke : hears Catalog.joab Catalog.absalom → reproach Catalog.joab) :
    ∃ p, hears p Catalog.absalom ∧ reproach p := by
  exact ⟨_,message,rebuke message⟩

/-! 2Sa.19.7 2Sa.19.8 | israel | What did Joab warn?
Joab warns the king that no one will stay through the night if he fails to go out. He sits at the gate. The warning alone does not entail the converse. -/
theorem notOne (gate : Prop)
    (remain : Talmud.Person → Nat)
    (warning : ¬gate → remain Catalog.israel = 0) :
     (0 < remain Catalog.israel → gate) ∧ ¬ (∀ (visits : Prop) (n : Nat), (¬visits → n = 0) → visits → 0 < n) := by
  constructor
  · grind
  · exact fun h => Nat.lt_irrefl _ (h True 0 (fun _ => rfl) trivial)

/-! 2Sa.19.9 2Sa.19.10 2Sa.19.11 2Sa.19.12 2Sa.19.13 2Sa.19.14 | david israel philistia absalom judah zadok abiathar joab amasa | How was Juda won back?
Israel recalls David’s rescue from the Philistines and Absalom’s death. David speaks to Juda through Sadoc and Abiathar. He promises Amasa the command held by Joab. -/
theorem amasaForJoab (rescues : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (dead : Talmud.Person → Prop)
    (envoys : Talmud.Person → Talmud.Person → List Talmud.Person)
    (leader : Bool → Talmud.Person)
    (memory : rescues Catalog.david Catalog.israel Catalog.philistia)
    (loss : dead Catalog.absalom)
    (message : envoys Catalog.david Catalog.judah = [Catalog.zadok,Catalog.abiathar])
    (former : leader false = Catalog.joab)
    (offer : leader true = Catalog.amasa) :
    rescues Catalog.david Catalog.israel Catalog.philistia ∧ dead Catalog.absalom ∧ leader true ≠ leader false ∧ leader true ∉ envoys Catalog.david Catalog.judah := by
  rw [former,offer,message]
  exact ⟨memory,loss,by decide,by decide⟩

/-! 2Sa.19.19 2Sa.19.20 2Sa.19.21 2Sa.19.22 2Sa.19.23 | joseph shimei david jerusalem abishai zeruiah israel | Was Semei put to death?
Semei says he came first of the house of Joseph and recalls David’s departure from Jerusalem. Abisai son of Sarvia proposes death. David spares Semei on the day of his restoration over Israel. -/
theorem noneKilled (first : Talmud.Person → Talmud.Person)
    (left : Talmud.Person → Catalog.Entry)
    (mother : Talmud.Person → Talmud.Person)
    (asks spares : Talmud.Person → Talmud.Person → Prop)
    (king : Talmud.Person → Talmud.Person)
    (house : first Catalog.joseph = Catalog.shimei)
    (capital : left Catalog.david = Catalog.jerusalem)
    (family : mother Catalog.abishai = Catalog.zeruiah)
    (sentence : asks Catalog.abishai Catalog.shimei)
    (answer : spares Catalog.david Catalog.shimei)
    (office : king Catalog.israel = Catalog.david) :
    left (king Catalog.israel) = Catalog.jerusalem ∧ spares (king Catalog.israel) (first Catalog.joseph) ∧ ∃ p, mother p = Catalog.zeruiah ∧ asks p (first Catalog.joseph) := by
  rw [office,capital,house]
  exact ⟨rfl,answer,_,family,sentence⟩

/-! 2Sa.19.24 2Sa.19.25 2Sa.19.26 2Sa.19.27 | mephibosheth saul jerusalem | Why had Miphiboseth not come?
Miphiboseth of the house of Saul comes from Jerusalem. He says that his servant deceived him. His unwashed feet and untrimmed beard date from the king’s departure. -/
theorem unwashed (house : Talmud.Person → Talmud.Person)
    (fromCity : Talmud.Person → Catalog.Entry)
    (washed trimmed : Talmud.Person → Prop)
    (kin : house Catalog.mephibosheth = Catalog.saul)
    (place : fromCity Catalog.mephibosheth = Catalog.jerusalem)
    (signs : ¬washed Catalog.mephibosheth ∧ ¬trimmed Catalog.mephibosheth) :
    ∃ p, house p = Catalog.saul ∧ fromCity p = Catalog.jerusalem ∧ ¬(washed p ∨ trimmed p) := by
  exact ⟨_,kin,place,fun h => h.elim signs.1 signs.2⟩

/-! 2Sa.19.28 2Sa.19.29 2Sa.19.30 | ziba mephibosheth | How were the lands divided?
The king orders a division. Miphiboseth offers Siba everything. On an equal split of a positive estate, that offer exceeds Siba’s allotted share. -/
theorem halves (share : Talmud.Person → Nat)
    (total : Nat)
    (positive : 0 < total)
    (split : share Catalog.ziba + share Catalog.mephibosheth = total)
    (equal : share Catalog.ziba = share Catalog.mephibosheth) :
    share Catalog.ziba < total ∧ 2 * share Catalog.ziba = total := by
  omega

/-! 2Sa.19.31 2Sa.19.32 2Sa.19.33 2Sa.19.34 2Sa.19.35 2Sa.19.36 | barzillai gileadites mahanaim jordan jerusalem | Why did Berzellai decline?
Berzellai the Galaadite is eighty. He supplied the king at Manaim. He declines to live at court in Jerusalem, though he goes with the king to the Jordan. -/
theorem fourscore (people : Talmud.Person → Catalog.Entry)
    (age : Talmud.Person → Nat)
    (helped accepts : Talmud.Person → Catalog.Entry → Prop)
    (reaches : Talmud.Person → Catalog.Entry → Prop)
    (kin : people Catalog.barzillai = Catalog.gileadites)
    (years : age Catalog.barzillai = 80)
    (past : helped Catalog.barzillai Catalog.mahanaim)
    (road : reaches Catalog.barzillai Catalog.jordan)
    (declines : ¬accepts Catalog.barzillai Catalog.jerusalem) :
    ∃ p, people p = Catalog.gileadites ∧ age p = 80 ∧ helped p Catalog.mahanaim ∧ reaches p Catalog.jordan ∧ ¬accepts p Catalog.jerusalem := by
  exact ⟨_,kin,years,past,road,declines⟩

/-! 2Sa.19.41 2Sa.19.42 2Sa.19.43 | judah david jordan israel | What did Israel claim?
Israel complains that Juda brought the king across the Jordan and claims ten parts in David. The claim of a larger share and the harder answer describe different speakers. -/
theorem tenParts (cross : Talmud.Person → Talmud.Person → Catalog.Entry)
    (parts : Talmud.Person → Talmud.Person → Nat)
    (harder : Talmud.Person → Talmud.Person → Prop)
    (complaint : cross Catalog.judah Catalog.david = Catalog.jordan)
    (claim : parts Catalog.israel Catalog.david = 10)
    (answer : harder Catalog.judah Catalog.israel) :
    ∃ p q, p ≠ q ∧ parts p Catalog.david = 10 ∧ harder q p ∧ cross q Catalog.david = Catalog.jordan := by
  exact ⟨Catalog.israel,Catalog.judah,by decide,claim,answer,complaint⟩

end Bible.TwoSamuelAbsalom

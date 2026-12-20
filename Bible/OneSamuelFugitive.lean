import Bible.Catalog

namespace Bible.OneSamuelFugitive

-- Abigail's gift to David (25:18).
def abigailGift : List (String × Nat) := [("loaves", 200), ("vessels of wine", 2), ("sheep", 5), ("measures of parched corn", 5), ("bunches of raisins", 100), ("cakes of figs", 200)]

/-! 1Sa.20.1 1Sa.20.2 1Sa.20.3 1Sa.20.4 | david naioth ramatha-samuel jonathan | How near was David to death?
David leaves Najoth in Ramatha and tells Jonathan there is only a step between himself and death. -/
theorem oneStep (fromPlace : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (steps : Talmud.Person → Talmud.Person → Nat)
    (flight : fromPlace Catalog.david = (Catalog.naioth,Catalog.«ramatha-samuel»))
    (danger : steps Catalog.david Catalog.jonathan = 1) :
    ∃ p, fromPlace p = (Catalog.naioth,Catalog.«ramatha-samuel») ∧ 0 < steps p Catalog.jonathan ∧ steps p Catalog.jonathan < 2 := by
  exact ⟨_,flight,by omega,by omega⟩

/-! 1Sa.20.5 1Sa.20.6 1Sa.20.7 1Sa.20.8 | david jonathan saul bethlehem | What was David’s test?
The new moon feast: if the king says “It is well,” there is peace; if he is angry, evil is determined. -/
theorem test (angry : Bool) : (if angry then "evil determined" else "peace") = "peace" ↔ angry = false := by cases angry <;> decide

/-! 1Sa.20.9 1Sa.20.10 1Sa.20.11 1Sa.20.12 1Sa.20.13 | jonathan david | Who will bring the answer?
David asks who will tell him if the king answers harshly. Jonathan takes David out to the field and undertakes to give him the answer. -/
theorem field (takes : Talmud.Person → Talmud.Person → String → Prop)
    (warns : Talmud.Person → Talmud.Person → Prop)
    (danger : Prop)
    (apart : takes Catalog.jonathan Catalog.david "field")
    (pledge : danger → warns Catalog.jonathan Catalog.david) :
    danger → ∃ p, takes p Catalog.david "field" ∧ warns p Catalog.david := by
  exact fun d => ⟨_,apart,pledge d⟩

/-! 1Sa.20.12 1Sa.20.13 1Sa.20.14 1Sa.20.15 1Sa.20.16 1Sa.20.17 | jonathan israel david | What covenant did Jonathan ask?
Before the God of Israel, Jonathan calls for lasting kindness to his house. The obligation extends beyond his lifetime. -/
theorem forEver (witness : Talmud.Person → Talmud.Person → Prop)
    (kind : Talmud.Person → Talmud.Person → Nat → Prop)
    (death : Nat)
    (sworn : witness Catalog.jonathan Catalog.israel)
    (forever : witness Catalog.jonathan Catalog.israel → ∀ t, kind Catalog.david Catalog.jonathan t) :
    ∃ t, death < t ∧ kind Catalog.david Catalog.jonathan t := by
  exact ⟨death + 1,Nat.lt_succ_self _,forever sworn _⟩

/-! 1Sa.20.18 1Sa.20.19 1Sa.20.20 1Sa.20.21 1Sa.20.22 1Sa.20.23 | jonathan david ezel-stone | What were the arrow signs?
Three arrows by the stone Ezel: “on this side … come thou”; “beyond thee … go in peace.” -/
theorem arrows (beyond : Bool) : (if beyond then "go" else "come") = "go" ↔ beyond = true := by cases beyond <;> decide

/-! 1Sa.20.24 1Sa.20.25 1Sa.20.26 1Sa.20.27 1Sa.20.28 1Sa.20.29 | saul abner david jesse jonathan bethlehem | Who sat at the feast?
Abner sits beside Saul. David son of Isai is absent both days. Jonathan gives the explanation about Bethlehem on the second day. -/
theorem emptyTwice (nextTo father : Talmud.Person → Talmud.Person)
    (present : Talmud.Person → Nat → Prop)
    (reply : Talmud.Person → Nat → Catalog.Entry)
    (seat : nextTo Catalog.saul = Catalog.abner)
    (son : father Catalog.david = Catalog.jesse)
    (empty : ¬present Catalog.david 1 ∧ ¬present Catalog.david 2)
    (excuse : reply Catalog.jonathan 2 = Catalog.bethlehem) :
    nextTo Catalog.saul ≠ Catalog.david ∧ reply Catalog.jonathan 2 = Catalog.bethlehem ∧ ∃ son, father son = Catalog.jesse ∧ ¬∃ day ∈ [1,2], present son day := by
  rw [seat]
  exact ⟨by decide,excuse,_,son,by simp [empty.1,empty.2]⟩

/-! 1Sa.20.30 1Sa.20.31 1Sa.20.32 1Sa.20.33 1Sa.20.34 | saul jonathan david jesse | Why was Jonathan’s kingdom not established?
Saul tells Jonathan that while David son of Isai lives his kingdom cannot be established. This is Saul’s stated condition for succession. -/
theorem notEstablished (father : Talmud.Person → Talmud.Person)
    (lives established : Talmud.Person → Prop)
    (warns : Talmud.Person → Talmud.Person → Prop)
    (warning : warns Catalog.saul Catalog.jonathan)
    (son : father Catalog.david = Catalog.jesse)
    (rule : ∀ p, warns Catalog.saul p → father Catalog.david = Catalog.jesse → lives Catalog.david → ¬established p) :
    established Catalog.jonathan → ¬lives Catalog.david := by
  exact fun h life => rule _ warning son life h

/-! 1Sa.20.35 1Sa.20.36 1Sa.20.37 1Sa.20.38 1Sa.20.39 1Sa.20.40 | jonathan david | Did the boy understand?
“He knew not at all what was doing: for only Jonathan and David knew the matter.” -/
theorem twoKnew (knows : Talmud.Person → Prop)
    (onlyTwo : ∀ p, knows p ↔ p = Catalog.jonathan ∨ p = Catalog.david) :
    ∀ p, knows p → p ≠ Catalog.david → p = Catalog.jonathan := by
  grind

/-! 1Sa.20.41 1Sa.20.42 1Sa.20.43 | david jonathan | How did they part?
David bows three times before parting from Jonathan. The two men appeal to their covenant on behalf of their descendants too. -/
theorem threeBows (bows : Talmud.Person → Talmud.Person → Nat)
    (descendants : Talmud.Person → Talmud.Person → Prop)
    (three : bows Catalog.david Catalog.jonathan = 3)
    (oath : descendants Catalog.jonathan Catalog.david) :
    ∃ p, descendants p Catalog.david ∧ 2 < bows Catalog.david p := by
  exact ⟨_,oath,by omega⟩

/-! 1Sa.21.1 1Sa.21.2 1Sa.21.3 1Sa.21.4 1Sa.21.5 1Sa.21.6 | david ahimelech nob | What did David ask of Achimelech?
David asks for five loaves or whatever is at hand. At Nobe Achimelech has only hallowed bread. The request does not determine the number actually given. -/
theorem fiveLoaves (asked : Talmud.Person → Talmud.Person → Nat)
    (common : Talmud.Person → Catalog.Entry → Nat)
    (need : asked Catalog.david Catalog.ahimelech = 5)
    (none : common Catalog.ahimelech Catalog.nob = 0) :
    common Catalog.ahimelech Catalog.nob < asked Catalog.david Catalog.ahimelech ∧ ∃ n : Nat, 0 < n ∧ n < asked Catalog.david Catalog.ahimelech := by
  exact ⟨by omega,1,by decide,by omega⟩

/-! 1Sa.21.7 1Sa.21.8 1Sa.21.9 | doeg edom saul david goliath elah-valley philistia ahimelech | What weapon was at Nobe?
Doeg the Edomite, Saul’s servant, is present. Achimelech offers the sword of the Philistine Goliath, whom David struck in the valley. -/
theorem goliathsSword (origin : Talmud.Person → Catalog.Entry)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (overcomes : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (sword : Talmud.Person → Talmud.Person)
    (man : origin Catalog.doeg = Catalog.edom ∧ serves Catalog.doeg Catalog.saul)
    (battle : overcomes Catalog.david Catalog.goliath Catalog.«elah-valley»)
    (champion : origin Catalog.goliath = Catalog.philistia)
    (weapon : sword Catalog.ahimelech = Catalog.goliath) :
    ∃ p, serves p Catalog.saul ∧ origin p ≠ origin (sword Catalog.ahimelech) ∧ overcomes Catalog.david (sword Catalog.ahimelech) Catalog.«elah-valley» := by
  refine ⟨_,man.2,?_⟩
  rw [weapon,champion,man.1]
  exact ⟨by decide,battle⟩

/-! 1Sa.21.10 1Sa.21.11 1Sa.21.12 1Sa.21.13 1Sa.21.14 1Sa.21.15 | david saul gath achish | How did David escape Achis?
Feigning madness, scrabbling on the doors and letting his spittle run down his beard: “Have we need of madmen?” -/
theorem feigned (king : Catalog.Entry → Talmud.Person)
    (flees actsBefore : Talmud.Person → Talmud.Person → Prop)
    (flight : flees Catalog.david Catalog.saul)
    (court : king Catalog.gath = Catalog.achish)
    (feigns : actsBefore Catalog.david Catalog.achish) :
    ∃ p, flees p Catalog.saul ∧ actsBefore p (king Catalog.gath) ∧ king Catalog.gath ≠ Catalog.saul := by
  rw [court]
  exact ⟨_,flight,feigns,by decide⟩

/-! 1Sa.22.1 1Sa.22.2 1Sa.23.13 | david adullam keilah | Who gathered at Odollam?
Distressed, indebted and discontented men gather around David in the cave of Odollam. The estimates of four hundred at the cave and six hundred leaving Ceila differ by two hundred. -/
theorem fourHundred (around : Talmud.Person → Catalog.Entry → Nat)
    (estimate : around Catalog.david Catalog.adullam = 400)
    (later : around Catalog.david Catalog.keilah = 600) :
    around Catalog.david Catalog.keilah - around Catalog.david Catalog.adullam = 200 ∧ 2 * around Catalog.david Catalog.keilah = 3 * around Catalog.david Catalog.adullam := by
  omega

/-! 1Sa.22.3 1Sa.22.4 1Sa.22.5 | david mizpah-moab moab gad-h1410h judah hereth | Where did David leave his parents?
David asks at Maspha of Moab for his parents to stay with the king. The prophet Gad sends David back into Juda, where he enters the forest of Haret. -/
theorem parentsInMoab (parents road : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (stay : parents Catalog.david = Catalog.«mizpah-moab»)
    (host : region Catalog.«mizpah-moab» = Catalog.moab)
    (command : sends Catalog.«gad-h1410h» Catalog.david Catalog.judah)
    (forest : road Catalog.david = Catalog.hereth) :
    sends Catalog.«gad-h1410h» Catalog.david Catalog.judah ∧ road Catalog.david ≠ parents Catalog.david ∧ region (parents Catalog.david) = Catalog.moab := by
  rw [stay,forest,host]
  exact ⟨command,by decide,rfl⟩

/-! 1Sa.22.6 1Sa.22.7 1Sa.22.8 | saul gibeah rama-gibeah david jesse benjamin | What did Saul ask the Benjamites?
From Gabaa, near the place the Douay calls Rama, Saul accuses the men of Benjamin of withholding news of David son of Isai. -/
theorem noInformer (station : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (informed : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (king : station Catalog.saul = (Catalog.gibeah,Catalog.«rama-gibeah»))
    (son : father Catalog.david = Catalog.jesse)
    (complaint : ¬informed Catalog.benjamin Catalog.saul Catalog.david) :
    ∃ p, station p = (Catalog.gibeah,Catalog.«rama-gibeah») ∧ ∃ q, father q = Catalog.jesse ∧ ¬informed Catalog.benjamin p q := by
  exact ⟨_,king,_,son,complaint⟩

/-! 1Sa.22.9 1Sa.22.10 | doeg edom saul ahimelech ahitub jesse nob goliath philistia | What did Doeg report?
Doeg, an Edomite in Saul’s service, says that the son of Isai met Achimelech son of Achitob at Nobe and received the sword of Goliath. -/
theorem doegReport (origin : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (sawSonWith : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (weapon : Talmud.Person → Talmud.Person)
    (role : origin Catalog.doeg = Catalog.edom ∧ serves Catalog.doeg Catalog.saul)
    (priest : father Catalog.ahimelech = Catalog.ahitub)
    (report : sawSonWith Catalog.doeg Catalog.jesse Catalog.ahimelech Catalog.nob)
    (sword : weapon Catalog.ahimelech = Catalog.goliath)
    (foe : origin Catalog.goliath = Catalog.philistia) :
    ∃ p, serves p Catalog.saul ∧ sawSonWith p Catalog.jesse Catalog.ahimelech Catalog.nob ∧ father Catalog.ahimelech = Catalog.ahitub ∧ origin p ≠ origin (weapon Catalog.ahimelech) := by
  refine ⟨_,role.2,report,priest,?_⟩
  rw [role.1,sword,foe]
  decide

/-! 1Sa.22.11 1Sa.22.12 1Sa.22.13 1Sa.22.14 1Sa.22.15 | ahimelech ahitub nob david jesse saul | How did Achimelech answer?
When summoned from Nobe, Achimelech son of Achitob describes David son of Isai as faithful to Saul. The priest denies knowledge of a conspiracy. -/
theorem faithful (father : Talmud.Person → Talmud.Person)
    (fromTown : Talmud.Person → Catalog.Entry)
    (faithfulTo : Talmud.Person → Talmud.Person → Prop)
    (knows : Talmud.Person → Prop)
    (priest : father Catalog.ahimelech = Catalog.ahitub ∧ fromTown Catalog.ahimelech = Catalog.nob)
    (servant : father Catalog.david = Catalog.jesse ∧ faithfulTo Catalog.david Catalog.saul)
    (denial : ¬knows Catalog.ahimelech) :
    ∃ p, father p = Catalog.ahitub ∧ fromTown p = Catalog.nob ∧ ¬knows p ∧ ∃ q, father q = Catalog.jesse ∧ faithfulTo q Catalog.saul := by
  exact ⟨_,priest.1,priest.2,denial,_,servant⟩

/-! 1Sa.22.16 1Sa.22.17 | ahimelech david | Would the guard kill the priests?
The guard refuses to carry out the sentence on Achimelech and the priests whom Saul accuses of helping David. -/
theorem refused (accused : Talmud.Person → Talmud.Person → Prop)
    (ordered struck : Talmud.Person → Prop)
    (charge : accused Catalog.ahimelech Catalog.david)
    (command : ordered Catalog.ahimelech)
    (refusal : ¬struck Catalog.ahimelech) :
    ∃ p, accused p Catalog.david ∧ ordered p ∧ ¬struck p := by
  exact ⟨_,charge,command,refusal⟩

/-! 1Sa.22.18 1Sa.22.19 | doeg edom nob | How many priests did Doeg kill?
The tally of eighty-five counts men wearing the linen ephod. The narrative of the attack on the town then names further victims. If these are additional the total is larger. -/
theorem eightyFive (country : Talmud.Person → Catalog.Entry)
    (priests others : Talmud.Person → Catalog.Entry → Nat)
    (origin : country Catalog.doeg = Catalog.edom)
    (count : priests Catalog.doeg Catalog.nob = 85)
    (more : 0 < others Catalog.doeg Catalog.nob) :
    ∃ p, country p = Catalog.edom ∧ 85 < priests p Catalog.nob + others p Catalog.nob := by
  exact ⟨_,origin,by omega⟩

/-! 1Sa.22.20 1Sa.22.21 1Sa.22.22 1Sa.22.23 | abiathar ahimelech ahitub david doeg edom saul | Who escaped?
Abiathar son of Achimelech escapes to David. David recalls seeing Doeg the Edomite and anticipating his report to Saul. -/
theorem oneEscaped (father : Talmud.Person → Talmud.Person)
    (fledTo : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (report : Talmud.Person → Talmud.Person → Prop)
    (family : father Catalog.abiathar = Catalog.ahimelech ∧ father Catalog.ahimelech = Catalog.ahitub)
    (flight : fledTo Catalog.abiathar = Catalog.david)
    (news : origin Catalog.doeg = Catalog.edom ∧ report Catalog.doeg Catalog.saul) :
    ∃ p, father (father p) = Catalog.ahitub ∧ fledTo p = Catalog.david ∧ ∃ q, origin q = Catalog.edom ∧ report q Catalog.saul := by
  exact ⟨Catalog.abiathar,by rw [family.1,family.2],flight,_,news⟩

/-! 1Sa.23.1 1Sa.23.2 1Sa.23.3 1Sa.23.4 1Sa.23.5 1Sa.23.6 | judah david keilah philistia abiathar ahimelech | Whom did David save?
Although afraid in Juda, David’s men follow him to save Ceila from the Philistines. Abiathar, son of Achimelech, brings the ephod there. -/
theorem ceila (fear : Talmud.Person → Prop)
    (saves : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (father : Talmud.Person → Talmud.Person)
    (arrives : Talmud.Person → Catalog.Entry → Prop)
    (fright : fear Catalog.judah)
    (rescue : saves Catalog.david Catalog.keilah Catalog.philistia)
    (son : father Catalog.abiathar = Catalog.ahimelech)
    (ephod : arrives Catalog.abiathar Catalog.keilah) :
    fear Catalog.judah ∧ ∃ town, saves Catalog.david town Catalog.philistia ∧ ∃ p, father p = Catalog.ahimelech ∧ arrives p town := by
  exact ⟨fright,_,rescue,_,son,ephod⟩

/-! 1Sa.23.7 1Sa.23.8 1Sa.23.9 1Sa.23.10 1Sa.23.11 1Sa.23.12 1Sa.23.13 | david abiathar israel keilah saul | Was Ceila a trap?
Saul expects the gates and bars of Ceila to hold David. David calls Abiathar for the ephod and asks what would happen if he remained. The answers concern that condition. David leaves and Saul abandons the expedition. -/
theorem gatesAndBars (inquires : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (stays comes : Talmud.Person → Catalog.Entry → Prop)
    (handsOver : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (prayer : inquires Catalog.david Catalog.abiathar Catalog.israel)
    (first : stays Catalog.david Catalog.keilah → comes Catalog.saul Catalog.keilah)
    (second : stays Catalog.david Catalog.keilah → handsOver Catalog.keilah Catalog.david Catalog.saul)
    (abandoned : ¬comes Catalog.saul Catalog.keilah) :
    inquires Catalog.david Catalog.abiathar Catalog.israel ∧ ¬stays Catalog.david Catalog.keilah ∧ ¬(stays Catalog.david Catalog.keilah ∧ ¬handsOver Catalog.keilah Catalog.david Catalog.saul) := by
  exact ⟨prayer,fun s => abandoned (first s),fun h => h.2 (second h.1)⟩

/-! 1Sa.23.14 1Sa.23.15 1Sa.23.16 1Sa.23.17 1Sa.23.18 | jonathan david horesh ziph saul israel | What did Jonathan say in the wood?
In the wood at Ziph Jonathan tells David that David will reign over Israel and Jonathan will be next to him. These are the ranks he predicts. -/
theorem nextToThee (meets : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (father : Talmud.Person → Talmud.Person)
    (rank : Talmud.Person → Talmud.Person → Nat)
    (wood : meets Catalog.jonathan Catalog.david Catalog.horesh Catalog.ziph)
    (son : father Catalog.jonathan = Catalog.saul)
    (first : rank Catalog.israel Catalog.david = 1)
    (next : rank Catalog.israel Catalog.jonathan = 2) :
    ∃ p, meets p Catalog.david Catalog.horesh Catalog.ziph ∧ father p = Catalog.saul ∧ rank Catalog.israel Catalog.david < rank Catalog.israel p := by
  exact ⟨_,wood,son,by omega⟩

/-! 1Sa.23.19 1Sa.23.20 1Sa.23.21 1Sa.23.22 1Sa.23.23 | ziph saul gibeah david horesh hachilah jeshimon judah | What did the Ziphites offer?
The men of Ziph report to Saul at Gabaa that David hides in the wood on Hachila beside Jesimon. Saul wants all his hiding places searched among the thousands of Juda. -/
theorem lurking (report : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (hideout : Talmud.Person → List Catalog.Entry)
    (search : Talmud.Person → Talmud.Person → Prop)
    (visit : report Catalog.ziph Catalog.saul = Catalog.gibeah)
    (landmarks : hideout Catalog.david = [Catalog.horesh,Catalog.hachilah,Catalog.jeshimon])
    (order : search Catalog.saul Catalog.judah) :
    report Catalog.ziph Catalog.saul ∉ hideout Catalog.david ∧ Catalog.hachilah ∈ hideout Catalog.david ∧ search Catalog.saul Catalog.judah := by
  rw [visit,landmarks]
  exact ⟨by decide,by decide,order⟩

/-! 1Sa.23.24 1Sa.23.25 1Sa.23.26 1Sa.23.27 1Sa.23.28 | ziph saul david maon arabah jeshimon philistia rock-of-escape | How did David escape at Maon?
The Ziphites go before Saul. David is at Maon, in the plain by Jesimon. At the Rock of division Saul breaks off the pursuit when news comes of a Philistine incursion. -/
theorem twoSides (ahead : Catalog.Entry → Talmud.Person → Prop)
    (camp : Talmud.Person → List Catalog.Entry)
    (turns : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (news : Catalog.Entry → Prop)
    (scouts : ahead Catalog.ziph Catalog.saul)
    (desert : camp Catalog.david = [Catalog.maon,Catalog.arabah,Catalog.jeshimon])
    (warning : news Catalog.philistia)
    (change : news Catalog.philistia → turns Catalog.saul Catalog.«rock-of-escape» = Catalog.philistia) :
    ahead Catalog.ziph Catalog.saul ∧ turns Catalog.saul Catalog.«rock-of-escape» ∉ camp Catalog.david := by
  rw [change warning,desert]
  exact ⟨scouts,by decide⟩

/-! 1Sa.24.1 1Sa.24.2 1Sa.24.3 | saul philistia israel david engedi wildgoats-rocks | How many sought David at Engaddi?
Back from pursuing the Philistines, Saul chooses three thousand men of Israel. He looks for David on the rocks of the wild goats at Engaddi. -/
theorem engaddi (returns : Talmud.Person → Catalog.Entry → Prop)
    (chosen : Talmud.Person → Talmud.Person → Nat)
    (seeks : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (back : returns Catalog.saul Catalog.philistia)
    (number : chosen Catalog.saul Catalog.israel = 3000)
    (search : seeks Catalog.saul Catalog.david Catalog.engedi Catalog.«wildgoats-rocks») :
    ∃ king, returns king Catalog.philistia ∧ chosen king Catalog.israel = 3000 ∧ seeks king Catalog.david Catalog.engedi Catalog.«wildgoats-rocks» := by
  exact ⟨_,back,number,search⟩

/-! 1Sa.24.4 1Sa.24.5 1Sa.24.6 1Sa.24.7 1Sa.24.8 | david saul | Why did David’s heart strike him?
He cut off only the hem of Saul’s robe: “The Lord be merciful unto me, that I may do no such thing to my master.” -/
theorem hemOnly (cuts strikes : Talmud.Person → Talmud.Person → Prop)
    (hem : cuts Catalog.david Catalog.saul)
    (oath : ¬strikes Catalog.david Catalog.saul) :
    ¬∀ p q, cuts p q → strikes p q := by
  exact fun h => oath (h _ _ hem)

/-! 1Sa.24.9 1Sa.24.10 1Sa.24.11 1Sa.24.12 1Sa.24.13 | david saul | What proof did David show?
The hem in his hand: “when I cut off the hem of thy robe, I would not put out my hand against thee.” -/
theorem proof (opportunity kills : Talmud.Person → Talmud.Person → Prop)
    (cave : opportunity Catalog.david Catalog.saul)
    (restraint : ¬kills Catalog.david Catalog.saul) :
    ∃ p q, opportunity p q ∧ ¬kills p q := by
  exact ⟨_,_,cave,restraint⟩

/-! 1Sa.24.9 1Sa.24.14 1Sa.24.15 1Sa.24.16 | israel saul david | Whom does Saul pursue?
David asks the king of Israel why he is pursuing a dead dog or a single flea. The paired descriptions apply to a single pursued man. -/
theorem flea (king : Talmud.Person → Talmud.Person)
    (targets : Talmud.Person → Talmud.Person → List String)
    (office : king Catalog.israel = Catalog.saul)
    (question : targets Catalog.saul Catalog.david = ["dead dog","flea"]) :
    (targets (king Catalog.israel) Catalog.david).Nodup ∧ (targets (king Catalog.israel) Catalog.david).length = 2 := by
  rw [office,question]
  decide

/-! 1Sa.24.17 1Sa.24.18 1Sa.24.19 1Sa.24.20 | david saul | What did Saul confess?
“Thou art more just than I: for thou hast done good to me, and I have rewarded thee with evil.” -/
theorem moreJust (good evil : Talmud.Person → Talmud.Person → Prop)
    (repaid : good Catalog.david Catalog.saul ∧ evil Catalog.saul Catalog.david)
    (opposites : ∀ p q, evil p q → ¬good p q) :
    good Catalog.david Catalog.saul ∧ ¬good Catalog.saul Catalog.david := by
  exact ⟨repaid.1,opposites _ _ repaid.2⟩

/-! 1Sa.24.21 1Sa.24.22 1Sa.24.23 | israel david saul | What did Saul ask David to swear?
Saul acknowledges David’s future kingship over Israel. David swears to preserve Saul’s offspring and name. -/
theorem swore (king : Talmud.Person → Talmud.Person)
    (oath : Talmud.Person → Talmud.Person → Prop)
    (preserve : Talmud.Person → Talmud.Person → Prop)
    (future : king Catalog.israel = Catalog.david)
    (sworn : oath Catalog.david Catalog.saul)
    (terms : ∀ p, oath p Catalog.saul → preserve p Catalog.saul) :
    preserve (king Catalog.israel) Catalog.saul := by
  rw [future]
  exact terms _ sworn

/-! 1Sa.25.1 1Sa.25.2 1Sa.25.3 | israel samuel ramatha-samuel david paran nabal maon caleb abigail carmel | Who were Nabal and Abigail?
Israel buries Samuel at Ramatha and David goes to Pharan. Nabal of Maon, of Caleb’s line and husband of Abigail, has three thousand sheep and a thousand goats at Carmel. -/
theorem flocks (buries : Talmud.Person → Talmud.Person → Catalog.Entry)
    (goes : Talmud.Person → Catalog.Entry)
    (house : Talmud.Person → Catalog.Entry × Talmud.Person × Talmud.Person)
    (animals : Talmud.Person → Catalog.Entry → Nat × Nat)
    (funeral : buries Catalog.israel Catalog.samuel = Catalog.«ramatha-samuel»)
    (desert : goes Catalog.david = Catalog.paran)
    (family : house Catalog.nabal = (Catalog.maon,Catalog.caleb,Catalog.abigail))
    (flock : animals Catalog.nabal Catalog.carmel = (3000,1000)) :
    goes Catalog.david ≠ buries Catalog.israel Catalog.samuel ∧ ∃ man, house man = (Catalog.maon,Catalog.caleb,Catalog.abigail) ∧ (animals man Catalog.carmel).1 + (animals man Catalog.carmel).2 = 4000 := by
  rw [desert,funeral]
  exact ⟨by decide,_,family,by rw [flock]; rfl⟩

/-! 1Sa.25.4 1Sa.25.5 1Sa.25.6 1Sa.25.7 1Sa.25.8 1Sa.25.9 | david nabal carmel | What did David’s ten men ask?
“We never molested them … give to thy servants whatsoever thy hand shall find.” -/
theorem tenMen (sent : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (party : sent Catalog.david Catalog.nabal Catalog.carmel = 10) :
    0 < sent Catalog.david Catalog.nabal Catalog.carmel ∧ sent Catalog.david Catalog.nabal Catalog.carmel ≠ 1 := by
  omega

/-! 1Sa.25.10 1Sa.25.11 1Sa.25.12 | david jesse nabal | How did Nabal answer?
“Who is David? … Shall I then take my bread … and give to men whom I know not whence they are?” -/
theorem whoIsDavid (father : Talmud.Person → Talmud.Person)
    (refuses : Talmud.Person → Talmud.Person → Prop)
    (son : father Catalog.david = Catalog.jesse)
    (bread : refuses Catalog.nabal Catalog.david) :
    ∃ p, father p = Catalog.jesse ∧ refuses Catalog.nabal p := by
  exact ⟨_,son,bread⟩

/-! 1Sa.25.14 1Sa.25.15 1Sa.25.16 1Sa.25.17 | abigail nabal david | What did the servant tell Abigail?
“They were a wall unto us both by night and day.” Evil is determined against thy husband. -/
theorem wall (warned : Talmud.Person → Talmud.Person → Prop)
    (guards : Talmud.Person → Talmud.Person → Bool → Prop)
    (message : warned Catalog.abigail Catalog.nabal)
    (watch : guards Catalog.david Catalog.nabal true ∧ guards Catalog.david Catalog.nabal false) :
    warned Catalog.abigail Catalog.nabal ∧ ∀ night, guards Catalog.david Catalog.nabal night := by
  exact ⟨message,fun night => by cases night <;> simp [watch.1,watch.2]⟩

/-! 1Sa.25.18 1Sa.25.19 1Sa.25.20 | abigail david nabal | What did Abigail bring?
Abigail takes six kinds of supplies to David without telling Nabal. The two hundred loaves and two hundred fig cakes are counted separately from the five sheep and five measures of corn. The six numerals add to 512 as a check on transcription. The measures have different units. -/
theorem gift (brings : Talmud.Person → Talmud.Person → List (String × Nat))
    (informed : Talmud.Person → Talmud.Person → Prop)
    (loads : brings Catalog.abigail Catalog.david = abigailGift)
    (quiet : ¬informed Catalog.abigail Catalog.nabal) :
    ¬informed Catalog.abigail Catalog.nabal ∧ (brings Catalog.abigail Catalog.david).length = 6 ∧ (brings Catalog.abigail Catalog.david).Nodup ∧ (brings Catalog.abigail Catalog.david)[0]? = some ("loaves",200) ∧ (brings Catalog.abigail Catalog.david).getLast? = some ("cakes of figs",200) ∧ ((brings Catalog.abigail Catalog.david).map Prod.snd).foldl (· + ·) 0 = 512 := by
  rw [loads]
  exact ⟨quiet,by decide⟩

/-! 1Sa.25.21 1Sa.25.22 | david | What had David sworn?
David has guarded the property without loss. Receiving evil in return, he vows that no male will remain by morning. -/
theorem vainKeeping (losses proposedSurvivors : Talmud.Person → Nat)
    (guard : losses Catalog.david = 0)
    (vow : proposedSurvivors Catalog.david = 0) :
    ¬(0 < losses Catalog.david ∨ 0 < proposedSurvivors Catalog.david) := by
  omega

/-! 1Sa.25.23 1Sa.25.24 1Sa.25.25 1Sa.25.26 1Sa.25.27 | abigail nabal david | What did Abigail plead?
Abigail associates Nabal’s name with folly but takes responsibility for the offence upon herself before David. -/
theorem foolByName (describes : Talmud.Person → Talmud.Person → String)
    (answersFor : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (name : describes Catalog.abigail Catalog.nabal = "folly")
    (plea : answersFor Catalog.abigail Catalog.nabal Catalog.david) :
    ∃ p q, p ≠ q ∧ describes p q = "folly" ∧ answersFor p q Catalog.david := by
  exact ⟨Catalog.abigail,Catalog.nabal,by decide,name,plea⟩

/-! 1Sa.25.23 1Sa.25.28 1Sa.25.29 1Sa.25.30 1Sa.25.31 | abigail david israel | What did Abigail foresee?
Abigail looks ahead to David’s rule over Israel. She asks him to avoid the future burden of having avenged himself or shed innocent blood. -/
theorem bundle (foresees : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (avenges blood regret : Talmud.Person → Prop)
    (hope : foresees Catalog.abigail Catalog.david Catalog.israel)
    (caution : avenges Catalog.david ∨ blood Catalog.david → regret Catalog.david) :
    ¬regret Catalog.david → foresees Catalog.abigail Catalog.david Catalog.israel ∧ ¬avenges Catalog.david ∧ ¬blood Catalog.david := by
  grind

/-! 1Sa.25.32 1Sa.25.33 1Sa.25.34 1Sa.25.35 | david israel abigail nabal | What did David bless?
David blesses the God of Israel and Abigail. He credits her timely meeting with sparing Nabal’s household. -/
theorem keptFromBlood (blessesGodOf : Talmud.Person → Talmud.Person → Prop)
    (stops : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (attacks : Talmud.Person → Talmud.Person → Prop)
    (thanks : blessesGodOf Catalog.david Catalog.israel)
    (meeting : stops Catalog.abigail Catalog.david Catalog.nabal)
    (effect : ∀ p q r, stops p q r → ¬attacks q r) :
    blessesGodOf Catalog.david Catalog.israel ∧ ¬attacks Catalog.david Catalog.nabal := by
  exact ⟨thanks,effect _ _ _ meeting⟩

/-! 1Sa.25.36 1Sa.25.37 1Sa.25.38 | nabal abigail | How did Nabal die?
Abigail tells Nabal in the morning. The time to his death is given as about ten days. -/
theorem tenDays (tells : Talmud.Person → Talmud.Person → Nat)
    (death : Talmud.Person → Nat)
    (interval : death Catalog.nabal = tells Catalog.abigail Catalog.nabal + 10) :
    tells Catalog.abigail Catalog.nabal < death Catalog.nabal ∧ death Catalog.nabal - tells Catalog.abigail Catalog.nabal = 10 := by
  omega

/-! 1Sa.25.39 1Sa.25.40 1Sa.25.41 1Sa.25.42 | nabal abigail david carmel | Whom did David send for?
After Nabal’s death David’s messengers go to Carmel. Abigail sets out with five waiting maids, six travellers counting Abigail herself and excluding the messengers. -/
theorem fiveDamsels (widow : Talmud.Person → Talmud.Person)
    (asksAt : Talmud.Person → Talmud.Person → Catalog.Entry)
    (maids : Talmud.Person → Nat)
    (husband : widow Catalog.nabal = Catalog.abigail)
    (proposal : asksAt Catalog.david Catalog.abigail = Catalog.carmel)
    (party : maids Catalog.abigail = 5) :
    asksAt Catalog.david (widow Catalog.nabal) = Catalog.carmel ∧ maids (widow Catalog.nabal) + 1 = 6 := by
  rw [husband,proposal,party]
  decide

/-! 1Sa.25.42 1Sa.25.43 1Sa.25.44 | david ahinoam abigail jezreel-h3157g saul michal palti laish gallim | Who were David’s wives?
David’s two wives here are Achinoam of Jezrahel and Abigail. Saul gives Michol to Phalti son of Lais of Gallim. -/
theorem twoWives (wives : Talmud.Person → List Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (gives : Talmud.Person → Talmud.Person → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (marriages : wives Catalog.david = [Catalog.ahinoam,Catalog.abigail])
    (first : home Catalog.ahinoam = Catalog.«jezreel-h3157g»)
    (transfer : gives Catalog.saul Catalog.michal = Catalog.palti)
    (family : father Catalog.palti = Catalog.laish)
    (place : home Catalog.palti = Catalog.gallim) :
    (wives Catalog.david).length = 2 ∧ Catalog.michal ∉ wives Catalog.david ∧ father (gives Catalog.saul Catalog.michal) = Catalog.laish ∧ home (gives Catalog.saul Catalog.michal) ≠ home Catalog.ahinoam := by
  rw [marriages,transfer,family,place,first]
  decide

end Bible.OneSamuelFugitive

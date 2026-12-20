import Bible.Catalog

namespace Bible.JoshuaJericho

-- Circuits of Jericho on each of the seven days.
def circuits : Nat → Nat
  | 7 => 7
  | _ => 1

-- The lot narrows from tribe to family to house to man.
def lot : List String := ["tribe of Juda", "family of Zare", "house of Zabdi", "Achan"]

/-! Jos.1.1 Jos.1.2 Jos.1.3 Jos.1.4 Jos.1.5 Jos.1.6 Jos.1.7 Jos.1.8 Jos.1.9 | joshua nun moses israel jordan heth lebanon euphrates great-sea | What is promised to Josue?
Josue son of Nun receives the promise of continuing help. Israel is to cross the Jordan and the description mentions Libanus, the Euphrates, the land of the Hethites and the great sea. Keep the river crossed distinct from the river of the boundary. -/
theorem asWithMoses (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.joshua = Catalog.nun)
    (withLeader : Talmud.Person → Prop)
    (past : withLeader Catalog.moses)
    (promise : withLeader Catalog.moses → withLeader Catalog.joshua)
    (cross : Talmud.Person → Catalog.Entry)
    (way : cross Catalog.israel = Catalog.jordan)
    (bounds : Talmud.Person → List Catalog.Entry)
    (territory : bounds Catalog.heth = [Catalog.lebanon,Catalog.euphrates,Catalog.«great-sea»]) :
    withLeader Catalog.joshua ∧ father Catalog.joshua ≠ Catalog.moses ∧
  Catalog.euphrates ∈ bounds Catalog.heth ∧ cross Catalog.israel ∉ bounds Catalog.heth := by
  refine ⟨promise past,?_⟩
  rw [line,way,territory]
  decide

/-! Jos.1.12 Jos.1.13 Jos.1.14 Jos.1.15 Jos.1.16 Jos.1.17 Jos.1.18 | reuben gad manasseh tribe-gad tribe-manasseh moses jordan joshua | What do the tribes beyond the Jordan answer?
Ruben, Gad and the half tribe of Manasses answer Josue. The promise to obey him as they obeyed Moses covers the command to pass armed over the Jordan. Count two full shares and one half in half shares. -/
theorem soObeyThee (army : List (Talmud.Person × Nat))
    (part : army = [(Catalog.reuben,2),(Catalog.gad,2),(Catalog.manasseh,1)])
    (tribe : Talmud.Person → Catalog.Entry)
    (g : tribe Catalog.gad = Catalog.«tribe-gad»)
    (m : tribe Catalog.manasseh = Catalog.«tribe-manasseh»)
    (heed : Talmud.Person → Catalog.Entry → Prop)
    (before : heed Catalog.moses Catalog.jordan)
    (answer : ∀ r,heed Catalog.moses r → heed Catalog.joshua r) :
    (army.map Prod.snd).sum = 5 ∧ (army.tail.map fun p => tribe p.1) = [Catalog.«tribe-gad»,Catalog.«tribe-manasseh»] ∧
  heed Catalog.joshua Catalog.jordan := by
  rw [part]
  exact ⟨rfl,by change [tribe Catalog.gad,tribe Catalog.manasseh] = _; rw [g,m],answer _ before⟩

/-! Jos.2.1 Jos.2.2 Jos.2.3 Jos.2.4 Jos.2.5 Jos.2.6 | joshua nun shittim jericho rahab israel | How did Rahab hide the spies?
Josue son of Nun sends the two from Setim to Jericho. Rahab acknowledges their coming but conceals the men. In this case admitting the visit is consistent with keeping their whereabouts hidden. -/
theorem hidden (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.joshua = Catalog.nun)
    (sent : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (spies : sent Catalog.joshua Catalog.shittim Catalog.jericho = 2)
    (acknowledge hide : Talmud.Person → Talmud.Person → Prop)
    (truth : acknowledge Catalog.rahab Catalog.israel)
    (roof : hide Catalog.rahab Catalog.israel) :
    sent Catalog.joshua Catalog.shittim Catalog.jericho = 2 ∧ father Catalog.joshua ≠ Catalog.rahab ∧
  ¬ (∀ host,acknowledge host Catalog.israel → ¬ hide host Catalog.israel) := by
  exact ⟨spies,by rw [line]; decide,fun h => h Catalog.rahab truth roof⟩

/-! Jos.2.8 Jos.2.9 Jos.2.10 Jos.2.11 Jos.2.12 Jos.2.13 Jos.2.14 | rahab egypt red-sea amorites jordan sihon og israel | What did Rahab ask in return?
Rahab has heard of the Red Sea on leaving Egypt and of the two Amorite kings across the Jordan. She seeks the safety of her family in return for showing mercy to the men. -/
theorem mercyForMercy (heard : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (sea : heard Catalog.rahab Catalog.egypt Catalog.«red-sea»)
    (kings : Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (defeat : kings Catalog.amorites Catalog.jordan = [Catalog.sihon,Catalog.og])
    (kind saved : Talmud.Person → Talmud.Person → Prop)
    (welcome : kind Catalog.rahab Catalog.israel)
    (terms : kind Catalog.rahab Catalog.israel → saved Catalog.israel Catalog.rahab) :
    heard Catalog.rahab Catalog.egypt Catalog.«red-sea» ∧ Catalog.«red-sea» ≠ Catalog.jordan ∧
  (kings Catalog.amorites Catalog.jordan).length = 2 ∧ (kings Catalog.amorites Catalog.jordan).Nodup ∧ saved Catalog.israel Catalog.rahab := by
  rw [defeat]
  exact ⟨sea,by decide,rfl,by decide,terms welcome⟩

/-! Jos.2.17 Jos.2.22 | rahab jericho | How long did the spies hide?
They are blameless of the oath unless the scarlet cord is missing. They stayed in the mountains three days. -/
theorem threeDays : (3 : Nat) = 1 + 1 + 1 := by decide

/-! Jos.5.2 Jos.5.3 Jos.5.4 Jos.5.5 Jos.5.6 Jos.5.7 Jos.5.8 Jos.5.9 | joshua gilgal israel egypt | Why the second circumcision?
Josue carries out the command at Galgal. Compare the men who left Egypt with the next generation in Israel. The second occasion need not be a second operation on the same people. -/
theorem secondCircumcision (already : Talmud.Person → Catalog.Entry → List Nat)
    (next : Talmud.Person → Catalog.Entry → List Nat)
    (apart : ∀ p,p ∈ next Catalog.joshua Catalog.gilgal → p ∉ already Catalog.israel Catalog.egypt)
    (p : Nat)
    (born : p ∈ next Catalog.joshua Catalog.gilgal) :
    p ∉ already Catalog.israel Catalog.egypt ∧ next Catalog.joshua Catalog.gilgal ≠ already Catalog.israel Catalog.egypt := by
  exact ⟨apart p born,fun same => apart p born (same ▸ born)⟩

/-! Exo.3.5 Jos.5.13 Jos.5.14 Jos.5.15 Jos.5.16 | joshua jericho moses | What was Josue told to loose?
The instruction outside Jericho repeats the command to Moses at the bush. Substituting the reason given in each case yields the same act. -/
theorem looseShoes (place : Talmud.Person → Catalog.Entry)
    (near : place Catalog.joshua = Catalog.jericho)
    (holy : Catalog.Entry → Prop)
    (here : holy Catalog.jericho)
    (bush : holy (place Catalog.moses))
    (loose : Talmud.Person → Prop)
    (command : ∀ p,holy (place p) → loose p) :
    loose Catalog.joshua ∧ loose Catalog.moses := by
  exact ⟨command _ (by rw [near]; exact here),command _ bush⟩

/-! Jos.6.1 Jos.6.2 Jos.6.3 Jos.6.4 Jos.6.5 | joshua jericho israel | How many times was Jericho compassed?
Once a day for six days and seven times on the seventh: thirteen circuits. -/
theorem thirteen (order : Talmud.Person → Catalog.Entry → Nat → Nat)
    (command : order Catalog.joshua Catalog.jericho = circuits)
    (walk : Talmud.Person → Nat → Nat)
    (obey : walk Catalog.israel = order Catalog.joshua Catalog.jericho) :
    ([1,2,3,4,5,6,7].map (walk Catalog.israel)).sum = 13 ∧ walk Catalog.israel 7 = 7 := by
  rw [obey,command]
  decide

/-! Jos.6.6 Jos.6.7 Jos.6.8 Jos.6.9 Jos.6.10 Jos.6.11 Jos.6.12 | nun joshua | In what order did they march?
Josue son of Nun calls the priests. Between the armed men and the rear guard, the seven trumpet bearers precede the ark. -/
theorem order (son : Talmud.Person → Talmud.Person)
    (line : son Catalog.nun = Catalog.joshua)
    (march : Talmud.Person → List String)
    (plan : march Catalog.joshua = ["armed","trumpets","ark","rear"])
    (priests horns : Nat)
    (seven : priests = 7)
    (each : horns = priests) :
    ((march (son Catalog.nun)).idxOf "trumpets" < (march (son Catalog.nun)).idxOf "ark") ∧ horns = 7 := by
  rw [line,plan,each,seven]
  decide

/-! Jos.6.13 Jos.6.14 Jos.6.15 Jos.6.16 | joshua israel | When did they shout?
On the seventh day, at the seventh going about. -/
theorem seventhOfSeventh (signal : Talmud.Person → Nat × Nat)
    (order : signal Catalog.joshua = (7,circuits 7))
    (shout : Talmud.Person → Nat × Nat)
    (obey : shout Catalog.israel = signal Catalog.joshua) :
    shout Catalog.israel = (7,7) ∧ (shout Catalog.israel).2 > circuits 6 := by
  rw [obey,order]
  decide

/-! Jos.6.17 Jos.6.18 Jos.6.19 Jos.6.20 Jos.6.21 Jos.6.24 | israel jericho | What was consecrated?
Israel is warned against taking what belongs to the ban at Jericho. The four classes of metal have a specified destination in the treasury. -/
theorem consecrated (treasury : Talmud.Person → Catalog.Entry → List String)
    (goods : treasury Catalog.israel Catalog.jericho = ["silver","gold","brass","iron"])
    (privateUse : String → Prop)
    (reserve : ∀ x,x ∈ treasury Catalog.israel Catalog.jericho → ¬ privateUse x) :
    (treasury Catalog.israel Catalog.jericho).length = 4 ∧ ¬ privateUse "gold" ∧ ¬ privateUse "iron" := by
  exact ⟨by rw [goods]; rfl,reserve _ (by rw [goods]; decide),reserve _ (by rw [goods]; decide)⟩

/-! Jos.2.12 Jos.2.13 Jos.2.14 Jos.6.17 Jos.6.22 Jos.6.23 Jos.6.24 Jos.6.25 | joshua rahab jericho israel | Who was saved?
The order at Jericho preserves Rahab’s household. The men bring them out and the account places her among Israel. This gives a counterexample to an unrestricted claim that everyone in the city perished. -/
theorem oathKept (ordered : Talmud.Person → Talmud.Person → Prop)
    (spared : ordered Catalog.joshua Catalog.rahab)
    (home : Talmud.Person → Catalog.Entry)
    (city : home Catalog.rahab = Catalog.jericho)
    (livesWith : Talmud.Person → Talmud.Person → Prop)
    (result : ordered Catalog.joshua Catalog.rahab → livesWith Catalog.rahab Catalog.israel) :
    ¬ (∀ p,home p = Catalog.jericho → ¬ livesWith p Catalog.israel) := by
  exact fun all => all _ city (result spared)

/-! Jos.6.26 Jos.6.27 | joshua jericho | What curse is on rebuilding Jericho?
The curse pronounced by Josue mentions the firstborn at the foundation and the youngest at the gates. If there is more than one child, the positions are distinct. -/
theorem firstAndLast (sons : List Talmud.Person)
    (many : 1 < sons.length)
    (milestones : Talmud.Person → Catalog.Entry → Nat × Nat)
    (curse : milestones Catalog.joshua Catalog.jericho = (1,sons.length)) :
    (milestones Catalog.joshua Catalog.jericho).1 < (milestones Catalog.joshua Catalog.jericho).2 := by
  rw [curse]
  exact many

/-! Jos.7.1 Jos.7.2 Jos.7.3 Jos.7.4 Jos.7.5 Jos.7.6 | joshua jericho ai beth-aven bethel israel shebarim achan | What scale of defeat does the first report from Hai describe?
Josue sends men from Jericho to Hai near Bethaven, east of Bethel. The narrative connects Achan’s act with Israel’s defeat. Of about three thousand sent, thirty-six fell during the rout toward Sabarim. At the round figure the deaths exceed one percent and fall below two. -/
theorem threeThousand (sent : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (scout : sent Catalog.joshua Catalog.jericho Catalog.ai = 3000)
    (near eastOf : Catalog.Entry → Catalog.Entry → Prop)
    (site : near Catalog.ai Catalog.«beth-aven» ∧ eastOf Catalog.ai Catalog.bethel)
    (lost : Talmud.Person → Catalog.Entry → Nat)
    (loss : lost Catalog.israel Catalog.shebarim = 36)
    (breach : Talmud.Person → Prop)
    (act : breach Catalog.achan)
    (people : breach Catalog.achan → breach Catalog.israel) :
    near Catalog.ai Catalog.«beth-aven» ∧ eastOf Catalog.ai Catalog.bethel ∧ breach Catalog.israel ∧
  sent Catalog.joshua Catalog.jericho Catalog.ai < 100 * lost Catalog.israel Catalog.shebarim ∧
  100 * lost Catalog.israel Catalog.shebarim < 2 * sent Catalog.joshua Catalog.jericho Catalog.ai := by
  rw [scout,loss]
  exact ⟨site.1,site.2,people act,by decide,by decide⟩

/-! Jos.7.7 Jos.7.8 Jos.7.9 Jos.7.10 Jos.7.11 Jos.7.12 Jos.7.13 Jos.7.14 Jos.7.15 | joshua jordan amorites canaan israel | Why could Israel not stand?
Josue asks why the people crossed the Jordan into danger from the Amorites and fears the response in Chanaan. The reply makes removal of the offence a necessary condition of standing against enemies. -/
theorem untilRemoved (fears : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (complaint : fears Catalog.joshua Catalog.jordan Catalog.amorites)
    (alarm : fears Catalog.joshua Catalog.jordan Catalog.canaan)
    (stands clear : Talmud.Person → Prop)
    (answer : stands Catalog.israel → clear Catalog.israel)
    (still : ¬ clear Catalog.israel) :
    fears Catalog.joshua Catalog.jordan Catalog.amorites ∧ fears Catalog.joshua Catalog.jordan Catalog.canaan ∧ ¬ stands Catalog.israel := by
  exact ⟨complaint,alarm,fun h => still (answer h)⟩

/-! Jos.7.1 Jos.7.16 Jos.7.17 Jos.7.18 | joshua israel judah zerah zabdi achan tribe-judah carmi-h3756h | How was Achan found?
Josue brings Israel forward by tribe, family, house and man. The lot names Juda, Zare, Zabdi and Achan. Charmi is part of the genealogy but has no separate selection step. -/
theorem narrowed (select : Talmud.Person → Talmud.Person → List Talmud.Person)
    (steps : select Catalog.joshua Catalog.israel = [Catalog.judah,Catalog.zerah,Catalog.zabdi,Catalog.achan])
    (tribe : Talmud.Person → Catalog.Entry)
    (reg : tribe Catalog.judah = Catalog.«tribe-judah»)
    (father : Talmud.Person → Talmud.Person)
    (carmi : father Catalog.achan = Catalog.«carmi-h3756h»)
    (zabdi : father Catalog.«carmi-h3756h» = Catalog.zabdi)
    (zerah : father Catalog.zabdi = Catalog.zerah) :
    let s := select Catalog.joshua Catalog.israel
  s.length = lot.length ∧ s.getLast? = some Catalog.achan ∧
  s.head?.map tribe = some Catalog.«tribe-judah» ∧ father Catalog.achan ∉ s ∧
  s[1]? = some (father (father (father Catalog.achan))) := by
  rw [steps,carmi,zabdi,zerah]
  exact ⟨rfl,rfl,congrArg some reg,by decide,rfl⟩

/-! Jos.7.19 Jos.7.20 Jos.7.21 Jos.7.22 Jos.7.23 | achan joshua babylon israel | What had Achan taken?
Achan tells Josue of a garment and two weights. The Hebrew describes the garment as from Sennaar, here under Babylon. The weights are two hundred sicles of silver and fifty of gold. Their sum concerns weight alone. -/
theorem stolen (report : Talmud.Person → Talmud.Person → Catalog.Entry × Nat × Nat)
    (items : report Catalog.achan Catalog.joshua = (Catalog.babylon,200,50))
    (find : Talmud.Person → Catalog.Entry × Nat × Nat)
    (found : find Catalog.israel = report Catalog.achan Catalog.joshua) :
    let goods := find Catalog.israel
  goods.1 = Catalog.babylon ∧ goods.2.1 = 4 * goods.2.2 ∧ goods.2.1 + goods.2.2 = 250 := by
  rw [found,items]
  decide

/-! Jos.7.24 Jos.7.25 Jos.7.26 | joshua achan achor-valley israel zerah | Why is it called Achor?
The account names Achan as a descendant of Zare. Josue and Israel take him to the valley of Achor. The name recalls the trouble he caused. The heap of stones marks the place where the descendant of Zare was taken. -/
theorem achor (takes : Talmud.Person → Talmud.Person → Catalog.Entry)
    (journey : takes Catalog.joshua Catalog.achan = Catalog.«achor-valley»)
    (heap : Talmud.Person → Catalog.Entry)
    (endOfRoad : heap Catalog.israel = takes Catalog.joshua Catalog.achan)
    (ancestor : Talmud.Person → Talmud.Person → Prop)
    (line : ancestor Catalog.zerah Catalog.achan) :
    heap Catalog.israel = Catalog.«achor-valley» ∧ (∃ p,ancestor Catalog.zerah p ∧ takes Catalog.joshua p = heap Catalog.israel) := by
  exact ⟨endOfRoad.trans journey,Catalog.achan,line,endOfRoad.symm⟩

/-! Jos.8.1 Jos.8.2 Jos.8.3 Jos.8.4 Jos.8.5 Jos.8.6 Jos.8.7 Jos.8.8 | joshua jericho ai | How was Hai to be taken?
The order to Josue allows spoil from Hai, in contrast with the ban at Jericho. The ambush is to enter after the pursuers leave. -/
theorem ambush (keep : Talmud.Person → Catalog.Entry → Prop)
    (earlier : ¬ keep Catalog.joshua Catalog.jericho)
    (now : keep Catalog.joshua Catalog.ai)
    (chase enter : Catalog.Entry → Prop)
    (plan : chase Catalog.ai → enter Catalog.ai)
    (leave : chase Catalog.ai) :
    enter Catalog.ai ∧ ¬ (∀ town,keep Catalog.joshua town ↔ keep Catalog.joshua Catalog.ai) := by
  exact ⟨plan leave,fun h => earlier ((h _).mpr now)⟩

/-! Jos.8.9 Jos.8.10 Jos.8.11 Jos.8.12 Jos.8.13 | joshua bethel ai israel | Do the two figures for the ambush have to be added?
Thirty thousand go by night. Five thousand are placed between Bethel and Hai. The text alone does not specify their overlap. The combined count is thirty-five thousand exactly if the groups are disjoint. If all five thousand were included in the first count, the total is thirty thousand. -/
theorem ambushers (sent : Talmud.Person → Nat)
    (night : sent Catalog.joshua = 30000)
    (between : Catalog.Entry → Catalog.Entry → Nat)
    (west : between Catalog.bethel Catalog.ai = 5000)
    (both total : Nat)
    (union : total + both = sent Catalog.joshua + between Catalog.bethel Catalog.ai)
    (bound : both ≤ between Catalog.bethel Catalog.ai)
    (levy : Talmud.Person → Nat)
    (force : levy Catalog.israel = total) :
    30000 ≤ levy Catalog.israel ∧ levy Catalog.israel ≤ 35000 ∧
  (levy Catalog.israel = 35000 ↔ both = 0) ∧ (levy Catalog.israel = 30000 ↔ both = 5000) := by
  omega

/-! Jos.8.14 Jos.8.15 Jos.8.16 Jos.8.17 | joshua arabah ai israel bethel | Who was left in the city?
The men who leave Hai and Bethel to pursue Israel find Josue’s force moving toward the plain. Given that both towns send everyone in pursuit, neither retains a defender. -/
theorem leftOpen (toward : Talmud.Person → Catalog.Entry)
    (flight : toward Catalog.joshua = Catalog.arabah)
    (stays : Catalog.Entry → Nat)
    (chase : Catalog.Entry → Talmud.Person → Prop)
    (pursue : chase Catalog.ai Catalog.israel ∧ chase Catalog.bethel Catalog.israel)
    (all : ∀ t,chase t Catalog.israel → stays t = 0) :
    toward Catalog.joshua = Catalog.arabah ∧ stays Catalog.ai + stays Catalog.bethel = 0 := by
  rw [all _ pursue.1,all _ pursue.2]
  exact ⟨flight,rfl⟩

/-! Jos.8.18 Jos.8.19 Jos.8.20 Jos.8.21 Jos.8.22 | joshua ai israel | What was the sign?
Josue raises his shield toward Hai. The ambush rises, sets the city on fire and Israel sees smoke. The signal reaches the main force through this sequence. -/
theorem shieldSign (shield : Talmud.Person → Catalog.Entry → Prop)
    (burns : Catalog.Entry → Prop)
    (sees : Talmud.Person → Catalog.Entry → Prop)
    (given : shield Catalog.joshua Catalog.ai)
    (ambush : ∀ town,shield Catalog.joshua town → burns town)
    (smoke : ∀ town,burns town → sees Catalog.israel town) :
    burns Catalog.ai ∧ sees Catalog.israel Catalog.ai := by
  exact ⟨ambush _ given,smoke _ (ambush _ given)⟩

/-! Jos.8.23 Jos.8.24 Jos.8.25 Jos.8.26 Jos.8.27 Jos.8.28 Jos.8.29 | ai israel joshua | How many fell at Hai?
The report counts twelve thousand from Hai. The Israelite action under Josue continues until the end of the fighting. The removal of the king’s body is ordered at sunset. -/
theorem twelveThousand (dead : Catalog.Entry → Nat)
    (city : dead Catalog.ai = 12000)
    (stops : Talmud.Person → Nat)
    (finish : Talmud.Person → Catalog.Entry → Nat)
    (order : finish Catalog.israel Catalog.ai ≤ stops Catalog.joshua)
    (sunset : Nat)
    (later : stops Catalog.joshua ≤ sunset) :
    dead Catalog.ai = 12 * 1000 ∧ finish Catalog.israel Catalog.ai ≤ sunset := by
  exact ⟨city,Nat.le_trans order later⟩

/-! Jos.8.30 Jos.8.31 Jos.8.32 Jos.8.33 | moses ebal-mount joshua israel levi gerizim-mount | What was done at Mount Hebal?
Josue builds on Hebal according to Moses. The priests of Levi stand with the ark. Israel is divided between the side of Garizim and the side of Hebal. Check that the altar is on exactly the second side. -/
theorem bothSides (altar : Talmud.Person → Catalog.Entry)
    (law : altar Catalog.moses = Catalog.«ebal-mount»)
    (built : altar Catalog.joshua = altar Catalog.moses)
    (sides : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (ark : sides Catalog.israel Catalog.levi = [Catalog.«gerizim-mount»,Catalog.«ebal-mount»]) :
    (sides Catalog.israel Catalog.levi).Nodup ∧ (sides Catalog.israel Catalog.levi)[1]? = some (altar Catalog.joshua) ∧
  (sides Catalog.israel Catalog.levi)[0]? ≠ some (altar Catalog.joshua) := by
  rw [ark,built,law]
  decide

/-! Jos.8.34 Jos.8.35 | joshua israel moses | Was anything left out?
“He left out nothing of those things which Moses had commanded, but he repeated all before all the people.” -/
theorem nothingLeftOut (commanded : Talmud.Person → List String)
    (read : Talmud.Person → Talmud.Person → List String)
    (whole : read Catalog.joshua Catalog.israel = commanded Catalog.moses) :
    ∀ x,x ∈ commanded Catalog.moses → x ∈ read Catalog.joshua Catalog.israel := by
  rw [whole]
  exact fun _ h => h

end Bible.JoshuaJericho

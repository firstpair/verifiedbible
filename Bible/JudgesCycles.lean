import Bible.Catalog

namespace Bible.JudgesCycles

-- Years of oppression and of rest in the first cycles of Judges.
structure Cycle where
  oppressor : String
  servedYears : Nat
  deliverer : String
  restYears : Nat
  deriving DecidableEq

def cycles : List Cycle :=
  [⟨"Chusan Rasathaim", 8, "Othoniel", 40⟩, ⟨"Eglon", 18, "Aod", 80⟩, ⟨"Jabin", 20, "Debbora and Barac", 40⟩,
   ⟨"Madian", 7, "Gedeon", 40⟩]

-- The tribes that did not drive out the Chanaanites in Judges 1.
def notDrivenOut : List String := ["Benjamin", "Manasses", "Ephraim", "Zabulon", "Aser", "Nephtali", "Dan"]

/-! Jdg.1.1 Jdg.1.2 Jdg.1.3 Jdg.1.4 | israel joshua judah simeon canaan bezek perizzites | Who goes up first after Josue?
Juda is chosen first after Josue. Simeon agrees to fight alongside his brother. At Bezec ten thousand of two peoples fall. A count of the whole force does not assign five thousand to each. -/
theorem judahFirst (lots : Talmud.Person → Talmud.Person → List Talmud.Person)
    (pair : lots Catalog.israel Catalog.joshua = [Catalog.judah,Catalog.simeon])
    (loss : Catalog.Entry → Catalog.Entry → Nat)
    (ten : loss Catalog.canaan Catalog.bezek + loss Catalog.perizzites Catalog.bezek = 10000) :
    (lots Catalog.israel Catalog.joshua).head? = some Catalog.judah ∧
  (loss Catalog.canaan Catalog.bezek = loss Catalog.perizzites Catalog.bezek ↔ loss Catalog.canaan Catalog.bezek = 5000) := by
  rw [pair]
  exact ⟨rfl,by omega⟩

/-! Jdg.1.5 Jdg.1.6 Jdg.1.7 | adoni-bezek bezek jerusalem canaan perizzites | Why did Adonibezec say God had repaid him?
Adonibezec recalls seventy kings who suffered what he himself endured. Count the seventy and the captive at Bezec separately. He dies in Jerusalem. -/
theorem requited (prisoners : Talmud.Person → List Talmud.Person)
    (seventy : (prisoners Catalog.«adoni-bezek»).length = 70)
    (distinct : (prisoners Catalog.«adoni-bezek»).Nodup)
    (other : Catalog.«adoni-bezek» ∉ prisoners Catalog.«adoni-bezek»)
    (endpoints : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (way : endpoints Catalog.«adoni-bezek» = (Catalog.bezek,Catalog.jerusalem))
    (defeated : Catalog.Entry → List Catalog.Entry)
    (battle : defeated Catalog.bezek = [Catalog.canaan,Catalog.perizzites]) :
    let all := List.cons Catalog.«adoni-bezek» (prisoners Catalog.«adoni-bezek»)
  all.length = 71 ∧ all.Nodup ∧
  defeated (endpoints Catalog.«adoni-bezek»).1 ≠ [] ∧ (endpoints Catalog.«adoni-bezek»).1 ≠ (endpoints Catalog.«adoni-bezek»).2 := by
  rw [way]
  exact ⟨by simp [seventy],List.nodup_cons.mpr ⟨other,distinct⟩,by simp [battle],by decide⟩

/-! Jdg.1.8 Jdg.1.9 Jdg.1.10 Jdg.1.11 | judah jerusalem hebron debir canaan negeb shephelah sheshai ahiman talmai-h8526g | What did Juda take?
After taking Jerusalem, Juda fights the Chanaanites in the hills, south and low country. Between Jerusalem and Dabir comes Hebron. Compare the three cities with the three men named there. -/
theorem judahTook (cities : Talmud.Person → List Catalog.Entry)
    (way : cities Catalog.judah = [Catalog.jerusalem,Catalog.hebron,Catalog.debir])
    (districts : Catalog.Entry → List Catalog.Entry)
    (land : districts Catalog.canaan = [Catalog.negeb,Catalog.shephelah])
    (fallen : Catalog.Entry → List Talmud.Person)
    (three : fallen Catalog.hebron = [Catalog.sheshai,Catalog.ahiman,Catalog.«talmai-h8526g»]) :
    (cities Catalog.judah)[1]?.map fallen = some [Catalog.sheshai,Catalog.ahiman,Catalog.«talmai-h8526g»] ∧
  (cities Catalog.judah).length = (fallen Catalog.hebron).length ∧
  (districts Catalog.canaan).length < (cities Catalog.judah).length := by
  rw [way,land]
  exact ⟨congrArg some three,by rw [three]; rfl,by decide⟩

/-! Jdg.1.16 Jdg.1.17 Jdg.1.18 Jdg.1.19 | kenite moses jericho negeb arad judah simeon canaan hormah gaza ashkelon ekron | Why were the valley people not destroyed?
The kinsmen of Moses travel south with Juda. After the joint attack with Simeon and three coastal victories the valley still resists. These gains do not imply complete possession. -/
theorem chariots (way : Catalog.Entry → Talmud.Person → List Catalog.Entry)
    (kin : way Catalog.kenite Catalog.moses = [Catalog.jericho,Catalog.negeb,Catalog.arad])
    (attack : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (together : attack Catalog.judah Catalog.simeon Catalog.canaan = Catalog.hormah)
    (coast : Talmud.Person → List Catalog.Entry)
    (took : coast Catalog.judah = [Catalog.gaza,Catalog.ashkelon,Catalog.ekron])
    (held : Talmud.Person → Bool → Prop)
    (hills : held Catalog.judah true)
    (valley : ¬ held Catalog.judah false) :
    (way Catalog.kenite Catalog.moses).getLast? = some Catalog.arad ∧
  (List.cons (attack Catalog.judah Catalog.simeon Catalog.canaan) (coast Catalog.judah)).Nodup ∧
  held Catalog.judah true ∧ ¬ (∀ t,held Catalog.judah t) := by
  rw [kin,together,took]
  exact ⟨rfl,by decide,hills,fun h => valley (h false)⟩

/-! Jdg.1.8 Jdg.1.20 Jdg.1.21 | moses caleb hebron anak judah jerusalem benjamin jebusites | Who did not destroy the Jebusites?
Moses’ promise to Caleb concerns Hebron. Benjamin lives with the Jebusites in Jerusalem even after Juda’s capture of the city. Taking a city need not remove all its inhabitants. -/
theorem benjaminFirst (given : Talmud.Person → Talmud.Person → Catalog.Entry)
    (promise : given Catalog.moses Catalog.caleb = Catalog.hebron)
    (displaced : Catalog.Entry → Talmud.Person)
    (sons : displaced Catalog.hebron = Catalog.anak)
    (took : Talmud.Person → Catalog.Entry → Prop)
    (won : took Catalog.judah Catalog.jerusalem)
    (remain : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (live : remain Catalog.benjamin Catalog.jebusites Catalog.jerusalem) :
    displaced (given Catalog.moses Catalog.caleb) = Catalog.anak ∧ notDrivenOut.head? = some "Benjamin" ∧
  ¬ (∀ c,took Catalog.judah c → ¬ remain Catalog.benjamin Catalog.jebusites c) := by
  rw [promise]
  exact ⟨sons,rfl,fun h => h _ won live⟩

/-! Jdg.1.22 Jdg.1.23 Jdg.1.24 Jdg.1.25 Jdg.1.26 | bethel luz joseph heth | How was Bethel taken?
A man shows the entrance and leaves with his kindred. His new Luza in the land of Hethim bears the old name of Bethel. A lookup by that name alone cannot determine which city is meant. -/
theorem twoLuzas (name : Catalog.Entry → String)
    (old : name Catalog.bethel = "Luza")
    (new : name Catalog.luz = "Luza")
    (took inLand : Talmud.Person → Catalog.Entry)
    (city : took Catalog.joseph = Catalog.bethel)
    (second : inLand Catalog.heth = Catalog.luz) :
    name (took Catalog.joseph) = name (inLand Catalog.heth) ∧
  ¬ (∀ a b,name a = name b → a = b) := by
  rw [city,second]
  have h := old.trans new.symm
  exact ⟨h,fun f => (by decide : Catalog.bethel ≠ Catalog.luz) (f _ _ h)⟩

/-! Jdg.1.27 Jdg.1.28 | manasseh beth-shean taanach dor ibleam megiddo israel canaan | What did Manasses do?
Manasses leaves five named cities. Even when Israel imposes tribute, the Chanaanites remain. Tribute and removal are separate questions. -/
theorem manassesCities (cities : Talmud.Person → List Catalog.Entry)
    (five : cities Catalog.manasseh = [Catalog.«beth-shean»,Catalog.taanach,Catalog.dor,Catalog.ibleam,Catalog.megiddo])
    (tax : Talmud.Person → Catalog.Entry → Prop)
    (pay : tax Catalog.israel Catalog.canaan)
    (stay : Catalog.Entry → Catalog.Entry → Prop)
    (left : ∀ c,c ∈ cities Catalog.manasseh → stay Catalog.canaan c) :
    (cities Catalog.manasseh).Nodup ∧ (cities Catalog.manasseh).length = 5 ∧
  tax Catalog.israel Catalog.canaan ∧ ∃ c,c ∈ cities Catalog.manasseh ∧ stay Catalog.canaan c := by
  have h : Catalog.dor ∈ cities Catalog.manasseh := by rw [five]; decide
  exact ⟨by rw [five]; decide,by rw [five]; decide,pay,_,h,left _ h⟩

/-! Jdg.1.29 Jdg.1.30 Jdg.1.31 Jdg.1.32 Jdg.1.33 | ephraim canaan gezer zebulun kitron nahalol asher acco sidon ahlab achzib-h0392h helbah aphek-h0663h rehob naphtali beth-shemesh-h1053i beth-anath | Which other tribes left the Chanaanite?
Seven tribes are counted from Benjamin through Dan. Compare the four interior lists. Aser’s seven towns outnumber the five named for the other three combined. -/
theorem sevenTribes (left : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (e : left Catalog.ephraim Catalog.canaan = [Catalog.gezer])
    (z : left Catalog.zebulun Catalog.canaan = [Catalog.kitron,Catalog.nahalol])
    (a : left Catalog.asher Catalog.canaan = [Catalog.acco,Catalog.sidon,Catalog.ahlab,Catalog.«achzib-h0392h»,Catalog.helbah,Catalog.«aphek-h0663h»,Catalog.rehob])
    (n : left Catalog.naphtali Catalog.canaan = [Catalog.«beth-shemesh-h1053i»,Catalog.«beth-anath»]) :
    notDrivenOut.length = 7 ∧ notDrivenOut.Nodup ∧
  (left Catalog.asher Catalog.canaan).length > (left Catalog.ephraim Catalog.canaan ++ left Catalog.zebulun Catalog.canaan ++ left Catalog.naphtali Catalog.canaan).length ∧
  (left Catalog.asher Catalog.canaan ++ left Catalog.ephraim Catalog.canaan ++ left Catalog.zebulun Catalog.canaan ++ left Catalog.naphtali Catalog.canaan).Nodup := by
  rw [a,e,z,n]
  decide

/-! Jdg.1.34 Jdg.1.35 Jdg.1.36 | dan amorites joseph beth-shemesh aijalon shaalbim akrabbim sela | Who was pressed back?
The Amorrhite holds Dan in the mountain. Joseph later exacts tribute. The list ends with Dan. Distinguish the three settlements from the two markers of the border. -/
theorem danLast (blocked : Catalog.Entry → Catalog.Entry)
    (who : blocked Catalog.dan = Catalog.amorites)
    (tax : Talmud.Person → Catalog.Entry)
    (later : tax Catalog.joseph = Catalog.amorites)
    (towns border : Catalog.Entry → List Catalog.Entry)
    (three : towns Catalog.amorites = [Catalog.«beth-shemesh»,Catalog.aijalon,Catalog.shaalbim])
    (edge : border Catalog.amorites = [Catalog.akrabbim,Catalog.sela]) :
    notDrivenOut.getLast? = some "Dan" ∧ blocked Catalog.dan = tax Catalog.joseph ∧
  (towns (blocked Catalog.dan) ++ border (tax Catalog.joseph)).Nodup := by
  rw [who,later,three,edge]
  decide

/-! Jdg.2.1 Jdg.2.2 Jdg.2.3 Jdg.2.4 Jdg.2.5 Jdg.2.6 | israel egypt gilgal bethel joshua | Why were the nations not driven out?
Israel had been brought out of Egypt but failed to break the local altars. The angel goes from Galgal to the place of weepers, grouped with Bethel in the name index. At that same destination the people both weep and offer sacrifice. -/
theorem weepers (fromLand : Talmud.Person → Catalog.Entry)
    (outward : fromLand Catalog.israel = Catalog.egypt)
    (route : List Catalog.Entry)
    (road : route = [Catalog.gilgal,Catalog.bethel])
    (obey remove : Talmud.Person → Prop)
    (failed : ¬ obey Catalog.israel)
    (warning : ¬ obey Catalog.israel → ¬ remove Catalog.israel)
    (weep offer : Talmud.Person → Catalog.Entry)
    (tears : weep Catalog.israel = Catalog.bethel)
    (gift : offer Catalog.israel = weep Catalog.israel)
    (sent : Talmud.Person → Talmud.Person)
    (away : sent Catalog.joshua = Catalog.israel) :
    ¬ remove (sent Catalog.joshua) ∧ route.getLast? = some (offer Catalog.israel) ∧
  fromLand Catalog.israel ∉ route := by
  rw [away,road,gift,tears,outward]
  exact ⟨warning failed,rfl,by decide⟩

/-! Jdg.2.7 Jdg.2.10 Jdg.2.11 Jdg.2.12 Jdg.2.13 | israel egypt baal ashtaroth-h6252g | What did the next generation do?
The elders who outlive Josue know the works done for Israel. A later generation turns to Baal and Astaroth, leaving the God who led their fathers from Egypt. Knowing the works does not follow from shared descent. -/
theorem knewNot (knows : Talmud.Person → Nat → Catalog.Entry → Prop)
    (elders later : Nat)
    (known : knows Catalog.israel elders Catalog.egypt)
    (lost : ¬ knows Catalog.israel later Catalog.egypt)
    (gods : Talmud.Person → Nat → List Catalog.Entry)
    (served : gods Catalog.israel later = [Catalog.baal,Catalog.«ashtaroth-h6252g»]) :
    elders ≠ later ∧ (gods Catalog.israel later).Nodup ∧ (gods Catalog.israel later).length = 2 := by
  rw [served]
  exact ⟨fun e => lost (e ▸ known),by decide,rfl⟩

/-! Jdg.2.14 Jdg.2.15 Jdg.2.16 Jdg.2.17 Jdg.2.18 Jdg.2.19 | israel | What is the pattern of the judges?
The judge’s lifetime bounds the deliverance. After death comes a worse relapse. Under that repeated pattern, compare the first and third lapses. -/
theorem pattern (fault : Talmud.Person → Nat → Nat)
    (n : Nat)
    (worse : ∀ i,fault Catalog.israel i < fault Catalog.israel (i+1)) :
    fault Catalog.israel n + 2 ≤ fault Catalog.israel (n+2) := by
  have h := worse n
  have k : fault Catalog.israel (n+1) < fault Catalog.israel (n+2) := worse (n+1)
  omega

/-! Jdg.2.20 Jdg.2.21 Jdg.2.22 Jdg.2.23 Jdg.3.1 Jdg.3.2 Jdg.3.3 Jdg.3.4 | joshua israel moses philistia canaan sidon hivites lebanon-mount hermon-mount hamath | Why were the nations left?
The survivors test obedience to Moses’ commands and train a generation unfamiliar with the wars of Chanaan. The five lords are Philistine. Sidon and the Hevites in Libanus are additional entries. -/
theorem fivePrinces (tested : Talmud.Person → Talmud.Person → Talmud.Person → List Catalog.Entry)
    (left : tested Catalog.joshua Catalog.israel Catalog.moses = [Catalog.philistia,Catalog.canaan,Catalog.sidon,Catalog.hivites])
    (lords : Catalog.Entry → Nat)
    (five : lords Catalog.philistia = 5)
    (extent : Catalog.Entry → Catalog.Entry → List Catalog.Entry)
    (range : extent Catalog.hivites Catalog.«lebanon-mount» = [Catalog.«hermon-mount»,Catalog.hamath]) :
    (tested Catalog.joshua Catalog.israel Catalog.moses).head?.map lords = some 5 ∧
  (tested Catalog.joshua Catalog.israel Catalog.moses).length < lords Catalog.philistia ∧
  (extent Catalog.hivites Catalog.«lebanon-mount»).Nodup := by
  rw [left,range]
  exact ⟨congrArg some five,by rw [five]; decide,by decide⟩

/-! Jdg.3.5 Jdg.3.6 Jdg.3.7 Jdg.3.8 | israel canaan heth amorites perizzites hivites jebusites mesopotamia cushan-rishathaim | How long did Israel serve Chusan?
Six peoples surround Israel. The first cycle records eight years under Chusan Rasathaim of Mesopotamia, two more years than the number of peoples in the list. -/
theorem chusan (among : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (six : among Catalog.israel = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites])
    (lord : Catalog.Entry → Talmud.Person)
    (king : lord Catalog.mesopotamia = Catalog.«cushan-rishathaim»)
    (years : Talmud.Person → Talmud.Person → Nat)
    (term : years Catalog.israel Catalog.«cushan-rishathaim» = 8) :
    let n := years Catalog.israel (lord Catalog.mesopotamia)
  cycles.head?.map (·.servedYears) = some n ∧ (among Catalog.israel).Nodup ∧ n = (among Catalog.israel).length + 2 := by
  rw [six,king,term]
  decide

/-! Jdg.3.8 Jdg.3.9 Jdg.3.10 Jdg.3.11 | caleb kenaz othniel cushan-rishathaim syria mesopotamia israel | How long did the land rest under Othoniel?
Israel’s deliverer is Othoniel son of Cenez, also named in Caleb’s family. The Douay calls Chusan king of Mesopotamia in verse eight and king of Syria in verse ten. The Russian retains Mesopotamia. The list records the two descriptions. The rest lasts five times the servitude. -/
theorem othoniel (family : Talmud.Person → Talmud.Person → Talmud.Person)
    (son : family Catalog.caleb Catalog.kenaz = Catalog.othniel)
    (realm : Talmud.Person → List Catalog.Entry)
    (rule : realm Catalog.«cushan-rishathaim» = [Catalog.syria,Catalog.mesopotamia])
    (rest serve : Talmud.Person → Talmud.Person → Nat)
    (peace : rest Catalog.israel Catalog.othniel = 40)
    (bond : serve Catalog.israel Catalog.«cushan-rishathaim» = 8) :
    cycles.head?.map (·.restYears) = some (rest Catalog.israel (family Catalog.caleb Catalog.kenaz)) ∧
  rest Catalog.israel Catalog.othniel = 5 * serve Catalog.israel Catalog.«cushan-rishathaim» ∧ (realm Catalog.«cushan-rishathaim»).Nodup := by
  rw [son,peace,bond,rule]
  decide

/-! Jdg.3.12 Jdg.3.13 Jdg.3.14 | moab eglon-h5700h jericho ammon amalek israel cushan-rishathaim | How long did Israel serve Eglon?
Eglon of Moab takes the city of palms with Ammon and Amalec. Compare eighteen years of service with the eight under Chusan. -/
theorem eglon (king : Catalog.Entry → Talmud.Person)
    (lord : king Catalog.moab = Catalog.«eglon-h5700h»)
    (allies : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (attack : allies Catalog.«eglon-h5700h» Catalog.jericho = [Catalog.ammon,Catalog.amalek])
    (serve : Talmud.Person → Talmud.Person → Nat)
    (new : serve Catalog.israel Catalog.«eglon-h5700h» = 18)
    (old : serve Catalog.israel Catalog.«cushan-rishathaim» = 8) :
    cycles[1]?.map (·.servedYears) = some (serve Catalog.israel (king Catalog.moab)) ∧
  serve Catalog.israel (king Catalog.moab) = serve Catalog.israel Catalog.«cushan-rishathaim» + 10 ∧
  Catalog.moab ∉ allies (king Catalog.moab) Catalog.jericho := by
  rw [lord,new,old,attack]
  decide

/-! Jdg.3.15 Jdg.3.16 Jdg.3.17 Jdg.3.18 Jdg.3.21 | moab eglon-h5700h israel ehud gera-h1617g benjamin | What was Aod’s sword?
Aod son of Gera carries Israel’s gifts to Eglon of Moab. He hides a two-edged blade at his right thigh and draws it with his left hand. Compare the sides directly. -/
theorem leftHanded (envoy : Talmud.Person → Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (lord : king Catalog.moab = Catalog.«eglon-h5700h»)
    (gift : envoy Catalog.israel Catalog.«eglon-h5700h» = Catalog.ehud)
    (ancestry : Talmud.Person → List Talmud.Person)
    (son : ancestry Catalog.ehud = [Catalog.«gera-h1617g»,Catalog.benjamin])
    (side : Talmud.Person → String → String)
    (draw : side Catalog.ehud "hand" = "left")
    (carry : side Catalog.ehud "thigh" = "right")
    (edges : Talmud.Person → Nat)
    (blade : edges Catalog.ehud = 2) :
    let e := envoy Catalog.israel (king Catalog.moab)
  edges e = (ancestry e).length ∧ side e "hand" ≠ side e "thigh" := by
  rw [lord,gift]
  simp [blade,son,carry,draw]

/-! Jdg.3.19 Jdg.3.20 Jdg.3.21 Jdg.3.22 Jdg.3.23 | ehud gilgal eglon-h5700h seirah | What word did Aod bring?
Aod returns from Galgal. The request for privacy comes before the king rises to receive the word from God. The blade and then the haft enter before Aod locks the doors. -/
theorem secretMessage (back : Talmud.Person → Catalog.Entry)
    (fromIdols : back Catalog.ehud = Catalog.gilgal)
    (request rose blade haft lock : Talmud.Person → Nat)
    (a : request Catalog.ehud < rose Catalog.«eglon-h5700h»)
    (b : rose Catalog.«eglon-h5700h» < blade Catalog.ehud)
    (c : blade Catalog.ehud < haft Catalog.ehud)
    (d : haft Catalog.ehud < lock Catalog.ehud) :
    back Catalog.ehud ≠ Catalog.seirah ∧ request Catalog.ehud + 4 ≤ lock Catalog.ehud := by
  rw [fromIdols]
  exact ⟨by decide,by omega⟩

/-! Jdg.3.24 Jdg.3.25 Jdg.3.26 Jdg.3.27 Jdg.3.28 Jdg.3.29 | ephraim ephraim-mount ehud israel seirah jordan moab | How did Aod escape?
While the servants wait at the locked doors, Aod gets away to Seirath. From mount Ephraim he leads Israel down to the Jordan and blocks the fords against Moab. -/
theorem escaped (mount : Talmud.Person → Catalog.Entry)
    (hill : mount Catalog.ephraim = Catalog.«ephraim-mount»)
    (way : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (path : way Catalog.ehud Catalog.israel = [Catalog.seirah,Catalog.«ephraim-mount»,Catalog.jordan])
    (cross : Catalog.Entry → Catalog.Entry → Prop)
    (blocked : ¬ cross Catalog.moab Catalog.jordan) :
    (way Catalog.ehud Catalog.israel)[1]? = some (mount Catalog.ephraim) ∧
  ∃ x,(way Catalog.ehud Catalog.israel).getLast? = some x ∧ ¬ cross Catalog.moab x := by
  rw [hill,path]
  exact ⟨rfl,_,rfl,blocked⟩

/-! Jdg.3.30 Jdg.3.31 | israel moab shamgar anath philistia | How long was the rest after Aod?
The eighty years after Moab’s defeat are twice the first rest and the longest in the four listed cycles. Samgar son of Anath then delivers Israel by striking six hundred Philistines. -/
theorem eighty (rest : Talmud.Person → Catalog.Entry → Nat)
    (peace : rest Catalog.israel Catalog.moab = 80)
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.shamgar = Catalog.anath)
    (struck : Talmud.Person → Catalog.Entry → Nat)
    (won : struck Catalog.shamgar Catalog.philistia = 600) :
    (cycles.map (·.restYears)).foldl max 0 = rest Catalog.israel Catalog.moab ∧
  cycles.head?.map (fun c => 2 * c.restYears) = some (rest Catalog.israel Catalog.moab) ∧
  (father Catalog.shamgar,struck Catalog.shamgar Catalog.philistia) = (Catalog.anath,600) := by
  rw [peace,son,won]
  decide

end Bible.JudgesCycles

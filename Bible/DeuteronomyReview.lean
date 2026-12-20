import Bible.Catalog

namespace Bible.DeuteronomyReview

-- The peoples whose land Israel passes by or takes in Deuteronomy 2–3.
inductive Way where
  | passBy
  | take
  deriving DecidableEq, Repr

def route : List (String × Way) :=
  [("Esau in Seir", .passBy), ("Moab", .passBy), ("Ammon", .passBy), ("Sehon of Hesebon", .take), ("Og of Basan", .take)]

/-! Deu.1.2 Deu.1.3 Deu.1.4 Deu.1.5 Deu.1.6 Deu.1.7 Deu.1.8 | sinai seir-mount kadesh moses israel moab jordan amorites sihon bashan og heshbon ashtaroth edrei abraham isaac | How long should the road from Horeb have taken?
The text gives eleven days for the route from Horeb to Cadesbarne by Mount Seir. The address is dated to the fortieth year, after the victories over Sehon and Og. These measures describe a road and a date respectively. The promise is traced through three patriarchs. -/
theorem elevenDays (days : Catalog.Entry → Catalog.Entry → Catalog.Entry → Nat)
    (road : days Catalog.sinai Catalog.«seir-mount» Catalog.kadesh = 11)
    (speech : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Nat × Nat × Nat)
    (date : speech Catalog.moses Catalog.israel Catalog.moab Catalog.jordan = (40,11,1))
    (king : Catalog.Entry → Talmud.Person)
    (s : king Catalog.amorites = Catalog.sihon)
    (o : king Catalog.bashan = Catalog.og)
    (cities : Talmud.Person → List Catalog.Entry)
    (h :  cities Catalog.sihon = [Catalog.heshbon])
    (a : cities Catalog.og = [Catalog.ashtaroth,Catalog.edrei])
    (promise : List Talmud.Person)
    (line : promise = [Catalog.abraham,Catalog.isaac,Catalog.israel]) :
    days Catalog.sinai Catalog.«seir-mount» Catalog.kadesh = 11 ∧ (speech Catalog.moses Catalog.israel Catalog.moab Catalog.jordan).1 = 40 ∧
  (cities (king Catalog.amorites) ++ cities (king Catalog.bashan)).Nodup ∧ promise.length = 3 ∧ promise.Nodup := by
  rw [road,date,s,o,h,a,line]
  decide

/-! Deu.1.9 Deu.1.10 Deu.1.11 Deu.1.12 Deu.1.14 Deu.1.18 | moses israel | Why could Moses not bear them alone?
“You are this day as the stars of heaven, for multitude.” One man cannot bear a people that grows past his strength. -/
theorem aloneNotAble (people strength : Nat) (h : strength < people) : ¬ people ≤ strength := by omega

/-! Deu.1.19 Deu.1.20 Deu.1.21 Deu.1.22 Deu.1.23 Deu.1.24 Deu.1.25 Deu.1.26 | amorites sinai kadesh eshcol-valley | What did the spies bring back?
The journey runs from Horeb to Cadesbarne. The scouts return from the valley of the cluster with fruit. The good report is compatible with a refusal to enter. Distinguish the quality of the land from the response of the people. -/
theorem goodLand (routeTo : Catalog.Entry → List Catalog.Entry)
    (steps : routeTo Catalog.amorites = [Catalog.sinai,Catalog.kadesh,Catalog.«eshcol-valley»])
    (good entered : Catalog.Entry → Prop)
    (report : good Catalog.«eshcol-valley»)
    (refusal : ¬ entered Catalog.amorites) :
    (routeTo Catalog.amorites).getLast? = some Catalog.«eshcol-valley» ∧ ¬ (good Catalog.«eshcol-valley» → entered Catalog.amorites) := by
  rw [steps]
  exact ⟨by decide,fun h => refusal (h report)⟩

/-! Deu.1.27 Deu.1.28 Deu.1.29 Deu.1.30 Deu.1.31 Deu.1.32 Deu.1.33 Deu.1.34 | israel amorites anak moses egypt | How had God carried them?
The fears about the Amorrhites and the sons of Enac are answered by the recollection of Egypt. Even the guidance by fire and cloud fails to secure trust. Ask whether having both kinds of guidance alone implies belief. -/
theorem fireAndCloud (fear : Talmud.Person → Catalog.Entry × Talmud.Person)
    (people : fear Catalog.israel = (Catalog.amorites,Catalog.anak))
    (remembers : Talmud.Person → Catalog.Entry)
    (past : remembers Catalog.moses = Catalog.egypt)
    (guide : Bool → String)
    (night : guide true = "fire")
    (day : guide false = "cloud")
    (believed : Talmud.Person → Prop)
    (no : ¬ believed Catalog.israel) :
    (fear Catalog.israel).1 ≠ remembers Catalog.moses ∧ ¬ (guide true ≠ guide false → believed Catalog.israel) := by
  rw [people,past,night,day]
  exact ⟨by decide,fun h => no (h (by decide))⟩

/-! Deu.1.35 Deu.1.36 Deu.1.37 Deu.1.38 Deu.1.39 | caleb jephunneh joshua nun moses israel | Who would enter instead?
Caleb receives the promise concerning the land he trod. Josue, who will lead Israel, is to enter. Moses is denied entry. The two named exceptions are identified by their fathers. -/
theorem josueEnters (father : Talmud.Person → Talmud.Person)
    (c : father Catalog.caleb = Catalog.jephunneh)
    (j : father Catalog.joshua = Catalog.nun)
    (enters : Talmud.Person → Prop)
    (caleb : enters Catalog.caleb)
    (no : ¬ enters Catalog.moses)
    (leads : Talmud.Person → Talmud.Person → Prop)
    (command : leads Catalog.joshua Catalog.israel)
    (leader : ∀ p, leads p Catalog.israel → enters p) :
    father Catalog.caleb ≠ father Catalog.joshua ∧ enters Catalog.caleb ∧ enters Catalog.joshua ∧ ¬ leads Catalog.moses Catalog.israel := by
  rw [c,j]
  exact ⟨by decide,caleb,leader _ command,fun h => no (leader _ h)⟩

/-! Deu.1.41 Deu.1.42 Deu.1.43 Deu.1.44 Deu.1.45 Deu.1.46 | amorites seir hormah kadesh | Why did the late attack fail?
The late offer to attack comes after the warning. The Amorrhites pursue them through Seir to Horma. Their prolonged stay at Cades follows. A willingness to fight cannot supply a missing necessary condition for victory. -/
theorem notAmongYou (chase : Catalog.Entry → List Catalog.Entry)
    (way : chase Catalog.amorites = [Catalog.seir,Catalog.hormah])
    (stay : Catalog.Entry)
    (camp : stay = Catalog.kadesh)
    (willing aided won : Prop)
    (necessary : won → aided)
    (without : ¬ aided)
    (offer : willing) :
    stay ∉ chase Catalog.amorites ∧ ¬ (willing → won) := by
  rw [camp,way]
  exact ⟨by decide,fun h => without (necessary (h offer))⟩

/-! Deu.2.2 Deu.2.3 Deu.2.4 Deu.2.5 Deu.2.6 Deu.2.7 Deu.2.8 Deu.2.9 Deu.2.19 | esau seir seir-mount arabah elath ezion-geber moab lot ammon ar | Why pass by Esau?
The descendants of Esau have Seir. The route turns from Elath and Asiongaber toward Moab. Both Ar of Moab and the land of Ammon are assigned to the descendants of Lot. Compare the three prohibitions of combat before the two wars. -/
theorem passEsau (home : Talmud.Person → Catalog.Entry)
    (esau : home Catalog.esau = Catalog.seir)
    (mountain : Catalog.Entry → Catalog.Entry)
    (hill : mountain Catalog.seir = Catalog.«seir-mount»)
    (through : Catalog.Entry → List Catalog.Entry)
    (plain : through Catalog.arabah = [Catalog.elath,Catalog.«ezion-geber»,Catalog.moab])
    (kin : Catalog.Entry → Talmud.Person)
    (moab : kin Catalog.moab = Catalog.lot)
    (ammon : kin Catalog.ammon = Catalog.lot)
    (city : Catalog.Entry → Catalog.Entry)
    (ar : city Catalog.moab = Catalog.ar) :
    mountain (home Catalog.esau) = Catalog.«seir-mount» ∧ (through Catalog.arabah).getLast? = some Catalog.moab ∧
  kin Catalog.moab = kin Catalog.ammon ∧ city Catalog.moab ≠ Catalog.ammon ∧ (route.take 3).all (·.2 == .passBy) = true := by
  rw [esau,hill,plain,moab,ammon,ar]
  decide

/-! Deu.2.10 Deu.2.11 Deu.2.12 | moab emim seir horites rephaim anak esau israel | Who lived in the lands before?
The Moabites call the former inhabitants Emims and class them among the giants. The comparison with the sons of Enac is about stature. In Seir the descendants of Esau follow the Horrhites. The two examples distinguish a name from a comparison. -/
theorem earlierPeoples (before : Catalog.Entry → Catalog.Entry)
    (m : before Catalog.moab = Catalog.emim)
    (s : before Catalog.seir = Catalog.horites)
    (kind : Catalog.Entry → Catalog.Entry)
    (giants : kind Catalog.emim = Catalog.rephaim)
    (like : Catalog.Entry → Talmud.Person)
    (stature : like Catalog.emim = Catalog.anak)
    (possess : Talmud.Person → Catalog.Entry)
    (land : possess Catalog.esau = Catalog.seir) :
    before Catalog.moab ≠ before (possess Catalog.esau) ∧ kind (before Catalog.moab) = Catalog.rephaim ∧
  like (before Catalog.moab) ∉ [Catalog.esau,Catalog.israel] := by
  rw [land,m,s,giants,stature]
  decide

/-! Deu.2.13 Deu.2.14 Deu.2.15 Deu.2.16 Deu.2.17 Deu.2.18 | kadesh zered moab ar | When were the men of war consumed?
The count from Cadesbarne to the torrent Zared is thirty-eight years. The generation of fighting men has passed away before the crossing at the border of Moab by Ar. In this reckoning an earlier date falls short of the stated interval. -/
theorem consumed (years : Catalog.Entry → Catalog.Entry → Nat)
    (interval : years Catalog.kadesh Catalog.zered = 38)
    (remaining : Catalog.Entry → Catalog.Entry → Nat)
    (spent : remaining Catalog.moab Catalog.ar = 0)
    (year : Nat)
    (earlier : year < years Catalog.kadesh Catalog.zered) :
    year ≤ 37 ∧ ¬ 0 < remaining Catalog.moab Catalog.ar := by
  omega

/-! Deu.2.20 Deu.2.21 Deu.2.22 Deu.2.23 | ammon rephaim seir horites hazerim avvim anak esau gaza caphtorim caphtor | How were the giants of Ammon replaced?
The account compares the displacement of the giants in Ammon, the Horrhites in Seir and the earlier occupants of the villages as far as Gaza. The third people came from Caphtor. The comparison with the sons of Enac concerns height. -/
theorem threeReplacements (earlier : Catalog.Entry → Catalog.Entry)
    (a : earlier Catalog.ammon = Catalog.rephaim)
    (s : earlier Catalog.seir = Catalog.horites)
    (g : earlier Catalog.hazerim = Catalog.avvim)
    (compared : Catalog.Entry → Talmud.Person)
    (size : compared Catalog.rephaim = Catalog.anak)
    (occupant : Catalog.Entry → Sum Talmud.Person Catalog.Entry)
    (esau : occupant Catalog.seir = .inl Catalog.esau)
    (coast : occupant Catalog.gaza = .inr Catalog.caphtorim)
    (fromLand : Catalog.Entry → Catalog.Entry)
    (came : fromLand Catalog.caphtorim = Catalog.caphtor) :
    ([Catalog.ammon,Catalog.seir,Catalog.hazerim].map earlier).Nodup ∧ compared (earlier Catalog.ammon) = Catalog.anak ∧
  occupant Catalog.seir ≠ occupant Catalog.gaza ∧ fromLand Catalog.caphtorim ≠ Catalog.gaza := by
  simp only [List.map_cons,List.map_nil,a,s,g,size,esau,coast,came]
  decide

/-! Deu.2.24 Deu.2.25 Deu.2.26 Deu.2.27 Deu.2.28 Deu.2.29 Deu.2.30 Deu.2.31 Deu.2.32 Deu.2.33 | amorites sihon heshbon arnon kedemoth jahaz esau seir moab ar jordan | Did Israel begin with war?
The instruction concerning the Arnon and Sehon precedes the message from Cademoth. The request appeals to Esau and Moab and names the Jordan as the goal. Only after refusal does the encounter at Jasa follow. Check that the route has three cases of passing by before this takeover. -/
theorem peaceFirst (king : Catalog.Entry → Talmud.Person)
    (k : king Catalog.amorites = Catalog.sihon)
    (capital : Talmud.Person → Catalog.Entry)
    (town : capital Catalog.sihon = Catalog.heshbon)
    (approach : Talmud.Person → List Catalog.Entry)
    (stages : approach Catalog.sihon = [Catalog.arnon,Catalog.kedemoth,Catalog.jahaz])
    (reference : Sum Talmud.Person Catalog.Entry → Catalog.Entry)
    (esau : reference (.inl Catalog.esau) = Catalog.seir)
    (moab : reference (.inr Catalog.moab) = Catalog.ar)
    (goal : Catalog.Entry)
    (river : goal = Catalog.jordan) :
    capital (king Catalog.amorites) = Catalog.heshbon ∧ (approach Catalog.sihon).idxOf Catalog.kedemoth < (approach Catalog.sihon).idxOf Catalog.jahaz ∧
  goal ∉ [reference (.inl Catalog.esau),reference (.inr Catalog.moab)] ∧
  route.idxOf ("Sehon of Hesebon", .take) = 3 := by
  rw [k,town,stages,esau,moab,river]
  decide

/-! Deu.3.1 Deu.3.2 Deu.3.3 Deu.3.4 Deu.3.5 Deu.3.6 Deu.3.7 | amorites sihon bashan og heshbon edrei argob | How were Og’s cities taken?
The account compares the victory at Edrai with the earlier one at Hesebon. Count the sixty cities of Argob separately from unwalled settlements. Only the last two entries of the route record a takeover. -/
theorem twoKings (king : Catalog.Entry → Talmud.Person)
    (first : king Catalog.amorites = Catalog.sihon)
    (second : king Catalog.bashan = Catalog.og)
    (city : Talmud.Person → Catalog.Entry)
    (h : city Catalog.sihon = Catalog.heshbon)
    (e : city Catalog.og = Catalog.edrei)
    (fenced : Catalog.Entry → Nat)
    (count : fenced Catalog.argob = 60)
    (unwalled : Nat)
    (also : 0 < unwalled) :
    city (king Catalog.amorites) ≠ city (king Catalog.bashan) ∧
  (route.filter (·.2 == .take)).length = 2 ∧ 60 < fenced Catalog.argob + unwalled := by
  rw [first,second,h,e]
  exact ⟨by decide,by decide,by omega⟩

/-! Deu.3.8 Deu.3.9 Deu.3.10 Deu.3.11 | sidon hermon-mount amorites bashan og rephaim gilead salecah edrei ammon rabbah | How large was Og’s bed?
Hermon has different names among the Sidonians and the Amorrhites. The account of Og’s kingdom reaches Selcha and Edrai and places his bed in Rabbath of Ammon. With a length of nine cubits and breadth of four the bed is more than twice as long as it is wide. -/
theorem ogBed (callIt : Catalog.Entry → Catalog.Entry → String)
    (s : callIt Catalog.sidon Catalog.«hermon-mount» = "Sarion")
    (a : callIt Catalog.amorites Catalog.«hermon-mount» = "Sanir")
    (king : Catalog.Entry → Talmud.Person)
    (only : king Catalog.bashan = Catalog.og)
    (remnant : Talmud.Person → Catalog.Entry)
    (stock : remnant Catalog.og = Catalog.rephaim)
    (limits : Catalog.Entry → List Catalog.Entry)
    (land : limits Catalog.gilead = [Catalog.bashan,Catalog.salecah,Catalog.edrei])
    (capital : Catalog.Entry → Catalog.Entry)
    (city : capital Catalog.ammon = Catalog.rabbah)
    (size : Talmud.Person → Catalog.Entry → Nat × Nat)
    (measure : size Catalog.og Catalog.rabbah = (9,4)) :
    let bed := size (king Catalog.bashan) (capital Catalog.ammon)
  bed.2 * 2 < bed.1 ∧ bed.1 * bed.2 = 36 ∧ remnant (king Catalog.bashan) = Catalog.rephaim ∧
  callIt Catalog.sidon Catalog.«hermon-mount» ≠ callIt Catalog.amorites Catalog.«hermon-mount» ∧
  capital Catalog.ammon ∉ limits Catalog.gilead := by
  rw [only,city,measure,stock,s,a,land]
  decide

/-! Deu.3.13 Deu.3.14 Deu.3.15 | manasseh tribe-manasseh gilead bashan argob og rephaim geshur maacah jair havvoth-jair machir | Who received Basan and Galaad?
The part allotted to half of Manasses includes Basan, the former kingdom of Og, described as the land of giants. Jair’s territory extends toward Gessuri and Machati. Distinguish his towns from the grant of Galaad to Machir. -/
theorem halfTribe (stock : Talmud.Person → Catalog.Entry)
    (m : stock Catalog.manasseh = Catalog.«tribe-manasseh»)
    (gift : Catalog.Entry → List Catalog.Entry)
    (half : gift Catalog.«tribe-manasseh» = [Catalog.gilead,Catalog.bashan,Catalog.argob])
    (ruled : Talmud.Person → Catalog.Entry)
    (k : ruled Catalog.og = Catalog.bashan)
    (knownFor : Catalog.Entry → Catalog.Entry)
    (giants : knownFor Catalog.bashan = Catalog.rephaim)
    (edge : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (limit : edge Catalog.argob = (Catalog.geshur,Catalog.maacah))
    (place : Talmud.Person → Catalog.Entry)
    (j : place Catalog.jair = Catalog.«havvoth-jair»)
    (g : place Catalog.machir = Catalog.gilead) :
    ruled Catalog.og ∈ gift (stock Catalog.manasseh) ∧ knownFor (ruled Catalog.og) = Catalog.rephaim ∧
  (edge Catalog.argob).1 ≠ (edge Catalog.argob).2 ∧ place Catalog.machir ∈ gift (stock Catalog.manasseh) ∧
  place Catalog.jair ≠ place Catalog.machir := by
  rw [m,half,k,giants,limit,j,g]
  decide

/-! Deu.3.12 Deu.3.16 Deu.3.17 Deu.3.18 Deu.3.19 Deu.3.20 | reuben gilead arnon jabbok gad aroer ammon israel jordan | What did the tribes beyond the Jordan promise?
Ruben and Gad hold land between the Arnon and the Jeboc by Ammon, with Aroer on the bank of the Arnon. The men go with Israel. Permission to return requires rest for their brethren beyond the Jordan. Prior possession alone cannot meet that condition. -/
theorem armedBefore (grant : Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (r : grant Catalog.reuben = (Catalog.gilead,Catalog.arnon,Catalog.jabbok))
    (g : grant Catalog.gad = grant Catalog.reuben)
    (bank : Catalog.Entry → Catalog.Entry)
    (aroer : bank Catalog.aroer = Catalog.arnon)
    (ammon : bank Catalog.ammon = Catalog.jabbok)
    (rest : Talmud.Person → Catalog.Entry → Prop)
    (mayReturn : Prop)
    (untilRest : mayReturn → rest Catalog.israel Catalog.jordan)
    (still : ¬ rest Catalog.israel Catalog.jordan) :
    grant Catalog.gad = (Catalog.gilead,bank Catalog.aroer,bank Catalog.ammon) ∧ ¬ mayReturn := by
  rw [g,r,aroer,ammon]
  exact ⟨rfl,fun h => still (untilRest h)⟩

/-! Deu.3.21 Deu.3.22 Deu.3.23 Deu.3.24 Deu.3.25 Deu.3.26 Deu.3.27 Deu.3.28 Deu.3.29 | joshua sihon og moses lebanon pisgah jordan beth-peor | What did Josue’s eyes see?
Moses tells Josue to remember the two defeated kings. He asks to cross and see Libanus, but is told to look from Phasga and commission Josue instead. Distinguish looking from crossing and the camp opposite Bethphogor from the lookout. -/
theorem soToAll (seen : Talmud.Person → List Talmud.Person)
    (kings : seen Catalog.joshua = [Catalog.sihon,Catalog.og])
    (request : Talmud.Person → Catalog.Entry)
    (land : request Catalog.moses = Catalog.lebanon)
    (view : Talmud.Person → Catalog.Entry)
    (top : view Catalog.moses = Catalog.pisgah)
    (cross : Talmud.Person → Catalog.Entry → Prop)
    (no : ¬ cross Catalog.moses Catalog.jordan)
    (yes : cross Catalog.joshua Catalog.jordan)
    (camp : Catalog.Entry)
    (valley : camp = Catalog.«beth-peor») :
    (seen Catalog.joshua).length = 2 ∧ view Catalog.moses ∉ [camp,request Catalog.moses] ∧
  ∃ p, cross p Catalog.jordan ∧ ¬ cross Catalog.moses Catalog.jordan := by
  rw [kings,top,valley,land]
  exact ⟨rfl,by decide,_,yes,no⟩

/-! Deu.4.1 Deu.4.2 Deu.4.3 Deu.4.4 | israel | What does the law forbid adding?
Read adding and taking away as separate operations on the command given to Israel. Appending a list preserves the word exactly when the appended list is empty. Taking an initial part preserves the word exactly when the full length is retained. -/
theorem notAdd (given : Talmud.Person → List String)
    (extra : List String)
    (n : Nat) :
    (given Catalog.israel ++ extra = given Catalog.israel ↔ extra = []) ∧
  ((given Catalog.israel).take n = given Catalog.israel ↔ (given Catalog.israel).length ≤ n) := by
  constructor
  · constructor
    · intro h
      have hl := congrArg List.length h
      simpa using hl
    · rintro rfl
      exact List.append_nil _
  · constructor
    · intro h
      have hl := congrArg List.length h
      rw [List.length_take] at hl
      omega
    · exact List.take_of_length_le

/-! Deu.4.8 Deu.4.9 Deu.4.10 Deu.4.11 Deu.4.12 Deu.4.13 Deu.4.14 Deu.4.15 | sinai | How many words were written on the tables?
The account at Horeb names ten words on two tables of stone. The total determines the number on the second table given the first. A division of five and five requires an additional assumption that the counts are equal. -/
theorem tenWords (words : Catalog.Entry → Nat × Nat)
    (total : (words Catalog.sinai).1 + (words Catalog.sinai).2 = 10) :
    (words Catalog.sinai).2 = 10 - (words Catalog.sinai).1 ∧
  ((words Catalog.sinai).1 = (words Catalog.sinai).2 ↔ words Catalog.sinai = (5,5)) := by
  generalize words Catalog.sinai = w at *
  obtain ⟨a,b⟩ := w
  simp only [Prod.mk.injEq]
  omega

/-! Deu.4.20 Deu.4.21 Deu.4.22 | israel egypt jordan moses | What is Egypt called?
Israel comes out of the iron furnace of Egypt. Moses then distinguishes his own future from that of the people who will pass the Jordan. Deliverance from Egypt and crossing the river are separate events. -/
theorem furnace (fromLand : Talmud.Person → Catalog.Entry)
    (furnace : fromLand Catalog.israel = Catalog.egypt)
    (crosses : Talmud.Person → Catalog.Entry → Prop)
    (people : crosses Catalog.israel Catalog.jordan)
    (no : ¬ crosses Catalog.moses Catalog.jordan) :
    fromLand Catalog.israel ≠ Catalog.jordan ∧ ¬ (crosses Catalog.israel Catalog.jordan → crosses Catalog.moses Catalog.jordan) := by
  rw [furnace]
  exact ⟨by decide,fun h => no (h people)⟩

/-! Deu.4.27 Deu.4.28 | israel | What gods would they serve in exile?
“Wood and stone, that neither see, nor hear, nor eat, nor smell.” Four senses denied. -/
theorem fourSenses : ["see", "hear", "eat", "smell"].length = 4 := by decide

/-! Deu.4.34 Deu.4.35 Deu.4.36 Deu.4.37 Deu.4.38 Deu.4.39 Deu.4.40 | israel egypt | How did they hear and see?
The account pairs the voice heard from heaven with the fire seen on earth. Apply both descriptions to those led out of Egypt. Keeping the source of each perception shows why the two descriptions can hold together. -/
theorem heardAndSeen (heard seen : Talmud.Person → String × String)
    (voice : heard Catalog.israel = ("heaven","voice"))
    (fire : seen Catalog.israel = ("earth","fire"))
    (ledOut : Talmud.Person → Catalog.Entry)
    (exodus : ledOut Catalog.israel = Catalog.egypt) :
    (heard Catalog.israel).1 ≠ (seen Catalog.israel).1 ∧ (heard Catalog.israel).2 ≠ (seen Catalog.israel).2 ∧ ledOut Catalog.israel = Catalog.egypt := by
  rw [voice,fire,exodus]
  decide

/-! Deu.4.44 Deu.4.45 Deu.4.46 Deu.4.47 Deu.4.48 Deu.4.49 | moses israel egypt jordan beth-peor amorites sihon bashan og heshbon aroer arnon hermon-mount | What did Moses set before them?
Moses sets the testimonies, ceremonies and judgments before Israel after the departure from Egypt. The valley faces Bethphogor beyond the Jordan. The account locates the land of the two kings between the Arnon and Hermon. -/
theorem lawSetBefore (words : Talmud.Person → Talmud.Person → List String)
    (three : words Catalog.moses Catalog.israel = ["testimonies","ceremonies","judgments"])
    (land : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (fromLand : land Catalog.israel = (Catalog.egypt,Catalog.jordan))
    (facing : Talmud.Person → Catalog.Entry)
    (valley : facing Catalog.moses = Catalog.«beth-peor»)
    (king : Catalog.Entry → Talmud.Person)
    (sehon : king Catalog.amorites = Catalog.sihon)
    (og : king Catalog.bashan = Catalog.og)
    (home : Talmud.Person → Catalog.Entry)
    (city : home Catalog.sihon = Catalog.heshbon)
    (bank : Catalog.Entry → Catalog.Entry)
    (river : bank Catalog.aroer = Catalog.arnon)
    (limits : Catalog.Entry × Catalog.Entry)
    (extent : limits = (Catalog.arnon,Catalog.«hermon-mount»)) :
    (words Catalog.moses Catalog.israel).Nodup ∧ (words Catalog.moses Catalog.israel).length = 3 ∧
  (land Catalog.israel).1 ≠ (land Catalog.israel).2 ∧ home (king Catalog.amorites) ≠ facing Catalog.moses ∧
  king Catalog.amorites ≠ king Catalog.bashan ∧ limits.1 = bank Catalog.aroer ∧ limits.1 ≠ limits.2 := by
  rw [three,fromLand,sehon,og,city,valley,river,extent]
  decide

end Bible.DeuteronomyReview

import Bible.Catalog

namespace Bible.JudgesNoKing

-- The three battles against Gabaa: Israel's losses and Benjamin's.
def israelLost : List Nat := [22000, 18000, 30]
def benjaminArmy : Nat := 25700
def benjaminRemnant : Nat := 600

/-! Jdg.17.1 Jdg.17.2 Jdg.17.3 Jdg.17.4 | ephraim ephraim-mount micah | How much silver became the idol?
Michas of mount Ephraim restores eleven hundred pieces of silver. Two hundred go to the silversmith. This leaves nine hundred outside the stated payment. The account does not say how those pieces were used. -/
theorem twoHundred (mount : Talmud.Person → Catalog.Entry)
    (area : mount Catalog.ephraim = Catalog.«ephraim-mount»)
    (home : Talmud.Person → Catalog.Entry)
    (site : home Catalog.micah = mount Catalog.ephraim)
    (restored paid : Talmud.Person → Nat)
    (allSilver : restored Catalog.micah = 1100)
    (smith : paid Catalog.micah = 200) :
    home Catalog.micah = Catalog.«ephraim-mount» ∧ paid Catalog.micah < restored Catalog.micah ∧ restored Catalog.micah - paid Catalog.micah = 900 := by
  rw [site,area,allSilver,smith]
  decide

/-! Jdg.17.5 Jdg.17.6 Jdg.17.7 Jdg.17.8 Jdg.17.9 | levi judah bethlehem micah ephraim ephraim-mount israel | Who came to Michas?
In the days when Israel has no king, a Levite leaves Bethlehem of Juda. His journey ends at the house of Michas on mount Ephraim. The references to Levi and Juda describe descent and residence respectively. -/
theorem levite (fromTown : Talmud.Person → Talmud.Person → Catalog.Entry)
    (home : fromTown Catalog.levi Catalog.judah = Catalog.bethlehem)
    (live : Talmud.Person → Talmud.Person → Catalog.Entry)
    (house : live Catalog.micah Catalog.ephraim = Catalog.«ephraim-mount»)
    (king : Talmud.Person → Option Talmud.Person)
    (none : king Catalog.israel = Option.none) :
    king Catalog.israel ≠ some Catalog.micah ∧ Catalog.levi ≠ Catalog.judah ∧ fromTown Catalog.levi Catalog.judah ≠ live Catalog.micah Catalog.ephraim := by
  rw [none,home,house]
  decide

/-! Jdg.17.10 Jdg.17.11 Jdg.17.12 Jdg.17.13 | micah levi | What was the Levite’s hire?
Michas offers the Levite ten pieces of silver annually, clothing and food. The silver amount alone determines the cash cost over any whole number of years. -/
theorem hire (silver : Talmud.Person → Talmud.Person → Nat)
    (rate : silver Catalog.micah Catalog.levi = 10)
    (cost : Nat → Nat)
    (contract : ∀ n,cost n = n * silver Catalog.micah Catalog.levi)
    (n : Nat) :
    cost (n+1) = cost n + 10 ∧ (cost n = 30 ↔ n = 3) := by
  rw [contract,contract,rate]
  omega

/-! Jdg.18.1 Jdg.18.2 Jdg.18.3 Jdg.18.4 Jdg.18.5 Jdg.18.6 Jdg.18.7 | tribe-dan dan ephraim zorah eshtaol ephraim-mount micah levi israel | How many spies did Dan send?
The five men of Dan leave Saraa and Esthaol, reach mount Ephraim and recognise the Levite at the house of Michas. They travel while Israel has no king. -/
theorem fiveSpies (number : Catalog.Entry → Nat)
    (five : number Catalog.«tribe-dan» = 5)
    (seek : Catalog.Entry → Catalog.Entry)
    (endOf : seek Catalog.«tribe-dan» = Catalog.dan)
    (route : Catalog.Entry → Talmud.Person → List Catalog.Entry)
    (road : route Catalog.«tribe-dan» Catalog.ephraim = [Catalog.zorah,Catalog.eshtaol,Catalog.«ephraim-mount»])
    (recognise : Talmud.Person → Talmud.Person)
    (voice : recognise Catalog.micah = Catalog.levi)
    (king : Talmud.Person → Option Talmud.Person)
    (vacant : king Catalog.israel = none) :
    number Catalog.«tribe-dan» = 5 ∧ seek Catalog.«tribe-dan» ∉ route Catalog.«tribe-dan» Catalog.ephraim ∧
  king Catalog.israel ≠ some (recognise Catalog.micah) ∧ recognise Catalog.micah ≠ Catalog.micah := by
  rw [five,endOf,road,vacant,voice]
  decide

/-! Jdg.18.7 Jdg.18.8 Jdg.18.9 Jdg.18.10 Jdg.18.28 | dan zorah eshtaol sidon | What did the spies find at Lais?
The scouts return to Saraa and Esthaol. The people of Lais follow Sidonian custom but live far from Sidon. Similar customs alone do not imply nearby help. -/
theorem secure (returned : Catalog.Entry → List Catalog.Entry)
    (towns : returned Catalog.dan = [Catalog.zorah,Catalog.eshtaol])
    (custom : Catalog.Entry → String)
    (alike : custom Catalog.dan = custom Catalog.sidon)
    (near : Catalog.Entry → Catalog.Entry → Prop)
    (far : ¬ near Catalog.dan Catalog.sidon) :
    Catalog.sidon ∉ returned Catalog.dan ∧ ¬ (∀ x y,custom x = custom y → near x y) := by
  rw [towns]
  exact ⟨by decide,fun f => far (f _ _ alike)⟩

/-! Jdg.18.11 Jdg.18.12 Jdg.18.13 | dan judah ephraim zorah eshtaol kiriath-jearim mahaneh-dan ephraim-mount micah | How many Danites set out?
Six hundred armed Danites follow. From Saraa and Esthaol they reach Cariathiarim of Juda, camp behind it and come to Michas on mount Ephraim. The named camp is an intermediate point. -/
theorem sixHundred (men : Catalog.Entry → Nat)
    (force : men Catalog.dan = 600)
    (way : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (route : way Catalog.judah Catalog.ephraim = [Catalog.zorah,Catalog.eshtaol,Catalog.«kiriath-jearim»,Catalog.«mahaneh-dan»,Catalog.«ephraim-mount»])
    (house : Talmud.Person → Catalog.Entry)
    (endOf : house Catalog.micah = Catalog.«ephraim-mount») :
    (way Catalog.judah Catalog.ephraim).getLast? = some (house Catalog.micah) ∧
  (way Catalog.judah Catalog.ephraim)[3]? ≠ some (house Catalog.micah) ∧ men Catalog.dan = 6 * 100 := by
  rw [route,endOf,force]
  decide

/-! Jdg.18.14 Jdg.18.15 Jdg.18.16 Jdg.18.17 | dan micah levi | What did the five tell the six hundred?
The four kinds of objects reported by the spies recur in a different order at the taking. The Levite stands at the door. The six hundred are outside the house. -/
theorem fourThings (report : Catalog.Entry → List String)
    (inventory : report Catalog.dan = ["ephod","theraphim","graven","molten"])
    (removed : Talmud.Person → List String)
    (goods : removed Catalog.micah = ["graven","ephod","theraphim","molten"])
    (door : Talmud.Person → Talmud.Person)
    (priest : door Catalog.micah = Catalog.levi) :
    door Catalog.micah ≠ Catalog.micah ∧ report Catalog.dan ≠ removed Catalog.micah ∧
  (report Catalog.dan).Perm (removed Catalog.micah) := by
  rw [priest,inventory,goods]
  refine ⟨by decide,by decide,?_⟩
  exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)

/-! Jdg.18.1 Jdg.18.18 Jdg.18.19 Jdg.18.20 | micah israel tribe-dan | Why did the Levite go with them?
The Danites contrast service in one household with service in a tribe of Israel. If a tribe comprises at least two households, the second proposal has broader scope. That alone says nothing about the propriety of taking the objects. -/
theorem oneOrTribe (scope : Talmud.Person → Nat)
    (one : scope Catalog.micah = 1)
    (families : Talmud.Person → Catalog.Entry → Nat)
    (many : 2 ≤ families Catalog.israel Catalog.«tribe-dan») :
    scope Catalog.micah < families Catalog.israel Catalog.«tribe-dan» := by
  omega

/-! Jdg.18.16 Jdg.18.21 Jdg.18.22 Jdg.18.23 Jdg.18.24 Jdg.18.25 Jdg.18.26 | dan micah | What did Michas protest?
Michas protests the taking of his priest and his gods. When he sees the men of Dan are stronger he turns back. Compare this outcome with his initial pursuit. -/
theorem stronger (men : Talmud.Person → Nat)
    (armed : Catalog.Entry → Nat)
    (force : armed Catalog.dan = 600)
    (weaker : men Catalog.micah < armed Catalog.dan)
    (continued : Talmud.Person → Prop)
    (limit : continued Catalog.micah → armed Catalog.dan ≤ men Catalog.micah) :
    men Catalog.micah < 600 ∧ ¬ continued Catalog.micah := by
  exact ⟨by omega,fun h => (Nat.not_le.mpr weaker) (limit h)⟩

/-! Jdg.18.27 Jdg.18.28 Jdg.18.29 | dan-h1835h israel dan beth-rehob micah sidon | What was Lais renamed?
The Danites take the objects of Michas to Lais in the land of Rohob, far from Sidon. The rebuilt city receives the name of Dan, son of Israel. Compare the two names of the town with the person for whom it was named. -/
theorem renamed (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.«dan-h1835h» = Catalog.israel)
    (old new : Catalog.Entry → String)
    (before : old Catalog.dan = "Lais")
    (after : new Catalog.dan = "Dan")
    (namesake : Catalog.Entry → Talmud.Person)
    (name : namesake Catalog.dan = Catalog.«dan-h1835h»)
    (region : Catalog.Entry → Catalog.Entry)
    (land : region Catalog.dan = Catalog.«beth-rehob»)
    (carried : Talmud.Person → Catalog.Entry)
    (objects : carried Catalog.micah = Catalog.dan) :
    old (carried Catalog.micah) ≠ new Catalog.dan ∧ father (namesake Catalog.dan) = Catalog.israel ∧ region Catalog.dan ≠ Catalog.sidon := by
  rw [objects,before,after,name,son,land]
  decide

/-! Jdg.18.30 Jdg.18.31 | tribe-dan jonathan-h3083g gershom moses manasseh-gershom micah dan israel shiloh | Who served the idol of Dan?
Jonathan and Gersam occur in both genealogies. The Douay names Moses in the third position. The Hebrew and Russian give Manasses. The two readings have the same first two entries. Michas’s image remains at Dan while the house of God is at Silo. -/
theorem jonathan (west east : Catalog.Entry → List Talmud.Person)
    (a : west Catalog.«tribe-dan» = [Catalog.«jonathan-h3083g»,Catalog.gershom,Catalog.moses])
    (b : east Catalog.«tribe-dan» = [Catalog.«jonathan-h3083g»,Catalog.gershom,Catalog.«manasseh-gershom»])
    (site : Talmud.Person → Catalog.Entry)
    (image : site Catalog.micah = Catalog.dan)
    (house : site Catalog.israel = Catalog.shiloh) :
    (west Catalog.«tribe-dan»).take 2 = (east Catalog.«tribe-dan»).take 2 ∧
  (west Catalog.«tribe-dan»).getLast? ≠ (east Catalog.«tribe-dan»).getLast? ∧ site Catalog.micah ≠ site Catalog.israel := by
  rw [a,b,image,house]
  decide

/-! Jdg.18.31 Jdg.19.1 Jdg.19.2 Jdg.19.3 Jdg.19.4 | israel levi ephraim ephraim-mount judah bethlehem | How long did the Levite stay at first?
The Levite lives on mount Ephraim. At Bethlehem of Juda the woman has been with her father four months. Her husband stays three days before the first attempt to depart. These durations have different units. -/
theorem threeDays (king : Talmud.Person → Option Talmud.Person)
    (vacant : king Catalog.israel = none)
    (home : Talmud.Person → Talmud.Person → Catalog.Entry)
    (origin : home Catalog.levi Catalog.ephraim = Catalog.«ephraim-mount»)
    (town : home Catalog.levi Catalog.judah = Catalog.bethlehem)
    (months days : Catalog.Entry → Nat)
    (away : months Catalog.bethlehem = 4)
    (stay : days Catalog.bethlehem = 3) :
    king Catalog.israel ≠ some Catalog.levi ∧ home Catalog.levi Catalog.ephraim ≠ home Catalog.levi Catalog.judah ∧
  (months (home Catalog.levi Catalog.judah),days (home Catalog.levi Catalog.judah)) = (4,3) := by
  rw [vacant,origin,town,away,stay]
  decide

/-! Jdg.19.5 Jdg.19.6 Jdg.19.7 Jdg.19.8 Jdg.19.9 | tribe-levi | How often did the father-in-law delay him?
The father detains the Levite on the fourth day and urges him again on the fifth. The second invitation fails to keep the travellers for another night. -/
theorem delayed (urged : Catalog.Entry → List Nat)
    (days : urged Catalog.«tribe-levi» = [4,5])
    (left : Catalog.Entry → Nat)
    (day : left Catalog.«tribe-levi» = 5) :
    (urged Catalog.«tribe-levi»).getLast? = some (left Catalog.«tribe-levi») ∧
  (urged Catalog.«tribe-levi»).filter (fun d => decide (d < left Catalog.«tribe-levi»)) = [4] := by
  rw [days,day]
  decide

/-! Jdg.19.10 Jdg.19.11 Jdg.19.12 Jdg.19.13 Jdg.19.14 | jerusalem jebusites benjamin tribe-benjamin gibeah israel ramah | Why not lodge in Jebus?
The traveller rejects Jebus as a non-Israelite city. He considers Gabaa or Rama and reaches Gabaa in Benjamin at sunset. The choice concerns where to lodge and offers no guarantee of safety. -/
theorem notJebus (people : Catalog.Entry → Catalog.Entry)
    (city : people Catalog.jerusalem = Catalog.jebusites)
    (clan : Talmud.Person → Catalog.Entry)
    (house : clan Catalog.benjamin = Catalog.«tribe-benjamin»)
    (town : people Catalog.gibeah = clan Catalog.benjamin)
    (considered : Talmud.Person → List Catalog.Entry)
    (choices : considered Catalog.israel = [Catalog.gibeah,Catalog.ramah]) :
    Catalog.jerusalem ∉ considered Catalog.israel ∧ (considered Catalog.israel).head?.map people = some Catalog.«tribe-benjamin» ∧
  people Catalog.jerusalem ≠ people Catalog.gibeah := by
  rw [choices,city,town,house]
  exact ⟨by decide,congrArg some (town.trans house),by decide⟩

/-! Jdg.19.15 Jdg.19.16 Jdg.19.17 Jdg.19.18 Jdg.19.19 Jdg.19.20 Jdg.19.21 | benjamin gibeah ephraim ephraim-mount judah bethlehem | Who took them in?
An old man from mount Ephraim, resident in Gabaa among the Benjamites, offers lodging. The journey from Bethlehem of Juda is also bound for mount Ephraim. The host shares the travellers’ destination as his place of origin. -/
theorem onlyOne (town : Talmud.Person → Catalog.Entry)
    (live : town Catalog.benjamin = Catalog.gibeah)
    (fromHill : town Catalog.ephraim = Catalog.«ephraim-mount»)
    (south : town Catalog.judah = Catalog.bethlehem)
    (hostFrom : Catalog.Entry → Catalog.Entry)
    (man : hostFrom Catalog.gibeah = Catalog.«ephraim-mount»)
    (journey : List Catalog.Entry)
    (road : journey = [town Catalog.judah,town Catalog.benjamin,town Catalog.ephraim]) :
    journey[1]?.map hostFrom = journey.getLast? ∧ journey.Nodup := by
  rw [road,live,fromHill,south]
  exact ⟨congrArg some man,by decide⟩

/-! Jdg.19.15 Jdg.19.22 Jdg.19.23 Jdg.19.24 | gibeah | What did the old man plead?
The host asks the attackers to spare his guest. He offers two women to them instead. His appeal for the safety of one person plainly fails to protect everyone under his roof. -/
theorem guest (spared offered : Catalog.Entry → String → Prop)
    (plea : spared Catalog.gibeah "guest")
    (first : offered Catalog.gibeah "daughter")
    (second : offered Catalog.gibeah "woman")
    (danger : ∀ x,offered Catalog.gibeah x → ¬ spared Catalog.gibeah x) :
    spared Catalog.gibeah "guest" ∧ ¬ spared Catalog.gibeah "daughter" ∧ ¬ spared Catalog.gibeah "woman" := by
  exact ⟨plea,danger _ first,danger _ second⟩

/-! Jdg.19.15 Jdg.19.25 Jdg.19.26 Jdg.19.27 Jdg.19.28 | gibeah | What was found at dawn?
After the assault the woman lies at the door. In the morning the man calls her, receives no reply and takes her away. Silence alone would not establish death. The Douay records his recognition of her death separately. -/
theorem noAnswer (call leave : Catalog.Entry → Nat)
    (later : call Catalog.gibeah < leave Catalog.gibeah)
    (reply : Catalog.Entry → Option Nat)
    (silence : reply Catalog.gibeah = none)
    (recognized : Catalog.Entry → Prop)
    (dead : recognized Catalog.gibeah) :
    call Catalog.gibeah < leave Catalog.gibeah ∧ recognized Catalog.gibeah ∧ ¬ (∃ t,reply Catalog.gibeah = some t ∧ call Catalog.gibeah ≤ t ∧ t < leave Catalog.gibeah) := by
  rw [silence]
  exact ⟨later,dead,by simp⟩

/-! Jdg.19.29 Jdg.19.30 | israel egypt | How many pieces were sent?
The Levite sends twelve pieces through the borders of Israel. Those who see them compare the crime with the whole period since the departure from Egypt. A count of pieces alone gives no guarantee of twelve distinct recipients. -/
theorem twelve (sent : Talmud.Person → List Catalog.Entry)
    (parts : (sent Catalog.israel).length = 12)
    (fromLand : Talmud.Person → Catalog.Entry)
    (exodus : fromLand Catalog.israel = Catalog.egypt) :
    (sent Catalog.israel).length = (List.replicate 12 (fromLand Catalog.israel)).length ∧
  ¬ (List.replicate 12 (fromLand Catalog.israel)).Nodup := by
  rw [parts,exodus]
  decide

/-! Jdg.20.1 Jdg.20.2 Jdg.20.3 | israel dan beersheba gilead benjamin mizpah tribe-levi | Who gathered at Maspha?
From Dan to Bersabee, including Galaad, the assembly comes to Maspha. Benjamin knows of the assembly. Awareness does not count Benjamin’s own forces among the four hundred thousand. The Levite is questioned there. -/
theorem fourHundredThousand (bounds : Talmud.Person → List Catalog.Entry)
    (extent : bounds Catalog.israel = [Catalog.dan,Catalog.beersheba,Catalog.gilead])
    (heard : Talmud.Person → Catalog.Entry)
    (news : heard Catalog.benjamin = Catalog.mizpah)
    (asked : Catalog.Entry → Catalog.Entry)
    (witness : asked Catalog.mizpah = Catalog.«tribe-levi»)
    (men : Talmud.Person → Catalog.Entry → Nat)
    (count : men Catalog.israel Catalog.mizpah = 400000) :
    asked (heard Catalog.benjamin) = Catalog.«tribe-levi» ∧ men Catalog.israel (heard Catalog.benjamin) = 400000 ∧
  heard Catalog.benjamin ∉ bounds Catalog.israel := by
  rw [extent,news,witness,count]
  decide

/-! Jdg.19.22 Jdg.19.23 Jdg.19.24 Jdg.19.25 Jdg.19.26 Jdg.19.27 Jdg.19.28 Jdg.19.29 Jdg.20.3 Jdg.20.4 Jdg.20.5 Jdg.20.6 Jdg.20.7 | benjamin gibeah levi israel | What did the Levite report?
The Levite reports the lodging in Gabaa of Benjamin, the attack and the woman’s death. The report before Israel omits the handing over of the woman. Compare the sequence of reported events with the account in the previous chapter. -/
theorem determine (town : Talmud.Person → Catalog.Entry)
    (place : town Catalog.benjamin = Catalog.gibeah)
    (account : Catalog.Entry → List String)
    (events : account Catalog.gibeah = ["lodging","attack","handed over","death","pieces"])
    (report : Talmud.Person → Talmud.Person → List String)
    (words : report Catalog.levi Catalog.israel = ["lodging","attack","death","pieces"]) :
    (account (town Catalog.benjamin)).erase "handed over" = report Catalog.levi Catalog.israel ∧
  "handed over" ∉ report Catalog.levi Catalog.israel ∧ "handed over" ∈ account (town Catalog.benjamin) := by
  rw [place,events,words]
  decide

/-! Jdg.20.8 Jdg.20.9 Jdg.20.10 Jdg.20.11 Jdg.20.17 | israel benjamin gibeah | How were provisions drawn?
One tenth of each group is to bring provisions for the expedition against Gabaa. Apply that rate to the four hundred thousand assembled separately from Benjamin. -/
theorem tenth (army : Talmud.Person → Talmud.Person → Nat)
    (count : army Catalog.israel Catalog.benjamin = 400000)
    (provision : Catalog.Entry → Nat)
    (rate : 10 * provision Catalog.gibeah = army Catalog.israel Catalog.benjamin) :
    provision Catalog.gibeah = 40000 ∧ army Catalog.israel Catalog.benjamin - provision Catalog.gibeah = 360000 := by
  omega

/-! Jdg.20.12 Jdg.20.13 Jdg.20.14 | benjamin tribe-benjamin israel gibeah | What did Benjamin refuse?
Israel requests the surrender of the men responsible. Benjamin assembles instead to fight. The text gives a case where the request is made and the tribe refuses it. -/
theorem refused (clan : Talmud.Person → Catalog.Entry)
    (which : clan Catalog.benjamin = Catalog.«tribe-benjamin»)
    (demand : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (request : demand Catalog.israel Catalog.«tribe-benjamin» Catalog.gibeah)
    (deliver : Catalog.Entry → Catalog.Entry → Prop)
    (no : ¬ deliver Catalog.«tribe-benjamin» Catalog.gibeah) :
    ¬ (∀ x,demand Catalog.israel (clan Catalog.benjamin) x → deliver (clan Catalog.benjamin) x) := by
  rw [which]
  exact fun h => no (h _ request)

/-! Jdg.20.15 Jdg.20.16 Jdg.20.17 | benjamin gibeah israel | How large were the armies?
The Douay gives twenty-five thousand swordsmen besides seven hundred from Gabaa. The Hebrew and Russian give twenty-six thousand before adding that group. Both totals are smaller than the four hundred thousand on Israel’s side. -/
theorem armies (west east : Talmud.Person → Nat)
    (w : west Catalog.benjamin = 25000)
    (e : east Catalog.benjamin = 26000)
    (localForce : Catalog.Entry → Nat)
    (town : localForce Catalog.gibeah = 700)
    (outside : Talmud.Person → Nat)
    (other : outside Catalog.israel = 400000) :
    west Catalog.benjamin + localForce Catalog.gibeah = benjaminArmy ∧
  east Catalog.benjamin + localForce Catalog.gibeah = benjaminArmy + 1000 ∧
  east Catalog.benjamin + localForce Catalog.gibeah < outside Catalog.israel := by
  rw [w,e,town,other]
  decide

/-! Jdg.20.18 Jdg.20.19 Jdg.20.20 Jdg.20.21 | israel benjamin judah shiloh bethel gibeah | What happened the first day?
Israel asks which tribe should go first against Benjamin. The answer is Juda. The Douay gives Silo for the consultation and the Hebrew has Bethel. The choice of a leader does not promise victory that day. -/
theorem firstDay (ask : Talmud.Person → Talmud.Person → Talmud.Person)
    (first : ask Catalog.israel Catalog.benjamin = Catalog.judah)
    (site : Bool → Catalog.Entry)
    (west : site false = Catalog.shiloh)
    (east : site true = Catalog.bethel)
    (lost : Talmud.Person → Catalog.Entry → Nat)
    (day : lost Catalog.israel Catalog.gibeah = 22000) :
    site false ≠ site true ∧ israelLost.head? = some (lost Catalog.israel Catalog.gibeah) ∧
  ¬ (ask Catalog.israel Catalog.benjamin = Catalog.judah → lost Catalog.israel Catalog.gibeah = 0) := by
  rw [first,west,east,day]
  decide

/-! Jdg.20.17 Jdg.20.21 Jdg.20.22 Jdg.20.23 Jdg.20.24 Jdg.20.25 | israel gibeah benjamin | What happened the second day?
Benjamin again comes out from Gabaa. The first two losses of Israel together amount to one tenth of its assembled force. -/
theorem secondDay (loss : Talmud.Person → Catalog.Entry → Nat → Nat)
    (a : loss Catalog.israel Catalog.gibeah 1 = 22000)
    (b : loss Catalog.israel Catalog.gibeah 2 = 18000)
    (force : Talmud.Person → Talmud.Person → Nat)
    (size : force Catalog.israel Catalog.benjamin = 400000) :
    israelLost.take 2 = [loss Catalog.israel Catalog.gibeah 1,loss Catalog.israel Catalog.gibeah 2] ∧
  10 * (israelLost.take 2).sum = force Catalog.israel Catalog.benjamin := by
  rw [a,b,size]
  decide

/-! Jdg.20.26 Jdg.20.27 Jdg.20.28 | phinehas eleazar aaron israel bethel benjamin | Who stood before the ark?
At the renewed inquiry Phinees stands before the ark. Follow the priestly line through Eleazar to Aaron. Israel receives an assurance concerning the next day’s encounter with Benjamin. -/
theorem phinees (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.phinehas = Catalog.eleazar)
    (line : father Catalog.eleazar = Catalog.aaron)
    (priest : Talmud.Person → Catalog.Entry → Talmud.Person)
    (ark : priest Catalog.israel Catalog.bethel = Catalog.phinehas)
    (today : Nat)
    (battle : Talmud.Person → Talmud.Person → Nat)
    (answer : battle Catalog.israel Catalog.benjamin = today + 1) :
    father (father (priest Catalog.israel Catalog.bethel)) = Catalog.aaron ∧
  priest Catalog.israel Catalog.bethel ≠ Catalog.eleazar ∧ today < battle Catalog.israel Catalog.benjamin := by
  rw [ark,son,line,answer]
  exact ⟨rfl,by decide,by omega⟩

/-! Jdg.20.29 Jdg.20.30 Jdg.20.31 Jdg.20.32 Jdg.20.33 Jdg.20.34 | benjamin bethel gibeah israel baal-tamar maareh-geba | How was the third battle won?
Benjamin follows the feigned retreat along the two highways. The forces at Baalthamar and the ambush come into play. The report of about thirty losses is much smaller than either of the first two figures. -/
theorem thirdDay (pursuit : Talmud.Person → List Catalog.Entry)
    (roads : pursuit Catalog.benjamin = [Catalog.bethel,Catalog.gibeah])
    (positions : Talmud.Person → List Catalog.Entry)
    (array : positions Catalog.israel = [Catalog.«baal-tamar»,Catalog.«maareh-geba»])
    (estimate : Talmud.Person → Nat)
    (n : estimate Catalog.israel = 30) :
    (pursuit Catalog.benjamin ++ positions Catalog.israel).Nodup ∧ israelLost.getLast? = some (estimate Catalog.israel) ∧
  ∀ k ∈ israelLost.take 2,estimate Catalog.israel < k := by
  rw [roads,array,n]
  decide

/-! Jdg.20.35 Jdg.20.36 Jdg.20.37 Jdg.20.38 Jdg.20.39 Jdg.20.40 Jdg.20.41 | israel gibeah benjamin | What was the sign to the ambush?
The ambush takes Gabaa before sending the smoke signal. Israel sees it, turns, and Benjamin flees. The two apparent flights occupy opposite sides of the signal. -/
theorem smoke (feint turn flee : Talmud.Person → Nat)
    (taken smokeAt : Catalog.Entry → Nat)
    (first : feint Catalog.israel < smokeAt Catalog.gibeah)
    (city : taken Catalog.gibeah < smokeAt Catalog.gibeah)
    (signal : smokeAt Catalog.gibeah ≤ turn Catalog.israel)
    (after : turn Catalog.israel < flee Catalog.benjamin) :
    taken Catalog.gibeah < turn Catalog.israel ∧ feint Catalog.israel < flee Catalog.benjamin ∧ smokeAt Catalog.gibeah < flee Catalog.benjamin := by
  omega

/-! Jdg.20.35 Jdg.20.42 Jdg.20.43 Jdg.20.44 Jdg.20.45 Jdg.20.46 | benjamin gibeah rimmon-h7417c gidom israel manahath-h4506a | How many of Benjamin fell?
The account of the pursuit divides the dead into eighteen thousand, five thousand and two thousand. Their sum agrees with verse forty-six and falls one hundred short of the figure in verse thirty-five. Menucha and Gidom are named in the eastern account. -/
theorem fell (loss : Talmud.Person → Catalog.Entry → Nat)
    (first : loss Catalog.benjamin Catalog.gibeah = 18000)
    (next : loss Catalog.benjamin Catalog.«rimmon-h7417c» = 5000)
    (last : loss Catalog.benjamin Catalog.gidom = 2000)
    (pursuit : Talmud.Person → List Catalog.Entry)
    (road : pursuit Catalog.israel = [Catalog.«manahath-h4506a»,Catalog.gibeah,Catalog.«rimmon-h7417c»,Catalog.gidom])
    (reported : Talmud.Person → Nat)
    (day : reported Catalog.benjamin = 25100) :
    let sum := loss Catalog.benjamin Catalog.gibeah + loss Catalog.benjamin Catalog.«rimmon-h7417c» + loss Catalog.benjamin Catalog.gidom
  sum = 25000 ∧ reported Catalog.benjamin = sum + 100 ∧ (pursuit Catalog.israel).Nodup := by
  rw [first,next,last,day,road]
  decide

/-! Jdg.20.15 Jdg.20.16 Jdg.20.35 Jdg.20.46 Jdg.20.47 Jdg.20.48 | benjamin rimmon-h7417c israel | How many remained?
Six hundred reach Remmon. Add this remnant to the 25,100 of verse thirty-five and the Douay’s 25,700 are accounted for. Substituting the 25,000 of verse forty-six leaves one hundred. Neither calculation identifies any additional casualties. -/
theorem remnant (survivors : Talmud.Person → Catalog.Entry → Nat)
    (six : survivors Catalog.benjamin Catalog.«rimmon-h7417c» = 600)
    (defeated : Talmud.Person → Talmud.Person → Nat)
    (day : defeated Catalog.israel Catalog.benjamin = 25100) :
    survivors Catalog.benjamin Catalog.«rimmon-h7417c» = benjaminRemnant ∧
  defeated Catalog.israel Catalog.benjamin + survivors Catalog.benjamin Catalog.«rimmon-h7417c» = benjaminArmy ∧
  benjaminArmy - 25000 - benjaminRemnant = 100 := by
  rw [six,day]
  decide

/-! Jdg.21.1 Jdg.21.2 Jdg.21.3 Jdg.21.4 Jdg.21.6 | israel benjamin mizpah shiloh bethel | What had Israel sworn?
Israel takes its oath at Maspha. The lament over Benjamin is placed at Silo in the Douay and at Bethel in the Hebrew. Neither location is the place of the oath. The loss feared is one tribe out of twelve. -/
theorem oneTribeLess (oath : Talmud.Person → Talmud.Person → Catalog.Entry)
    (whereAt : oath Catalog.israel Catalog.benjamin = Catalog.mizpah)
    (lament : Bool → Catalog.Entry)
    (west : lament false = Catalog.shiloh)
    (east : lament true = Catalog.bethel)
    (tribes : Talmud.Person → Nat)
    (whole : tribes Catalog.israel = 12) :
    (∀ e,lament e ≠ oath Catalog.israel Catalog.benjamin) ∧ tribes Catalog.israel - 1 = 11 := by
  rw [whereAt,whole]
  exact ⟨by intro e; cases e <;> simp [west,east] <;> decide,rfl⟩

/-! Jdg.21.5 Jdg.21.6 Jdg.21.7 Jdg.21.8 Jdg.21.9 Jdg.21.10 | jabesh gilead mizpah shiloh israel | Who did not come up?
No one from Jabes Galaad is found at the assembly. The Douay mentions Silo in the second notice. The force sent afterwards is ten thousand in the Douay, twelve thousand in the Hebrew. The numbers describe those sent, not those absent. -/
theorem jabesAbsent (turnout : Catalog.Entry → Catalog.Entry → Catalog.Entry → Nat)
    (first : turnout Catalog.jabesh Catalog.gilead Catalog.mizpah = 0)
    (second : turnout Catalog.jabesh Catalog.gilead Catalog.shiloh = 0)
    (force : Talmud.Person → Catalog.Entry → Bool → Nat)
    (west : force Catalog.israel Catalog.jabesh false = 10000)
    (east : force Catalog.israel Catalog.jabesh true = 12000) :
    turnout Catalog.jabesh Catalog.gilead Catalog.mizpah + turnout Catalog.jabesh Catalog.gilead Catalog.shiloh = 0 ∧
  force Catalog.israel Catalog.jabesh true = force Catalog.israel Catalog.jabesh false + 2000 := by
  omega

/-! Jdg.20.47 Jdg.21.10 Jdg.21.11 Jdg.21.12 Jdg.21.13 Jdg.21.14 | benjamin rimmon-h7417c jabesh gilead shiloh canaan | How many wives were found?
Four hundred women from Jabes Galaad are brought to the camp at Silo in Chanaan. Even under the elders’ proposed pairing, two hundred of the six hundred survivors of Benjamin remain without wives. -/
theorem shortfall (escaped : Talmud.Person → Catalog.Entry → Nat)
    (men : escaped Catalog.benjamin Catalog.«rimmon-h7417c» = 600)
    (fromTown : Catalog.Entry → Catalog.Entry → Nat)
    (women : fromTown Catalog.jabesh Catalog.gilead = 400)
    (atCamp : Catalog.Entry → Catalog.Entry → Nat)
    (arrival : atCamp Catalog.shiloh Catalog.canaan = fromTown Catalog.jabesh Catalog.gilead) :
    escaped Catalog.benjamin Catalog.«rimmon-h7417c» - atCamp Catalog.shiloh Catalog.canaan = 200 ∧
  atCamp Catalog.shiloh Catalog.canaan < benjaminRemnant := by
  unfold benjaminRemnant
  omega

/-! Jdg.21.15 Jdg.21.16 Jdg.21.17 Jdg.21.18 | israel benjamin | Why could they not give their own daughters?
Israel wishes to preserve Benjamin. The elders reason that anyone keeping the oath may not give his daughter. On their own terms the desire to preserve the tribe does not remove that restriction. -/
theorem bound (keep give : Talmud.Person → Talmud.Person → Prop)
    (vow : ∀ x,keep x Catalog.israel → ¬ give x Catalog.benjamin)
    (preserve : Talmud.Person → Talmud.Person → Prop)
    (want : preserve Catalog.israel Catalog.benjamin) :
    preserve Catalog.israel Catalog.benjamin ∧ ¬ (∃ x,keep x Catalog.israel ∧ give x Catalog.benjamin) := by
  exact ⟨want,by rintro ⟨x,h,k⟩; exact vow x h k⟩

/-! Jdg.21.19 Jdg.21.20 Jdg.21.21 | bethel shiloh lebonah shechem benjamin | Where were the rest to find wives?
The yearly feast is at Silo. The directions place it north of Bethel, south of Lebona and east of the road from Bethel to Sichem. They locate the vineyards where the men of Benjamin are told to wait. -/
theorem dance (north east : Catalog.Entry → Nat)
    (road : Catalog.Entry → Catalog.Entry → Nat)
    (lower : north Catalog.bethel < north Catalog.shiloh)
    (upper : north Catalog.shiloh < north Catalog.lebonah)
    (right : road Catalog.bethel Catalog.shechem < east Catalog.shiloh)
    (waitAt : Talmud.Person → Catalog.Entry)
    (feast : waitAt Catalog.benjamin = Catalog.shiloh) :
    north Catalog.bethel + 2 ≤ north Catalog.lebonah ∧ north (waitAt Catalog.benjamin) < north Catalog.lebonah ∧
  road Catalog.bethel Catalog.shechem < east (waitAt Catalog.benjamin) := by
  rw [feast]
  omega

/-! Jdg.21.22 Jdg.21.23 Jdg.21.24 | israel benjamin | Were the fathers forsworn?
The elders distinguish the fathers giving their daughters from the men of Benjamin carrying them away. This tests the wording of the elders’ defence. Nothing in the distinction establishes the women’s consent. -/
theorem notGiven (gave took : Talmud.Person → Talmud.Person → Prop)
    (defence : ¬ gave Catalog.israel Catalog.benjamin)
    (act : took Catalog.benjamin Catalog.israel)
    (king : Talmud.Person → Option Talmud.Person)
    (vacant : king Catalog.israel = none) :
    king Catalog.israel = none ∧ ¬ (∀ p q,took q p → gave p q) := by
  exact ⟨vacant,fun h => defence (h _ _ act)⟩

end Bible.JudgesNoKing

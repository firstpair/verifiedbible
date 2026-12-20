import Bible.Catalog
import Bible.MicahAgreements

namespace Bible.MicahTowns

/-! Mic.1.1 Mic.1.5 Mic.1.6 Mic.1.9 | micah-h4318k moresheth jotham ahaz hezekiah judah israel samaria jerusalem | How many affected cities are named in the title, compared to the kings used for dating the vision?
Micah of Moresheth sees a vision concerning two cities under three kings of Judah. The questions in verse five pair Samaria with Jacob and Jerusalem with Judah. A title dated by Judean kings thus extends further than the Judean capital. -/
theorem capitals (fromTown : Talmud.Person → Catalog.Entry → Prop)
    (king : Talmud.Person → Talmud.Person → Prop)
    (origin : fromTown Catalog.«micah-h4318k» Catalog.moresheth)
    (reigns : ∀ p ∈ [Catalog.jotham,Catalog.ahaz,Catalog.hezekiah], king p Catalog.judah) :
    let dates := [Catalog.jotham,Catalog.ahaz,Catalog.hezekiah]
    let cities := [(Catalog.israel,Catalog.samaria),(Catalog.judah,Catalog.jerusalem)]
    fromTown Catalog.«micah-h4318k» Catalog.moresheth ∧ dates.eraseDups.length = cities.length + 1 ∧
    (cities.filter (fun c => c.1 != Catalog.judah)).map Prod.snd = [Catalog.samaria] ∧
    (∀ p ∈ dates, king p Catalog.judah) := by
  exact ⟨origin,by decide,by decide,reigns⟩

/-! Mic.1.10 Mic.1.11 Mic.1.12 Mic.1.13 Mic.1.14 Mic.1.15 | gath ophrah-h6084g shaphir zaanan beth-ezel maroth jerusalem lachish moresheth achzib mareshah adullam | Where do the wordplays in the lament give way to the name of a town again?
The English lines pass from Geth through translated phrases before naming Jerusalem. The table aligns the ordinary words for dust, beauty, boundaries, adjacency and bitterness with the places in the Hebrew index. It also distinguishes Geth in verse ten from the later phrase corresponding to Moresheth-gath. -/
theorem places :
    let phrases := [("Geth",Catalog.gath),("house of Dust",Catalog.«ophrah-h6084g»),("Beautiful place",Catalog.shaphir),("confines",Catalog.zaanan),("House adjoining",Catalog.«beth-ezel»),("bitterness",Catalog.maroth),("Jerusalem",Catalog.jerusalem),("Lachis",Catalog.lachish),("inheritance of Geth",Catalog.moresheth),("houses of lying",Catalog.achzib),("Maresa",Catalog.mareshah),("Odollam",Catalog.adullam)]
    let places := phrases.map Prod.snd
    places.Nodup ∧ ((places.drop 1).take 5).length = 5 ∧ places[6]? = some Catalog.jerusalem ∧
    (places.drop 7).take 3 = [Catalog.lachish,Catalog.moresheth,Catalog.achzib] ∧ places.getLast? = some Catalog.adullam := by
  decide

/-! Mic.1.13 Mic.1.14 Mic.1.15 Mic.2.7 Mic.2.12 Mic.3.1 Mic.3.8 Mic.3.9 Mic.3.10 | israel lachish adullam | Can the promise to gather Israel erase the earlier accusation against the rulers?
In the lament the offences of Israel are found in Lachis, and its glory reaches Odollam. The house addressed as Jacob and Israel receives both the promise of gathering and the call for judgment. Neither a second name nor a change from indictment to promise requires a second people. -/
theorem hear (fault glory : Talmud.Person → Catalog.Entry → Prop)
    (called gathered : Talmud.Person → Prop)
    (found : fault Catalog.israel Catalog.lachish)
    (arrival : glory Catalog.israel Catalog.adullam)
    (remnant : gathered Catalog.israel)
    (chiefs : called Catalog.israel) :
    ∃ p, glory p Catalog.adullam ∧ gathered p ∧ called p ∧ ¬ (gathered p → ¬ fault p Catalog.lachish) := by
  exact ⟨_,arrival,remnant,chiefs,fun h => h remnant found⟩

/-! Mic.3.9 Mic.3.10 Mic.3.11 Mic.3.12 | israel jerusalem | In the two Talmud readings of Jerusalem’s fall, which third count completes the match?
The princes of Israel are accused of perverting judgment, with Sion and Jerusalem facing ruin. With the first two counts set to one, the two imported counts agree exactly when the count assigned to money is one. Therefore that agreement rules out a count of zero at the same place. -/
theorem judgments (money : Talmud.Person → Catalog.Entry → Nat) :
    let cost := money Catalog.israel Catalog.jerusalem
    Talmud.JudgesOfIsraelAndThreeCalamities.calamities 1 1 cost = Talmud.ThreeDecreesForThreeSins.decrees →
    cost ≠ 0 ∧ cost < 2 := by
  intro cost same
  have h := (MicahAgreements.decrees cost).mp same
  omega

/-! Mic.4.2 Mic.4.7 Mic.4.8 Mic.4.10 Mic.4.11 Mic.4.13 | israel jerusalem tower-of-eder babylon | Can the city from which instruction goes out be distinguished from the promised place of rescue?
The flock’s tower belongs to the address to Jerusalem. Teaching goes out from Sion. The daughter of Sion goes into the country and then reaches Babylon, where the promise places redemption. The points of departure and rescue are different even though the audience remains the same. -/
theorem tower (ofCity : Catalog.Entry → Catalog.Entry → Prop)
    (teaches rescued : Talmud.Person → Catalog.Entry → Prop)
    (journey : Catalog.Entry → Catalog.Entry → Prop)
    (house : teaches Catalog.israel Catalog.jerusalem)
    (flock : ofCity Catalog.«tower-of-eder» Catalog.jerusalem)
    (out : journey Catalog.jerusalem Catalog.babylon)
    (there : rescued Catalog.israel Catalog.babylon) :
    ∃ source endPoint, ofCity Catalog.«tower-of-eder» source ∧ teaches Catalog.israel source ∧ journey source endPoint ∧
    rescued Catalog.israel endPoint ∧ source ≠ endPoint := by
  exact ⟨_,_,flock,house,out,there,by decide⟩

/-! Mic.5.1 Mic.5.2 Mic.5.3 | bethlehem judah israel | Does the scale of Bethlehem’s place among the clans measure the scope of the ruler’s office?
The town belongs among the thousands of Judah. The ruler who comes from it is to rule Israel. Taking that promise as a premise excludes a rule that no small town can supply such a ruler. The preceding verse about the stricken judge supplies no identity between the two offices. -/
theorem little (small : Catalog.Entry → Talmud.Person → Prop)
    (origin : Nat → Catalog.Entry → Prop)
    (rules : Nat → Talmud.Person → Prop)
    (little : small Catalog.bethlehem Catalog.judah)
    (promise : ∃ x, origin x Catalog.bethlehem ∧ rules x Catalog.israel) :
    ¬ ∀ town, small town Catalog.judah → ∀ x, origin x town → ¬ rules x Catalog.israel := by
  obtain ⟨p,fromTown,office⟩ := promise
  exact fun rule => rule _ little _ fromTown office

/-! Mic.5.5 Mic.5.6 Mic.5.7 Mic.5.8 | assyria nimrod israel gentile | Do the dew and lion images require different remnants?
In the invasion passage the land of Assyria stands beside the land of Nemrod. After that warning a single remnant of Jacob is compared to dew and to a lion among the nations. The shared subject does not force its two images to have the same effect. -/
theorem dew (invades : Catalog.Entry → Prop)
    (land : Talmud.Person → Catalog.Entry)
    (resisted : Catalog.Entry → Prop)
    (likeDew likeLion : Talmud.Person → Catalog.Entry → Prop)
    (danger : invades Catalog.assyria)
    (reply : invades Catalog.assyria → resisted (land Catalog.nimrod))
    (drops : likeDew Catalog.israel Catalog.gentile)
    (lion : likeLion Catalog.israel Catalog.gentile) :
    resisted (land Catalog.nimrod) ∧ ¬ ∀ p, likeDew p Catalog.gentile → ¬ likeLion p Catalog.gentile := by
  exact ⟨reply danger,fun h => h _ drops lion⟩

/-! Mic.6.2 Mic.6.4 Mic.6.5 Mic.6.16 | moses aaron miriam balak moab balaam beor egypt shittim gilgal omri ahab israel | Which names recall the exodus, which belong to the exchange over Moab, and which belong to the indictment?
The plea against Israel recalls the three leaders sent before the people leaving Egypt, then the purpose of Balac and the answer of Balaam. Setim and Galgal bound the reminder. The later charge names the statutes of Amri and works of Achab. -/
theorem caseList :
    let leaders := [Catalog.moses,Catalog.aaron,Catalog.miriam]
    let exchange : List (Talmud.Person × Sum Talmud.Person Catalog.Entry) := [(Catalog.balak,.inr Catalog.moab),(Catalog.balaam,.inl Catalog.beor)]
    let route := [Catalog.egypt,Catalog.shittim,Catalog.gilgal]
    let charged := [Catalog.omri,Catalog.ahab]
    (leaders ++ exchange.map Prod.fst ++ charged).Nodup ∧ leaders.length = charged.length + 1 ∧
    route.Nodup ∧ exchange[1]? = some (Catalog.balaam,.inl Catalog.beor) ∧ Catalog.israel ∉ leaders := by
  decide

/-! Mic.7.12 | assyria egypt euphrates | Which stretch of the journey is more explicit in the Russian version?
Douay repeats the fortified cities and says the river. The Russian reading names Egypt and the Euphrates, providing the two directory entries alongside Assyria. Both continue with the movement from sea to sea. Compare the express names in these phrases. -/
theorem river :
    let en := [("from Assyria",some Catalog.assyria),("fortified cities",none),("to the river",none)]
    let ru := [("из Ассирии",some Catalog.assyria),("от Египта",some Catalog.egypt),("до реки Евфрата",some Catalog.euphrates)]
    (en.filterMap Prod.snd) = (ru.filterMap Prod.snd).take 1 ∧
    (ru.filterMap Prod.snd).drop (en.filterMap Prod.snd).length = [Catalog.egypt,Catalog.euphrates] := by
  decide

/-! Mic.7.14 Mic.7.15 Mic.7.20 | israel abraham bashan gilead egypt carmel-mount | Which places belong to the flock’s pasture, and which to the recollection of deliverance?
Carmel is the setting of the flock. Basan and Galaad are the two places requested for feeding. The wonders at the exodus from Egypt supply a separate comparison with the days of old, and the closing oath names Jacob and Abraham. -/
theorem flock (sworn : Talmud.Person → Prop)
    (truth : sworn Catalog.israel)
    (mercy : sworn Catalog.abraham) :
    let pasture := [Catalog.bashan,Catalog.gilead]
    Catalog.egypt ∉ pasture ∧ Catalog.«carmel-mount» ∉ pasture ∧ pasture.Nodup ∧
    ∀ p ∈ [Catalog.israel,Catalog.abraham], sworn p := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p h
  simp at h
  rcases h with rfl | rfl <;> assumption

end Bible.MicahTowns

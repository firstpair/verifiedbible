import Bible.Catalog

namespace Bible.EzekielTyre

/-! Ezk.26.1 Ezk.26.2 Ezk.26.3 Ezk.26.4 Ezk.26.5 Ezk.26.6 | jerusalem tyre | Does Tyre’s expectation of redirected trade follow from Jerusalem’s fall?
In year eleven Tyre takes the broken gate of the peoples as a prospect of gain. The answer brings nations like waves against Tyre, strips her walls and towers, and leaves a rock for nets while her dependent settlements fall. Any calculation requiring Tyre to keep her defences misses this counterexample. -/
theorem gain (broken defended filled : Catalog.Entry → Prop)
    (gate : broken Catalog.jerusalem)
    (waves : ¬ defended Catalog.tyre)
    (need : filled Catalog.tyre → defended Catalog.tyre) :
    ¬ (broken Catalog.jerusalem → filled Catalog.tyre) := by
  grind

/-! Ezk.26.7 Ezk.26.8 Ezk.26.9 Ezk.26.10 Ezk.26.11 | nebuchadnezzar babylon tyre | What separates the arrival of the besieger from the trampling of the streets?
Nabuchodonosor of Babylon is named against Tyre. Siege works and rams strike the defences, the noise reaches the walls and the horses enter. If entry waits for a breach and trampling follows entry, a breach is necessary even for the last event. -/
theorem engines (king : Talmud.Person → Catalog.Entry → Prop)
    (attacks : Talmud.Person → Catalog.Entry → Prop)
    (breach enter trample : Catalog.Entry → Prop)
    (named : king Catalog.nebuchadnezzar Catalog.babylon ∧ attacks Catalog.nebuchadnezzar Catalog.tyre)
    (gate : enter Catalog.tyre → breach Catalog.tyre)
    (streets : trample Catalog.tyre → enter Catalog.tyre) :
    ∃ p, king p Catalog.babylon ∧ attacks p Catalog.tyre ∧ (¬ breach Catalog.tyre → ¬ trample Catalog.tyre) := by
  exact ⟨_,named.1,named.2,fun h k => h (gate (streets k))⟩

/-! Ezk.26.4 Ezk.26.5 Ezk.26.12 Ezk.26.13 Ezk.26.14 |  | Which materials are cast into the water between the two descriptions of the net-drying rock?
The first picture of bare rock and spread nets is repeated after plunder and loss of music. Stones, timber and dust are assigned to the waters. Merchandise is taken as spoil. Restricting the water inventory to the explicit debris leaves the goods out. -/
theorem nets :
    let nets := [5,14]
  let intoWater := [("stones",12),("timber",12),("dust",12)]
  intoWater.length = 3 ∧ intoWater.all (fun item => nets.head! < item.2 && item.2 < nets.getLast!) ∧ "merchandise" ∉ intoWater.map Prod.fst := by
  decide

/-! Ezk.26.15 Ezk.26.16 Ezk.26.17 Ezk.26.18 | tyre | How far beyond Tyre does the sound of its fall carry in the lament?
The islands tremble and princes of the sea leave their thrones, exchanging robes for trembling and taking up a lament. Ships are astonished. With no one sailing out, the islands are still troubled. News of the fall need not require an outgoing ship in this description. -/
theorem shores (outbound heard : Catalog.Entry → Prop)
    (troubled : Nat → Prop)
    (fall : heard Catalog.tyre)
    (islands : heard Catalog.tyre → ∃ i, troubled i)
    (blocked : ¬ outbound Catalog.tyre) : ¬ ∀ i, troubled i → outbound Catalog.tyre := by
  obtain ⟨i,h⟩ := islands fall
  exact fun rule => blocked (rule i h)

/-! Ezk.26.19 Ezk.26.20 Ezk.26.21 |  | What limit does the descent under many waters place on a future search?
The city is covered by the deep and brought down to the pit. The final statement considers even a deliberate search. If each search after that descent fails, a reported successful search in that period contradicts the statement independently of how many attempts preceded it. -/
theorem search (descent : Nat)
    (searched found : Nat → Prop)
    (limit : ∀ t, descent ≤ t → searched t → ¬ found t) :
    ¬ ∃ t, searched t ∧ found t ∧ descent ≤ t := by
  grind

/-! Ezk.27.1 Ezk.27.2 Ezk.27.3 Ezk.27.4 Ezk.27.5 Ezk.27.7 | hermon-mount lebanon egypt cyprus tyre | Can the claim of perfect beauty be read as a claim of complete self-supply?
Tyre speaks at the entrance of the sea, trading with many islands. Neighbours build her, with Sanir for planks, Libanus for masts, Egyptian sailcloth and island cloth of Elisa. Even a single one of these identified external sources defeats a claim that all supplies originated at Tyre. -/
theorem builders (source : String → Catalog.Entry)
    (plank : source "planks" = Catalog.«hermon-mount»)
    (mast : source "mast" = Catalog.lebanon)
    (sail : source "sail" = Catalog.egypt)
    (cloth : source "covering" = Catalog.cyprus) :
    let inputs := ["planks","mast","sail","covering"].map (fun part => (source part).slug)
  inputs.Nodup ∧ Catalog.tyre.slug ∉ inputs := by
  simp only [List.map_cons,List.map_nil,plank,mast,sail,cloth]
  decide

/-! Ezk.27.6 Ezk.27.7 Ezk.27.8 Ezk.27.9 | bashan india italy egypt cyprus sidon arabia tyre gebal | Which items belong to the furnishings and which to the crew in the English reading?
Basan provides oars, India the ivory, Italy material for cabins, Egypt linen and Elisa the covering. Sidon and the Arabians row, Tyre supplies pilots, and Gebal furnishes mariners. On these entries the sets of source keys for equipment and personnel do not intersect. -/
theorem indianIvory :
    let fittings := [Catalog.bashan,Catalog.india,Catalog.italy,Catalog.egypt,Catalog.cyprus]
  let personnel := [Catalog.sidon,Catalog.arabia,Catalog.tyre,Catalog.gebal]
  fittings.Nodup ∧ personnel.Nodup ∧ fittings.any personnel.contains = false ∧ (fittings ++ personnel).length = 9 := by
  decide

/-! Ezk.27.6 Ezk.27.8 Ezk.27.12 Ezk.27.26 | italy arabia carthage-merchants arvad cyprus tarshish | How many distinct combinations of island, second rowing group, metal supplier and wind do the five editions give?
The four fields are read in verse order. Kittim uses the Cyprus key and Arad the Arvad key. Douay differs from Latin and Italian at the rowing bench. Hebrew and Russian agree with those two on Arvad while changing the island, supplier and wind. Exactly three combinations result. -/
theorem fiveReadings :
    let en := (Catalog.italy,Catalog.arabia,Catalog.«carthage-merchants»,"south")
  let la := (Catalog.italy,Catalog.arvad,Catalog.«carthage-merchants»,"south")
  let it := (Catalog.italy,Catalog.arvad,Catalog.«carthage-merchants»,"south")
  let ru := (Catalog.cyprus,Catalog.arvad,Catalog.tarshish,"east")
  let he := (Catalog.cyprus,Catalog.arvad,Catalog.tarshish,"east")
  la = it ∧ ru = he ∧ en.1 = la.1 ∧ en.2.1 ≠ la.2.1 ∧ en.2.2 = la.2.2 ∧ la.2.1 = he.2.1 ∧ la.1 ≠ he.1 ∧ la.2.2.1 ≠ he.2.2.1 ∧ la.2.2.2 ≠ he.2.2.2 ∧ [en,la,it,ru,he].eraseDups.length = 3 := by
  decide

/-! Ezk.27.8 Ezk.27.9 Ezk.27.10 Ezk.27.11 | persia lud libya arvad helech gamad sidon arabia tyre gebal | Which reading shares a rower’s place with a name on the walls?
The personnel from Gebal and Tyre have roles apart from the rowers. With Arvad beside Sidon, one rowing key reappears with the troops and tower guards. With the Arabians beside Sidon, neither key reappears in this defence inventory. This is a comparison of groups, with no conclusion about any individual holding two jobs. -/
theorem arvad :
    let defence := [Catalog.persia.slug,Catalog.lud.slug,Catalog.libya.slug,Catalog.arvad.slug,Catalog.helech.slug,Catalog.gamad.slug]
  let rowers := fun other : Catalog.Entry => [Catalog.sidon.slug,other.slug]
  (rowers Catalog.arvad).filter defence.contains = [Catalog.arvad.slug] ∧ (rowers Catalog.arabia).filter defence.contains = [] ∧ [Catalog.tyre.slug,Catalog.gebal.slug].any defence.contains = false := by
  decide

/-! Ezk.27.12 Ezk.27.19 | carthage-merchants tarshish vedan greece uzal-h0187h | What survives the change of supplier and the reversal of the last two metals?
The Douay credits the Carthaginians with silver, iron, tin and lead. Russian names Tarshish and reverses lead and tin. The list of metals is a permutation even though the sequence differs. Wrought iron reappears in the entry indexed with Vedan, Greece and Uzal. -/
theorem metalOrder :
    let douay := (Catalog.«carthage-merchants»,["silver","iron","tin","lead"])
  let russian := (Catalog.tarshish,["silver","iron","lead","tin"])
  let later := [Catalog.vedan,Catalog.greece,Catalog.«uzal-h0187h»]
  douay.2.Perm russian.2 ∧ douay.2 ≠ russian.2 ∧ "iron" ∈ douay.2 ∧ later.any [douay.1,russian.1].contains = false := by
  refine ⟨List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)),?_⟩
  decide

/-! Ezk.27.13 Ezk.27.14 Ezk.27.15 Ezk.27.16 Ezk.27.20 Ezk.27.22 | greece tubal meshech beth-togarmah dedan syria sheba raamah-h7484h | Can the inventory be inverted to give exactly one commodity per group and one group per commodity?
The lists of people and brass vessels, horses and mules, ivory and ebony, textiles, precious stones and spices give several types of trade. Even a small selection of the stated associations has repeated sellers and repeated products. Dedan and the precious stones witness failure in opposite directions. -/
theorem goods :
    let trade := [(Catalog.greece,"brass"),(Catalog.tubal,"brass"),(Catalog.meshech,"brass"),(Catalog.«beth-togarmah»,"mules"),(Catalog.dedan,"ivory"),(Catalog.syria,"stones"),(Catalog.dedan,"tapestry"),(Catalog.sheba,"stones"),(Catalog.«raamah-h7484h»,"stones")]
  (trade.filter (fun t => t.1 == Catalog.dedan)).map Prod.snd = ["ivory","tapestry"] ∧ (trade.filter (fun t => t.2 == "stones")).map Prod.fst = [Catalog.syria,Catalog.sheba,Catalog.«raamah-h7484h»] := by
  decide

/-! Ezk.27.17 Ezk.27.18 | judah israel damascus minnith helbon sahar | Which keys describe products in the Hebrew inventory and which name suppliers?
Wheat at the entry for Juda and Israel carries the Minnith key. The Damascus entry gives wine and wool with the Helbon and Sahar associations. Grouping by the two consecutive commodity descriptions leaves three supplier keys and three distinct product annotations. -/
theorem produce :
    let suppliers := [Catalog.judah.slug,Catalog.israel.slug,Catalog.damascus.slug]
  let descriptions := [Catalog.minnith.slug,Catalog.helbon.slug,Catalog.sahar.slug]
  suppliers.Nodup ∧ descriptions.Nodup ∧ suppliers.length = descriptions.length ∧ suppliers.any descriptions.contains = false := by
  decide

/-! Ezk.27.21 Ezk.27.22 Ezk.27.23 Ezk.27.24 | arabia kedar sheba raamah-h7484h haran calneh eden-h5729 assyria chilmad | Which name carries over from the livestock and spice entries into the list before the bales?
Arabia and Cedar are associated with livestock, Saba and Reema with spices and stones. The list introducing the bales has Haran, Chene, Eden, Saba, Assur and Chelmad. Intersecting that list with the preceding four names singles out Saba. -/
theorem bales :
    let earlier := [Catalog.arabia.slug,Catalog.kedar.slug,Catalog.sheba.slug,Catalog.«raamah-h7484h».slug]
  let later := [Catalog.haran.slug,Catalog.calneh.slug,Catalog.«eden-h5729».slug,Catalog.sheba.slug,Catalog.assyria.slug,Catalog.chilmad.slug]
  later.filter earlier.contains = [Catalog.sheba.slug] ∧ (earlier ++ later).eraseDups.length = 9 := by
  decide

/-! Ezk.27.25 Ezk.27.26 Ezk.27.27 Ezk.27.28 | tarshish tyre | Do the richly laden ships establish that the cargo arrived?
Tyre’s sea trade, with ships indexed as Tarshish in the Hebrew, culminates in great waters. The wind breaks the ship, merchandise and officers fall, and the pilots’ cry disturbs the fleet. A loaded vessel lost before delivery is a counterexample to counting its cargo as delivered. -/
theorem loss (loaded lost delivered : Catalog.Entry → Catalog.Entry → Prop)
    (fullShip : loaded Catalog.tarshish Catalog.tyre)
    (wreck : lost Catalog.tarshish Catalog.tyre)
    (beforePort : ∀ s p, lost s p → ¬ delivered s p) : ¬ ∀ s p, loaded s p → delivered s p := by
  grind

/-! Ezk.27.27 Ezk.27.28 Ezk.27.29 Ezk.27.30 Ezk.27.31 |  | Why does the lament on shore leave room for deaths at sea?
The crew and soldiers caught in the ruin fall with the cargo. Rowers, mariners and pilots also come down from their ships to stand on land and mourn with dust, ashes and haircloth. The descriptions can have distinct subjects in a fleet. Identical occupations would not make all the ships one. -/
theorem shore :
    ∃ pilot aboard fell mourned : Nat → Prop, (∀ p, aboard p → fell p) ∧ (∀ p, mourned p → ¬ fell p) ∧ (∃ p, pilot p ∧ aboard p) ∧ (∃ p, pilot p ∧ mourned p) := by
  refine ⟨fun _ => True,fun p => p = 0,fun p => p = 0,fun p => p = 1,fun _ h => h,?_,⟨0,trivial,rfl⟩,⟨1,trivial,rfl⟩⟩
  intro p h
  simp [h]

/-! Ezk.27.29 Ezk.27.30 Ezk.27.31 Ezk.27.32 Ezk.27.33 Ezk.27.34 Ezk.27.35 Ezk.27.36 | tyre | How can the song be loud while Tyre has become silent?
Sailors ashore sing over the city once enriching kings by sea. Its riches are now at the bottom, its island neighbours astonished and its merchants hissing. The voices belong to the mourners. Attributing all audible speech in the scene to Tyre would contradict the question in their song. -/
theorem voices (silent : Catalog.Entry → Prop)
    (sings : Nat → Prop)
    (city : silent Catalog.tyre)
    (lament : ∃ p, sings p) : ¬ ∀ p, sings p → ¬ silent Catalog.tyre := by
  grind

/-! Ezk.26.16 Ezk.26.17 Ezk.26.18 Ezk.27.30 Ezk.27.31 Ezk.27.32 Ezk.27.33 Ezk.27.34 Ezk.27.35 Ezk.27.36 |  | Which responses recur from the first maritime lament to the second?
Princes of the sea in the first scene and seafarers in the second voice the question about the city. The specified sequences differ in their gestures and in the place of the merchants. Both include the lament and the alarm of islands. Comparing the motifs preserves that pair. -/
theorem laments :
    let princes := ["leave thrones","remove robes","lament","islands troubled"]
  let sailors := ["dust","ashes","haircloth","lament","islands troubled","merchants hiss"]
  princes.filter sailors.contains = ["lament","islands troubled"] ∧ sailors.filter princes.contains = princes.filter sailors.contains := by
  decide

/-! Ezk.28.1 Ezk.28.2 Ezk.28.3 Ezk.28.4 Ezk.28.5 | daniel tyre | Would superior wisdom and prosperous trade establish the prince’s claim to divinity?
The address to Tyre’s prince introduces comparison with Daniel and speaks of trade, treasure and a lifted heart. Granting the comparison for the sake of argument, a wiser merchant may still be human. The proposed inference needs a further premise linking understanding to the claimed status. -/
theorem secrets (wisdom : Talmud.Person → Nat)
    (skill : Catalog.Entry → Nat)
    (trade divine : Catalog.Entry → Prop)
    (comparison : wisdom Catalog.daniel < skill Catalog.tyre)
    (rich : trade Catalog.tyre)
    (denial : ¬ divine Catalog.tyre) :
    ¬ ∀ p, wisdom Catalog.daniel < skill p → trade p → divine p := by
  grind

/-! Ezk.28.6 Ezk.28.7 Ezk.28.8 Ezk.28.9 Ezk.28.10 |  | What is the force of repeating the claim in front of the slayers?
Strangers with swords bring the prince down in the heart of the sea. The question asks whether the boast survives the encounter. If divinity as claimed would exclude being killed by these strangers, their success directly rules out the claim. -/
theorem mortal (boast slain divine : Prop)
    (spoken : boast)
    (attack : slain)
    (test : divine → ¬ slain) : boast ∧ ¬ divine ∧ ¬ (boast → divine) := by
  grind

/-! Ezk.28.11 Ezk.28.12 Ezk.28.13 Ezk.28.14 Ezk.28.15 | tyre eden | How many stones are listed before gold in the lament over the king?
The king of Tyre is described amid the paradise indexed with Eden, with stones as a covering and the protective cherub on the mountain. Nine particular stones are listed before the separate reference to gold. The later discovery of iniquity marks a limit to the earlier perfection. -/
theorem covering (placed : Catalog.Entry → Catalog.Entry → Prop)
    (scene : placed Catalog.tyre Catalog.eden) :
    let gems := ["sardius","topaz","jasper","chrysolite","onyx","beryl","sapphire","carbuncle","emerald"]
  placed Catalog.tyre Catalog.eden ∧ gems.Nodup ∧ gems.length = 9 ∧ "gold" ∉ gems := by
  refine ⟨scene,?_⟩
  decide

/-! Ezk.28.15 Ezk.28.16 Ezk.28.17 Ezk.28.18 Ezk.28.19 |  | How can an earlier perfection coexist with the later loss of wisdom?
The limit is the discovery of wrong. Trade brings violence, beauty leads to pride, wisdom is lost and the figure is cast down and reduced to ashes before onlookers. Excellence over the earlier interval alone cannot ensure excellence at the later event. -/
theorem beauty (wise : Nat → Prop)
    (start discovery loss : Nat)
    (before : start < discovery)
    (after : discovery ≤ loss)
    (initial : ∀ t, start ≤ t → t < discovery → wise t)
    (later : ¬ wise loss) : ∃ a b, a < b ∧ wise a ∧ ¬ wise b := by
  exact ⟨start,loss,Nat.lt_of_lt_of_le before after,initial start (Nat.le_refl _) before,later⟩

/-! Ezk.28.20 Ezk.28.21 Ezk.28.22 Ezk.28.23 Ezk.28.24 Ezk.28.25 Ezk.28.26 | sidon israel gentile | Which two changes accompany secure residence in the concluding promise?
The word to Sidon concerns judgement and the end of a painful threat to Israel. Gathering in sight of the Gentiles and removal of surrounding threats lead to secure dwelling, houses and vineyards. Keeping both conditions avoids inferring safety from gathering alone. -/
theorem nearAndFar (judged : Catalog.Entry → Prop)
    (gathered : Talmud.Person → Catalog.Entry → Prop)
    (thorn secure builds plants : Talmud.Person → Prop)
    (sidon : judged Catalog.sidon)
    (relief : judged Catalog.sidon → ¬ thorn Catalog.israel)
    (returning : gathered Catalog.israel Catalog.gentile)
    (peace : gathered Catalog.israel Catalog.gentile → ¬ thorn Catalog.israel → secure Catalog.israel)
    (settle : secure Catalog.israel → builds Catalog.israel ∧ plants Catalog.israel) :
    ¬ thorn Catalog.israel ∧ builds Catalog.israel ∧ plants Catalog.israel := by
  grind

end Bible.EzekielTyre

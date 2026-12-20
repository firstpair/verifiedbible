import Bible.Catalog

namespace Bible.EzekielSisters

/-! Ezk.22.1 Ezk.22.2 Ezk.22.3 Ezk.22.4 Ezk.22.5 Ezk.22.6 | israel gentile | Whose display of strength is connected with the city’s approaching disgrace?
The command to judge the city joins shed blood and idolatry. The princes of Israel use their arms for bloodshed, and the reproach reaches the Gentiles near and far. One such use of strength suffices to refute a description of every prince’s strength as innocent. -/
theorem blood (prince : Talmud.Person → Nat → Prop)
    (sheds : Nat → Prop)
    (mock : Catalog.Entry → Prop)
    (people : ∃ p, prince Catalog.israel p)
    (violence : ∀ p, prince Catalog.israel p → sheds p)
    (publicShame : mock Catalog.gentile) :
    mock Catalog.gentile ∧ ¬ ∀ p, prince Catalog.israel p → ¬ sheds p := by
  grind

/-! Ezk.22.7 Ezk.22.8 Ezk.22.9 Ezk.22.10 Ezk.22.11 Ezk.22.12 Ezk.22.13 |  | Why would a defence against only the charge of taking bribes fall short?
The indictment ranges over mistreatment of relatives, strangers, orphans and widows, profanation, slander, sexual wrongs, blood money and financial gain. Covetousness and bloodshed draw the response. Even removing bribes from the indictment would leave both oppression and profanation independent grounds. -/
theorem charge (oppress profane bribes free : Prop)
    (wrongs : oppress ∧ profane)
    (defence : free → ¬ oppress ∧ ¬ profane ∧ ¬ bribes) : ¬ free ∧ ¬ (¬ bribes ∧ free) := by
  grind

/-! Ezk.22.13 Ezk.22.14 Ezk.22.15 Ezk.22.16 | gentile | What answer does the promised action give to the question about prevailing hands?
After the clapping of hands comes the question whether the city can withstand the coming days. If prevailing would prevent scattering, the announced scattering precludes that answer. The Gentiles are witnesses at the close. -/
theorem strength (prevail scattered : Prop)
    (visible : Catalog.Entry → Prop)
    (resistance : prevail → ¬ scattered)
    (sentence : scattered)
    (witness : scattered → visible Catalog.gentile) : ¬ prevail ∧ visible Catalog.gentile := by
  grind

/-! Ezk.22.17 Ezk.22.18 Ezk.22.19 Ezk.22.20 Ezk.22.21 Ezk.22.22 | israel jerusalem | Why do four metals in the dross list become five in the furnace comparison?
Israel is called the dross of silver and is gathered into Jerusalem for melting. Brass, tin, iron and lead are enumerated first. The later list adds silver at its head, preserving the order of the other metals. -/
theorem dross (gather : Talmud.Person → Catalog.Entry → Prop)
    (city : gather Catalog.israel Catalog.jerusalem) :
    let dross := ["brass","tin","iron","lead"]
  let melted := ["silver","brass","tin","iron","lead"]
  gather Catalog.israel Catalog.jerusalem ∧ melted.tail = dross ∧ melted.length = dross.length + 1 := by
  exact ⟨city,rfl,rfl⟩

/-! Ezk.22.23 Ezk.22.24 Ezk.22.25 Ezk.22.26 Ezk.22.27 Ezk.22.28 Ezk.22.29 |  | How many groups are charged in the description of a land without rain?
The land is unclean and receives no rain on the day of wrath. Prophets, priests, princes, prophets again, and the people are described. Counting the prophets once for predation and again for false assurances gives five accusations by group, involving four distinct groups. -/
theorem rain :
    let accusations := ["prophets","priests","princes","prophets","people"]
  accusations.length = 5 ∧ accusations.eraseDups.length = 4 ∧ accusations.count "prophets" = 2 := by
  decide

/-! Ezk.22.26 Ezk.22.30 Ezk.22.31 |  | What exactly is ruled out by finding no one to repair the hedge and stand in the gap?
Priests fail to distinguish holy and profane. The search for a defender of the land ends in judgement. Failure to find anyone satisfying the combined description rules out every repairer also standing in the breach, without denying the existence of someone capable of just one task. -/
theorem gap (repairs stands : Nat → Prop)
    (noneFound : ¬ ∃ p, repairs p ∧ stands p) : ∀ p, repairs p → ¬ stands p := by
  grind

/-! Ezk.23.1 Ezk.23.2 Ezk.23.3 Ezk.23.4 | oholah samaria oholibah jerusalem egypt | What do the two names tell the reader about the common origin and different cities of the sisters?
Two daughters of one mother have a common youth in Egypt. Oolla is assigned to Samaria and Ooliba to Jerusalem. With a single city per name those unequal cities force distinct named figures, while allowing a common place of youth. -/
theorem names (city youth : Talmud.Person → Catalog.Entry)
    (first : city Catalog.oholah = Catalog.samaria)
    (second : city Catalog.oholibah = Catalog.jerusalem)
    (origin : youth Catalog.oholah = Catalog.egypt ∧ youth Catalog.oholibah = Catalog.egypt) :
    youth Catalog.oholah = youth Catalog.oholibah ∧ city Catalog.oholah ≠ city Catalog.oholibah ∧ Catalog.oholah ≠ Catalog.oholibah := by
  rw [first,second,origin.1,origin.2]
  exact ⟨rfl,fun h => (by decide : Catalog.samaria.slug ≠ Catalog.jerusalem.slug) (congrArg Catalog.Entry.slug h),fun h => (by decide : Catalog.oholah.slug ≠ Catalog.oholibah.slug) (congrArg Talmud.Person.slug h)⟩

/-! Ezk.23.5 Ezk.23.6 Ezk.23.7 Ezk.23.8 Ezk.23.9 Ezk.23.10 | oholah assyria egypt | Does turning toward the Assyrians erase Oolla’s earlier attachment?
The description of the mounted Assyrians is followed by the continuing reference to Egypt. Those once sought receive power over Oolla and remove her children. The case shows that a later attachment need not exclude an earlier one and can coincide with exposure to the same power. -/
theorem assyria (seeks handedTo : Talmud.Person → Catalog.Entry → Prop)
    (ties : seeks Catalog.oholah Catalog.assyria ∧ seeks Catalog.oholah Catalog.egypt)
    (sentence : handedTo Catalog.oholah Catalog.assyria) :
    ∃ p, seeks p Catalog.egypt ∧ ∃ nation, seeks p nation ∧ handedTo p nation ∧ nation.slug ≠ Catalog.egypt.slug := by
  exact ⟨_,ties.2,_,ties.1,sentence,by decide⟩

/-! Ezk.23.11 Ezk.23.12 Ezk.23.13 Ezk.23.14 Ezk.23.15 Ezk.23.16 Ezk.23.17 Ezk.23.18 | oholibah assyria chaldea babylon | What steps separate seeing painted figures from the arrival of the Babylonians?
Ooliba has seen her sister’s fate and takes the same way with Assyria. Painted Chaldeans in Babylonian dress precede messengers to Chaldea, then the arrival and alienation of the Babylonians. The message is an intermediate action between sight and arrival. -/
theorem portraits (imitates : Talmud.Person → Catalog.Entry → Prop)
    (sees sends comes : Catalog.Entry → Nat)
    (way : imitates Catalog.oholibah Catalog.assyria)
    (orderOfEvents : sees Catalog.chaldea < sends Catalog.chaldea ∧ sends Catalog.chaldea < comes Catalog.babylon) :
    imitates Catalog.oholibah Catalog.assyria ∧ sees Catalog.chaldea + 2 ≤ comes Catalog.babylon := by
  grind

/-! Ezk.23.19 Ezk.23.20 Ezk.23.21 Ezk.23.22 Ezk.23.27 | oholibah egypt | What change is announced in the remembrance of Egypt?
The younger sister renews the conduct of her youth in Egypt. The former partners are raised against her and the attachment is to cease. The same figure can remember Egypt in the first scene and cease to do so later only if the two observations are distinguished. -/
theorem renewal (remembers : Talmud.Person → Catalog.Entry → Nat → Prop)
    (early late : Nat)
    (renewed : remembers Catalog.oholibah Catalog.egypt early)
    (ceased : ¬ remembers Catalog.oholibah Catalog.egypt late) : early ≠ late := by
  grind

/-! Ezk.23.22 Ezk.23.23 Ezk.23.24 | oholibah babylon chaldea shoa koa assyria | Why can the names Pekod, Shoa and Koa be found alongside a list of titles?
The army against Ooliba includes Babylon, Chaldea and Assyria. Hebrew and Russian give three intervening names where the Douay, Italian and Latin give ranks. Pekod shares the Babylon directory key. Keeping the surface name with each key preserves six named mentions under five unique keys. -/
theorem retinue (target : Talmud.Person → Prop)
    (oracle : target Catalog.oholibah) :
    let roster := [("Babylon",Catalog.babylon.slug),("Chaldea",Catalog.chaldea.slug),("Pekod",Catalog.babylon.slug),("Shoa",Catalog.shoa.slug),("Koa",Catalog.koa.slug),("Assyria",Catalog.assyria.slug)]
  target Catalog.oholibah ∧ (roster.map Prod.fst).eraseDups.length = 6 ∧ (roster.map Prod.snd).eraseDups.length = 5 := by
  refine ⟨oracle,?_⟩
  decide

/-! Ezk.23.23 Ezk.23.24 Ezk.23.25 Ezk.23.26 Ezk.23.27 Ezk.23.28 Ezk.23.29 Ezk.23.30 | babylon chaldea assyria | Does past alliance ensure present protection?
The armed company judges the city, strips away its ornaments and takes its labour. Those formerly sought are now hated. The earlier relationship with Babylon, Chaldea and Assyria offers a counterexample to any general guarantee of present protection by a former partner. -/
theorem allies (past hostile : Catalog.Entry → Prop)
    (ties : ∀ x ∈ [Catalog.babylon,Catalog.chaldea,Catalog.assyria], past x ∧ hostile x) :
    ¬ ∀ x, past x → ¬ hostile x := by
  have h := ties Catalog.babylon (by simp)
  exact fun defence => defence _ h.1 h.2

/-! Ezk.23.31 Ezk.23.32 Ezk.23.33 Ezk.23.34 Ezk.23.35 | samaria | What does finishing the sister’s cup add to being given it?
Following the sister’s way leads to receiving Samaria’s deep cup of grief and drinking to the dregs. The transfer fixes which cup is meant. Exhaustion of its contents is a second claim, and the two together identify the amount consumed. -/
theorem cup (capacity : Catalog.Entry → Nat)
    (drunk : Nat)
    (fits : drunk ≤ capacity Catalog.samaria)
    (dregs : capacity Catalog.samaria - drunk = 0) : drunk = capacity Catalog.samaria := by
  omega

/-! Ezk.23.36 Ezk.23.37 Ezk.23.38 Ezk.23.39 | oholah oholibah | Can a change of place separate the two charges by a day?
The charge against Oolla and Ooliba joins sacrifice of their children and entry into the sanctuary on the same day, together with profanation of the sabbaths. Entering a different place supplies no intervening day. -/
theorem sameDay (sacrifice entry : Talmud.Person → Nat)
    (same : ∀ p ∈ [Catalog.oholah,Catalog.oholibah], sacrifice p = entry p) :
    ∀ p ∈ [Catalog.oholah,Catalog.oholibah], ¬ ∃ day, sacrifice p < day ∧ day < entry p := by
  intro p hp
  rw [same p hp]
  omega

/-! Ezk.23.40 Ezk.23.41 Ezk.23.42 Ezk.23.43 Ezk.23.44 | oholah oholibah sheba-h7614g | Which facts concerning the visitors survive a change in the rendering of the desert crowd?
A messenger, washing, adornment and a prepared table precede the crowd with bracelets and crowns. The directory associates a Sabean reading with Sheba. The Douay describes people from the desert. The visitors coming to both named sisters can be recorded without requiring a unique ethnic identification. -/
theorem visitors (visits : Nat → Talmud.Person → Prop)
    (company : ∃ p, visits p Catalog.oholah ∧ visits p Catalog.oholibah) :
    ∃ origin : Nat → Option Talmud.Person, ∃ p, visits p Catalog.oholah ∧ visits p Catalog.oholibah ∧ origin p ≠ some Catalog.«sheba-h7614g» := by
  obtain ⟨p,h,k⟩ := company
  exact ⟨fun _ => none,p,h,k,by simp⟩

/-! Ezk.23.45 Ezk.23.46 Ezk.23.47 Ezk.23.48 Ezk.23.49 |  | Which later action would show that the intended lesson of the judgement had failed?
The verdict concerns adultery and bloodshed. The assembly inflicts punishment and burns the houses. The stated purpose extends to others learning to refrain. Any instance of imitation among those addressed would refute universal success of that particular lesson. -/
theorem lesson (addressed learns imitates : Nat → Prop)
    (lesson : ∀ p, learns p → ¬ imitates p)
    (counter : ∃ p, addressed p ∧ imitates p) : ¬ ∀ p, addressed p → learns p := by
  grind

/-! Ezk.24.1 Ezk.24.2 2Ki.25.1 | babylon jerusalem | Do the written day and the siege report agree on all three calendar fields?
The prophet must write down the date on which the king of Babylon sets himself against Jerusalem. The siege notice in Kings gives the ninth year, tenth month and tenth day. Agreement of the two numerical triples is independent of converting either one to a modern calendar. -/
theorem siegeDate (date : Catalog.Entry → Catalog.Entry → Nat × Nat × Nat)
    (record : date Catalog.babylon Catalog.jerusalem = (9,10,10)) :
    let kings := (9,10,10)
  date Catalog.babylon Catalog.jerusalem = kings ∧ (date Catalog.babylon Catalog.jerusalem).2.1 = (date Catalog.babylon Catalog.jerusalem).2.2 := by
  rw [record]
  exact ⟨rfl,rfl⟩

/-! Ezk.24.3 Ezk.24.4 Ezk.24.5 Ezk.24.6 Ezk.24.9 Ezk.24.10 Ezk.24.11 Ezk.24.12 |  | Is consuming the contents of the pot the same as cleansing its metal?
Water, meat and bones go into the pot. The pieces come out, the contents are consumed and the empty brass is put on coals. Yet rust remains. Empty and heated can both hold while clean fails. -/
theorem pot (empty hot rust clean : Prop)
    (scene : empty ∧ hot ∧ rust)
    (cleansed : clean → ¬ rust) : ¬ (empty ∧ hot → clean) := by
  grind

/-! Ezk.24.7 Ezk.24.8 Ezk.24.12 Ezk.24.13 Ezk.24.14 |  | What links the blood on rock with the rust left by the fire?
Blood is left visible on the smooth rock, beyond the covering dust. Even fire fails to remove the rust. If complete concealment would require covering the blood and complete cleansing would require removing the rust, neither defence succeeds before judgement. -/
theorem exposed (bloodCovered rustGone hidden clean : Prop)
    (rock : ¬ bloodCovered)
    (metal : ¬ rustGone)
    (cover : hidden → bloodCovered)
    (wash : clean → rustGone) : ¬ (hidden ∨ clean) := by
  grind

/-! Ezk.24.15 Ezk.24.16 Ezk.24.17 Ezk.24.18 Ezk.24.19 | a-wife-of-ezekiel | Why are two mornings required in the account of the prophet’s wife?
The prohibition on tears and ordinary outward mourning accompanies a death that evening. The prophet speaks to the people in the morning and performs the commanded sign in the morning after her death. The people then seek its meaning. On a timeline with evenings between successive mornings, one morning cannot serve both acts. -/
theorem evening (speaks obeys : Nat)
    (death : Talmud.Person → Nat)
    (prior : speaks < death Catalog.«a-wife-of-ezekiel»)
    (afterward : death Catalog.«a-wife-of-ezekiel» < obeys) :
    speaks ≠ obeys ∧ speaks + 2 ≤ obeys := by
  omega

/-! Ezk.24.17 Ezk.24.20 Ezk.24.21 Ezk.24.22 Ezk.24.23 Ezk.24.24 | ezekiel israel | Which visible actions are copied when Ezechiel becomes a sign for Israel?
The interpretation joins the loss of sanctuary and children to the earlier mourning instructions. A covered head, shod feet, uncovered face and abstention from mourners’ food occur on both sides. The retained sighing distinguishes prescribed conduct from freedom from grief. -/
theorem mourning (actions : Talmud.Person → List Bool)
    (sign : actions Catalog.ezekiel = [true,true,false,false])
    (copy : actions Catalog.israel = actions Catalog.ezekiel) :
    actions Catalog.israel = [true,true,false,false] ∧ (actions Catalog.israel).count true = 2 := by
  rw [copy,sign]
  decide

/-! Ezk.24.25 Ezk.24.26 Ezk.24.27 Ezk.3.26 Ezk.3.27 |  | Which encounter supplies a definite end to the silence foreseen earlier?
The earlier word provides for speech at divine prompting. Loss of the people’s strength and delight is followed by a fugitive’s report. The promise of speech on that very occasion supplies an actual counterexample to continued silence if a messenger arrives. -/
theorem escape (arrives speaks : Nat → Prop)
    (message : ∃ day, arrives day)
    (opened : ∀ day, arrives day → speaks day) :
    ∃ day, arrives day ∧ ¬ (∀ t, day ≤ t → ¬ speaks t) := by
  obtain ⟨d,h⟩ := message
  exact ⟨d,h,fun mute => mute d (Nat.le_refl d) (opened d h)⟩

/-! Ezk.25.1 Ezk.25.2 Ezk.25.3 Ezk.25.4 Ezk.25.5 Ezk.25.6 Ezk.25.7 | ammon israel judah east rabbah | Who benefits from the fruit and milk after Ammon rejoices at the losses of its neighbours?
Gloating over Israel and Juda is followed by people of the east enjoying the produce. The oracle assigns the city of Rabbath to camels and the land of Ammon to flocks. -/
theorem ammon (mocks : Catalog.Entry → Talmud.Person → Prop)
    (enjoys : Catalog.Entry → Catalog.Entry → Prop)
    (rest : Catalog.Entry → String)
    (disdain : mocks Catalog.ammon Catalog.israel ∧ mocks Catalog.ammon Catalog.judah)
    (fruit : enjoys Catalog.east Catalog.ammon)
    (city : rest Catalog.rabbah = "camels")
    (country : rest Catalog.ammon = "flocks") :
    rest Catalog.rabbah ≠ rest Catalog.ammon ∧ ∃ p, mocks Catalog.ammon Catalog.israel ∧ mocks Catalog.ammon Catalog.judah ∧ enjoys p Catalog.ammon ∧ p ≠ Catalog.ammon := by
  rw [city,country]
  exact ⟨by decide,_,disdain.1,disdain.2,fruit,by decide⟩

/-! Ezk.25.8 Ezk.25.9 Ezk.25.10 Ezk.25.11 | moab judah seir beth-jeshimoth baal-meon kiriathaim ammon east | Which three cities belong to the exposed flank in the oracle concerning Moab?
Moab and Seir speak of Juda as like the other nations. Three cities mark the opening of Moab’s flank. Ammon and the people of the east enter the description of the transfer. Neither belongs among those three city names. -/
theorem cities (says : Catalog.Entry → Talmud.Person → Prop)
    (claim : says Catalog.moab Catalog.judah ∧ says Catalog.seir Catalog.judah) :
    let cities := [Catalog.«beth-jeshimoth».slug,Catalog.«baal-meon».slug,Catalog.kiriathaim.slug]
  says Catalog.moab Catalog.judah ∧ says Catalog.seir Catalog.judah ∧ cities.Nodup ∧ cities.length = 3 ∧ Catalog.ammon.slug ∉ cities ∧ Catalog.east.slug ∉ cities := by
  refine ⟨claim.1,claim.2,?_⟩
  decide

/-! Ezk.25.12 Ezk.25.13 Ezk.25.14 | edom judah israel teman-h8487h dedan | How are the parties to the two acts of vengeance distinguished?
Edom’s vengeance against Juda precedes vengeance upon Edom by the hand of Israel. The extent includes the south, indexed with Teman, and Dedan. In the ordered pairs of agent and object it is Edom that changes from first to second position. -/
theorem edom :
    let first := (Catalog.edom.slug,Catalog.judah.slug)
  let reply := (Catalog.israel.slug,Catalog.edom.slug)
  let border := [Catalog.«teman-h8487h».slug,Catalog.dedan.slug]
  first.1 = reply.2 ∧ first.2 ≠ reply.1 ∧ first.1 ∉ border ∧ border.Nodup := by
  decide

/-! Ezk.25.15 Ezk.25.16 Ezk.25.17 | philistia | What would a surviving coastal remnant imply about fulfilment of the oracle?
The answer to the Philistines’ long enmity extends to the remnant of the sea coast. On a reading requiring the loss of all such survivors, finding one surviving member of that coastal group would be sufficient to deny completion of that clause. -/
theorem seaCoast (coast survives : Catalog.Entry → Nat → Prop)
    (fulfilled : Prop)
    (extent : fulfilled → ∀ p, coast Catalog.philistia p → ¬ survives Catalog.philistia p) :
    (∃ p, coast Catalog.philistia p ∧ survives Catalog.philistia p) → ¬ fulfilled := by
  grind

end Bible.EzekielSisters

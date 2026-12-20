import Bible.Catalog

namespace Bible.TwoChroniclesCaptivity

-- The last kings: (king, age at accession, reign as given) (33:1–36:11).
def lastKings : List (String × Nat × String) :=
  [("Manasses", 12, "55 years"), ("Amon", 22, "2 years"), ("Josias", 8, "31 years"), ("Joachaz", 23, "3 months"),
   ("Joakim", 25, "11 years"), ("Joachin", 8, "3 months and 10 days"), ("Sedecias", 21, "11 years")]

/-! 2Ch.30.1 2Ch.30.2 2Ch.30.3 2Ch.30.4 2Ch.30.5 | hezekiah israel judah ephraim manasseh beersheba dan passover jerusalem | Why was the Pasch kept in the second month?
Ezechias sends to Israel and Juda and writes to Ephraim and Manasses. The people have yet to assemble and too few priests are ready. The invitation extends from Bersabee to Dan for the second month in Jerusalem. -/
theorem secondMonth (sends letters : Talmud.Person → List Talmud.Person)
    (span : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (assembly : Catalog.Entry → Catalog.Entry × Nat)
    (ready gathered first : Prop)
    (a : sends Catalog.hezekiah = [Catalog.israel,Catalog.judah] ∧ letters Catalog.hezekiah = [Catalog.ephraim,Catalog.manasseh])
    (b : span Catalog.israel = (Catalog.beersheba,Catalog.dan) ∧ assembly Catalog.passover = (Catalog.jerusalem,2))
    (c : ¬ ready ∧ ¬ gathered)
    (d : first → ready ∧ gathered) :
    (sends Catalog.hezekiah ++ letters Catalog.hezekiah).Nodup ∧
    (assembly Catalog.passover).1 ∉ [(span Catalog.israel).1,(span Catalog.israel).2] ∧
    (assembly Catalog.passover).2 = 1+1 ∧ ¬ first := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,by decide,rfl,fun h => c.1 (d h).1⟩

/-! 2Ch.30.6 2Ch.30.7 2Ch.30.8 2Ch.30.9 | israel judah abraham isaac assyria | What did the letters promise?
The appeal invokes Abraham, Isaac and Israel and addresses Israel and Juda. Turning back carries a conditional promise of mercy for the captives and their return. The remnant is described in relation to Assyria. -/
theorem turnAgain (address fathers : List Talmud.Person)
    (escape : Talmud.Person → Catalog.Entry)
    (turn mercy returnHome : Prop)
    (a : address = [Catalog.israel,Catalog.judah] ∧ fathers = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (b : escape Catalog.israel = Catalog.assyria)
    (c : turn → mercy ∧ returnHome) :
    address.filter (· ∈ fathers) = [Catalog.israel] ∧ escape Catalog.israel = Catalog.assyria ∧
    ((¬ mercy ∨ ¬ returnHome) → ¬ turn) := by
  rw [a.1,a.2,b]
  exact ⟨by decide,rfl,fun n h => n.elim (· (c h).1) (· (c h).2)⟩

/-! 2Ch.30.10 2Ch.30.11 2Ch.30.12 | ephraim manasseh zebulun asher jerusalem judah | How were the posts received?
Messengers pass through Ephraim, Manasses and Zabulon. Some men of Aser, Manasses and Zabulon respond. Two names are common to the itineraries. The unified response of Juda is separately described. -/
theorem someCame (route came : List Talmud.Person)
    (toCity : Talmud.Person → Catalog.Entry)
    (united : Talmud.Person → Prop)
    (a : route = [Catalog.ephraim,Catalog.manasseh,Catalog.zebulun] ∧ came = [Catalog.asher,Catalog.manasseh,Catalog.zebulun])
    (b : ∀ p ∈ came, toCity p = Catalog.jerusalem)
    (c : united Catalog.judah) :
    route.filter (· ∈ came) = [Catalog.manasseh,Catalog.zebulun] ∧
    (∃ p ∉ route, toCity p = Catalog.jerusalem) ∧ united Catalog.judah := by
  rw [a.1,a.2]
  exact ⟨by decide,⟨Catalog.asher,by decide,b _ (by rw [a.2]; decide)⟩,c⟩

/-! 2Ch.30.13 2Ch.30.14 2Ch.30.15 2Ch.30.16 2Ch.30.17 | jerusalem kidron passover moses levi | Who prepared the Passover for those who were not yet sanctified?
The discarded altars go out of Jerusalem to the torrent Cedron. On day fourteen of the second month the Levites act for those unable to prepare in time. Moses is named for the written order. -/
theorem levites (removed : Catalog.Entry → Catalog.Entry)
    (date : Catalog.Entry → Nat × Nat)
    (order : Catalog.Entry → Talmud.Person)
    (ready : Talmud.Person → Prop)
    (acts : Talmud.Person → Talmud.Person → Prop)
    (a : removed Catalog.jerusalem = Catalog.kidron ∧ date Catalog.passover = (2,14))
    (b : order Catalog.passover = Catalog.moses ∧ ∀ p, ¬ ready p → acts Catalog.levi p) :
    removed Catalog.jerusalem ≠ Catalog.jerusalem ∧ date Catalog.passover = (2,14) ∧ order Catalog.passover ≠ Catalog.levi ∧
    ¬ ∃ p, ¬ ready p ∧ ¬ acts Catalog.levi p := by
  rw [a.1,a.2,b.1]
  refine ⟨by decide,rfl,by decide,?_⟩
  rintro ⟨p,n,k⟩
  exact k (b.2 _ n)

/-! 2Ch.30.18 2Ch.30.19 2Ch.30.20 | passover ephraim manasseh issachar zebulun hezekiah | What did Ezechias pray for those who ate unclean?
Ezechias intercedes for worshippers from four named tribes who ate without the prescribed preparation. His plea concerns those seeking with the whole heart. The report that he was heard is separate from the question of their ritual preparation. -/
theorem wholeHeart (groups : Catalog.Entry → List Talmud.Person)
    (heard : Talmud.Person → Prop)
    (eats pure seeks mercy : Talmud.Person → Prop)
    (a : groups Catalog.passover = [Catalog.ephraim,Catalog.manasseh,Catalog.issachar,Catalog.zebulun])
    (b : ∃ p, eats p ∧ ¬ pure p)
    (c : heard Catalog.hezekiah ∧ (heard Catalog.hezekiah → ∀ p, seeks p → mercy p)) :
    (groups Catalog.passover).length = 4 ∧ ¬ (∀ p, eats p → pure p) ∧ ∀ p, seeks p → mercy p := by
  rw [a]
  obtain ⟨p,h,k⟩ := b
  exact ⟨rfl,fun all => k (all _ h),c.2 c.1⟩

/-! 2Ch.30.21 2Ch.30.22 2Ch.30.23 2Ch.30.24 2Ch.30.25 2Ch.30.26 2Ch.30.27 | judah hezekiah levi israel solomon david jerusalem | How long was the feast kept?
The assembly keeps seven days and adds seven more. The royal and princely gifts together give 2,000 bullocks and 17,000 sheep. The comparison with Solomon concerns joy in Jerusalem. -/
theorem feast (king father : Talmud.Person → Talmud.Person)
    (leads : Talmud.Person → Talmud.Person → Prop)
    (feast : Catalog.Entry → List Nat)
    (gifts : Talmud.Person → Nat × Nat)
    (princes : Nat × Nat)
    (a : king Catalog.judah = Catalog.hezekiah ∧ leads Catalog.hezekiah Catalog.levi)
    (b : king Catalog.israel = Catalog.solomon ∧ father Catalog.solomon = Catalog.david)
    (c : feast Catalog.jerusalem = [7,7])
    (d : gifts Catalog.hezekiah = (1000,7000) ∧ princes = (1000,10000)) :
    let royal := gifts (king Catalog.judah)
    leads (king Catalog.judah) Catalog.levi ∧ father (king Catalog.israel) = Catalog.david ∧ (feast Catalog.jerusalem).sum = 14 ∧
    royal.1 + princes.1 = 2000 ∧ royal.2 + princes.2 = 17000 := by
  dsimp only
  rw [a.1,b.1,b.2,c,d.1,d.2]
  exact ⟨a.2,rfl,rfl,rfl,rfl⟩

/-! 2Ch.31.1 2Ch.31.2 2Ch.31.3 2Ch.31.4 | israel asherah judah benjamin ephraim manasseh sabbath moses hezekiah jerusalem levi | What was the king’s part?
The removal of groves ranges over four territories. Ezechias provides the regular offerings, including the sabbath provision in the law of Moses. Jerusalem is asked to support the priests and Levites so that they can attend to that law. -/
theorem kingsPart (cleared : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (order provides : Catalog.Entry → Talmud.Person)
    (supports : Catalog.Entry → Talmud.Person → Prop)
    (attends : Talmud.Person → Talmud.Person → Prop)
    (a : cleared Catalog.israel Catalog.asherah = [Catalog.judah,Catalog.benjamin,Catalog.ephraim,Catalog.manasseh])
    (b : order Catalog.sabbath = Catalog.moses ∧ provides Catalog.sabbath = Catalog.hezekiah)
    (c : supports Catalog.jerusalem Catalog.levi)
    (d : supports Catalog.jerusalem Catalog.levi → attends Catalog.levi Catalog.moses) :
    (cleared Catalog.israel Catalog.asherah).length = 4 ∧ (cleared Catalog.israel Catalog.asherah).Nodup ∧
    order Catalog.sabbath ≠ provides Catalog.sabbath ∧ attends Catalog.levi (order Catalog.sabbath) := by
  rw [a,b.1,b.2]
  exact ⟨rfl,by decide,by decide,d c⟩

/-! 2Ch.31.5 2Ch.31.6 2Ch.31.7 2Ch.31.8 2Ch.31.9 2Ch.31.10 | israel judah hezekiah levi azariah-h5838p zadok | How long were the heaps gathered?
Israel and Juda bring offerings. The heap building begins in month three and ends in month seven. The labels differ by four and include five months when both endpoints are counted. Azarias of the line of Sadoc reports a surplus. -/
theorem heaps (brought : List Talmud.Person)
    (asks : Talmud.Person → Talmud.Person)
    (answer line : Talmud.Person → Talmud.Person)
    (first last surplus : Nat)
    (a : brought = [Catalog.israel,Catalog.judah] ∧ asks Catalog.hezekiah = Catalog.levi)
    (b : answer Catalog.hezekiah = Catalog.«azariah-h5838p» ∧ line Catalog.«azariah-h5838p» = Catalog.zadok)
    (c : first = 3 ∧ last = 7 ∧ 0 < surplus) :
    asks Catalog.hezekiah ∉ brought ∧ line (answer Catalog.hezekiah) = Catalog.zadok ∧
    last - first = 4 ∧ last - first + 1 = 5 ∧ surplus ≠ 0 := by
  rw [a.1,a.2,b.1,b.2,c.1,c.2.1]
  exact ⟨by decide,rfl,rfl,rfl,Nat.ne_of_gt c.2.2⟩

/-! 2Ch.31.11 2Ch.31.12 2Ch.31.13 2Ch.31.14 2Ch.31.15 | levi conaniah shimei-h8096q father-of-conaniah jehiel-h3171l azaziah-h5812i nahath-h5184h asahel-h6214i jerimoth-h3406o jozabad-h3107k eliel-h0447n ismachiah mahath-h4287h benaiah-h1141m hezekiah azariah-h5838p kore-h6981h imnah eden-h5731g miniamin jeshua-h3442h shemaiah-h8098l amariah-h0568k shecaniah-h7935i | Who was over the storehouses?
The two brothers head the stores. Their shared father is an unnamed relation supplied by the index. Ten overseers follow and six serve under Core. The Azarias among the ten and the high priest of that name are distinguished in Hebrew. -/
theorem stewards (heads assistants distribution : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (command : Talmud.Person → Talmud.Person)
    (a : heads Catalog.levi = [Catalog.conaniah,Catalog.«shimei-h8096q»])
    (b : father Catalog.conaniah = Catalog.«father-of-conaniah» ∧ father Catalog.«shimei-h8096q» = Catalog.«father-of-conaniah»)
    (c : assistants Catalog.conaniah = [Catalog.«jehiel-h3171l»,Catalog.«azaziah-h5812i»,Catalog.«nahath-h5184h»,
       Catalog.«asahel-h6214i»,Catalog.«jerimoth-h3406o»,Catalog.«jozabad-h3107k»,
       Catalog.«eliel-h0447n»,Catalog.ismachiah,Catalog.«mahath-h4287h»,Catalog.«benaiah-h1141m»])
    (d : command Catalog.hezekiah = Catalog.«azariah-h5838p» ∧ father Catalog.«kore-h6981h» = Catalog.imnah)
    (e : distribution Catalog.«kore-h6981h» = [Catalog.«eden-h5731g»,Catalog.miniamin,Catalog.«jeshua-h3442h»,Catalog.«shemaiah-h8098l»,
       Catalog.«amariah-h0568k»,Catalog.«shecaniah-h7935i»]) :
    let staff := assistants Catalog.conaniah
    (heads Catalog.levi).length = 2 ∧ father Catalog.conaniah = father Catalog.«shimei-h8096q» ∧ staff.length = 10 ∧
    staff[1]? ≠ some (command Catalog.hezekiah) ∧ (distribution Catalog.«kore-h6981h»).length = 6 ∧
    father Catalog.«kore-h6981h» ∉ distribution Catalog.«kore-h6981h» ∧
    (heads Catalog.levi ++ staff ++ distribution Catalog.«kore-h6981h»).Nodup := by
  rw [a,b.1,b.2,c,d.1,d.2,e]
  decide

/-! 2Ch.31.16 2Ch.31.17 2Ch.31.18 2Ch.31.19 2Ch.31.20 2Ch.31.21 | levi aaron hezekiah judah | Why did Ezechias prosper?
The account distinguishes provision for the family register from the twenty-year threshold for Levitical service. It describes Ezechias’s conduct throughout Juda and his wholehearted service. -/
theorem prospered (age : Talmud.Person → Nat)
    (familyMinimum : Nat)
    (receives : Talmud.Person → Prop)
    (acts : Talmud.Person → Talmud.Person → Prop)
    (whole prospers : Talmud.Person → Prop)
    (a : age Catalog.levi = 20 ∧ familyMinimum = 3 ∧ receives Catalog.aaron)
    (b : acts Catalog.hezekiah Catalog.judah ∧ whole Catalog.hezekiah)
    (c : whole Catalog.hezekiah → prospers Catalog.hezekiah) :
    age Catalog.levi - familyMinimum = 17 ∧ receives Catalog.aaron ∧ (∃ n, familyMinimum ≤ n ∧ n < age Catalog.levi) ∧
    acts Catalog.hezekiah Catalog.judah ∧ prospers Catalog.hezekiah := by
  rw [a.1,a.2.1]
  exact ⟨rfl,a.2.2,⟨3,by decide⟩,b.1,c b.2⟩

/-! 2Ch.32.1 2Ch.32.2 2Ch.32.3 2Ch.32.4 2Ch.32.5 | assyria sennacherib judah jerusalem hezekiah david millo | How did Ezechias meet Sennacherib?
Sennacherib’s advance on Jerusalem prompts Ezechias to stop the outside springs and brook and repair Mello in David’s city. If all outside sources on that route are stopped and usable water requires an open one, none of those sources supplies the invader. -/
theorem springs (king : Catalog.Entry → Talmud.Person)
    (advance : Talmud.Person → Talmud.Person → Catalog.Entry)
    (repaired : Talmud.Person → Talmud.Person → Catalog.Entry)
    (outside : Catalog.Entry → List Nat)
    (stopped : Nat → Prop)
    (supplies : Nat → Talmud.Person → Prop)
    (a : king Catalog.assyria = Catalog.sennacherib ∧ advance Catalog.sennacherib Catalog.judah = Catalog.jerusalem)
    (b : repaired Catalog.hezekiah Catalog.david = Catalog.millo)
    (c : ∀ spring ∈ outside Catalog.jerusalem, stopped spring)
    (d : ∀ spring, supplies spring Catalog.sennacherib → ¬ stopped spring) :
    repaired Catalog.hezekiah Catalog.david = Catalog.millo ∧
    ¬ ∃ source ∈ outside (advance (king Catalog.assyria) Catalog.judah), supplies source (king Catalog.assyria) := by
  rw [a.1,a.2]
  refine ⟨b,?_⟩
  rintro ⟨s,h,k⟩
  exact d _ k (c _ h)

/-! 2Ch.32.6 2Ch.32.7 2Ch.32.8 | judah hezekiah assyria | What was with Sennacherib?
The speech distinguishes the human strength of Assyria from the help claimed for Juda. The comparison serves to encourage the people. It supplies no troop count. -/
theorem armOfFlesh (king : Talmud.Person → Talmud.Person)
    (withThem : Catalog.Entry → String)
    (withUs : Talmud.Person → String)
    (encourages : Talmud.Person → Talmud.Person → Prop)
    (a : king Catalog.judah = Catalog.hezekiah ∧ encourages Catalog.hezekiah Catalog.judah)
    (b : withThem Catalog.assyria = "arm of flesh" ∧ withUs Catalog.judah = "the Lord our God") :
    encourages (king Catalog.judah) Catalog.judah ∧ withThem Catalog.assyria ≠ withUs Catalog.judah := by
  rw [a.1,b.1,b.2]
  exact ⟨a.2,by decide⟩

/-! 2Ch.32.9 2Ch.32.10 2Ch.32.11 2Ch.32.12 2Ch.32.13 2Ch.32.14 2Ch.32.15 | assyria sennacherib judah hezekiah lachish jerusalem | What did Sennacherib’s servants ask?
The Assyrian king sends his challenge from Lachis to Ezechias and the people at Jerusalem. Failure to deliver the other nations by itself cannot exclude deliverance here. That inference needs a premise including this city in the earlier cases. -/
theorem trust (ruler : Catalog.Entry → Talmud.Person)
    (king : Talmud.Person → Talmud.Person)
    (besieges : Talmud.Person → Catalog.Entry)
    (sent : Talmud.Person → Talmud.Person → Catalog.Entry)
    (earlier : Catalog.Entry → Prop)
    (delivered : Catalog.Entry → Prop)
    (a : ruler Catalog.assyria = Catalog.sennacherib ∧ king Catalog.judah = Catalog.hezekiah)
    (b : besieges Catalog.sennacherib = Catalog.lachish ∧ sent Catalog.sennacherib Catalog.hezekiah = Catalog.jerusalem)
    (c : ∀ p, earlier p → ¬ delivered p) :
    besieges (ruler Catalog.assyria) ≠ sent (ruler Catalog.assyria) (king Catalog.judah) ∧
    (delivered Catalog.jerusalem → ¬ earlier Catalog.jerusalem) ∧
    ¬ (∀ before saved : Catalog.Entry → Prop, (∀ x, before x → ¬ saved x) → ¬ saved Catalog.jerusalem) := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,fun h p => c _ p h,fun all => all (fun _ => False) (fun _ => True)
      (fun _ f => f.elim) trivial⟩

/-! 2Ch.32.16 2Ch.32.17 2Ch.32.18 2Ch.32.19 | hezekiah israel jerusalem hebrew | How did they speak of the God of Jerusalem?
The letters concern the God of Israel and the challenge to Ezechias. The shouted words are in the Jews’ language for those on Jerusalem’s wall. The intention to frighten the hearers is distinct from achieving it. -/
theorem blasphemy (letters : Talmud.Person → Talmud.Person)
    (language : Catalog.Entry → Catalog.Entry)
    (aimed : Catalog.Entry → Prop)
    (a : letters Catalog.hezekiah = Catalog.israel ∧ language Catalog.jerusalem = Catalog.hebrew)
    (b : aimed Catalog.jerusalem) :
    letters Catalog.hezekiah = Catalog.israel ∧ (∃ city, language city = Catalog.hebrew ∧ aimed city) ∧
    ¬ (∀ success : Catalog.Entry → Prop, aimed Catalog.jerusalem → success Catalog.jerusalem) := by
  exact ⟨a.1,⟨_,a.2,b⟩,fun f => f (fun _ => False) b⟩

/-! 2Ch.32.20 2Ch.32.21 2Ch.32.22 2Ch.32.23 | assyria sennacherib judah hezekiah isaiah amoz jerusalem | How did Sennacherib return?
Ezechias and Isaias son of Amos pray. The king of Assyria returns in disgrace and the king of Juda and inhabitants of Jerusalem are delivered. The king who returns in disgrace is distinct from the king who is delivered. -/
theorem shame (ruler : Catalog.Entry → Talmud.Person)
    (king father : Talmud.Person → Talmud.Person)
    (prays returned : Talmud.Person → Prop)
    (delivered : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (a : ruler Catalog.assyria = Catalog.sennacherib ∧ king Catalog.judah = Catalog.hezekiah)
    (b : father Catalog.isaiah = Catalog.amoz ∧ prays Catalog.hezekiah ∧ prays Catalog.isaiah)
    (c : returned Catalog.sennacherib ∧ delivered Catalog.hezekiah Catalog.jerusalem Catalog.sennacherib) :
    (∃ p, father p = Catalog.amoz ∧ prays p ∧ prays (king Catalog.judah)) ∧
    ruler Catalog.assyria ≠ king Catalog.judah ∧ returned (ruler Catalog.assyria) ∧ delivered (king Catalog.judah) Catalog.jerusalem (ruler Catalog.assyria) := by
  rw [a.1,a.2]
  exact ⟨⟨_,b.1,b.2.2,b.2.1⟩,by decide,c⟩

/-! 2Ch.32.24 2Ch.32.25 2Ch.32.26 | hezekiah jerusalem judah | Why did wrath come upon Ezechias?
Ezechias receives a sign, then his heart is lifted up. Both the king and Jerusalem humble themselves. The wrath directed against Juda does not come in his days. The claim has a time limit. -/
theorem lifted (pride humility : Talmud.Person → Nat)
    (humbled : Catalog.Entry → Prop)
    (angry : Talmud.Person → Prop)
    (days : Talmud.Person → Nat)
    (falls : Talmud.Person → Nat → Prop)
    (a : pride Catalog.hezekiah < humility Catalog.hezekiah ∧ humbled Catalog.jerusalem ∧ angry Catalog.judah)
    (b : humbled Catalog.jerusalem → ∀ t < days Catalog.hezekiah, ¬ falls Catalog.judah t) :
    pride Catalog.hezekiah ≠ humility Catalog.hezekiah ∧ angry Catalog.judah ∧
    ∀ t, falls Catalog.judah t → days Catalog.hezekiah ≤ t := by
  exact ⟨Nat.ne_of_lt a.1,a.2.2,fun t h => Nat.le_of_not_gt (fun e => b a.2.1 t e h)⟩

/-! 2Ch.32.27 2Ch.32.28 2Ch.32.29 2Ch.32.30 2Ch.32.31 | hezekiah gihon-spring david babylon | Where did Ezechias turn the waters of Gihon?
The upper source is stopped and the water directed below toward the west of David’s city. These statements distinguish the old outlet from the new course. Babylon is the origin of the separate embassy. -/
theorem gihon (upperStopped : Talmud.Person → Catalog.Entry → Prop)
    (routed : Talmud.Person → Catalog.Entry → Talmud.Person → String)
    (embassy : Talmud.Person → Catalog.Entry)
    (a : upperStopped Catalog.hezekiah Catalog.«gihon-spring»)
    (b : routed Catalog.hezekiah Catalog.«gihon-spring» Catalog.david = "west")
    (c : embassy Catalog.hezekiah = Catalog.babylon) :
    ∃ p source, upperStopped p source ∧ routed p source Catalog.david = "west" ∧
    embassy p ≠ source ∧ ¬ (upperStopped p source → routed p source Catalog.david = "none") := by
  refine ⟨_,_,a,b,?_,?_⟩
  · rw [c]; decide
  · rw [b]; intro h; exact (by decide : ("west" : String) ≠ "none") (h a)

/-! 2Ch.32.32 2Ch.32.33 | hezekiah judah israel isaiah amoz david manasseh-h4519h jerusalem | Where was Ezechias buried?
The book of the kings of Juda and Israel appears in all five texts. Latin, Italian, Hebrew and Russian also mention the vision of Isaias son of Amos. Ezechias is buried above the tombs of David’s sons and Manasses succeeds him. -/
theorem above (books : Talmud.Person → List Talmud.Person)
    (vision father above successor : Talmud.Person → Talmud.Person)
    (mourned : Talmud.Person → Catalog.Entry)
    (a : books Catalog.hezekiah = [Catalog.judah,Catalog.israel])
    (b : vision Catalog.hezekiah = Catalog.isaiah ∧ father Catalog.isaiah = Catalog.amoz)
    (c : above Catalog.hezekiah = Catalog.david ∧ successor Catalog.hezekiah = Catalog.«manasseh-h4519h» ∧ mourned Catalog.judah = Catalog.jerusalem) :
    father (vision Catalog.hezekiah) = Catalog.amoz ∧ Catalog.judah ∈ books Catalog.hezekiah ∧ Catalog.israel ∈ books Catalog.hezekiah ∧
    [above Catalog.hezekiah,Catalog.hezekiah,successor Catalog.hezekiah].Nodup ∧ mourned Catalog.judah = Catalog.jerusalem := by
  rw [a,b.1,b.2,c.1,c.2.1,c.2.2]
  decide

/-! 2Ch.33.1 2Ch.33.2 2Ch.33.3 2Ch.33.4 2Ch.33.5 2Ch.33.6 2Ch.33.7 2Ch.33.8 2Ch.33.9 | manasseh-h4519h hezekiah baal asherah topheth jerusalem david solomon israel moses judah | What did Manasses do?
Manasses rebuilds what Ezechias removed. The acts at the high places and in the valley of Benennom are distinguished from the promise concerning Jerusalem given to David and Solomon. The law is named with Moses. -/
theorem manasses (father : Talmud.Person → Talmud.Person)
    (worship : Talmud.Person → List Catalog.Entry)
    (valley : Talmud.Person → Catalog.Entry)
    (promise : Catalog.Entry → List Talmud.Person)
    (law : Talmud.Person → Talmud.Person)
    (misled : Talmud.Person → Talmud.Person)
    (years : Talmud.Person → Nat × String)
    (a : father Catalog.«manasseh-h4519h» = Catalog.hezekiah ∧ years Catalog.«manasseh-h4519h» = (12,"55 years"))
    (b : worship Catalog.«manasseh-h4519h» = [Catalog.baal,Catalog.asherah] ∧ valley Catalog.«manasseh-h4519h» = Catalog.topheth)
    (c : promise Catalog.jerusalem = [Catalog.david,Catalog.solomon] ∧ law Catalog.israel = Catalog.moses ∧ misled Catalog.judah = Catalog.«manasseh-h4519h») :
    let k := misled Catalog.judah
    lastKings.head? = some ("Manasses",years k) ∧ valley k ∉ worship k ∧
    (promise Catalog.jerusalem ++ [law Catalog.israel,father k,k]).Nodup := by
  dsimp only
  rw [c.2.2,c.1,c.2.1,a.1,a.2,b.1,b.2]
  decide

/-! 2Ch.33.10 2Ch.33.11 2Ch.33.12 2Ch.33.13 | assyria manasseh-h4519h babylon jerusalem | How was Manasses restored?
The Assyrian captains take Manasses bound to Babylon. Distress and prayer precede his restoration to Jerusalem. The destination of captivity and the city of return are distinguished. -/
theorem penance (taken : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (returned : Talmud.Person → Catalog.Entry)
    (chains prayer restored : Talmud.Person → Nat)
    (a : taken Catalog.assyria Catalog.«manasseh-h4519h» = Catalog.babylon ∧ returned Catalog.«manasseh-h4519h» = Catalog.jerusalem)
    (b : chains Catalog.«manasseh-h4519h» < prayer Catalog.«manasseh-h4519h» ∧ prayer Catalog.«manasseh-h4519h» < restored Catalog.«manasseh-h4519h») :
    ∃ p, taken Catalog.assyria p ≠ returned p ∧ chains p < restored p := by
  refine ⟨Catalog.«manasseh-h4519h»,?_,Nat.lt_trans b.1 b.2⟩
  rw [a.1,a.2]
  decide

/-! 2Ch.33.14 2Ch.33.15 2Ch.33.16 2Ch.33.17 2Ch.33.18 2Ch.33.19 2Ch.33.20 | david jerusalem gihon-spring fish-gate ophel judah israel chronicles hozai-record asherah manasseh-h4519h amon | What did Manasses do after his return?
The wall goes from the Fish gate round to Ophel on the west of Gihon. The city of David is also the setting of the altar repair. Alongside the royal record for Israel, the closing verses name Hozai in connection with the prayer and the earlier groves. Amon succeeds Manasses. -/
theorem repaired (city : Talmud.Person → Catalog.Entry)
    (wall : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (served : Talmud.Person → Talmud.Person)
    (records : Catalog.Entry → Talmud.Person)
    (about : Talmud.Person → Catalog.Entry)
    (successor : Talmud.Person → Talmud.Person)
    (a : city Catalog.david = Catalog.jerusalem ∧ wall Catalog.«gihon-spring» = (Catalog.«fish-gate»,Catalog.ophel))
    (b : served Catalog.judah = Catalog.israel ∧ records Catalog.chronicles = Catalog.israel)
    (c : about Catalog.«hozai-record» = Catalog.asherah ∧ successor Catalog.«manasseh-h4519h» = Catalog.amon) :
    let ends := wall Catalog.«gihon-spring»
    [ends.1,ends.2,city Catalog.david,Catalog.«gihon-spring»].Nodup ∧ served Catalog.judah = records Catalog.chronicles ∧
    about Catalog.«hozai-record» = Catalog.asherah ∧ successor Catalog.«manasseh-h4519h» ≠ Catalog.«manasseh-h4519h» := by
  rw [a.1,a.2,b.1,b.2,c.1,c.2]
  decide

/-! 2Ch.33.12 2Ch.33.13 2Ch.33.21 2Ch.33.22 2Ch.33.23 2Ch.33.24 2Ch.33.25 | amon manasseh-h4519h josiah jerusalem | How was Amon unlike his father?
Amon reigns two years in Jerusalem. He imitates his father’s worship without his father’s humility. His servants kill him and the people make Josias king. -/
theorem amon (father successor : Talmud.Person → Talmud.Person)
    (humbled : Talmud.Person → Prop)
    (reign : Talmud.Person → Catalog.Entry → Nat × String)
    (a : father Catalog.amon = Catalog.«manasseh-h4519h» ∧ successor Catalog.amon = Catalog.josiah)
    (b : humbled Catalog.«manasseh-h4519h» ∧ ¬ humbled Catalog.amon)
    (c : reign Catalog.amon Catalog.jerusalem = (22,"2 years")) :
    lastKings[1]? = some ("Amon",reign Catalog.amon Catalog.jerusalem) ∧
    humbled (father Catalog.amon) ∧ ¬ humbled Catalog.amon ∧ successor Catalog.amon ≠ father Catalog.amon := by
  rw [a.1,a.2,c]
  exact ⟨rfl,b.1,b.2,by decide⟩

/-! 2Ch.34.1 2Ch.34.2 2Ch.34.3 2Ch.34.4 2Ch.34.5 2Ch.34.6 2Ch.34.7 | judah josiah david baal asherah israel manasseh ephraim simeon naphtali jerusalem | When did Josias begin to seek God?
Josias becomes king at age eight. His eighth regnal year marks the beginning of his seeking and the twelfth the cleansing of Juda and Jerusalem. Four regnal year numbers separate the notices. The work continues into the northern towns before his return. -/
theorem josias (king : Talmud.Person → Talmud.Person)
    (patternOf : Talmud.Person → Talmud.Person)
    (seek clean : Talmud.Person → Nat)
    (removed : Talmud.Person → List Catalog.Entry)
    (towns : Talmud.Person → List Talmud.Person)
    (back : Talmud.Person → Catalog.Entry)
    (a : king Catalog.judah = Catalog.josiah ∧ patternOf Catalog.josiah = Catalog.david)
    (b : seek Catalog.josiah = 8 ∧ clean Catalog.josiah = 12)
    (c : removed Catalog.josiah = [Catalog.baal,Catalog.asherah])
    (d : towns Catalog.israel = [Catalog.manasseh,Catalog.ephraim,Catalog.simeon,Catalog.naphtali] ∧ back Catalog.josiah = Catalog.jerusalem) :
    let k := king Catalog.judah
    lastKings[2]? = some ("Josias",8,"31 years") ∧ clean k - seek k = 4 ∧
    (removed k).length = 2 ∧ (towns Catalog.israel).length = 4 ∧ patternOf k ∉ towns Catalog.israel ∧ back k = Catalog.jerusalem := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c,d.1,d.2]
  decide

/-! 2Ch.34.8 2Ch.34.9 2Ch.34.10 2Ch.34.11 2Ch.34.12 2Ch.34.13 | shaphan maaseiah-h4641k joah-h3098j azaliah joahaz levi manasseh ephraim israel judah benjamin jerusalem hilkiah merari jahath-h3189k obadiah-h5662o kohath zechariah-h2148n meshullam-h4918n | Who oversaw the repairs?
The delegation of three goes to Helcias. The Levites collect funds from the named regions and bring them to Jerusalem. Four other Levites are named over the work, two each from Merari and Caath. -/
theorem overseers (delegation : List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (fromPeople : Talmud.Person → List Talmud.Person)
    (received : Catalog.Entry → Talmud.Person)
    (overseers : Talmud.Person → List Talmud.Person)
    (a : delegation = [Catalog.shaphan,Catalog.«maaseiah-h4641k»,Catalog.«joah-h3098j»])
    (b : father Catalog.shaphan = Catalog.azaliah ∧ father Catalog.«joah-h3098j» = Catalog.joahaz)
    (c : fromPeople Catalog.levi = [Catalog.manasseh,Catalog.ephraim,Catalog.israel,Catalog.judah,Catalog.benjamin] ∧ received Catalog.jerusalem = Catalog.hilkiah)
    (d : overseers Catalog.merari = [Catalog.«jahath-h3189k»,Catalog.«obadiah-h5662o»])
    (e : overseers Catalog.kohath = [Catalog.«zechariah-h2148n»,Catalog.«meshullam-h4918n»]) :
    let crew := overseers Catalog.merari ++ overseers Catalog.kohath
    delegation.length = 3 ∧ crew.length = 4 ∧ (delegation ++ crew).Nodup ∧
    [father Catalog.shaphan,father Catalog.«joah-h3098j»,received Catalog.jerusalem].Nodup ∧
    (fromPeople Catalog.levi).length = 5 ∧ (fromPeople Catalog.levi).Nodup := by
  rw [a,b.1,b.2,c.1,c.2,d,e]
  decide

/-! 2Ch.34.14 2Ch.34.15 2Ch.34.16 2Ch.34.17 2Ch.34.18 2Ch.34.19 2Ch.34.20 2Ch.34.21 | moses hilkiah shaphan ahikam achbor asaiah micaiah-h4320g israel judah | What did Helcias find?
Helcias finds the law associated with Moses and hands it to Saphan. Both are later among the five sent to inquire for Israel and Juda. The list calls the son of Micha Abdon, linked to Achobor in Kings. -/
theorem book (finder receiver father : Talmud.Person → Talmud.Person)
    (sent : List Talmud.Person)
    (forPeople : List Talmud.Person)
    (a : finder Catalog.moses = Catalog.hilkiah ∧ receiver Catalog.hilkiah = Catalog.shaphan)
    (b : sent = [Catalog.hilkiah,Catalog.ahikam,Catalog.achbor,Catalog.shaphan,Catalog.asaiah])
    (c : father Catalog.ahikam = Catalog.shaphan ∧ father Catalog.achbor = Catalog.«micaiah-h4320g»)
    (d : forPeople = [Catalog.israel,Catalog.judah]) :
    finder Catalog.moses ∈ sent ∧ receiver (finder Catalog.moses) ∈ sent ∧ sent.length = 5 ∧ sent.Nodup ∧
    father Catalog.ahikam = receiver (finder Catalog.moses) ∧ father Catalog.achbor ∉ sent ∧ forPeople.length = 2 := by
  rw [a.1,a.2,b,c.1,c.2,d]
  decide

/-! 2Ch.34.22 2Ch.34.23 2Ch.34.24 2Ch.34.25 2Ch.34.26 2Ch.34.27 2Ch.34.28 | hilkiah huldah jerusalem second-quarter shallum-h7967h tikvah harhas israel judah | What did Olda answer?
Helcias consults Olda in Jerusalem’s second quarter. Her husband Sellum is identified through Thecuath and Hasra. She announces judgment on the place and tells the king of Juda he will be gathered before he sees that evil. -/
theorem olda (consults husband father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (speaksOf : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (burial disaster : Nat)
    (a : consults Catalog.hilkiah = Catalog.huldah ∧ home Catalog.huldah = (Catalog.jerusalem,Catalog.«second-quarter»))
    (b : husband Catalog.huldah = Catalog.«shallum-h7967h» ∧ father Catalog.«shallum-h7967h» = Catalog.tikvah ∧ father Catalog.tikvah = Catalog.harhas)
    (c : speaksOf Catalog.huldah Catalog.israel Catalog.judah ∧ burial < disaster) :
    let p := consults Catalog.hilkiah
    (home p).2 = Catalog.«second-quarter» ∧ (home p).1 ≠ (home p).2 ∧
    father (father (husband p)) = Catalog.harhas ∧ speaksOf p Catalog.israel Catalog.judah ∧ ¬ disaster ≤ burial := by
  dsimp only
  rw [a.1,a.2,b.1,b.2.1,b.2.2]
  exact ⟨rfl,by decide,rfl,c.1,Nat.not_le_of_lt c.2⟩

/-! 2Ch.34.29 2Ch.34.30 2Ch.34.31 2Ch.34.32 2Ch.34.33 | judah jerusalem levi benjamin josiah israel | How long did they follow the Lord?
The covenant is made in Jerusalem before the people and Levites. Benjamin is among those adjured. The claim about Israel’s remaining faithful is limited to the lifetime of Josias. -/
theorem allDays (assembly : Talmud.Person → Catalog.Entry)
    (hears sworn : Talmud.Person → Prop)
    (alive departed : Talmud.Person → Nat → Prop)
    (a : assembly Catalog.judah = Catalog.jerusalem ∧ hears Catalog.levi ∧ sworn Catalog.benjamin)
    (b : ∀ t, alive Catalog.josiah t → ¬ departed Catalog.israel t) :
    assembly Catalog.judah = Catalog.jerusalem ∧ hears Catalog.levi ∧ sworn Catalog.benjamin ∧
    ∀ t, departed Catalog.israel t → ¬ alive Catalog.josiah t := by
  exact ⟨a.1,a.2.1,a.2.2,fun t h k => b t k h⟩

/-! 2Ch.35.1 2Ch.35.2 2Ch.35.3 2Ch.35.4 2Ch.35.5 2Ch.35.6 | josiah passover jerusalem holy-place solomon david israel moses levi | Where was the ark put?
Josias fixes Passover on the fourteenth day of the first month at Jerusalem. He tells the Levites to put the ark in the house built by Solomon son of David. Carrying it ceases while the service of Israel under the law of Moses continues. -/
theorem noMore (date : Talmud.Person → Catalog.Entry → Catalog.Entry × Nat × Nat)
    (builder : Catalog.Entry → Talmud.Person)
    (father law : Talmud.Person → Talmud.Person)
    (carry : Talmud.Person → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (a : date Catalog.josiah Catalog.passover = (Catalog.jerusalem,1,14))
    (b : builder Catalog.«holy-place» = Catalog.solomon ∧ father Catalog.solomon = Catalog.david)
    (c : law Catalog.israel = Catalog.moses ∧ ¬ carry Catalog.levi ∧ serves Catalog.levi Catalog.israel) :
    (date Catalog.josiah Catalog.passover).2 = (1,14) ∧ father (builder Catalog.«holy-place») = Catalog.david ∧
    builder Catalog.«holy-place» ≠ law Catalog.israel ∧ serves Catalog.levi Catalog.israel ∧ ¬ carry Catalog.levi := by
  rw [a,b.1,b.2,c.1]
  exact ⟨rfl,rfl,by decide,c.2.2,c.2.1⟩

/-! 2Ch.31.12 2Ch.31.13 2Ch.35.7 2Ch.35.8 2Ch.35.9 | josiah passover hilkiah zechariah-h2148o jehiel-h3171m levi conaniah-josiah shemaiah-h8098m nethanel-h5417m hashabiah-h2811l jeiel-h3273m jozabad-h3107l conaniah | What did Josias give the people?
Josias supplies 30,000 small animals and 3,000 oxen. Three rulers give to the priests and six leaders to the Levites. Across the three numbered gifts there are 37,600 small animals and 3,800 oxen. Chonenias is kept separate from the earlier steward. -/
theorem gift (royal : Talmud.Person → Catalog.Entry → Nat × Nat)
    (rulers : List Talmud.Person)
    (leaders : Talmud.Person → List Talmud.Person)
    (priestly levitical : Nat × Nat)
    (a : royal Catalog.josiah Catalog.passover = (30000,3000))
    (b : rulers = [Catalog.hilkiah,Catalog.«zechariah-h2148o»,Catalog.«jehiel-h3171m»] ∧ priestly = (2600,300))
    (c : leaders Catalog.levi = [Catalog.«conaniah-josiah»,Catalog.«shemaiah-h8098m»,Catalog.«nethanel-h5417m»,
       Catalog.«hashabiah-h2811l»,Catalog.«jeiel-h3273m»,Catalog.«jozabad-h3107l»] ∧ levitical = (5000,500)) :
    let gifts := [royal Catalog.josiah Catalog.passover,priestly,levitical]
    (gifts.map Prod.fst).sum = 37600 ∧ (gifts.map Prod.snd).sum = 3800 ∧
    (leaders Catalog.levi).length = 2*rulers.length ∧ (rulers ++ leaders Catalog.levi).Nodup ∧
    Catalog.conaniah ∉ leaders Catalog.levi := by
  rw [a,b.1,b.2,c.1,c.2]
  decide

/-! 2Ch.35.10 2Ch.35.11 2Ch.35.12 2Ch.35.13 2Ch.35.14 2Ch.35.15 2Ch.35.16 2Ch.35.17 | israel josiah moses passover levi aaron david asaph heman jeduthun | Which offerings are roasted and which are boiled?
The Passover is roasted with fire and the peace offerings are boiled. Levites prepare for the sons of Aaron. The singers of Asaph remain at their stations under the order associated with David, Asaph, Heman and Idithun. -/
theorem roasted (orders law : Talmud.Person → Talmud.Person)
    (method : Catalog.Entry → String)
    (peace : String)
    (prepare : Talmud.Person → Talmud.Person → Prop)
    (music : List Talmud.Person)
    (a : orders Catalog.israel = Catalog.josiah ∧ law Catalog.israel = Catalog.moses)
    (b : method Catalog.passover = "roast" ∧ peace = "boil")
    (c : prepare Catalog.levi Catalog.aaron ∧ music = [Catalog.david,Catalog.asaph,Catalog.heman,Catalog.jeduthun]) :
    orders Catalog.israel ≠ law Catalog.israel ∧ method Catalog.passover ≠ peace ∧ prepare Catalog.levi Catalog.aaron ∧
    (music.filter (· = Catalog.asaph)).length = 1 ∧ music.length = 4 := by
  rw [a.1,a.2,b.1,b.2,c.2]
  exact ⟨by decide,by decide,c.1,by decide⟩

/-! 2Ch.35.18 2Ch.35.19 | josiah passover jerusalem levi judah israel samuel | What does the comparison with Samuel’s time exclude?
The Passover in Jerusalem is placed in Josias’s eighteenth year. The comparison since Samuel excludes an equal celebration in the earlier interval. It leaves room for earlier observances on a different scale. -/
theorem noneLike (year : Talmud.Person → Catalog.Entry → Nat)
    (gathered : Catalog.Entry → List Talmud.Person)
    (since : Talmud.Person → List Nat)
    (kept equalScale : Nat → Prop)
    (a : year Catalog.josiah Catalog.passover = 18 ∧ gathered Catalog.jerusalem = [Catalog.levi,Catalog.judah,Catalog.israel])
    (b : ∀ t ∈ since Catalog.samuel, ¬ equalScale t) :
    year Catalog.josiah Catalog.passover = 18 ∧ (gathered Catalog.jerusalem).Nodup ∧
    ∀ t ∈ since Catalog.samuel, kept t → ¬ equalScale t := by
  rw [a.1,a.2]
  exact ⟨rfl,by decide,fun t h _ => b _ h⟩

/-! 2Ch.35.20 2Ch.35.21 2Ch.35.22 2Ch.35.23 2Ch.35.24 2Ch.35.25 2Ch.35.26 2Ch.35.27 | egypt neco carchemish euphrates judah josiah megiddo jerusalem jeremiah israel | Why did Josias die?
Nechao’s campaign heads for Charcamis on the Euphrates. Josias meets him at Mageddo, is wounded, and is taken to Jerusalem. The account names Jeremias in particular among those lamenting the king of Juda. -/
theorem nechao (king : Catalog.Entry → Talmud.Person)
    (ruler : Talmud.Person → Talmud.Person)
    (goal : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (met : Talmud.Person → Talmud.Person → Catalog.Entry)
    (carried : Talmud.Person → Catalog.Entry)
    (laments : Talmud.Person → Talmud.Person → Prop)
    (custom : Talmud.Person → Prop)
    (a : king Catalog.egypt = Catalog.neco ∧ goal Catalog.neco = (Catalog.carchemish,Catalog.euphrates))
    (b : ruler Catalog.judah = Catalog.josiah ∧ met Catalog.josiah Catalog.neco = Catalog.megiddo)
    (c : carried Catalog.josiah = Catalog.jerusalem ∧ laments Catalog.jeremiah Catalog.josiah ∧ custom Catalog.israel) :
    let n := king Catalog.egypt
    let j := ruler Catalog.judah
    [met j n,(goal n).1,(goal n).2,carried j].Nodup ∧ laments Catalog.jeremiah j ∧ custom Catalog.israel := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1]
  exact ⟨by decide,c.2⟩

/-! 2Ch.36.1 2Ch.36.2 2Ch.36.3 2Ch.36.4 | jerusalem jehoahaz-h3059h josiah egypt neco judah jehoiakim | How long did Joachaz reign?
The people appoint the son of Josias in Jerusalem. After three months the king of Egypt deposes him and makes his brother Eliakim king under the name Joakim. Hebrew names Nechao here. The fine comprises a hundred talents of silver and one of gold. -/
theorem joachaz (popular : Catalog.Entry → Talmud.Person)
    (father brother : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (appointed : Talmud.Person → Talmud.Person → Talmud.Person)
    (names : Talmud.Person → String × String)
    (taken : Talmud.Person → Catalog.Entry)
    (fine : Nat × Nat)
    (a : popular Catalog.jerusalem = Catalog.«jehoahaz-h3059h» ∧ father Catalog.«jehoahaz-h3059h» = Catalog.josiah)
    (b : king Catalog.egypt = Catalog.neco ∧ appointed Catalog.neco Catalog.judah = Catalog.jehoiakim)
    (c : brother Catalog.«jehoahaz-h3059h» = Catalog.jehoiakim ∧ taken Catalog.«jehoahaz-h3059h» = Catalog.egypt)
    (d : names Catalog.jehoiakim = ("Eliakim","Joakim") ∧ fine = (100,1)) :
    let son := popular Catalog.jerusalem
    let nextKing := appointed (king Catalog.egypt) Catalog.judah
    lastKings[3]? = some ("Joachaz",23,"3 months") ∧ father son = Catalog.josiah ∧
    nextKing = brother son ∧ son ≠ nextKing ∧ (names nextKing).1 ≠ (names nextKing).2 ∧
    king (taken son) = Catalog.neco ∧ fine.1 = 100*fine.2 := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1,c.2,b.1,d.1,d.2]
  decide

/-! 2Ki.24.8 2Ch.36.5 2Ch.36.6 2Ch.36.7 2Ch.36.8 2Ch.36.9 2Ch.36.10 | chaldea nebuchadnezzar jerusalem jehoiakim jehoiachin zedekiah babylon judah israel | What became of Joakim and Joachin?
Nabuchodonosor takes the two successive kings to Babylon. Their reigns in Jerusalem are measured in years for Joakim and in months and days for Joachin. The eight years of age in Douay Chronicles differ from eighteen in Kings. Sedecias succeeds them. -/
theorem joachin (ruler : Catalog.Entry → Talmud.Person)
    (carried : Talmud.Person → Talmud.Person → Catalog.Entry)
    (series : Catalog.Entry → List Talmud.Person)
    (records : List Talmud.Person)
    (a : ruler Catalog.chaldea = Catalog.nebuchadnezzar ∧ series Catalog.jerusalem = [Catalog.jehoiakim,Catalog.jehoiachin,Catalog.zedekiah])
    (b : carried Catalog.nebuchadnezzar Catalog.jehoiakim = Catalog.babylon ∧ carried Catalog.nebuchadnezzar Catalog.jehoiachin = Catalog.babylon)
    (c : records = [Catalog.judah,Catalog.israel]) :
    let n := ruler Catalog.chaldea
    carried n Catalog.jehoiakim = carried n Catalog.jehoiachin ∧ (series Catalog.jerusalem).getLast? = some Catalog.zedekiah ∧
    (series Catalog.jerusalem ++ records).Nodup ∧ (lastKings.drop 4).take 2 =
      [("Joakim",25,"11 years"),("Joachin",8,"3 months and 10 days")] := by
  rw [a.1,a.2,c]
  dsimp only
  rw [b.1,b.2]
  decide

/-! 2Ch.36.11 2Ch.36.12 2Ch.36.13 2Ch.36.14 2Ch.36.15 2Ch.36.16 | jerusalem zedekiah jeremiah nebuchadnezzar israel gentile | Why was there no remedy?
Sedecias rejects the word of Jeremias and rebels against the king who took his oath. The rulers imitate the Gentiles and the people abuse the messengers. Daily admonition and the eventual absence of a remedy can hold together. -/
theorem noRemedy (king : Catalog.Entry → Talmud.Person)
    (heard rebel : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Talmud.Person → Prop)
    (imitates : Catalog.Entry → Catalog.Entry → Prop)
    (warned mocked wrath remedy : Prop)
    (a : king Catalog.jerusalem = Catalog.zedekiah ∧ ¬ heard Catalog.zedekiah Catalog.jeremiah)
    (b : rebel Catalog.zedekiah Catalog.nebuchadnezzar ∧ ¬ returns Catalog.zedekiah Catalog.israel)
    (c : imitates Catalog.jerusalem Catalog.gentile ∧ warned ∧ mocked)
    (d : mocked → wrath)
    (e : wrath → ¬ remedy) :
    lastKings.getLast? = some ("Sedecias",21,"11 years") ∧
    ¬ heard (king Catalog.jerusalem) Catalog.jeremiah ∧ rebel (king Catalog.jerusalem) Catalog.nebuchadnezzar ∧
    ¬ returns (king Catalog.jerusalem) Catalog.israel ∧ imitates Catalog.jerusalem Catalog.gentile ∧ warned ∧ ¬ remedy := by
  rw [a.1]
  exact ⟨by decide,a.2,b.1,b.2,c.1,c.2.1,e (d c.2.2)⟩

/-! 2Ch.36.17 2Ch.36.18 2Ch.36.19 2Ch.36.20 2Ch.36.21 | chaldea jerusalem babylon persia jeremiah sabbath | How long did the land keep its sabbaths?
The Chaldeans break down Jerusalem and take the remnant to Babylon. Service there lasts until Persian rule. The seventy years attach to desolation and the word of Jeremias. During that entire period the land keeps sabbath. -/
theorem seventy (destroyed exiled untilRule : Catalog.Entry → Catalog.Entry)
    (years : Talmud.Person → Nat)
    (rests : Catalog.Entry → Nat → Prop)
    (a : destroyed Catalog.chaldea = Catalog.jerusalem ∧ exiled Catalog.jerusalem = Catalog.babylon ∧ untilRule Catalog.babylon = Catalog.persia)
    (b : years Catalog.jeremiah = 70)
    (c : ∀ t, t < years Catalog.jeremiah → rests Catalog.sabbath t) :
    untilRule (exiled (destroyed Catalog.chaldea)) = Catalog.persia ∧
    (∀ t, t < 70 → rests Catalog.sabbath t) ∧ (∀ t, ¬ rests Catalog.sabbath t → 70 ≤ t) := by
  rw [a.1,a.2.1,a.2.2]
  rw [b] at c
  exact ⟨rfl,c,fun t h => Nat.le_of_not_gt (fun k => h (c _ k))⟩

/-! 2Ch.36.22 2Ch.36.23 Ezr.1.1 Ezr.1.2 Ezr.1.3 | persia cyrus jeremiah jerusalem judah | Who ends the book?
Cyrus of Persia proclaims the rebuilding in Jerusalem of Juda in his first year, fulfilling the word of Jeremias. Ezra begins with the same charge and goes on to specify who should go up. -/
theorem cyrus (king prophet : Catalog.Entry → Talmud.Person)
    (year : Talmud.Person → Nat)
    (charge : Talmud.Person → Catalog.Entry × Talmud.Person)
    (invites : Talmud.Person → Prop)
    (a : king Catalog.persia = Catalog.cyrus ∧ year Catalog.cyrus = 1)
    (b : prophet Catalog.persia = Catalog.jeremiah ∧ charge Catalog.cyrus = (Catalog.jerusalem,Catalog.judah))
    (c : invites Catalog.cyrus) :
    let k := king Catalog.persia
    year k = 1 ∧ k ≠ prophet Catalog.persia ∧ (charge k).1 = Catalog.jerusalem ∧
    (charge k).2 = Catalog.judah ∧ invites k := by
  dsimp only
  rw [a.1,a.2,b.1,b.2]
  exact ⟨rfl,by decide,rfl,rfl,c⟩

end Bible.TwoChroniclesCaptivity

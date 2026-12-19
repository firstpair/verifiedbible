import Bible.Catalog

namespace Bible.MachabeesOpening

/-! 1Ma.1.1 1Ma.1.2 1Ma.1.3 1Ma.1.4 1Ma.1.5 | alexander-macedon philip-macedon macedonia greece darius-medes persia media | How does the book distinguish the conqueror from the defeated king before it mentions tribute?
The first line identifies Alexander through Philip the Macedonian and the reign in Greece. Darius is named as king of the Persians and Medes. The following conquests extend the first king’s dominion. The two identifiers can be followed through the report without confusing the starting realm with either of the defeated king’s lands. -/
theorem twoKings (son defeats : Talmud.Person → Talmud.Person → Prop)
    (fromRegion reigns : Talmud.Person → Catalog.Entry → Prop)
    (family : son Catalog.«alexander-macedon» Catalog.«philip-macedon» ∧ fromRegion Catalog.«philip-macedon» Catalog.macedonia)
    (start : reigns Catalog.«alexander-macedon» Catalog.greece)
    (opponent : reigns Catalog.«darius-medes» Catalog.persia ∧ reigns Catalog.«darius-medes» Catalog.media)
    (victory : defeats Catalog.«alexander-macedon» Catalog.«darius-medes») :
    ∃ a b f, a ≠ b ∧ son a f ∧ fromRegion f Catalog.macedonia ∧ reigns a Catalog.greece ∧ defeats a b ∧ reigns b Catalog.persia ∧ reigns b Catalog.media := by
  exact ⟨_,_,_,by decide,family.1,family.2,start,victory,opponent⟩

/-! 1Ma.1.1 1Ma.1.6 1Ma.1.7 1Ma.1.8 1Ma.1.9 1Ma.1.10 | alexander-macedon kittim | Why do the division of the kingdom and the assumption of crowns fall on different sides of a death?
The ruler coming from the land of Cethim is Alexander. At the end of a twelve-year reign he divides the kingdom while alive. His companions put on crowns after his death. This ordering puts the division before their coronations even though no interval is specified. -/
theorem crowns (fromPeople : Talmud.Person → Catalog.Entry → Prop)
    (divides dies : Talmud.Person → Nat)
    (crowns : Nat)
    (origin : fromPeople Catalog.«alexander-macedon» Catalog.kittim)
    (alive : divides Catalog.«alexander-macedon» < dies Catalog.«alexander-macedon»)
    (later : dies Catalog.«alexander-macedon» < crowns) :
    ∃ k, fromPeople k Catalog.kittim ∧ divides k + 2 ≤ crowns := by
  exact ⟨_,origin,by omega⟩

/-! 1Ma.1.11 1Ma.1.21 1Ma.1.57 | antiochus-illustrious antiochus-great rome greeks-ma egypt judah | Which Antiochus anchors the three numbered events in this chapter?
The son of another king named Antiochus had been a hostage in Rome. The reign begins in year 137 of the Greek reckoning. The return from Egypt is dated 143 and the altar in the cities of Juda belongs to 145. The year numbers differ by six and two, without specifying anniversaries. -/
theorem greekEra (son : Talmud.Person → Talmud.Person → Prop)
    (hostage : Talmud.Person → Catalog.Entry → Prop)
    (reign : Talmud.Person → Catalog.Entry → Nat)
    (returnYear : Talmud.Person → Catalog.Entry → Nat)
    (altarYear : Talmud.Person → Talmud.Person → Nat)
    (kin : son Catalog.«antiochus-illustrious» Catalog.«antiochus-great»)
    (rome : hostage Catalog.«antiochus-illustrious» Catalog.rome)
    (years : reign Catalog.«antiochus-illustrious» Catalog.«greeks-ma» = 137 ∧ returnYear Catalog.«antiochus-illustrious» Catalog.egypt = 143 ∧ altarYear Catalog.«antiochus-illustrious» Catalog.judah = 145) :
    ∃ k, son k Catalog.«antiochus-great» ∧ hostage k Catalog.rome ∧ reign k Catalog.«greeks-ma» + 6 = returnYear k Catalog.egypt ∧ returnYear k Catalog.egypt + 2 = altarYear k Catalog.judah := by
  exact ⟨_,kin,rome,by omega,by omega⟩

/-! 1Ma.1.12 1Ma.1.13 1Ma.1.14 1Ma.1.15 1Ma.1.16 1Ma.1.43 | israel jerusalem | Did the king’s general decree precede every local departure from the covenant?
Some Israelites propose a pact, obtain leave and build a place of exercise in Jerusalem. This local request comes before the general decree later in the chapter. At least one change can therefore be placed before that wider command. -/
theorem license (propose enterPact : Talmud.Person → Nat)
    (build : Catalog.Entry → Nat)
    (permit decree : Nat)
    (request : propose Catalog.israel < permit)
    (action : permit ≤ build Catalog.jerusalem)
    (change : build Catalog.jerusalem ≤ enterPact Catalog.israel)
    (later : enterPact Catalog.israel < decree) :
    propose Catalog.israel < decree ∧ build Catalog.jerusalem < decree := by
  omega

/-! 1Ma.1.17 1Ma.1.18 1Ma.1.19 1Ma.1.20 1Ma.1.21 1Ma.1.22 | antiochus-illustrious egypt ptolemee-egypt israel jerusalem | How far does the expedition with ships and elephants establish the king’s aim?
Antiochus seeks a second kingdom, enters Egypt with ships as well as land forces, and Ptolemee flees. The account then moves from the spoils of Egypt to an advance against Israel and Jerusalem. Entry and victory over the opposing king establish a campaign. The premises leave the duration of rule over Egypt open. -/
theorem twoRealms (entersByFleet rules : Talmud.Person → Catalog.Entry → Prop)
    (fleesBefore advancesAgainstHouse : Talmud.Person → Talmud.Person → Prop)
    (reaches : Talmud.Person → Catalog.Entry → Prop)
    (ships : entersByFleet Catalog.«antiochus-illustrious» Catalog.egypt)
    (king : rules Catalog.«ptolemee-egypt» Catalog.egypt)
    (retreat : fleesBefore Catalog.«ptolemee-egypt» Catalog.«antiochus-illustrious»)
    (returnTrip : advancesAgainstHouse Catalog.«antiochus-illustrious» Catalog.israel ∧ reaches Catalog.«antiochus-illustrious» Catalog.jerusalem) :
    ∃ k p, entersByFleet k Catalog.egypt ∧ rules p Catalog.egypt ∧ fleesBefore p k ∧ advancesAgainstHouse k Catalog.israel ∧ reaches k Catalog.jerusalem := by
  exact ⟨_,_,ships,king,retreat,returnTrip⟩

/-! 1Ma.1.22 1Ma.1.23 1Ma.1.24 1Ma.1.25 1Ma.1.26 1Ma.1.27 1Ma.1.28 1Ma.1.29 | israel jerusalem | What does the movement from treasury to marriage bed add to the report of loss?
The sanctuary in Jerusalem loses furnishings and hidden treasure, and people are killed. Mourning reaches the house of Jacob, including elders, young people and those at a wedding. Even one mourning bride outside the sanctuary rules out restricting the account of loss to those inside. -/
theorem mourning (insideSanctuaryOf : Catalog.Entry → Nat → Prop)
    (mournsInHouse : Talmud.Person → Nat → Prop)
    (bride : Nat)
    (report : mournsInHouse Catalog.israel bride)
    (location : ¬ insideSanctuaryOf Catalog.jerusalem bride) :
    ¬ ∀ p, mournsInHouse Catalog.israel p → insideSanctuaryOf Catalog.jerusalem p := by
  exact fun h => location (h _ report)

/-! 1Ma.1.30 1Ma.1.31 1Ma.1.32 1Ma.1.33 1Ma.1.34 | judah jerusalem israel | Why did acceptance of the collector’s words fail as protection for the city?
After two full years the collector comes to the cities of Juda and to Jerusalem. His peaceable words gain belief, then an attack, destruction and captivity follow. Jerusalem supplies a case where people of Israel suffered despite trusting the assurance. -/
theorem peaceWords (sentTo : Talmud.Person → Catalog.Entry → Prop)
    (believed : Catalog.Entry → Prop)
    (lossIn : Talmud.Person → Catalog.Entry → Prop)
    (visit : sentTo Catalog.judah Catalog.jerusalem)
    (trust : believed Catalog.jerusalem)
    (attack : lossIn Catalog.israel Catalog.jerusalem) :
    ¬ ∀ c, sentTo Catalog.judah c → believed c → ¬ lossIn Catalog.israel c := by
  exact fun h => h _ visit trust attack

/-! 1Ma.1.35 1Ma.1.36 1Ma.1.37 1Ma.1.38 1Ma.1.39 1Ma.1.40 1Ma.1.41 1Ma.1.42 | jerusalem david israel | Can strengthening a wall and losing the security of a sanctuary describe the same occupation?
The occupiers fortify the city of David, collect spoils from Jerusalem and lie in wait against the sanctuary. The population flees and festivals become mourning. Strength for the garrison can coincide with danger to the house of Israel at the same site. -/
theorem fortress (fortifiedQuarter threatensHouse : Catalog.Entry → Talmud.Person → Prop)
    (desolate : Catalog.Entry → Prop)
    (towers : fortifiedQuarter Catalog.jerusalem Catalog.david)
    (ambush : threatensHouse Catalog.jerusalem Catalog.israel)
    (sanctuary : desolate Catalog.jerusalem) :
    ∃ c, fortifiedQuarter c Catalog.david ∧ threatensHouse c Catalog.israel ∧ desolate c := by
  exact ⟨_,towers,ambush,sanctuary⟩

/-! 1Ma.1.43 1Ma.1.44 1Ma.1.45 1Ma.1.46 1Ma.1.65 1Ma.1.66 1Ma.1.67 | israel antiochus-illustrious | Does assent by the nations imply assent by every Israelite?
Antiochus commands uniformity. The narrative speaks of consent among nations and of many in Israel. The closing report of those who chose death rather than violation establishes an exception to individual unanimity even in the presence of actual assent. -/
theorem allNations (member : Talmud.Person → Nat → Prop)
    (obeys : Nat → Talmud.Person → Prop)
    (many : ∃ p, member Catalog.israel p ∧ obeys p Catalog.«antiochus-illustrious»)
    (resist : ∃ p, member Catalog.israel p ∧ ¬ obeys p Catalog.«antiochus-illustrious») :
    ∃ a b, a ≠ b ∧ member Catalog.israel a ∧ member Catalog.israel b ∧ obeys a Catalog.«antiochus-illustrious» ∧ ¬ obeys b Catalog.«antiochus-illustrious» := by
  grind

/-! 1Ma.1.46 1Ma.1.47 1Ma.1.48 1Ma.1.49 1Ma.1.50 1Ma.1.51 1Ma.1.52 1Ma.1.53 1Ma.1.54 1Ma.1.55 1Ma.1.56 | antiochus-illustrious jerusalem judah israel | How can sacrifices be forbidden and commanded in the same letters?
The orders reaching Jerusalem and the cities of Juda prohibit temple offerings and sabbath observance while imposing other altars and practices on Israel. Rulers enforce them on pain of death. If the required and prohibited rites cannot coincide under a consistent order, they must have different objects. -/
theorem orders (sent : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (forbids requires : Talmud.Person → Nat → Prop)
    (letters : sent Catalog.«antiochus-illustrious» Catalog.jerusalem Catalog.judah)
    (temple imposed : Nat)
    (ban : forbids Catalog.israel temple)
    (order : requires Catalog.israel imposed)
    (consistent : ∀ h a, requires h a → ¬ forbids h a) :
    ∃ k city district, sent k city district ∧ temple ≠ imposed := by
  exact ⟨_,_,_,letters,fun e => consistent _ _ order (e ▸ ban)⟩

/-! 1Ma.1.57 1Ma.1.58 1Ma.1.59 1Ma.1.60 1Ma.1.61 1Ma.1.62 1Ma.1.63 1Ma.1.64 | antiochus-illustrious chislev israel judah | What interval separates the installation on the altar from the sacrifice upon it?
The action of Antiochus on the fifteenth of Casleu is followed by incense, destruction of books and enforcement among Israel in the cities of Juda. The sacrifice on the twenty-fifth is ten days later. Monthly enforcement and the penalty for circumcision are separate statements of scope. -/
theorem twoDays (installs : Talmud.Person → Catalog.Entry → Nat)
    (sacrifice : Catalog.Entry → Nat)
    (enforced : Talmud.Person → Talmud.Person → Prop)
    (day : installs Catalog.«antiochus-illustrious» Catalog.chislev = 15)
    (rite : sacrifice Catalog.chislev = 25)
    (cities : enforced Catalog.israel Catalog.judah) :
    ∃ people district, enforced people district ∧ sacrifice Catalog.chislev - installs Catalog.«antiochus-illustrious» Catalog.chislev = 10 := by
  exact ⟨_,_,cities,by omega⟩

/-! 1Ma.2.1 1Ma.2.2 1Ma.2.3 1Ma.2.4 1Ma.2.5 | simeon-ma john-mathathias mathathias-modin john-gaddis joarib-ma jerusalem modin-ma | What prevents the two Johns in the household at Modin from collapsing into one generation?
The genealogy puts John son of Simeon above Mathathias, and John Gaddis among the five sons below him. The priestly family of Joarib connects Jerusalem and Modin. A strictly increasing birth order along the parental links separates the two Johns without relying on their surnames. -/
theorem twoJohns (parent : Talmud.Person → Talmud.Person → Prop)
    (born : Talmud.Person → Nat)
    (member fromCity lives : Talmud.Person → Catalog.Entry → Prop)
    (up : parent Catalog.«simeon-ma» Catalog.«john-mathathias» ∧ parent Catalog.«john-mathathias» Catalog.«mathathias-modin»)
    (down : parent Catalog.«mathathias-modin» Catalog.«john-gaddis»)
    (place : member Catalog.«mathathias-modin» Catalog.«joarib-ma» ∧ fromCity Catalog.«mathathias-modin» Catalog.jerusalem ∧ lives Catalog.«mathathias-modin» Catalog.«modin-ma»)
    (order : ∀ p c, parent p c → born p < born c) :
    ∃ priest, member priest Catalog.«joarib-ma» ∧ fromCity priest Catalog.jerusalem ∧ lives priest Catalog.«modin-ma» ∧ born Catalog.«john-mathathias» < born Catalog.«john-gaddis» ∧ born Catalog.«simeon-ma» < born priest := by
  exact ⟨_,place.1,place.2.1,place.2.2,Nat.lt_trans (order _ _ up.2) (order _ _ down),Nat.lt_trans (order _ _ up.1) (order _ _ up.2)⟩

/-! 1Ma.2.2 1Ma.2.3 1Ma.2.4 1Ma.2.5 1Ma.2.6 1Ma.2.14 | john-gaddis simon-thasi machabeus eleazar-abaron jonathan-apphus mathathias-modin | Do the surnames in the introduction increase the number of sons who can join the lament?
The household witnesses the harm to Juda and Jerusalem and the sons join their father in mourning. Gaddis, Thasi, Machabeus, Abaron and Apphus are surnames attached to the five brothers. Counting the registered people once each gives five, with no repeated key. -/
theorem brothers :
    let sons := [Catalog.«john-gaddis»,Catalog.«simon-thasi»,Catalog.machabeus,Catalog.«eleazar-abaron»,Catalog.«jonathan-apphus»]; sons.Nodup ∧ sons.length = 5 ∧ Catalog.«mathathias-modin» ∉ sons := by
  decide

/-! 1Ma.2.6 1Ma.2.7 1Ma.2.8 1Ma.2.9 1Ma.2.10 1Ma.2.11 1Ma.2.12 1Ma.2.13 1Ma.2.14 | mathathias-modin judah jerusalem | Whose loss does Mathathias lament before his own property is left behind?
His speech names the wrong done to the people of Juda, the ruined holy city, the temple vessels, the old and the young. He and his sons put on haircloth. The same speaker therefore mourns a people and a place together. The lament need not be reduced to private dispossession. -/
theorem lament (mournsHouse : Talmud.Person → Talmud.Person → Prop)
    (mournsCity : Talmud.Person → Catalog.Entry → Prop)
    (people : mournsHouse Catalog.«mathathias-modin» Catalog.judah)
    (ruin : mournsCity Catalog.«mathathias-modin» Catalog.jerusalem) :
    ∃ p, mournsHouse p Catalog.judah ∧ mournsCity p Catalog.jerusalem := by
  exact ⟨_,people,ruin⟩

/-! 1Ma.2.15 1Ma.2.16 1Ma.2.17 1Ma.2.18 1Ma.2.19 1Ma.2.20 1Ma.2.21 1Ma.2.22 | antiochus-illustrious modin-ma judah jerusalem mathathias-modin israel | Does the envoys’ appeal to precedent settle the response of Mathathias?
The envoys of Antiochus come to Modin and invoke the conduct of Juda and those left in Jerusalem. Many Israelites consent, but the prominent man asked to go first refuses even on the supposition that all the nations obey. A claim about other places fails as a rule for every household in Modin. -/
theorem firstInModin (orders : Talmud.Person → Catalog.Entry → Prop)
    (claim : Talmud.Person → Catalog.Entry → Prop)
    (ofHouse obeys : Talmud.Person → Talmud.Person → Prop)
    (decree : orders Catalog.«antiochus-illustrious» Catalog.«modin-ma»)
    (appeal : claim Catalog.judah Catalog.jerusalem)
    (one : ofHouse Catalog.«mathathias-modin» Catalog.israel)
    (refusal : ¬ obeys Catalog.«mathathias-modin» Catalog.«antiochus-illustrious») :
    ∃ k place, orders k place ∧ ¬ (claim Catalog.judah Catalog.jerusalem → ∀ p, ofHouse p Catalog.israel → obeys p k) := by
  exact ⟨_,_,decree,fun h => refusal (h appeal _ one)⟩

/-! 1Ma.2.23 1Ma.2.24 1Ma.2.25 1Ma.2.26 | judah modin-ma antiochus-illustrious mathathias-modin | Which distinction is necessary in counting the immediate victims at Modin?
A Jewish worshipper approaches the altar and the king’s agent compels sacrifice. The account makes Mathathias responsible for killing both. With the worshipper and the official distinguished, a count of only one person fails regardless of the common time of the actions. -/
theorem twoDeaths (ofHouse agentOf killed : Talmud.Person → Talmud.Person → Prop)
    (atAltar : Talmud.Person → Catalog.Entry → Prop)
    (man officer : Talmud.Person)
    (localMan : ofHouse man Catalog.judah ∧ atAltar man Catalog.«modin-ma»)
    (envoy : agentOf officer Catalog.«antiochus-illustrious»)
    (apart : man ≠ officer)
    (report : killed Catalog.«mathathias-modin» man ∧ killed Catalog.«mathathias-modin» officer) :
    ∃ x y, x ≠ y ∧ atAltar x Catalog.«modin-ma» ∧ ofHouse x Catalog.judah ∧ agentOf y Catalog.«antiochus-illustrious» ∧ killed Catalog.«mathathias-modin» x ∧ killed Catalog.«mathathias-modin» y := by
  exact ⟨_,_,apart,localMan.2,localMan.1,envoy,report⟩

/-! 1Ma.2.26 1Ma.2.27 1Ma.2.28 Num.25.7 Num.25.14 | mathathias-modin phinehas zimri-h2174g salu zimri | Whom does the narrator invoke as a precedent before the flight into the mountains?
The call to join Mathathias follows the comparison with Phinees. The patronymic of Zamri in Numbers distinguishes him from the later king of Israel. The example belongs to an earlier story and is identified independently of the two deaths at Modin. -/
theorem exampleOfZeal (comparedWith struck son : Talmud.Person → Talmud.Person → Prop)
    (parallel : comparedWith Catalog.«mathathias-modin» Catalog.phinehas)
    (event : struck Catalog.phinehas Catalog.«zimri-h2174g»)
    (family : son Catalog.«zimri-h2174g» Catalog.salu) :
    ∃ p victim, comparedWith Catalog.«mathathias-modin» p ∧ struck p victim ∧ son victim Catalog.salu ∧ victim ≠ Catalog.zimri := by
  exact ⟨_,_,parallel,event,family,by decide⟩

/-! 1Ma.2.29 1Ma.2.30 1Ma.2.31 1Ma.2.32 1Ma.2.33 1Ma.2.34 1Ma.2.35 1Ma.2.36 1Ma.2.37 1Ma.2.38 | jerusalem david antiochus-illustrious | How does refusal to profane the sabbath differ from a report of armed resistance?
Families take refuge in the desert. The force from Jerusalem’s city of David offers life on submission to Antiochus. The refugees refuse the edict but neither throw stones nor close the hiding places. Their refusal and lack of defence occur in the same group of a thousand victims. -/
theorem desert (garrison : Catalog.Entry → Talmud.Person → Prop)
    (refuse : Nat → Talmud.Person → Prop)
    (fight : Nat → Prop)
    (company : Nat)
    (source : garrison Catalog.jerusalem Catalog.david)
    (answer : refuse company Catalog.«antiochus-illustrious»)
    (passive : ¬ fight company) :
    ∃ c, garrison c Catalog.david ∧ ¬ ∀ g, refuse g Catalog.«antiochus-illustrious» → fight g := by
  exact ⟨_,source,fun h => passive (h _ answer)⟩

/-! 1Ma.2.38 1Ma.2.39 1Ma.2.40 1Ma.2.41 | mathathias-modin | What does the resolution after the deaths actually require on the sabbath?
Mathathias and his friends hear and mourn. They fear destruction if everyone declines to fight. Their resolution names a party who attacks them on the sabbath. A rule of defence exactly in that circumstance satisfies the resolution without requiring a first attack on every sabbath. -/
theorem sabbath (hears : Talmud.Person → Prop)
    (news : hears Catalog.«mathathias-modin»)
    (sabbath attacked : Nat → Prop) :
    ∃ p, hears p ∧ ∃ defend : Nat → Prop, (∀ d, sabbath d → attacked d → defend d) ∧ ∀ d, ¬ attacked d → ¬ defend d := by
  exact ⟨_,news,fun d => sabbath d ∧ attacked d,fun _ s a => ⟨s,a⟩,fun _ n h => n h.2⟩

/-! 1Ma.2.42 1Ma.2.43 1Ma.2.44 1Ma.2.45 1Ma.2.46 1Ma.2.47 1Ma.2.48 | assideans israel mathathias-modin | Who joins the movement between the sabbath decision and the recovery of the law?
The text singles out the Assideans among Israel and adds the support of fugitives. Mathathias and his friends then tear down altars and enforce circumcision in Israel. Under the account of the alliance, at least one named group of Israel participates alongside the leader. -/
theorem allies (within joins : Catalog.Entry → Talmud.Person → Prop)
    (actsIn : Talmud.Person → Talmud.Person → Prop)
    (people : within Catalog.assideans Catalog.israel)
    (support : joins Catalog.assideans Catalog.«mathathias-modin»)
    (campaign : actsIn Catalog.«mathathias-modin» Catalog.israel) :
    ∃ g p, within g Catalog.israel ∧ joins g p ∧ actsIn p Catalog.israel := by
  exact ⟨_,_,people,support,campaign⟩

/-! 1Ma.2.49 1Ma.2.50 1Ma.2.51 1Ma.2.52 1Ma.2.53 1Ma.2.54 | mathathias-modin abraham joseph phinehas egypt | Does the dying father’s appeal promise the same office to everyone who is faithful?
Mathathias urges his sons to recall ancestral deeds. Abraham’s trial leads to a reckoning of justice, Joseph’s obedience to rule in Egypt and the zeal of Phinees to priesthood. The three examples link three descriptions of reward to three different recipients. They do not specify one office for all. -/
theorem firstThree (recalls : Talmud.Person → Talmud.Person → Prop)
    (just priest : Talmud.Person → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (listOfFathers : recalls Catalog.«mathathias-modin» Catalog.abraham ∧ recalls Catalog.«mathathias-modin» Catalog.joseph ∧ recalls Catalog.«mathathias-modin» Catalog.phinehas)
    (results : just Catalog.abraham ∧ rules Catalog.joseph Catalog.egypt ∧ priest Catalog.phinehas) :
    ∃ a b c, [a,b,c].Nodup ∧ (recalls Catalog.«mathathias-modin» a ∧ recalls Catalog.«mathathias-modin» b ∧ recalls Catalog.«mathathias-modin» c) ∧ just a ∧ rules b Catalog.egypt ∧ priest c := by
  exact ⟨_,_,_,by decide,listOfFathers,results⟩

/-! 1Ma.2.55 1Ma.2.56 1Ma.2.57 1Ma.2.58 | joshua israel caleb david elijah joshua-h3091j | Who is the Jesus followed by Caleb in the catalogue of ancestors?
Joshua is recalled for fulfilling the word and ruling in Israel, followed by Caleb’s inheritance, David’s throne and the ascent of Elias. The directory distinguishes the leader alongside Caleb from the later high priest of the same name. -/
theorem nextFour (rulesHouse : Talmud.Person → Talmud.Person → Prop)
    (inherits enthroned taken : Talmud.Person → Prop)
    (office : rulesHouse Catalog.joshua Catalog.israel)
    (gifts : inherits Catalog.caleb ∧ enthroned Catalog.david ∧ taken Catalog.elijah) :
    ∃ p a b c, rulesHouse p Catalog.israel ∧ p ≠ Catalog.«joshua-h3091j» ∧ [p,a,b,c].Nodup ∧ inherits a ∧ enthroned b ∧ taken c := by
  exact ⟨_,_,_,_,office,by decide,by decide,gifts⟩

/-! 1Ma.2.59 1Ma.2.60 1Ma.2.61 1Ma.2.62 1Ma.2.63 1Ma.2.64 | hananiah azariah mishael daniel | What diversity of rescue underlies the final appeal for courage?
Ananias, Azarias and Misael are named together in the flame. Daniel follows in the lions’ den. The common inference about trust is drawn from different dangers. Counting named witnesses gives four even though only two rescues are recounted here. -/
theorem twoDangers (fire lions : Talmud.Person → Prop)
    (three : fire Catalog.hananiah ∧ fire Catalog.azariah ∧ fire Catalog.mishael)
    (one : lions Catalog.daniel) :
    ∃ a b c d, [a,b,c,d].Nodup ∧ (fire a ∧ fire b ∧ fire c) ∧ lions d := by
  exact ⟨_,_,_,_,by decide,three,one⟩

/-! 1Ma.2.65 1Ma.2.66 1Ma.2.67 1Ma.2.68 1Ma.2.69 1Ma.2.70 | mathathias-modin simon-thasi machabeus modin-ma israel | Which two tasks does Mathathias leave to different sons before his burial?
Simon is to be heard for counsel, Judas Machabeus to lead the army. The appeal to receive observers of the law and the blessing precede burial at Modin and the mourning of Israel. Both commissions can be traced to the same father without making the counsellor and commander identical. -/
theorem charge (adviser captain mournedBy : Talmud.Person → Talmud.Person → Prop)
    (buried : Talmud.Person → Catalog.Entry → Prop)
    (appointments : adviser Catalog.«mathathias-modin» Catalog.«simon-thasi» ∧ captain Catalog.«mathathias-modin» Catalog.machabeus)
    (burial : buried Catalog.«mathathias-modin» Catalog.«modin-ma» ∧ mournedBy Catalog.«mathathias-modin» Catalog.israel) :
    ∃ p a b, adviser p a ∧ captain p b ∧ a ≠ b ∧ buried p Catalog.«modin-ma» ∧ mournedBy p Catalog.israel := by
  exact ⟨_,_,_,appointments.1,appointments.2,by decide,burial⟩

/-! 1Ma.3.1 1Ma.3.2 1Ma.3.3 1Ma.3.4 1Ma.3.5 1Ma.3.6 1Ma.3.7 1Ma.3.8 1Ma.3.9 | machabeus judah israel | How can the same deeds grieve kings and make Jacob glad?
Judas succeeds with the support of his brothers and his father’s allies. The lion image describes his pursuit of those troubling his people. The cities of Juda see his campaign and the house of Israel rejoices. Taking the opposed reactions to the same deeds seriously distinguishes the two audiences. -/
theorem succession (gladdens campaignsInHouse grieves : Talmud.Person → Talmud.Person → Prop)
    (k : Talmud.Person)
    (city : campaignsInHouse Catalog.machabeus Catalog.judah)
    (joy : gladdens Catalog.machabeus Catalog.israel)
    (loss : grieves Catalog.machabeus k)
    (opposed : ∀ p, grieves Catalog.machabeus p → ¬ gladdens Catalog.machabeus p) :
    ∃ p, campaignsInHouse p Catalog.judah ∧ gladdens p Catalog.israel ∧ grieves p k ∧ k ≠ Catalog.israel := by
  exact ⟨_,city,joy,loss,fun h => opposed _ loss (h.symm ▸ joy)⟩

/-! 1Ma.3.10 1Ma.3.11 1Ma.3.12 | apollonius-sword samaria israel machabeus | How can an object from the defeated army be followed beyond the battle?
Apollonius gathers forces from Samaria against Israel. After his death Judas takes his sword and uses it for the rest of his life. The weapon links the commander who gathered the army to the opponent who survived him. -/
theorem sword (raises : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (owned uses : Talmud.Person → Nat → Prop)
    (levy : raises Catalog.«apollonius-sword» Catalog.samaria Catalog.israel)
    (trophy : ∃ s, owned Catalog.«apollonius-sword» s ∧ uses Catalog.machabeus s) :
    ∃ a b s, a ≠ b ∧ raises a Catalog.samaria Catalog.israel ∧ owned a s ∧ uses b s := by
  obtain ⟨s,h,u⟩ := trophy
  exact ⟨_,_,s,by decide,levy,h,u⟩

/-! 1Ma.3.13 1Ma.3.14 1Ma.3.15 1Ma.3.16 1Ma.3.17 1Ma.3.18 1Ma.3.23 | seron syria israel machabeus bethoron-pass | What becomes of Seron’s boast at Bethoron?
The captain of Syria expects glory for defeating Judas and advances against Israel. At Bethoron the small fasting company voices its fears. Seron’s defeat gives a counterexample to a rule predicting victory solely from the greater force. -/
theorem odds (commands approaches : Talmud.Person → Catalog.Entry → Prop)
    (targets beats : Talmud.Person → Talmud.Person → Prop)
    (size : Talmud.Person → Nat)
    (post : commands Catalog.seron Catalog.syria)
    (enemy : targets Catalog.seron Catalog.israel)
    (passage : approaches Catalog.machabeus Catalog.«bethoron-pass»)
    (odds : size Catalog.machabeus < size Catalog.seron)
    (fall : beats Catalog.machabeus Catalog.seron) :
    ∃ x y, commands x Catalog.syria ∧ targets x Catalog.israel ∧ approaches y Catalog.«bethoron-pass» ∧ size y < size x ∧ beats y x := by
  exact ⟨_,_,post,enemy,passage,odds,fall⟩

/-! 1Ma.3.17 1Ma.3.18 1Ma.3.19 1Ma.3.20 1Ma.3.21 1Ma.3.22 1Ma.3.23 1Ma.3.24 | machabeus | Does the smaller force in the speech require a smaller power of deliverance?
Judas distinguishes the invaders’ purpose from defence of lives and laws. He places strength in heaven and denies that numbers bound deliverance. Suppose deliverance is possible with the larger company and is equally possible at either size. The fear based on fewness cannot rule it out for the smaller company. -/
theorem deliverance (says : Talmud.Person → Prop)
    (sizeSmall sizeLarge : Nat)
    (canDeliver : Nat → Prop)
    (speech : says Catalog.machabeus)
    (equalPower : canDeliver sizeLarge ↔ canDeliver sizeSmall)
    (possible : canDeliver sizeLarge) :
    ∃ p, says p ∧ ¬ (sizeSmall < sizeLarge ∧ ¬ canDeliver sizeSmall) := by
  exact ⟨_,speech,fun h => h.2 (equalPower.mp possible)⟩

/-! 1Ma.3.23 1Ma.3.24 1Ma.3.25 1Ma.3.26 1Ma.3.27 | seron bethoron-pass philistia antiochus-illustrious machabeus | What connects a retreat into Philistine territory with the king’s new levy?
The defeat of Seron is followed by pursuit down Bethoron, eight hundred fallen and survivors in Philistia. News of Judas reaches Antiochus before he summons his forces. In that sequence the pursuit also precedes the levy. -/
theorem flight (fallen : Talmud.Person → Nat)
    (flight : Catalog.Entry → Catalog.Entry → Nat)
    (heard : Talmud.Person → Talmud.Person → Nat)
    (levy : Talmud.Person → Nat)
    (defeat : fallen Catalog.seron = 800)
    (report : flight Catalog.«bethoron-pass» Catalog.philistia < heard Catalog.«antiochus-illustrious» Catalog.machabeus)
    (anger : heard Catalog.«antiochus-illustrious» Catalog.machabeus < levy Catalog.«antiochus-illustrious») :
    ∃ a k, fallen a = 800 ∧ flight Catalog.«bethoron-pass» Catalog.philistia + 2 ≤ levy k := by
  exact ⟨_,Catalog.«antiochus-illustrious»,defeat,by omega⟩

/-! 1Ma.3.27 1Ma.3.28 1Ma.3.29 1Ma.3.30 1Ma.3.31 | antiochus-illustrious persia | Why can a king who has paid a year’s wages still propose to collect tribute in Persia?
Low tribute and the cost of earlier gifts worry Antiochus after he pays the army. If remaining funds and expected revenue fall short of further charges, an additional receipt that does cover the shortfall must be positive. The proposal to travel supplies no report of actual collection. -/
theorem revenue (proposes : Talmud.Person → Catalog.Entry → Prop)
    (balance tribute charges extra : Nat)
    (plan : proposes Catalog.«antiochus-illustrious» Catalog.persia)
    (shortfall : balance + tribute < charges) :
    ∃ k, proposes k Catalog.persia ∧ (charges ≤ balance + tribute + extra → 0 < extra) := by
  exact ⟨_,plan,by omega⟩

/-! 1Ma.3.32 1Ma.3.33 1Ma.3.34 1Ma.3.35 1Ma.3.36 1Ma.3.37 | lysias-regent euphrates egypt antiochus-eupator antiochus-illustrious antioch | Who stays under the regent’s care when the king crosses the Euphrates?
Lysias receives the western charge extending from the Euphrates to the river of Egypt, care of the young Antiochus and half the forces. The elder Antiochus leaves Antioch and crosses with the remaining half. The two bearers of the name have different roles. Either equal share counted twice recovers the force before departure. -/
theorem twoHalves (charge crosses : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (tutor : Talmud.Person → Talmud.Person → Prop)
    (force : Talmud.Person → Nat)
    (total : Nat)
    (region : charge Catalog.«lysias-regent» Catalog.euphrates Catalog.egypt)
    (child : tutor Catalog.«lysias-regent» Catalog.«antiochus-eupator»)
    (route : crosses Catalog.«antiochus-illustrious» Catalog.antioch Catalog.euphrates)
    (split : force Catalog.«lysias-regent» + force Catalog.«antiochus-illustrious» = total)
    (equal : force Catalog.«lysias-regent» = force Catalog.«antiochus-illustrious») :
    ∃ r s k, charge r Catalog.euphrates Catalog.egypt ∧ tutor r s ∧ crosses k Catalog.antioch Catalog.euphrates ∧ s ≠ k ∧ 2 * force k = total := by
  exact ⟨_,_,_,region,child,route,by decide,by omega⟩

/-! 1Ma.3.34 1Ma.3.35 1Ma.3.36 1Ma.3.37 1Ma.3.38 1Ma.3.39 1Ma.3.40 | lysias-regent judea jerusalem israel ptolemee-dorymenus dorymenus nicanor-ma gorgias judah emmaus-camp | How many of the king’s friends are named in the delegation of the order against Jerusalem?
The orders concerning Judea target Israel and the remnant of Jerusalem and envisage resettlement. Lysias chooses Ptolemee son of Dorymenus, Nicanor and Gorgias. The army sent into the district of Juda camps near Emmaus. Naming three envoys of the order proves nothing about completion of the intended resettlement. -/
theorem commission (mandate : Talmud.Person → Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (son selects : Talmud.Person → Talmud.Person → Prop)
    (camp : Talmud.Person → Catalog.Entry → Prop)
    (orders : mandate Catalog.«lysias-regent» Catalog.judea Catalog.jerusalem Catalog.israel)
    (family : son Catalog.«ptolemee-dorymenus» Catalog.dorymenus)
    (officers : selects Catalog.«lysias-regent» Catalog.«ptolemee-dorymenus» ∧ selects Catalog.«lysias-regent» Catalog.«nicanor-ma» ∧ selects Catalog.«lysias-regent» Catalog.gorgias)
    (place : camp Catalog.judah Catalog.«emmaus-camp») :
    ∃ l a b c, mandate l Catalog.judea Catalog.jerusalem Catalog.israel ∧ [a,b,c].Nodup ∧ son a Catalog.dorymenus ∧ (selects l a ∧ selects l b ∧ selects l c) ∧ camp Catalog.judah Catalog.«emmaus-camp» := by
  exact ⟨_,_,_,_,orders,by decide,family,officers,place⟩

/-! 1Ma.3.40 1Ma.3.41 1Ma.3.42 1Ma.3.43 1Ma.3.44 1Ma.3.45 1Ma.3.46 | emmaus-camp israel syria machabeus mizpah jerusalem | How do the purposes of the two assemblies differ?
Around Emmaus merchants come to buy Israelites as captives and forces of Syria join. Judas and his brothers know the threat. With Jerusalem laid waste they gather at Maspha, a place of prayer, to seek mercy as well as to prepare for battle. These are two distinct gathering points oriented toward the same people. -/
theorem assemblies (market intercession : Catalog.Entry → Talmud.Person → Prop)
    (support opposite : Catalog.Entry → Catalog.Entry → Prop)
    (gathers : Talmud.Person → Catalog.Entry → Prop)
    (buyers : market Catalog.«emmaus-camp» Catalog.israel)
    (allies : support Catalog.syria Catalog.«emmaus-camp»)
    (leader : gathers Catalog.machabeus Catalog.mizpah)
    (site : opposite Catalog.mizpah Catalog.jerusalem)
    (prayer : intercession Catalog.mizpah Catalog.israel) :
    ∃ a b, a ≠ b ∧ market a Catalog.israel ∧ support Catalog.syria a ∧ gathers Catalog.machabeus b ∧ opposite b Catalog.jerusalem ∧ intercession b Catalog.israel := by
  exact ⟨_,_,by decide,buyers,allies,leader,site,prayer⟩

/-! 1Ma.3.47 1Ma.3.48 1Ma.3.49 1Ma.3.50 1Ma.3.51 1Ma.3.52 1Ma.3.53 1Ma.3.54 | nazirites | What condition of standing against the nations do the assembled people express?
They fast, expose the books, bring the ornaments and offerings and summon the Nazarites who have completed their days. With the holy place profaned their question about survival makes divine aid necessary. Under that reading even the full observance of these preparations cannot imply standing without aid. -/
theorem petition (called : Catalog.Entry → Prop)
    (aid stand ready : Prop)
    (rites : called Catalog.nazirites)
    (plea : ¬ aid → ¬ stand) : ∃ g, called g ∧ ¬ (ready ∧ stand ∧ ¬ aid) := by
  exact ⟨_,rites,fun h => plea h.2.2 h.2.1⟩

/-! 1Ma.3.55 1Ma.3.56 1Ma.3.57 1Ma.3.58 1Ma.3.59 1Ma.3.60 | machabeus emmaus-camp | What follows for those remaining under the appointed captains south of Emmaus?
Judas appoints officers and orders builders, the betrothed, planters and the fearful home. He then calls for courage by morning while submitting the outcome to heaven. If all those dismissed leave, a person still present belongs to none of the four categories. -/
theorem dismissals (stationed : Talmud.Person → Catalog.Entry → Prop)
    (build pledged plant afraid remains : Nat → Prop)
    (camp : stationed Catalog.machabeus Catalog.«emmaus-camp»)
    (order : ∀ p, build p ∨ pledged p ∨ plant p ∨ afraid p → ¬ remains p) :
    ∃ k, stationed k Catalog.«emmaus-camp» ∧ ∀ p, remains p → ¬ build p ∧ ¬ pledged p ∧ ¬ plant p ∧ ¬ afraid p := by
  refine ⟨_,camp,?_⟩
  grind

/-! 1Ma.4.1 1Ma.4.2 1Ma.4.3 1Ma.4.4 1Ma.4.5 1Ma.4.6 1Ma.4.7 | gorgias judah machabeus emmaus-camp | Did finding an empty camp establish that Judas had fled from Gorgias?
Gorgias goes by night against the Jewish camp while Judas moves against Emmaus. Finding no one, Gorgias searches the mountains. At daybreak Judas appears on the plain with three thousand. Even the five thousand men of the night force, before counting horsemen, outnumber that company by two thousand. -/
theorem emptyCamp (raids : Talmud.Person → Talmud.Person → Prop)
    (moves : Talmud.Person → Catalog.Entry → Prop)
    (night dawn : Talmud.Person → Nat)
    (vacantTo onPlain : Talmud.Person → Prop)
    (aim : raids Catalog.gorgias Catalog.judah)
    (other : moves Catalog.machabeus Catalog.«emmaus-camp»)
    (absence : vacantTo Catalog.gorgias)
    (appearance : onPlain Catalog.machabeus)
    (counts : night Catalog.gorgias = 5000 ∧ dawn Catalog.machabeus = 3000) :
    ∃ a b, raids a Catalog.judah ∧ moves b Catalog.«emmaus-camp» ∧ vacantTo a ∧ onPlain b ∧ night a = dawn b + 2000 := by
  exact ⟨_,_,aim,other,absence,appearance,by omega⟩

/-! 1Ma.4.8 1Ma.4.9 1Ma.4.10 1Ma.4.11 | machabeus pharaoh red-sea israel | What use does Judas make of the earlier rescue at the Red Sea?
The appeal to remember names Pharaoh as pursuer and the Red Sea as the site of the fathers’ rescue. It grounds a call to pray for Israel in the current danger. The earlier rescue is a counterexample to the claim that a great pursuing army invariably excludes deliverance. -/
theorem remember (recalls : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (pursues : Talmud.Person → Catalog.Entry → Prop)
    (saved : Talmud.Person → Catalog.Entry → Prop)
    (appeal : recalls Catalog.machabeus Catalog.pharaoh Catalog.«red-sea»)
    (pursuit : pursues Catalog.pharaoh Catalog.«red-sea»)
    (ancestors : saved Catalog.israel Catalog.«red-sea») :
    ∃ p k, recalls p k Catalog.«red-sea» ∧ ¬ ∀ site, pursues k site → ¬ saved Catalog.israel site := by
  exact ⟨_,_,appeal,fun h => h _ pursuit ancestors⟩

/-! 1Ma.4.12 1Ma.4.13 1Ma.4.14 1Ma.4.15 1Ma.4.16 | machabeus gezeron idumea ashdod jabneel | Are the three thousand fallen assigned to just one of the named plains?
After the trumpet and rout the pursuit reaches Gezeron and the plains of Idumea, Azotus and Jamnia. Judas returns with his men. The text gives a combined figure. Even if the four named places exhaust a partition of that figure, no one place can be assigned the entire loss from the total alone. -/
theorem pursuit (reached : Talmud.Person → Catalog.Entry → Prop)
    (route : reached Catalog.machabeus Catalog.gezeron ∧ reached Catalog.machabeus Catalog.idumea ∧ reached Catalog.machabeus Catalog.ashdod ∧ reached Catalog.machabeus Catalog.jabneel) :
    ∃ p, (reached p Catalog.gezeron ∧ reached p Catalog.idumea ∧ reached p Catalog.ashdod ∧ reached p Catalog.jabneel) ∧ ∃ a b c d : Nat, a + b + c + d = 3000 ∧ a < 3000 ∧ b < 3000 ∧ c < 3000 ∧ d < 3000 := by
  exact ⟨_,route,750,750,750,750,by decide⟩

/-! 1Ma.4.16 1Ma.4.17 1Ma.4.18 1Ma.4.19 1Ma.4.20 1Ma.4.21 1Ma.4.22 1Ma.4.23 1Ma.4.24 1Ma.4.25 | machabeus gorgias israel | When does taking the sea purple become consistent with Judas’s earlier prohibition?
Judas warns against taking spoils while Gorgias remains nearby. Smoke reveals the burning camp. Seeing Judas ready on the plain, the opposing force flees. Gold, silver and purple of the sea are taken after the flight, before the thanksgiving for Israel’s deliverance. The ban need only apply to the first interval. -/
theorem smoke (warn takesPurple flees thanksgivingOf : Talmud.Person → Nat)
    (danger : warn Catalog.machabeus < flees Catalog.gorgias)
    (safe : flees Catalog.gorgias < takesPurple Catalog.machabeus)
    (hymn : takesPurple Catalog.machabeus < thanksgivingOf Catalog.israel) :
    warn Catalog.machabeus < takesPurple Catalog.machabeus ∧ flees Catalog.gorgias < thanksgivingOf Catalog.israel := by
  omega

/-! 1Ma.4.26 1Ma.4.27 1Ma.4.28 1Ma.4.29 1Ma.4.34 | lysias-regent israel machabeus bethoron-pass judea | How does the size of the new levy compare with the force meeting it?
The report of failure in Israel brings Lysias back the next year. At Bethoron in Judea Judas has ten thousand. The sixty thousand chosen men alone amount to six times that force. The stated loss of five thousand amounts to half the size of Judas’s company. It need not denote the five thousand horsemen. -/
theorem numbers (failureAgainst : Talmud.Person → Talmud.Person → Prop)
    (meetsIn : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (chosen company fallen : Talmud.Person → Nat)
    (report : failureAgainst Catalog.«lysias-regent» Catalog.israel)
    (place : meetsIn Catalog.machabeus Catalog.«bethoron-pass» Catalog.judea)
    (n : chosen Catalog.«lysias-regent» = 60000 ∧ company Catalog.machabeus = 10000 ∧ fallen Catalog.«lysias-regent» = 5000) :
    ∃ a b, failureAgainst a Catalog.israel ∧ meetsIn b Catalog.«bethoron-pass» Catalog.judea ∧ chosen a = 6 * company b ∧ 2 * fallen a = company b := by
  exact ⟨_,_,report,place,by omega,by omega⟩

/-! 1Ma.4.30 1Ma.4.31 1Ma.4.32 1Ma.4.33 | david israel jonathan saul | Which earlier rescues enter the prayer before battle?
The address to the saviour of Israel recalls David and the action of Jonathan son of Saul with his armourbearer. The request for the army to be handed over and the prospect of praise follow these examples. Two different named agents serve as precedents for the same people. -/
theorem examples (helpedHouse son : Talmud.Person → Talmud.Person → Prop)
    (first : helpedHouse Catalog.david Catalog.israel)
    (second : helpedHouse Catalog.jonathan Catalog.israel)
    (family : son Catalog.jonathan Catalog.saul) :
    ∃ a b, a ≠ b ∧ helpedHouse a Catalog.israel ∧ helpedHouse b Catalog.israel ∧ son b Catalog.saul := by
  exact ⟨_,_,by decide,first,second,family⟩

/-! 1Ma.4.34 1Ma.4.35 1Ma.4.36 1Ma.4.37 1Ma.4.38 1Ma.4.39 1Ma.4.40 1Ma.4.41 | lysias-regent judah antioch judea machabeus jerusalem | Does the departure of Lysias mean that all opposition has left Jerusalem?
After seeing the Jews’ resolve Lysias goes to Antioch to recruit for a return to Judea. Judas and his brothers ascend Sion, mourn the state of the sanctuary and still have to post men against the castle during the cleansing. A retreat in the field is compatible with a continuing local threat. -/
theorem guardAtFortress (facesHouse : Talmud.Person → Talmud.Person → Prop)
    (recruits : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (opposesCastle : Talmud.Person → Catalog.Entry → Prop)
    (battle : facesHouse Catalog.«lysias-regent» Catalog.judah)
    (plan : recruits Catalog.«lysias-regent» Catalog.antioch Catalog.judea)
    (guard : opposesCastle Catalog.machabeus Catalog.jerusalem) :
    ¬ ∀ p, facesHouse p Catalog.judah → recruits p Catalog.antioch Catalog.judea → ∀ q, ¬ opposesCastle q Catalog.jerusalem := by
  exact fun h => h _ battle plan _ guard

/-! 1Ma.4.42 1Ma.4.43 1Ma.4.44 1Ma.4.45 1Ma.4.46 1Ma.4.47 1Ma.4.48 |  | What question is left unresolved even as the new altar is built?
The chosen priests cleanse the holy places. The profaned altar is pulled down, its stones kept for a prophetic answer and whole stones used for the replacement. If stones still set aside are unavailable to the builders, a stone in the new altar cannot be one of those awaiting an answer. -/
theorem stones (kept used : Nat → Prop)
    (oldStones : ∃ s, kept s)
    (newStones : ∃ s, used s)
    (reserve : ∀ s, kept s → ¬ used s) : ∃ a b, kept a ∧ used b ∧ a ≠ b := by
  grind

/-! 1Ma.4.47 1Ma.4.48 1Ma.4.49 1Ma.4.50 1Ma.4.51 1Ma.4.52 1Ma.4.53 1Ma.4.54 1Ma.4.55 1Ma.1.57 1Ma.1.58 1Ma.1.59 1Ma.1.60 1Ma.1.61 1Ma.1.62 | chislev | How precisely does the day of sacrifice correspond to the earlier desecration?
After the new altar, vessels, lamps, loaves and veils are ready, the people dedicate the altar with song. The twenty-fifth of Casleu in year 148 corresponds to the earlier sacrifice on the twenty-fifth in 145. The installation on the fifteenth marks a different day of that month. -/
theorem anniversary (earlier later installation : Catalog.Entry → Nat)
    (y z : Nat)
    (days : earlier Catalog.chislev = 25 ∧ later Catalog.chislev = 25 ∧ installation Catalog.chislev = 15)
    (dates : y = 145 ∧ z = 148) :
    ∃ m, earlier m = later m ∧ installation m ≠ later m ∧ z = y + 3 := by
  exact ⟨Catalog.chislev,by omega,by omega,by omega⟩

/-! 1Ma.4.56 1Ma.4.57 1Ma.4.58 1Ma.4.59 | machabeus israel chislev | What part of the inaugural celebration is repeated by decree?
Eight days of offerings and joy accompany the renewed building. Judas, his brothers and the assembly of Israel prescribe the same span annually from the twenty-fifth of Casleu. Counting the opening day gives offsets zero through seven, with no assumption about the length of that month. -/
theorem eightDays (decree : Talmud.Person → Talmud.Person → Catalog.Entry → Nat → Prop)
    (rule : decree Catalog.machabeus Catalog.israel Catalog.chislev 25) :
    ∃ p, decree p Catalog.israel Catalog.chislev 25 ∧ ∀ d : Nat, d < 8 ↔ d ≤ 7 := by
  exact ⟨_,rule,by omega⟩

/-! 1Ma.4.60 1Ma.4.61 | jerusalem beth-zur idumea | What are the two geographic objects of the concluding precautions?
Walls and towers protect Sion from renewed trampling. A garrison and the securing of Bethsura provide defence against Idumea. The two site keys keep the sanctuary and frontier positions distinct. -/
theorem defences (walls : Catalog.Entry → Prop)
    (defend : Catalog.Entry → Catalog.Entry → Prop)
    (upper : walls Catalog.jerusalem)
    (frontier : defend Catalog.«beth-zur» Catalog.idumea) :
    ∃ a b, a ≠ b ∧ walls a ∧ defend b Catalog.idumea := by
  exact ⟨_,_,by decide,upper,frontier⟩

end Bible.MachabeesOpening

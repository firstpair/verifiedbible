import Bible.Catalog

namespace Bible.NehemiahWall

-- The families and towns of the people as Nehemias found them recorded (7:8–38).
def laity : List (String × Nat) :=
  [("Pharos", 2172), ("Sephatia", 372), ("Area", 652), ("Phahath Moab", 2818), ("Elam", 1254), ("Zethua", 845),
   ("Zachai", 760), ("Bannui", 648), ("Bebai", 628), ("Azgad", 2322), ("Adonicam", 667), ("Beguai", 2067),
   ("Adin", 655), ("Ater", 98), ("Hasem", 328), ("Besai", 324), ("Hareph", 112), ("Gabaon", 95),
   ("Bethlehem and Netupha", 188), ("Anathoth", 128), ("Bethazmoth", 42), ("Cariathiarim", 743),
   ("Rama and Geba", 621), ("Machmas", 122), ("Bethel and Hai", 123), ("the other Nebo", 52),
   ("the other Elam", 1254), ("Harem", 320), ("Jericho", 345), ("Lod", 721), ("Senaa", 3930)]

-- Priests, Levites, singers, porters, Nathinites and the unproven families (7:39–62).
def clergy : List Nat := [973, 1052, 1247, 1017, 74, 148, 138, 392, 642]

/-! Neh.1.1 Neh.1.2 Neh.1.3 Neh.1.4 | nehemiah hacaliah hanani-h2607j judah susa chislev jerusalem | Where does Nehemias learn what happened to Jerusalem?
Hanani brings the news to the son of Helchias in Susa in Casleu. The wall and gates reported damaged are in Jerusalem. The location of the report and the location of the damage are different. -/
theorem news (father : Talmud.Person → Talmud.Person)
    (fromPeople : Talmud.Person → Talmud.Person)
    (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (location : Talmud.Person → Catalog.Entry)
    (damaged : Catalog.Entry → Prop)
    (family : father Catalog.nehemiah = Catalog.hacaliah)
    (party : fromPeople Catalog.«hanani-h2607j» = Catalog.judah)
    (palace : location Catalog.nehemiah = Catalog.susa)
    (news : hears Catalog.nehemiah Catalog.«hanani-h2607j» Catalog.chislev Catalog.jerusalem)
    (ruin : damaged Catalog.jerusalem) :
    ∃ listener visitor city, father listener = Catalog.hacaliah ∧ fromPeople visitor = Catalog.judah ∧
    hears listener visitor Catalog.chislev city ∧ damaged city ∧ city ≠ location listener := by
  refine ⟨_,_,_,family,party,news,ruin,?_⟩
  rw [palace]
  decide

/-! Neh.1.5 Neh.1.6 Neh.1.7 Neh.1.8 Neh.1.9 Neh.1.10 Neh.1.11 | moses israel | What conditions accompany the promise of gathering?
The word to Moses concerns Israel even in distant exile. It mentions return and keeping the commandments. A model with return but no observance shows why dropping the second condition would strengthen the promise. -/
theorem gather (promised : Talmud.Person → Talmud.Person → Prop)
    (returns obeys gathered : Prop)
    (word : promised Catalog.moses Catalog.israel)
    (terms : promised Catalog.moses Catalog.israel → returns ∧ obeys → gathered) :
    (returns → obeys → gathered) ∧ ¬ (∀ a b c : Prop, (a ∧ b → c) → a → c) := by
  exact ⟨fun a b => terms word ⟨a,b⟩, fun h => h True False False And.right trivial⟩

/-! Neh.1.1 Neh.2.1 Neh.2.2 Neh.2.3 Neh.2.4 Neh.2.5 Neh.2.6 Neh.2.7 Neh.2.8 | artaxerxes chislev abib judah judea euphrates asaph-h0623j | Can both dates be year twenty while the letters have separate purposes?
The royal date in Nisan shares the year number of the news in Casleu. The letters to the governors beyond the river concern passage to Judea. The request to Asaph concerns timber. The calendar comparison is developed separately in ReturnAgreements. -/
theorem nisan (year : Talmud.Person → Catalog.Entry → Nat)
    (district : Talmud.Person → Catalog.Entry)
    (passage : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (timber : Talmud.Person → Talmud.Person → Prop)
    (earlier : year Catalog.artaxerxes Catalog.chislev = 20)
    (audience : year Catalog.artaxerxes Catalog.abib = 20)
    (land : district Catalog.judah = Catalog.judea)
    (letters : passage Catalog.artaxerxes Catalog.euphrates Catalog.judea)
    (forest : timber Catalog.artaxerxes Catalog.«asaph-h0623j») :
    year Catalog.artaxerxes Catalog.chislev = year Catalog.artaxerxes Catalog.abib ∧ Catalog.chislev ≠ Catalog.abib ∧
    passage Catalog.artaxerxes Catalog.euphrates (district Catalog.judah) ∧ timber Catalog.artaxerxes Catalog.«asaph-h0623j» := by
  rw [land]
  exact ⟨earlier.trans audience.symm,by decide,letters,forest⟩

/-! Neh.2.9 Neh.2.10 | euphrates sanballat horonites tobiah ammon israel | Which two hearers object after the letters are delivered?
After the handover to the governors beyond the river, Sanaballat the Horonite and Tobias the Ammonite are both troubled by the effort for Israel. The directory separates this Tobias from the family in the book of Tobias. -/
theorem grieved (group : Talmud.Person → Catalog.Entry)
    (objects : Talmud.Person → Talmud.Person → Prop)
    (letters : Catalog.Entry → Prop)
    (handover : letters Catalog.euphrates)
    (first : group Catalog.sanballat = Catalog.horonites)
    (second : group Catalog.tobiah = Catalog.ammon)
    (news : ∀ p ∈ [Catalog.sanballat,Catalog.tobiah], objects p Catalog.israel) :
    letters Catalog.euphrates ∧ ∃ p q, objects p Catalog.israel ∧ objects q Catalog.israel ∧ group p ≠ group q := by
  refine ⟨handover,Catalog.sanballat,Catalog.tobiah,news _ (by decide),news _ (by decide),?_⟩
  rw [first,second]
  decide

/-! Neh.2.11 Neh.2.12 Neh.2.13 Neh.2.14 Neh.2.15 Neh.2.16 | nehemiah jerusalem valley-gate dragon-spring dung-gate fountain-gate shelah-h7975a judah | Where does the night inspection return after passing the fountain and aqueduct?
The survey leaves Jerusalem by the valley gate and comes back there. The dragon fountain and the fountain gate occur at different stops. The rider reports that his mount cannot pass by the aqueduct. He has yet to tell the people of Juda his purpose. -/
theorem byNight (route : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (ride : route Catalog.nehemiah Catalog.jerusalem = [Catalog.«valley-gate»,Catalog.«dragon-spring»,Catalog.«dung-gate»,Catalog.«fountain-gate»,Catalog.«shelah-h7975a»,Catalog.«valley-gate»])
    (informed : Talmud.Person → Talmud.Person → Prop)
    (silence : ¬ informed Catalog.nehemiah Catalog.judah) :
    let stops := route Catalog.nehemiah Catalog.jerusalem
    stops.head? = stops.getLast? ∧ stops[1]? ≠ stops[3]? ∧ stops[4]? = some Catalog.«shelah-h7975a» ∧
    (stops.take 5).Nodup ∧ ¬ stops.Nodup ∧ ¬ informed Catalog.nehemiah Catalog.judah := by
  rw [ride]
  exact ⟨rfl,by decide,rfl,by decide,by decide,silence⟩

/-! Neh.2.17 Neh.2.18 Neh.2.19 Neh.2.20 | sanballat horonites tobiah ammon geshem arabia jerusalem | How does the answer apply to the three mockers?
The list joins Gossem the Arabian to the Horonite and Ammonite. The reply denies each of them a share, a right and a memorial in Jerusalem. -/
theorem noPart (group : Talmud.Person → Catalog.Entry)
    (humiliates : Talmud.Person → Prop)
    (share right memory : Talmud.Person → Catalog.Entry → Prop)
    (first : group Catalog.sanballat = Catalog.horonites)
    (second : group Catalog.tobiah = Catalog.ammon)
    (third : group Catalog.geshem = Catalog.arabia)
    (mock : ∀ p ∈ [Catalog.sanballat,Catalog.tobiah,Catalog.geshem], humiliates p)
    (answer : ∀ p, humiliates p → ¬ share p Catalog.jerusalem ∧ ¬ right p Catalog.jerusalem ∧ ¬ memory p Catalog.jerusalem) :
    ([Catalog.sanballat,Catalog.tobiah,Catalog.geshem].map group).Nodup ∧
    ¬ share Catalog.sanballat Catalog.jerusalem ∧ ¬ right Catalog.tobiah Catalog.jerusalem ∧ ¬ memory Catalog.geshem Catalog.jerusalem := by
  simp only [List.map_cons,List.map_nil,first,second,third]
  exact ⟨by decide,(answer _ (mock _ (by decide))).1,(answer _ (mock _ (by decide))).2.1,(answer _ (mock _ (by decide))).2.2⟩

/-! Neh.3.1 Neh.3.2 Neh.3.3 Neh.3.4 Neh.3.5 Neh.3.6 Neh.3.7 Neh.3.8 Neh.3.9 Neh.3.10 Neh.3.11 Neh.3.12 Neh.3.13 Neh.3.14 | eliashib-h0475m sheep-gate tower-of-hananel tower-of-the-hundred imri-h0566h jericho zaccur-h2139l fish-gate hakkoz-h6976j meremoth senaah uriah-h0223h baana-h1195i berechiah-h1296k meshezabel-h4898g meshullam zadok-h6659j tekoa besodeiah joiada-h3111g meshullam-h4918s paseah-h6454i yeshanah-gate euphrates gibeon jadon melatiah meronothite mizpah broad-wall hananiah-h2608s harhaiah jerusalem uzziel-h5816l hur-h2354i rephaiah-h7509j harumaph hashabneiah hattush-h2407i jedaiah-h3042h harim-h2766i hasshub-h2815h malchijah-h4441m pahath-moab-h6355h tower-of-the-ovens hallohesh shallum-h7967q dung-gate hanun-h2586h valley-gate zanoah beth-haccherem malchijah-h4441n rechab-h7394i | Where do the five gates occur in the first half of the repair account?
The rows group the indexed keys of verses 1 through 14. The flock gate comes first, the fish gate shares its verse with Asnaa and Marimuth, and the stretch begun at the valley gate reaches the dung gate mentioned again in the next verse. -/
theorem gates (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (entries : rows = [
     [.inl Catalog.«eliashib-h0475m»,.inr Catalog.«sheep-gate»,.inr Catalog.«tower-of-hananel»,.inr Catalog.«tower-of-the-hundred»],
     [.inl Catalog.«imri-h0566h»,.inr Catalog.jericho,.inl Catalog.«zaccur-h2139l»],
     [.inr Catalog.«fish-gate»,.inl Catalog.«hakkoz-h6976j»,.inl Catalog.meremoth,.inl Catalog.senaah,.inl Catalog.«uriah-h0223h»],
     [.inl Catalog.«baana-h1195i»,.inl Catalog.«berechiah-h1296k»,.inl Catalog.«meshezabel-h4898g»,.inl Catalog.meshullam,.inl Catalog.«zadok-h6659j»],
     [.inr Catalog.tekoa],
     [.inl Catalog.besodeiah,.inl Catalog.«joiada-h3111g»,.inl Catalog.«meshullam-h4918s»,.inl Catalog.«paseah-h6454i»,.inr Catalog.«yeshanah-gate»],
     [.inr Catalog.euphrates,.inr Catalog.gibeon,.inl Catalog.jadon,.inl Catalog.melatiah,.inr Catalog.meronothite,.inr Catalog.mizpah],
     [.inr Catalog.«broad-wall»,.inl Catalog.«hananiah-h2608s»,.inl Catalog.harhaiah,.inr Catalog.jerusalem,.inl Catalog.«uzziel-h5816l»],
     [.inl Catalog.«hur-h2354i»,.inr Catalog.jerusalem,.inl Catalog.«rephaiah-h7509j»],
     [.inl Catalog.harumaph,.inl Catalog.hashabneiah,.inl Catalog.«hattush-h2407i»,.inl Catalog.«jedaiah-h3042h»],
     [.inl Catalog.«harim-h2766i»,.inl Catalog.«hasshub-h2815h»,.inl Catalog.«malchijah-h4441m»,.inl Catalog.«pahath-moab-h6355h»,.inr Catalog.«tower-of-the-ovens»],
     [.inl Catalog.hallohesh,.inr Catalog.jerusalem,.inl Catalog.«shallum-h7967q»],
     [.inr Catalog.«dung-gate»,.inl Catalog.«hanun-h2586h»,.inr Catalog.«valley-gate»,.inr Catalog.zanoah],
     [.inr Catalog.«beth-haccherem»,.inr Catalog.«dung-gate»,.inl Catalog.«malchijah-h4441n»,.inl Catalog.«rechab-h7394i»]]) :
    let found := fun (n : Nat) (place : Catalog.Entry) => (rows[n]?.getD []).contains (.inr place)
    rows.length = 14 ∧ found 0 Catalog.«sheep-gate» ∧ found 2 Catalog.«fish-gate» ∧ found 5 Catalog.«yeshanah-gate» ∧
    found 12 Catalog.«valley-gate» ∧ found 12 Catalog.«dung-gate» ∧ found 13 Catalog.«dung-gate» ∧
    .inl Catalog.senaah ∈ rows[2]?.getD [] ∧ .inl Catalog.meremoth ∈ rows[2]?.getD [] := by
  rw [entries]
  decide

/-! Neh.3.15 Neh.3.16 Neh.3.17 Neh.3.18 Neh.3.19 Neh.3.20 Neh.3.21 Neh.3.22 Neh.3.23 Neh.3.24 Neh.3.25 Neh.3.26 Neh.3.27 Neh.3.28 Neh.3.29 Neh.3.30 Neh.3.31 | col-hozeh-h3626g david fountain-gate mizpah shallum-h7968 shelah-h7975a azbuk beth-zur nehemiah-h5166i bani-h1137l hashabiah-h2811n keilah levi rehum-h7348g bavvai henadad-h2582h ezer-h5829i jeshua-h3442l baruch-h1263g eliashib-h0475m zabbai-h2079h hakkoz-h6976j meremoth uriah-h0223h jordan ananiah azariah-h5838w benjamin-h1144j hasshub-h2815i maaseiah-h4641p binnui-h1131k henadad-h2582i palal parosh-h6551i pedaiah-h6305j uzai nathinites-temple ophel water-gate tekoa horse-gate east-gate immer-h0564j shecaniah-h7935l shemaiah-h8098r zadok-h6659k berechiah-h1296k hananiah-h2608g hanun-h2586i malchijah-h4441o meshullam muster-gate shelemiah-h8018i zalaph sheep-gate | How does the repair list run from the fountain gate back to the flock gate?
The first row includes the pool of Siloe. The priests from the Jordan appear before the Nathinites at the water gate. In Douay numbering the goldsmith’s son and judgment gate are in verse 30. Verse 31 closes the circuit. -/
theorem roundAgain (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (entries : rows = [
     [.inl Catalog.«col-hozeh-h3626g»,.inl Catalog.david,.inr Catalog.«fountain-gate»,.inr Catalog.mizpah,.inl Catalog.«shallum-h7968»,.inr Catalog.«shelah-h7975a»],
     [.inl Catalog.azbuk,.inr Catalog.«beth-zur»,.inl Catalog.david,.inl Catalog.«nehemiah-h5166i»],
     [.inl Catalog.«bani-h1137l»,.inl Catalog.«hashabiah-h2811n»,.inr Catalog.keilah,.inl Catalog.levi,.inl Catalog.«rehum-h7348g»],
     [.inl Catalog.bavvai,.inl Catalog.«henadad-h2582h»,.inr Catalog.keilah],
     [.inl Catalog.«ezer-h5829i»,.inl Catalog.«jeshua-h3442l»,.inr Catalog.mizpah],
     [.inl Catalog.«baruch-h1263g»,.inl Catalog.«eliashib-h0475m»,.inl Catalog.«zabbai-h2079h»],
     [.inl Catalog.«eliashib-h0475m»,.inl Catalog.«hakkoz-h6976j»,.inl Catalog.meremoth,.inl Catalog.«uriah-h0223h»],
     [.inr Catalog.jordan],
     [.inl Catalog.ananiah,.inl Catalog.«azariah-h5838w»,.inl Catalog.«benjamin-h1144j»,.inl Catalog.«hasshub-h2815i»,.inl Catalog.«maaseiah-h4641p»],
     [.inl Catalog.«azariah-h5838w»,.inl Catalog.«binnui-h1131k»,.inl Catalog.«henadad-h2582i»],
     [.inl Catalog.palal,.inl Catalog.«parosh-h6551i»,.inl Catalog.«pedaiah-h6305j»,.inl Catalog.uzai],
     [.inr Catalog.«nathinites-temple»,.inr Catalog.ophel,.inr Catalog.«water-gate»],
     [.inr Catalog.ophel,.inr Catalog.tekoa],
     [.inr Catalog.«horse-gate»],
     [.inr Catalog.«east-gate»,.inl Catalog.«immer-h0564j»,.inl Catalog.«shecaniah-h7935l»,.inl Catalog.«shemaiah-h8098r»,.inl Catalog.«zadok-h6659k»],
     [.inl Catalog.«berechiah-h1296k»,.inl Catalog.«hananiah-h2608g»,.inl Catalog.«hanun-h2586i»,.inl Catalog.«malchijah-h4441o»,.inl Catalog.meshullam,.inr Catalog.«muster-gate»,.inr Catalog.«nathinites-temple»,.inl Catalog.«shelemiah-h8018i»,.inl Catalog.zalaph],
     [.inr Catalog.«sheep-gate»]]) :
    let line := fun n : Nat => rows[n-15]?.getD []
    rows.length = 17 ∧ .inr Catalog.«fountain-gate» ∈ line 15 ∧ .inr Catalog.«shelah-h7975a» ∈ line 15 ∧
    .inr Catalog.jordan ∈ line 22 ∧ .inr Catalog.«water-gate» ∈ line 26 ∧
    .inl Catalog.«malchijah-h4441o» ∈ line 30 ∧ .inr Catalog.«muster-gate» ∈ line 30 ∧ line 31 = [.inr Catalog.«sheep-gate»] := by
  rw [entries]
  decide

/-! Neh.4.1 Neh.4.2 Neh.4.3 Neh.4.4 Neh.4.5 Neh.4.6 | sanballat samaria tobiah ammon judah | What does the half-way report establish in spite of the mockery?
Sanaballat addresses the Samaritans and Tobias the Ammonite joins him in mocking Juda. Reading the report as half the intended height gives positive progress with as much still to do as has been done. -/
theorem half (addresses : Talmud.Person → Catalog.Entry → Prop)
    (country : Talmud.Person → Catalog.Entry)
    (mock : Talmud.Person → Talmud.Person → Prop)
    (crowd : addresses Catalog.sanballat Catalog.samaria)
    (origin : country Catalog.tobiah = Catalog.ammon)
    (words : ∀ p ∈ [Catalog.sanballat,Catalog.tobiah], mock p Catalog.judah)
    (built height : Nat)
    (half : 2 * built = height)
    (wall : 0 < height) :
    addresses Catalog.sanballat Catalog.samaria ∧ (∃ p, country p = Catalog.ammon ∧ mock p Catalog.judah) ∧
    0 < built ∧ built < height ∧ height - built = built := by
  exact ⟨crowd,⟨_,origin,words _ (by decide)⟩,by omega,by omega,by omega⟩

/-! Neh.4.7 Neh.4.8 Neh.4.9 Neh.4.10 Neh.4.11 Neh.4.12 Neh.4.13 Neh.4.14 Neh.4.15 | sanballat tobiah arabia ammon ashdod judah jerusalem | Does prayer replace the watch on the wall?
The threat to Jerusalem brings together the two leaders with the Arabians, Ammonites and Azotians. The people of Juda both pray and keep watch. The response excludes a rule that prayer displaces practical precautions. -/
theorem watch (opposition : List (Sum Talmud.Person Catalog.Entry))
    (enemies : opposition = [.inl Catalog.sanballat,.inl Catalog.tobiah,.inr Catalog.arabia,.inr Catalog.ammon,.inr Catalog.ashdod])
    (pray : Talmud.Person → Prop)
    (guard : Talmud.Person → Catalog.Entry → Prop)
    (appeal : pray Catalog.judah)
    (wall : guard Catalog.judah Catalog.jerusalem) :
    opposition.Nodup ∧ ¬ (∀ p, pray p → ¬ guard p Catalog.jerusalem) := by
  rw [enemies]
  exact ⟨by decide,fun rule => rule _ appeal wall⟩

/-! Neh.4.16 Neh.4.17 Neh.4.18 Neh.4.19 Neh.4.20 Neh.4.21 Neh.4.22 Neh.4.23 | judah jerusalem | What is divided between the guards and builders, and what is shared?
Half the young men work and half stand ready in Juda. The instruction to spend the night in Jerusalem applies to the whole company. Given an equal division, the number staying is twice the number working. -/
theorem oneHand (men : Talmud.Person → Nat)
    (stay : Catalog.Entry → Nat)
    (workers guard : Nat)
    (division : men Catalog.judah = workers + guard)
    (equal : workers = guard)
    (night : stay Catalog.jerusalem = men Catalog.judah) :
    stay Catalog.jerusalem = 2 * workers ∧ (0 < workers → guard < stay Catalog.jerusalem) := by
  omega

/-! Neh.5.1 Neh.5.2 Neh.5.3 Neh.5.4 Neh.5.5 | judah | Which two pressures lead families to give up control of their fields?
The complaints in Juda include a mortgage to obtain grain and borrowing for the royal tribute. The text supplies reasons for both forms of loss without assigning both reasons to every household. -/
theorem cry (Family : Type)
    (belongs : Family → Talmud.Person → Prop)
    (grain tribute pledged : Family → Prop)
    (famine : ∃ p, belongs p Catalog.judah ∧ grain p)
    (tax : ∃ p, belongs p Catalog.judah ∧ tribute p)
    (cost : ∀ p, grain p ∨ tribute p → pledged p) :
    (∃ p, belongs p Catalog.judah ∧ pledged p ∧ grain p) ∧ ∃ q, belongs q Catalog.judah ∧ pledged q ∧ tribute q := by
  obtain ⟨p,b,g⟩ := famine
  obtain ⟨q,c,t⟩ := tax
  exact ⟨⟨_,b,cost p (.inl g),g⟩,_,c,cost q (.inr t),t⟩

/-! Neh.5.6 Neh.5.7 Neh.5.8 Neh.5.9 Neh.5.10 Neh.5.11 Neh.5.12 Neh.5.13 | judah gentile | What does restitution of a hundredth require for a loan in integral units?
After recalling the redemption of Jews sold to the nations, Nehemias calls for restitution. For one kind of goods measured in multiples of a hundred, returning the hundredth leaves ninety-nine equal parts. This reckoning does not assume a period of interest. -/
theorem hundredth (redeemed : Talmud.Person → Catalog.Entry → Prop)
    (earlier : redeemed Catalog.judah Catalog.gentile)
    (amount part : Nat)
    (units : amount = 100 * part) :
    redeemed Catalog.judah Catalog.gentile ∧ amount / 100 = part ∧ amount - part = 99 * part := by
  exact ⟨earlier,by omega,by omega⟩

/-! Neh.5.14 Neh.5.15 Neh.5.16 Neh.5.17 Neh.5.18 Neh.5.19 | judah nehemiah artaxerxes judea | How do the named years agree with the twelve-year interval?
Artaxerxes’ twentieth and thirty-second years bound Nehemias’s term in Juda. Counting elapsed years gives twelve. Counting both endpoint labels would give thirteen. -/
theorem twelveYears (term : Talmud.Person → Catalog.Entry → Nat × Nat)
    (governor : Talmud.Person → Talmud.Person)
    (appointment : governor Catalog.judah = Catalog.nehemiah)
    (dates : term Catalog.artaxerxes Catalog.judea = (20,32)) :
    let span := term Catalog.artaxerxes Catalog.judea
    governor Catalog.judah = Catalog.nehemiah ∧ span.2 - span.1 = 12 ∧ span.2 + 1 - span.1 = 13 := by
  rw [dates]
  exact ⟨appointment,rfl,rfl⟩

/-! Neh.6.1 Neh.6.2 Neh.6.3 Neh.6.4 Neh.6.5 Neh.6.6 Neh.6.7 Neh.6.8 Neh.6.9 | jerusalem sanballat tobiah geshem ono arabia judah | Are all the opponents named as senders of the invitation to Ono?
Sanaballat, Tobias and Gossem hear of the work in Jerusalem. Sanaballat and Gossem the Arabian send the first invitations. The fifth message is by Sanaballat’s servant and contains an allegation about Juda. -/
theorem fiveTimes (hear : Catalog.Entry → List Talmud.Person)
    (send : Catalog.Entry → List Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (letter : Talmud.Person → Talmud.Person → Nat)
    (news : hear Catalog.jerusalem = [Catalog.sanballat,Catalog.tobiah,Catalog.geshem])
    (overtures : send Catalog.ono = [Catalog.sanballat,Catalog.geshem])
    (arabian : origin Catalog.geshem = Catalog.arabia)
    (fifth : letter Catalog.sanballat Catalog.judah = 4 + 1) :
    Catalog.tobiah ∈ hear Catalog.jerusalem ∧ Catalog.tobiah ∉ send Catalog.ono ∧ Catalog.arabia ∈ (send Catalog.ono).map origin ∧
    letter Catalog.sanballat Catalog.judah > (send Catalog.ono).length := by
  rw [news,overtures,fifth]
  simp only [List.map_cons,List.map_nil,arabian]
  exact ⟨by decide,by decide,by simp,by decide⟩

/-! Neh.6.10 Neh.6.11 Neh.6.12 Neh.6.13 Neh.6.14 | shemaiah-h8098s delaiah-h1806j mehetabel-h4105h tobiah sanballat noadiah-h5129h | Which warning is attributed to payment by the two opponents?
Samaia is identified through Delaia and Metabeel. Both Sanaballat and Tobias are said to have hired him. Noadias is mentioned with other prophets in the prayer. The charge of taking payment is specific to Samaia here. -/
theorem flee (father : Talmud.Person → Talmud.Person)
    (hires : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.«shemaiah-h8098s» = Catalog.«delaiah-h1806j»)
    (earlier : father Catalog.«delaiah-h1806j» = Catalog.«mehetabel-h4105h»)
    (one : hires Catalog.tobiah Catalog.«shemaiah-h8098s»)
    (two : hires Catalog.sanballat Catalog.«shemaiah-h8098s») :
    ∃ p, father (father p) = Catalog.«mehetabel-h4105h» ∧ hires Catalog.tobiah p ∧ hires Catalog.sanballat p ∧ p ≠ Catalog.«noadiah-h5129h» := by
  exact ⟨_,by rw [line,earlier],one,two,by decide⟩

/-! Neh.6.15 Neh.6.16 Neh.6.17 Neh.6.18 Neh.6.19 | judah tobiah jehohanan-h3076o daughter-of-shecaniah daughter-of-meshullam shecaniah-h7935m meshullam arah-h0733i berechiah-h1296k | How does the text connect Tobias and his son to two houses in Juda?
The wall takes fifty-two days, or seven weeks and three days. The correspondence that follows mentions two different marriage ties. The fathers of the two wives are Sechenias and Mosollam. -/
theorem fiftyTwo (days : Nat)
    (elapsed : days = 52)
    (letters : Talmud.Person → Talmud.Person → Prop)
    (contact : letters Catalog.judah Catalog.tobiah)
    (father wife : Talmud.Person → Talmud.Person)
    (son : father Catalog.«jehohanan-h3076o» = Catalog.tobiah)
    (elder : wife Catalog.tobiah = Catalog.«daughter-of-shecaniah»)
    (younger : wife Catalog.«jehohanan-h3076o» = Catalog.«daughter-of-meshullam»)
    (one : father Catalog.«daughter-of-shecaniah» = Catalog.«shecaniah-h7935m»)
    (two : father Catalog.«daughter-of-meshullam» = Catalog.meshullam)
    (house : father Catalog.«shecaniah-h7935m» = Catalog.«arah-h0733i»)
    (other : father Catalog.meshullam = Catalog.«berechiah-h1296k») :
    days = 7 * 7 + 3 ∧ letters Catalog.judah (father Catalog.«jehohanan-h3076o») ∧
    father (wife Catalog.tobiah) ≠ father (wife Catalog.«jehohanan-h3076o») ∧
    father (father (wife Catalog.tobiah)) ≠ father (father (wife Catalog.«jehohanan-h3076o»)) := by
  rw [son,elder,younger,one,two,house,other]
  exact ⟨elapsed,contact,by decide,by decide⟩

/-! Neh.7.1 Neh.7.2 Neh.7.3 Neh.7.4 Neh.7.5 | jerusalem hanani-h2607j hananiah-h2608h levi | Does an appointed gatekeeper have authority to open the gates before the sun is hot?
The Levites are appointed and Hanani and Hananias receive the instruction for Jerusalem. The heat of the sun is a necessary condition. The order gives no permission to open earlier merely because the watch is in position. -/
theorem sunHot (guards : Catalog.Entry → List Talmud.Person)
    (watch : guards Catalog.jerusalem = [Catalog.«hanani-h2607j»,Catalog.«hananiah-h2608h»])
    (appointed : Talmud.Person → Prop)
    (service : appointed Catalog.levi)
    (hot openGate : Prop)
    (rule : openGate → hot) :
    Catalog.«hanani-h2607j» ∈ guards Catalog.jerusalem ∧ appointed Catalog.levi ∧ (¬ hot → ¬ openGate) ∧ ¬ (∀ h g : Prop, (g → h) → h → g) := by
  rw [watch]
  exact ⟨by decide,service,fun cool g => cool (rule g),fun h => h True False (fun _ => trivial) trivial⟩

/-! Neh.7.6 Neh.7.7 Neh.7.8 Neh.7.9 Neh.7.10 Neh.7.11 Neh.7.12 Neh.7.13 Neh.7.14 Neh.7.15 Neh.7.16 Neh.7.17 Neh.7.18 Neh.7.19 Neh.7.20 Neh.7.21 Neh.7.22 Neh.7.23 Neh.7.24 Neh.7.25 Neh.7.26 Neh.7.27 Neh.7.28 Neh.7.29 Neh.7.30 Neh.7.31 Neh.7.32 Neh.7.33 Neh.7.34 Neh.7.35 Neh.7.36 Neh.7.37 Neh.7.38 | nebuchadnezzar babylon judah judea israel zerubbabel joshua-h3091j nehemiah-h5166g azariah-h5838x reelaiah nahamani mordecai-h4782g bilshan mispar bigvai-h0902g rehum baanah-h1196i parosh shephatiah arah jeshua-h3442i joab-h3097i pahath-moab elam-h5867b zattu zaccai bani-h1137q bebai azgad adonikam bigvai adin ater hezekiah-h2396i hashum bezai jorah gibeon bethlehem netophah anathoth beth-azmaveth beeroth chephirah kiriath-jearim geba ramah michmash ai bethel nebo-h5015g harim-h2766h jericho hadid lod ono senaah | How do the thirty-one counts follow the twelve leaders of the return?
The people of Israel return from the king of Babylon’s captivity to Judea. The thirty-one entries after Baana give 25,406 people. The two Elam counts agree. Bethlehem and Netupha share one number, and Senaa alone exceeds three thousand. -/
theorem people (seat : Talmud.Person → Catalog.Entry)
    (home : Talmud.Person → Catalog.Entry)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (king : seat Catalog.nebuchadnezzar = Catalog.babylon)
    (province : home Catalog.judah = Catalog.judea)
    (returns : route Catalog.israel = (seat Catalog.nebuchadnezzar,home Catalog.judah))
    (leaders : List Talmud.Person)
    (roll : leaders = [Catalog.zerubbabel,Catalog.«joshua-h3091j»,Catalog.«nehemiah-h5166g»,Catalog.«azariah-h5838x»,Catalog.reelaiah,Catalog.nahamani,
        Catalog.«mordecai-h4782g»,Catalog.bilshan,Catalog.mispar,Catalog.«bigvai-h0902g»,Catalog.rehum,Catalog.«baanah-h1196i»])
    (heads : List (List (Sum Talmud.Person Catalog.Entry)))
    (entries : heads = [
     [.inl Catalog.parosh],
     [.inl Catalog.shephatiah],
     [.inl Catalog.arah],
     [.inl Catalog.«jeshua-h3442i»,.inl Catalog.«joab-h3097i»,.inl Catalog.«pahath-moab»],
     [.inl Catalog.«elam-h5867b»],
     [.inl Catalog.zattu],
     [.inl Catalog.zaccai],
     [.inl Catalog.«bani-h1137q»],
     [.inl Catalog.bebai],
     [.inl Catalog.azgad],
     [.inl Catalog.adonikam],
     [.inl Catalog.bigvai],
     [.inl Catalog.adin],
     [.inl Catalog.ater,.inl Catalog.«hezekiah-h2396i»],
     [.inl Catalog.hashum],
     [.inl Catalog.bezai],
     [.inl Catalog.jorah],
     [.inr Catalog.gibeon],
     [.inr Catalog.bethlehem,.inr Catalog.netophah],
     [.inr Catalog.anathoth],
     [.inr Catalog.«beth-azmaveth»],
     [.inr Catalog.beeroth,.inr Catalog.chephirah,.inr Catalog.«kiriath-jearim»],
     [.inr Catalog.geba,.inr Catalog.ramah],
     [.inr Catalog.michmash],
     [.inr Catalog.ai,.inr Catalog.bethel],
     [.inr Catalog.«nebo-h5015g»],
     [.inl Catalog.«elam-h5867b»],
     [.inl Catalog.«harim-h2766h»],
     [.inr Catalog.jericho],
     [.inr Catalog.hadid,.inr Catalog.lod,.inr Catalog.ono],
     [.inl Catalog.senaah]]) :
    let rows := heads.zip (laity.map Prod.snd)
    route Catalog.israel = (Catalog.babylon,Catalog.judea) ∧ leaders.length = 12 ∧
    heads.length = laity.length ∧ rows.length = 31 ∧ (rows.map Prod.snd).sum = 25406 ∧
    rows[4]? = rows[26]? ∧ rows[4]? = some ([.inl Catalog.«elam-h5867b»],1254) ∧
    rows[18]? = some ([.inr Catalog.bethlehem,.inr Catalog.netophah],188) ∧
    rows.filter (fun r => r.2 > 3000) = [([.inl Catalog.senaah],3930)] := by
  rw [entries,returns,king,province,roll]
  decide

/-! Neh.7.39 Neh.7.40 Neh.7.41 Neh.7.42 Neh.7.43 Neh.7.44 Neh.7.45 Neh.7.46 Neh.7.47 Neh.7.48 Neh.7.49 Neh.7.50 Neh.7.51 Neh.7.52 Neh.7.53 Neh.7.54 Neh.7.55 Neh.7.56 Neh.7.57 Neh.7.58 Neh.7.59 Neh.7.60 Neh.7.61 Neh.7.62 Neh.7.63 Neh.7.64 Neh.7.65 | jedaiah-h3048h jeshua-h3442g immer pashhur harim levi jeshua kadmiel hodaviah asaph akkub ater-h0333h hatita shallum-h7967m shobai talmon hasupha nathinites-temple tabbaoth ziha hagabah keros lebanah padon shalmai siaha gahar giddel hanan-h2605j nekoda reaiah rezin-h7526h gazzam paseah uzza besai meunim nephushesim bakbuk hakupha harhur bazluth harsha mehida barkos sisera-h5516h temah hatipha neziah peruda solomon sophereth sotai darkon giddel-h1435h jaalah ami hattil pochereth-hazzebaim shephatiah-h8203m addan cherub immer-h0564i israel tel-harsha tel-melah delaiah nekoda-h5353h tobiah-h2900h barzillai barzillai-h1271i gileadites habaiah hakkoz | Can the list after Senaa be totalled without counting every named household as a separate number?
Four priestly entries give 4,289. The next three counts cover the Levites, the children of Asaph and six families of porters. The Nathinites share a total with the children of Solomon’s servants. The last 642 are followed by a priestly claim without a number. The nine figures give 5,683. -/
theorem others (rows : List (List (Sum Talmud.Person Catalog.Entry)))
    (entries : rows = [
     [.inl Catalog.«jedaiah-h3048h»,.inl Catalog.«jeshua-h3442g»],
     [.inl Catalog.immer],
     [.inl Catalog.pashhur],
     [.inl Catalog.harim,.inl Catalog.levi],
     [.inl Catalog.jeshua,.inl Catalog.kadmiel],
     [.inl Catalog.hodaviah],
     [.inl Catalog.asaph],
     [.inl Catalog.akkub,.inl Catalog.«ater-h0333h»,.inl Catalog.hatita,.inl Catalog.«shallum-h7967m»,.inl Catalog.shobai,.inl Catalog.talmon],
     [.inl Catalog.hasupha,.inr Catalog.«nathinites-temple»,.inl Catalog.tabbaoth,.inl Catalog.ziha],
     [.inl Catalog.hagabah,.inl Catalog.keros,.inl Catalog.lebanah,.inl Catalog.padon,.inl Catalog.shalmai,.inl Catalog.siaha],
     [.inl Catalog.gahar,.inl Catalog.giddel,.inl Catalog.«hanan-h2605j»],
     [.inl Catalog.nekoda,.inl Catalog.reaiah,.inl Catalog.«rezin-h7526h»],
     [.inl Catalog.gazzam,.inl Catalog.paseah,.inl Catalog.uzza],
     [.inl Catalog.besai,.inr Catalog.meunim,.inr Catalog.nephushesim],
     [.inl Catalog.bakbuk,.inl Catalog.hakupha,.inl Catalog.harhur],
     [.inl Catalog.bazluth,.inl Catalog.harsha,.inl Catalog.mehida],
     [.inl Catalog.barkos,.inl Catalog.«sisera-h5516h»,.inl Catalog.temah],
     [.inl Catalog.hatipha,.inl Catalog.neziah],
     [.inl Catalog.peruda,.inl Catalog.solomon,.inl Catalog.sophereth,.inl Catalog.sotai],
     [.inl Catalog.darkon,.inl Catalog.«giddel-h1435h»,.inl Catalog.jaalah],
     [.inl Catalog.ami,.inl Catalog.hattil,.inl Catalog.«pochereth-hazzebaim»,.inl Catalog.«shephatiah-h8203m»],
     [.inr Catalog.«nathinites-temple»,.inl Catalog.solomon],
     [.inr Catalog.addan,.inr Catalog.cherub,.inr Catalog.«immer-h0564i»,.inl Catalog.israel,.inr Catalog.«tel-harsha»,.inr Catalog.«tel-melah»],
     [.inl Catalog.delaiah,.inl Catalog.«nekoda-h5353h»,.inl Catalog.«tobiah-h2900h»],
     [.inl Catalog.barzillai,.inl Catalog.«barzillai-h1271i»,.inr Catalog.gileadites,.inl Catalog.habaiah,.inl Catalog.hakkoz],
     [],
     []]) :
    rows.length = 27 ∧ (clergy.take 4).sum = 4289 ∧
    (clergy.drop 4).take 3 = [74,148,138] ∧
    rows[6]? = some [.inl Catalog.asaph] ∧ (rows[7]?.map List.length) = some 6 ∧
    rows[21]? = some [.inr Catalog.«nathinites-temple»,.inl Catalog.solomon] ∧
    clergy.drop 7 = [392,642] ∧ rows.drop 25 = [[],[]] ∧ clergy.sum = 5683 := by
  rw [entries]
  decide

/-! Neh.7.66 Neh.7.67 Neh.7.68 Neh.7.69 Neh.7.70 Neh.7.71 Neh.7.72 Neh.7.73 | israel levi nathinites-temple | What gap remains between the enumerated groups and the stated assembly?
The figures give 31,089, leaving 11,271 to reach 42,360. Even the 7,337 servants listed separately would not close that gap. The gifts are grouped by unit. The Levites and Nathinites are among those settled with Israel. -/
theorem total (settled : Sum Talmud.Person Catalog.Entry → Prop)
    (cities : ∀ k ∈ [.inl Catalog.israel,.inl Catalog.levi,.inr Catalog.«nathinites-temple»], settled k)
    (gold silver garments bowls : List Nat)
    (drams : gold = [1000,20000,20000])
    (pounds : silver = [2200,2000])
    (robes : garments = [530,67])
    (vessels : bowls = [50]) :
    (laity.map Prod.snd).sum + clergy.sum = 31089 ∧ 42360 - 31089 = 11271 ∧
    31089 + 7337 < 42360 ∧ 736 + 245 + 435 + 6720 = 8136 ∧
    (gold.sum,silver.sum,garments.sum,bowls.sum) = (41000,4200,597,50) ∧
    settled (.inl Catalog.levi) ∧ settled (.inr Catalog.«nathinites-temple») := by
  rw [drams,pounds,robes,vessels]
  exact ⟨by decide,by decide,by decide,by decide,by decide,cities _ (by decide),cities _ (by decide)⟩

end Bible.NehemiahWall

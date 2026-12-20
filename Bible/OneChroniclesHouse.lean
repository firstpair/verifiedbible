import Bible.Catalog

namespace Bible.OneChroniclesHouse

-- The census returned by Joab (21:5), Levi and Benjamin not numbered (21:6).
def israelCount : Nat := 1100000
def judaCount : Nat := 470000

-- The three choices offered by Gad (21:12).
def choices : List (String × Nat) := [("years of famine", 3), ("months of flight", 3), ("days of the sword of the Lord", 3)]

/-! 1Ch.17.1 1Ch.17.2 1Ch.17.3 1Ch.17.4 1Ch.17.5 1Ch.17.6 | david nathan israel | Did the Lord ask for a house of cedar?
David’s house is of cedar while the ark is under skins. Nathan first encourages him and then brings a prohibition. The absence of an earlier request to Israel’s judges and David’s proposal can hold together. -/
theorem tabernacle (dwelling : Talmud.Person → String)
    (encourages forbids : Talmud.Person → Talmud.Person → Prop)
    (asked : Talmud.Person → Talmud.Person → Prop)
    (judges : Talmud.Person → List Talmud.Person)
    (a : dwelling Catalog.david = "cedar")
    (b : encourages Catalog.nathan Catalog.david ∧ forbids Catalog.nathan Catalog.david)
    (c : ∀ p ∈ judges Catalog.israel, ¬ asked Catalog.israel p) :
    (∃ p, dwelling p = "cedar" ∧ encourages Catalog.nathan p ∧ forbids Catalog.nathan p) ∧
    ¬ ∃ j ∈ judges Catalog.israel, asked Catalog.israel j := by
  refine ⟨⟨Catalog.david,a,b⟩,?_⟩
  rintro ⟨j,h,k⟩
  exact c j h k

/-! 1Ch.17.7 1Ch.17.8 1Ch.17.9 1Ch.17.10 | david israel | What had the Lord done for David?
The shepherd becomes ruler of Israel. The promise of a house is made to this same person. The house in the promise concerns his descendants. -/
theorem fromPastures (shepherd : Talmud.Person → Prop)
    (ruler : Talmud.Person → Talmud.Person)
    (house : Talmud.Person → Prop)
    (a : shepherd Catalog.david)
    (b : ruler Catalog.israel = Catalog.david)
    (c : house Catalog.david) :
    ∃ p, shepherd p ∧ ruler Catalog.israel = p ∧ house p := by
  exact ⟨Catalog.david,a,b,c⟩

/-! 1Ch.17.11 1Ch.17.12 1Ch.17.13 1Ch.17.14 1Ch.17.15 | nathan david | What was promised to David’s seed?
Nathan reports that a son of David will build the house. On the promise that the throne remains established in every future generation, a final generation of rule is impossible. -/
theorem fatherAndSon (reports : Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person)
    (builds : Talmud.Person → Prop)
    (throne : Talmud.Person → Nat → Prop)
    (a : reports Catalog.nathan Catalog.david)
    (b : reports Catalog.nathan Catalog.david → builds (son Catalog.david) ∧ ∀ n, throne (son Catalog.david) n) :
    builds (son Catalog.david) ∧ ¬ ∃ last, ∀ n, throne (son Catalog.david) n → n ≤ last := by
  obtain ⟨work,always⟩ := b a
  refine ⟨work,?_⟩
  rintro ⟨n,h⟩
  exact Nat.not_succ_le_self n (h _ (always (n+1)))

/-! 1Ch.17.16 1Ch.17.17 1Ch.17.18 1Ch.17.19 | david | What did David answer?
David’s question about his house follows a gift already received. He also acknowledges a word about its future. The prayer thus goes beyond the present occasion. -/
theorem whoAmI (asks : Talmud.Person → Prop)
    (promised : Talmud.Person → Nat → Prop)
    (now later : Nat)
    (a : asks Catalog.david)
    (b : promised Catalog.david now)
    (c : promised Catalog.david later)
    (d : now < later) :
    ∃ p, asks p ∧ promised p now ∧ ∃ n, promised p n ∧ n ≠ now := by
  exact ⟨Catalog.david,a,b,later,c,Nat.ne_of_gt d⟩

/-! 1Ch.17.20 1Ch.17.21 1Ch.17.22 1Ch.17.23 1Ch.17.24 1Ch.17.25 1Ch.17.26 1Ch.17.27 | lord israel egypt david | Is there any like the Lord?
The prayer calls the Lord unique and recalls the people delivered from Egypt. The promise to David’s house supplies his reason for praying. -/
theorem noneLike (likeGod : Catalog.Entry → Prop)
    (delivered : Talmud.Person → Catalog.Entry → Prop)
    (heard prays : Talmud.Person → Prop)
    (a : ∀ x, likeGod x → x = Catalog.lord)
    (b : delivered Catalog.israel Catalog.egypt)
    (c : heard Catalog.david)
    (d : ∀ p, heard p → prays p) :
    prays Catalog.david ∧ delivered Catalog.israel Catalog.egypt ∧ ¬ ∃ x, likeGod x ∧ x ≠ Catalog.lord := by
  refine ⟨d _ c,b,?_⟩
  rintro ⟨x,h,diff⟩
  exact diff (a x h)

/-! 1Ch.18.1 1Ch.18.2 1Ch.18.3 1Ch.18.4 1Ch.18.5 1Ch.18.6 | david philistia gath moab zobah hadadezer hamath euphrates syria damascus | What did David take from Adarezer?
The campaign reaches toward the Euphrates. David takes 1,000 chariots and reserves 100. The horsemen and foot soldiers number 27,000 together, while the 22,000 in the following engagement belong to the force from Damascus. -/
theorem adarezer (seized : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (tribute : Catalog.Entry → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (front : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (capture : Talmud.Person → Nat × Nat × Nat)
    (kept : Talmud.Person → Nat)
    (loss : Catalog.Entry → Catalog.Entry → Nat)
    (a : seized Catalog.david Catalog.philistia = Catalog.gath ∧ tribute Catalog.moab = Catalog.david)
    (b : king Catalog.zobah = Catalog.hadadezer ∧ front Catalog.hadadezer Catalog.hamath = Catalog.euphrates)
    (c : capture Catalog.hadadezer = (1000,7000,20000) ∧ kept Catalog.david = 100)
    (d : loss Catalog.syria Catalog.damascus = 22000 ∧ tribute Catalog.syria = Catalog.david) :
    let totals := capture (king Catalog.zobah)
    front (king Catalog.zobah) Catalog.hamath = Catalog.euphrates ∧ tribute Catalog.moab = tribute Catalog.syria ∧
    seized Catalog.david Catalog.philistia ≠ Catalog.damascus ∧ totals.1 = 10 * kept Catalog.david ∧
    totals.2.1 + totals.2.2 = 27000 ∧ loss Catalog.syria Catalog.damascus = totals.2.2 + 2000 := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  decide

/-! 1Ch.18.7 1Ch.18.8 1Ch.18.9 1Ch.18.10 1Ch.18.11 | david jerusalem zobah hadadezer tibhath berothah solomon molten-sea hamath toi joram-h3141g edom moab ammon philistia amalek | What became of the spoils?
Gold went to Jerusalem. Thebath and Chun supply the brass from which Solomon makes the sea, pillars and vessels. Thou of Emath sends Adoram after the defeat of Adarezer. Five peoples are named in the final dedication. -/
theorem consecrated (king son : Catalog.Entry → Talmud.Person)
    (gold : Talmud.Person → Catalog.Entry)
    (cities : Talmud.Person → List Catalog.Entry)
    (usedFor : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (consecrated : Talmud.Person → List Catalog.Entry)
    (a : gold Catalog.david = Catalog.jerusalem)
    (b : king Catalog.zobah = Catalog.hadadezer ∧ cities Catalog.hadadezer = [Catalog.tibhath,Catalog.berothah])
    (c : ∀ t ∈ cities Catalog.hadadezer, usedFor Catalog.solomon t = Catalog.«molten-sea»)
    (d : king Catalog.hamath = Catalog.toi ∧ son Catalog.hamath = Catalog.«joram-h3141g»)
    (e : consecrated Catalog.david = [Catalog.edom,Catalog.moab,Catalog.ammon,Catalog.philistia,Catalog.amalek]) :
    (consecrated Catalog.david).length = 5 ∧ gold Catalog.david ∉ cities (king Catalog.zobah) ∧
    [king Catalog.zobah,king Catalog.hamath,son Catalog.hamath].Nodup ∧
    usedFor Catalog.solomon Catalog.tibhath = Catalog.«molten-sea» ∧ usedFor Catalog.solomon Catalog.berothah = Catalog.«molten-sea» := by
  rw [e,a,b.1,b.2,d.1,d.2]
  exact ⟨rfl,by decide,by decide,c _ (by rw [b.2]; decide),c _ (by rw [b.2]; decide)⟩

/-! 1Ch.18.12 1Ch.18.13 | abishai edom salt-valley zeruiah david | How many Edomites did Abisai slay?
Abisai son of Sarvia is named with the eighteen thousand in the valley of salt. The account distinguishes him from David, whom Edom serves after the garrison is established. -/
theorem edomites (loss : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (commander : Catalog.Entry → Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (serves : Catalog.Entry → Talmud.Person)
    (a : loss Catalog.abishai Catalog.edom Catalog.«salt-valley» = 18000)
    (b : commander Catalog.«salt-valley» = Catalog.abishai ∧ mother Catalog.abishai = Catalog.zeruiah)
    (c : serves Catalog.edom = Catalog.david) :
    mother (commander Catalog.«salt-valley») = Catalog.zeruiah ∧ commander Catalog.«salt-valley» ≠ serves Catalog.edom ∧
    loss (commander Catalog.«salt-valley») Catalog.edom Catalog.«salt-valley» = 18*1000 := by
  rw [b.1,b.2,c,a]
  decide

/-! 1Ch.18.14 1Ch.18.15 1Ch.18.16 1Ch.18.17 | israel david joab jehoshaphat-h3092g zadok ahimelech-h0288i seraiah-h8304g benaiah zeruiah ahilud ahitub-h0285h abiathar jehoiada-h3077g cherethite pelethites | Who served David’s government?
The list gives six names before the sons of David. The two priests are Sadoc and Achimelech. Banaias is attached to both the Cerethi and the Phelethi. -/
theorem officers (king : Talmud.Person → Talmud.Person)
    (officers priests : Talmud.Person → List Talmud.Person)
    (parent : Talmud.Person → Talmud.Person)
    (commands : Talmud.Person → List Catalog.Entry)
    (a : king Catalog.israel = Catalog.david)
    (b : officers Catalog.david = [Catalog.joab,Catalog.«jehoshaphat-h3092g»,Catalog.zadok,Catalog.«ahimelech-h0288i»,
       Catalog.«seraiah-h8304g»,Catalog.benaiah])
    (c : priests Catalog.david = [Catalog.zadok,Catalog.«ahimelech-h0288i»])
    (d : parent Catalog.joab = Catalog.zeruiah ∧ parent Catalog.«jehoshaphat-h3092g» = Catalog.ahilud)
    (e : parent Catalog.zadok = Catalog.«ahitub-h0285h» ∧ parent Catalog.«ahimelech-h0288i» = Catalog.abiathar)
    (f : parent Catalog.benaiah = Catalog.«jehoiada-h3077g» ∧ commands Catalog.benaiah = [Catalog.cherethite,Catalog.pelethites]) :
    let people := officers (king Catalog.israel)
    people.length = 6 ∧ (people.drop 2).take 2 = priests Catalog.david ∧
    ((people.take 4).map parent).Nodup ∧ parent Catalog.benaiah ∉ people ∧ (commands Catalog.benaiah).length = 2 := by
  rw [a,b,c,f.1,f.2]
  refine ⟨rfl,rfl,?_,by decide⟩
  change [parent Catalog.joab,parent Catalog.«jehoshaphat-h3092g»,parent Catalog.zadok,parent Catalog.«ahimelech-h0288i»].Nodup
  rw [d.1,d.2,e.1,e.2]
  decide

/-! 1Ch.19.1 1Ch.19.2 1Ch.19.3 1Ch.19.4 1Ch.19.5 | ammon nahash-h5176h hanun david jericho | How did Hanon treat David’s servants?
David sends comforters on the death of Naas. His successor Hanon shames them. The order at Jericho makes regrowth a necessary condition for the return of each servant. -/
theorem beards (king successor : Catalog.Entry → Talmud.Person)
    (sent : Talmud.Person → Talmud.Person → List Talmud.Person)
    (shamed : Talmud.Person → Talmud.Person → Prop)
    (waits : Talmud.Person → Catalog.Entry → Prop)
    (regrown returns : Talmud.Person → Prop)
    (a : king Catalog.ammon = Catalog.«nahash-h5176h» ∧ successor Catalog.ammon = Catalog.hanun)
    (b : ∀ p ∈ sent Catalog.david Catalog.hanun, shamed Catalog.hanun p ∧ waits p Catalog.jericho)
    (c : ∀ p, waits p Catalog.jericho → returns p → regrown p) :
    king Catalog.ammon ≠ successor Catalog.ammon ∧
    ∀ p ∈ sent Catalog.david (successor Catalog.ammon), shamed Catalog.hanun p ∧ (¬ regrown p → ¬ returns p) := by
  rw [a.1,a.2]
  refine ⟨by decide,?_⟩
  intro p sentP
  obtain ⟨affront,place⟩ := b p sentP
  exact ⟨affront,fun h k => h (c _ place k)⟩

/-! 1Ch.19.6 1Ch.19.7 1Ch.19.8 1Ch.19.9 | ammon hanun mesopotamia aram-maacah zobah maacah medeba david joab | What did Ammon hire?
The money is sent to three regions for a combined force. The 32,000 chariots are counted separately from the king of Maacha and his people. The text gives no unit price. -/
theorem hired (ruler : Catalog.Entry → Talmud.Person)
    (sources : Talmud.Person → List Catalog.Entry)
    (talents chariots : Talmud.Person → Nat)
    (camp : Catalog.Entry → Catalog.Entry)
    (sent : Talmud.Person → Talmud.Person)
    (a : ruler Catalog.ammon = Catalog.hanun)
    (b : sources Catalog.hanun = [Catalog.mesopotamia,Catalog.«aram-maacah»,Catalog.zobah])
    (c : talents Catalog.hanun = 1000 ∧ chariots Catalog.hanun = 32000)
    (d : camp Catalog.maacah = Catalog.medeba ∧ sent Catalog.david = Catalog.joab) :
    let k := ruler Catalog.ammon
    (sources k).length = 3 ∧ camp Catalog.maacah ∉ sources k ∧
    talents k = 1000 ∧ chariots k = 32 * 1000 ∧ sent Catalog.david ≠ k := by
  dsimp only
  rw [a,b,c.1,c.2,d.1,d.2]
  decide

/-! 1Ch.19.10 1Ch.19.11 1Ch.19.12 1Ch.19.13 1Ch.19.14 1Ch.19.15 | joab israel jerusalem syria abishai ammon | How did Joab divide the battle?
Joab chooses men of Israel against Syria and puts Abisai opposite Ammon. The promise of support covers either front. Joab returns to Jerusalem after both forces flee. -/
theorem help (selects : Talmud.Person → Talmud.Person)
    (front : Talmud.Person → Catalog.Entry)
    (pressed : Catalog.Entry → Prop)
    (helps : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry)
    (a : selects Catalog.joab = Catalog.israel ∧ returns Catalog.joab = Catalog.jerusalem)
    (b : front Catalog.joab = Catalog.syria ∧ front Catalog.abishai = Catalog.ammon)
    (c : pressed Catalog.syria → helps Catalog.abishai Catalog.joab)
    (d : pressed Catalog.ammon → helps Catalog.joab Catalog.abishai) :
    selects Catalog.joab = Catalog.israel ∧ returns Catalog.joab ≠ front Catalog.joab ∧
    (pressed (front Catalog.joab) ∨ pressed (front Catalog.abishai) →
     helps Catalog.abishai Catalog.joab ∨ helps Catalog.joab Catalog.abishai) := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨rfl,by decide,Or.imp c d⟩

/-! 1Ch.19.16 1Ch.19.17 1Ch.19.18 1Ch.19.19 | syria euphrates david israel jordan hadadezer shobach ammon | How many Syrians fell?
The reinforcements come from beyond the River, indexed as the Euphrates. David crosses the Jordan. The losses distinguish 7,000 chariots, 40,000 foot soldiers and Sophach the commander. -/
theorem syrians (reinforced : Catalog.Entry → Catalog.Entry)
    (crossed : Talmud.Person → Talmud.Person → Catalog.Entry)
    (captain : Talmud.Person → Talmud.Person)
    (fell : Talmud.Person → Prop)
    (losses : Catalog.Entry → Nat × Nat)
    (helps : Catalog.Entry → Catalog.Entry → Prop)
    (a : reinforced Catalog.syria = Catalog.euphrates ∧ crossed Catalog.david Catalog.israel = Catalog.jordan)
    (b : captain Catalog.hadadezer = Catalog.shobach ∧ fell Catalog.shobach)
    (c : losses Catalog.syria = (7000,40000))
    (d : ¬ helps Catalog.syria Catalog.ammon) :
    reinforced Catalog.syria ≠ crossed Catalog.david Catalog.israel ∧ fell (captain Catalog.hadadezer) ∧
    (losses Catalog.syria).1 = 7*1000 ∧ (losses Catalog.syria).2 = 40*1000 ∧ ¬ helps Catalog.syria Catalog.ammon := by
  rw [a.1,a.2,b.1,c]
  exact ⟨by decide,b.2,rfl,rfl,d⟩

/-! 1Ch.20.1 1Ch.20.2 1Ch.20.3 | ammon rabbah joab david jerusalem | Does the gold weight give the weight of the entire crown?
Joab attacks Rabba of Ammon while David remains in Jerusalem. The crown is reported with a talent of gold and precious stones. Counting the gold alone gives a strict lower bound if the stones have positive weight in the same units. -/
theorem crown (attacks stays : Talmud.Person → Catalog.Entry → Prop)
    (capital : Catalog.Entry → Catalog.Entry)
    (city : capital Catalog.ammon = Catalog.rabbah)
    (expedition : attacks Catalog.joab Catalog.rabbah)
    (home : stays Catalog.david Catalog.jerusalem)
    (talent gold stones total : Nat)
    (report : gold = talent)
    (gems : 0 < stones)
    (parts : gold + stones ≤ total) :
    ∃ commander king, attacks commander (capital Catalog.ammon) ∧ stays king Catalog.jerusalem ∧ commander ≠ king ∧ talent < total := by
  rw [city]
  exact ⟨_,_,expedition,home,by decide,by omega⟩

/-! 1Ch.20.4 1Ch.20.5 1Ch.20.6 1Ch.20.7 | sibbecai hushathites gezer philistia saph elhanan lahmi goliath jaare-oregim bethlehem jonathan-shimeah huge-man gath shimeah david rapha israel | Which of the three encounters gives the count of fingers and toes?
The first encounter is at Gazer against the Philistines. The second names Goliath’s brother in Hebrew and gives the Bethlehem description in Douay. In Geth it is Jonathan’s opponent alone for whom six digits on each hand and foot yield twenty-four. -/
theorem sixFingers (killed son brother : Talmud.Person → Talmud.Person → Prop)
    (origin field : Talmud.Person → Catalog.Entry)
    (enemy : Catalog.Entry → Catalog.Entry)
    (insults : Talmud.Person → Talmud.Person)
    (digits : Talmud.Person → Nat)
    (a : origin Catalog.sibbecai = Catalog.hushathites ∧ field Catalog.sibbecai = Catalog.gezer ∧ enemy Catalog.gezer = Catalog.philistia)
    (b : killed Catalog.sibbecai Catalog.saph ∧ killed Catalog.elhanan Catalog.lahmi ∧ brother Catalog.lahmi Catalog.goliath)
    (c : son Catalog.elhanan Catalog.«jaare-oregim» ∧ origin Catalog.elhanan = Catalog.bethlehem)
    (d : killed Catalog.«jonathan-shimeah» Catalog.«huge-man» ∧ field Catalog.«jonathan-shimeah» = Catalog.gath)
    (e : son Catalog.«jonathan-shimeah» Catalog.shimeah ∧ brother Catalog.shimeah Catalog.david)
    (f : son Catalog.«huge-man» Catalog.rapha ∧ insults Catalog.«huge-man» = Catalog.israel ∧ digits Catalog.«huge-man» = 2*6 + 2*6) :
    (∃ v, origin v = Catalog.hushathites ∧ enemy (field v) = Catalog.philistia ∧ killed v Catalog.saph) ∧
    (∃ v t, son v Catalog.«jaare-oregim» ∧ origin v = Catalog.bethlehem ∧ killed v t ∧ brother t Catalog.goliath) ∧
    ∃ v p t, son v p ∧ brother p Catalog.david ∧ field v = Catalog.gath ∧ killed v t ∧
      son t Catalog.rapha ∧ insults t = Catalog.israel ∧ digits t = 24 := by
  exact ⟨⟨_,a.1,a.2.1 ▸ a.2.2,b.1⟩,⟨_,_,c.1,c.2,b.2⟩,⟨_,_,_,e.1,e.2,d.2,d.1,f⟩⟩

/-! 1Ch.21.1 1Ch.21.2 1Ch.21.3 1Ch.21.4 | satan david israel beersheba dan joab jerusalem | Who moved David to number Israel?
The instigation by Satan is followed by a royal order from Bersabee to Dan. Joab’s objection did not prevent his journey or his return to Jerusalem. -/
theorem objected (moves : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (commissions : Talmud.Person → Talmud.Person)
    (objects travels : Talmud.Person → Prop)
    (back : Talmud.Person → Catalog.Entry)
    (a : moves Catalog.satan Catalog.david Catalog.israel)
    (b : bounds Catalog.israel = (Catalog.beersheba,Catalog.dan) ∧ commissions Catalog.david = Catalog.joab)
    (c : objects Catalog.joab ∧ travels Catalog.joab ∧ back Catalog.joab = Catalog.jerusalem) :
    ∃ k p, moves Catalog.satan k Catalog.israel ∧ commissions k = p ∧ objects p ∧ travels p ∧
    back p ≠ (bounds Catalog.israel).1 ∧ back p ≠ (bounds Catalog.israel).2 := by
  refine ⟨_,_,a,b.2,c.1,c.2.1,?_⟩
  rw [c.2.2,b.1]
  decide

/-! 1Ch.21.5 1Ch.21.6 1Ch.21.7 1Ch.21.8 | joab david israel judah levi benjamin | What was the number?
Joab’s two reported numbers sum to 1,570,000 and differ by 630,000. The exclusion of Levi and Benjamin prevents an inference that every tribe was counted. -/
theorem census (report : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (omitted : Talmud.Person → List Talmud.Person)
    (a : report Catalog.joab Catalog.david Catalog.israel = israelCount)
    (b : report Catalog.joab Catalog.david Catalog.judah = judaCount)
    (c : omitted Catalog.joab = [Catalog.levi,Catalog.benjamin]) :
    let n := report Catalog.joab Catalog.david
    n Catalog.israel + n Catalog.judah = 1570000 ∧ n Catalog.israel = n Catalog.judah + 630000 ∧
    (omitted Catalog.joab).length = 2 ∧ (omitted Catalog.joab).Nodup := by
  dsimp only
  rw [a,b,c]
  decide

/-! 1Ch.21.9 1Ch.21.10 1Ch.21.11 1Ch.21.12 1Ch.21.13 | gad-h1410h david israel | What were the three choices?
Gad gives David three options for Israel. They have the same numerical coefficient, with three distinct descriptions naming years, months and days. -/
theorem threeThrees (offers : Talmud.Person → Talmud.Person → Talmud.Person → List (String × Nat))
    (a : offers Catalog.«gad-h1410h» Catalog.david Catalog.israel = choices) :
    let options := offers Catalog.«gad-h1410h» Catalog.david Catalog.israel
    options.length = 3 ∧ options.all (·.2 = 3) = true ∧ (options.map Prod.fst).Nodup := by
  rw [a]
  decide

/-! 1Ch.21.14 1Ch.21.15 1Ch.21.16 1Ch.21.17 | israel david jerusalem ornan jebusites | Where stood the angel?
David sees the sword over Jerusalem. The order to stop comes at the floor of Ornan the Jebusite. Israel’s toll is given in thousands. -/
theorem seventyThousand (thousands : Talmud.Person → Nat)
    (saw : Talmud.Person → Catalog.Entry)
    (atFloor : Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (halted : Talmud.Person → Prop)
    (a : thousands Catalog.israel = 70 ∧ saw Catalog.david = Catalog.jerusalem)
    (b : atFloor = Catalog.ornan ∧ people Catalog.ornan = Catalog.jebusites ∧ halted Catalog.ornan) :
    thousands Catalog.israel * 1000 = 70000 ∧ saw Catalog.david = Catalog.jerusalem ∧
    people atFloor = Catalog.jebusites ∧ halted atFloor := by
  rw [a.1,b.1]
  exact ⟨rfl,a.2,b.2⟩

/-! 1Ch.21.18 1Ch.21.19 1Ch.21.20 1Ch.21.21 1Ch.21.22 1Ch.21.23 1Ch.21.24 | gad-h1410h david ornan jebusites | Why would David not take the floor freely?
Gad directs David to the floor of Ornan. The owner offers to give it, but David’s insistence on paying its full worth excludes a free transfer if the site has positive value. -/
theorem notFree (directs : Talmud.Person → Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (offers : Talmud.Person → Talmud.Person → Prop)
    (value : Talmud.Person → Nat)
    (paid : Talmud.Person → Talmud.Person → Nat)
    (a : directs Catalog.«gad-h1410h» Catalog.david = Catalog.ornan ∧ people Catalog.ornan = Catalog.jebusites)
    (b : offers Catalog.ornan Catalog.david)
    (c : paid Catalog.david Catalog.ornan = value Catalog.ornan)
    (d : 0 < value Catalog.ornan) :
    ∃ p, directs Catalog.«gad-h1410h» Catalog.david = p ∧ people p = Catalog.jebusites ∧
    offers p Catalog.david ∧ paid Catalog.david p ≠ 0 := by
  exact ⟨_,a.1,a.2,b,by rw [c]; exact Nat.ne_of_gt d⟩

/-! 1Ch.21.25 1Ch.21.26 1Ch.21.27 1Ch.21.28 1Ch.21.29 1Ch.21.30 | david ornan jebusites moses gibeon | What did David give Ornan?
The 600 sicles of gold pay for the place. David offers at the floor of Ornan, while the tabernacle made by Moses is at Gabaon. His inability to go there distinguishes the sites. -/
theorem sixHundred (gold : Talmud.Person → Talmud.Person → Nat)
    (people floor tabernacle : Talmud.Person → Catalog.Entry)
    (offered : Talmud.Person → Catalog.Entry → Prop)
    (a : gold Catalog.david Catalog.ornan = 600 ∧ people Catalog.ornan = Catalog.jebusites)
    (b : offered Catalog.david (floor Catalog.ornan))
    (c : tabernacle Catalog.moses = Catalog.gibeon ∧ ¬ offered Catalog.david Catalog.gibeon) :
    ∃ p, people p = Catalog.jebusites ∧ gold Catalog.david p = 6*100 ∧
    offered Catalog.david (floor p) ∧ floor p ≠ tabernacle Catalog.moses := by
  refine ⟨_,a.2,a.1,b,?_⟩
  rw [c.1]
  intro h
  exact c.2 (h ▸ b)

/-! 1Ch.22.1 1Ch.22.2 1Ch.22.3 1Ch.22.4 1Ch.22.5 | david israel sidon tyre solomon | Why did David prepare in abundance?
David provides stonecutters from Israel and receives cedar from Sidon and Tyre for the young Solomon. Both sources of cedar have the same recipient. -/
theorem prepared (stonecutters : Talmud.Person → Talmud.Person)
    (cedar : Catalog.Entry → Talmud.Person)
    (prepares : Talmud.Person → Talmud.Person)
    (young : Talmud.Person → Prop)
    (a : stonecutters Catalog.david = Catalog.israel)
    (b : cedar Catalog.sidon = Catalog.david ∧ cedar Catalog.tyre = Catalog.david)
    (c : prepares Catalog.david = Catalog.solomon ∧ young Catalog.solomon) :
    ∃ p, stonecutters p = Catalog.israel ∧ cedar Catalog.sidon = p ∧ cedar Catalog.tyre = p ∧
    young (prepares p) ∧ prepares p ≠ p := by
  refine ⟨_,a,b.1,b.2,?_⟩
  rw [c.1]
  exact ⟨c.2,by decide⟩

/-! 1Ch.22.6 1Ch.22.7 1Ch.22.8 1Ch.22.9 1Ch.22.10 | david solomon israel | Why was David not to build?
The prohibition on account of bloodshed concerns David. The commission to build and the rest promised to Israel are attached to his son Solomon. -/
theorem manOfRest (blood builds : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person)
    (peace : Talmud.Person → Talmud.Person → Prop)
    (a : blood Catalog.david)
    (b : blood Catalog.david → ¬ builds Catalog.david)
    (c : son Catalog.david = Catalog.solomon)
    (d : builds Catalog.solomon ∧ peace Catalog.israel Catalog.solomon) :
    ¬ builds Catalog.david ∧ builds (son Catalog.david) ∧ peace Catalog.israel (son Catalog.david) ∧ son Catalog.david ≠ Catalog.david := by
  rw [c]
  exact ⟨b a,d.1,d.2,by decide⟩

/-! 1Ch.22.11 1Ch.22.12 1Ch.22.13 1Ch.22.14 1Ch.22.15 1Ch.22.16 | moses israel | What had David prepared?
David’s charge to keep the teaching given through Moses precedes the inventory. In talents the recorded silver is ten times the gold. Their subtotal leaves the unweighed brass and iron open. -/
theorem treasure (taught : Talmud.Person → Talmud.Person → Prop)
    (gold silver : Nat)
    (keeps prospers : Prop)
    (a : taught Catalog.moses Catalog.israel)
    (b : taught Catalog.moses Catalog.israel → keeps → prospers)
    (c : gold = 100000 ∧ silver = 1000000) :
    (keeps → prospers) ∧ silver = 10*gold ∧ gold + silver = 1100000 := by
  exact ⟨b a,by omega,by omega⟩

/-! 1Ch.22.17 1Ch.22.18 1Ch.22.19 | israel david solomon | What did David charge the princes?
David asks the princes of Israel to aid Solomon. If each prince follows the charge, each helps the same builder and joins in seeking the Lord. -/
theorem arise (princes : Talmud.Person → List Talmud.Person)
    (charges : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (seeks : Talmud.Person → Prop)
    (helps : Talmud.Person → Talmud.Person → Prop)
    (a : ∀ p ∈ princes Catalog.israel, charges Catalog.david p Catalog.solomon)
    (b : ∀ p, charges Catalog.david p Catalog.solomon → seeks p ∧ helps p Catalog.solomon) :
    ¬ ∃ p ∈ princes Catalog.israel, ¬ seeks p ∨ ¬ helps p Catalog.solomon := by
  rintro ⟨p,h,f⟩
  obtain ⟨s,t⟩ := b p (a _ h)
  exact f.elim (· s) (· t)

end Bible.OneChroniclesHouse

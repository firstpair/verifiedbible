import Bible.Catalog

namespace Bible.TwoSamuelCovenant

-- Those whose spoil David dedicated (8:12).
def dedicatedFrom : List String := ["Syria", "Moab", "Ammon", "Philistines", "Amalec", "Adarezer"]

-- David's officers (8:16–18).
def officers : List (String × String) :=
  [("army", "Joab"), ("recorder", "Josaphat"), ("priests", "Sadoc and Achimelech"), ("scribe", "Saraias"), ("Cerethi and Phelethi", "Banaias")]

/-! 2Sa.6.1 2Sa.6.2 2Sa.6.3 2Sa.6.4 2Sa.6.5 | david israel judah kiriath-jearim abinadab-h0041g hill-abinadab uzzah ahio | How was the ark brought out?
David gathers thirty thousand men of Israel. They go with the men of Juda to fetch the ark. Oza and Ahio drive it away from the house of Abinadab on the hill at Cariathiarim. -/
theorem newCart (muster : Talmud.Person → Talmud.Person → Nat)
    (fetch : Talmud.Person → Catalog.Entry)
    (home : Talmud.Person → Catalog.Entry)
    (hill : Catalog.Entry → Catalog.Entry)
    (drivers : Talmud.Person → List Talmud.Person)
    (count : muster Catalog.david Catalog.israel = 30000)
    (town : fetch Catalog.judah = Catalog.«kiriath-jearim»)
    (site : home Catalog.«abinadab-h0041g» = Catalog.«hill-abinadab» ∧ hill Catalog.«kiriath-jearim» = Catalog.«hill-abinadab»)
    (cart : drivers Catalog.«abinadab-h0041g» = [Catalog.uzzah,Catalog.ahio]) :
    hill (fetch Catalog.judah) = home Catalog.«abinadab-h0041g» ∧ (drivers Catalog.«abinadab-h0041g»).Nodup ∧ (drivers Catalog.«abinadab-h0041g»).length < muster Catalog.david Catalog.israel := by
  rw [town,site.1,site.2,cart,count]
  decide

/-! 2Sa.6.6 2Sa.6.7 2Sa.6.8 | uzzah nacon david | Why was Oza struck?
He put out his hand to the ark when the oxen kicked; struck for his rashness. The place was called the striking of Oza. -/
theorem rashness (atFloor : Talmud.Person → Talmud.Person → Prop)
    (grievesFor : Talmud.Person → Talmud.Person → Prop)
    (floor : atFloor Catalog.uzzah Catalog.nacon)
    (grief : grievesFor Catalog.david Catalog.uzzah) :
    ∃ p, atFloor p Catalog.nacon ∧ grievesFor Catalog.david p ∧ p ≠ Catalog.david := by
  exact ⟨_,floor,grief,by decide⟩

/-! 2Sa.6.9 2Sa.6.10 2Sa.6.11 | david obed-edom gath | How long was the ark with Obededom?
David turns the ark aside to the house of Obededom the Gethite. The stay lasts three months and the house receives a blessing. -/
theorem threeMonths (chooses : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (months : Talmud.Person → Nat)
    (blessed : Talmud.Person → Prop)
    (host : chooses Catalog.david = Catalog.«obed-edom»)
    (place : origin Catalog.«obed-edom» = Catalog.gath)
    (stay : months Catalog.«obed-edom» = 3)
    (good : blessed Catalog.«obed-edom») :
    origin (chooses Catalog.david) = Catalog.gath ∧ months (chooses Catalog.david) < 4 ∧ blessed (chooses Catalog.david) := by
  rw [host,place,stay]
  exact ⟨rfl,by decide,good⟩

/-! 2Sa.6.12 2Sa.6.13 2Sa.6.14 2Sa.6.15 | david israel obed-edom | How was the ark brought up?
David leads Israel as the ark leaves the house of Obededom. The account describes a pair of animals sacrificed after six paces. A single report does not establish repetition after every six paces. -/
theorem sixPaces (leads : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (animals : Nat → List String)
    (procession : leads Catalog.david Catalog.israel Catalog.«obed-edom»)
    (report : animals 6 = ["ox","ram"]) :
    leads Catalog.david Catalog.israel Catalog.«obed-edom» ∧ (animals 6).length = 2 ∧ ¬(∀ offerings : Nat → List String, offerings 6 = animals 6 → offerings 12 = animals 6) := by
  refine ⟨procession,by rw [report]; rfl,?_⟩
  intro all
  rw [report] at all
  have h := all (fun n => if n = 6 then ["ox","ram"] else []) rfl
  contradiction

/-! 2Sa.6.16 2Sa.6.17 2Sa.6.18 2Sa.6.19 | michal saul david israel | What did each of the people receive?
Michol daughter of Saul sees David dancing. At the distribution to Israel, both men and women receive bread, meat and flour with oil. With the same gift per person, three items go to each recipient. -/
theorem threeGifts (father : Talmud.Person → Talmud.Person)
    (sees : Talmud.Person → Talmud.Person → Prop)
    (gifts : Talmud.Person → Talmud.Person → Bool → List String)
    (witness : father Catalog.michal = Catalog.saul ∧ sees Catalog.michal Catalog.david)
    (portions : ∀ b, gifts Catalog.david Catalog.israel b = ["bread","beef","flour with oil"]) :
    sees Catalog.michal Catalog.david ∧ father Catalog.michal = Catalog.saul ∧ gifts Catalog.david Catalog.israel true = gifts Catalog.david Catalog.israel false ∧ (gifts Catalog.david Catalog.israel false).length = 3 := by
  rw [portions,portions false]
  exact ⟨witness.2,witness.1,rfl,rfl⟩

/-! 2Sa.6.20 2Sa.6.21 2Sa.6.22 2Sa.6.23 | michal saul israel david | What did Michol reproach?
That the king uncovered himself before handmaids; David: “I will be little in my own eyes.” Michol had no child. -/
theorem noChild (father king : Talmud.Person → Talmud.Person)
    (reproaches : Talmud.Person → Talmud.Person → Prop)
    (children : Talmud.Person → List Talmud.Person)
    (house : father Catalog.michal = Catalog.saul)
    (office : king Catalog.israel = Catalog.david)
    (words : reproaches Catalog.michal Catalog.david)
    (childless : children Catalog.michal = []) :
    ∃ p, father p = Catalog.saul ∧ reproaches p (king Catalog.israel) ∧ ¬∃ q, q ∈ children p := by
  rw [office]
  exact ⟨_,house,words,by simp [childless]⟩

/-! 2Sa.7.1 2Sa.7.2 2Sa.7.3 | nathan | What did David propose?
“I dwell in a house of cedar, and the ark of God is lodged within skins.” -/
theorem cedarAndSkins (kingsHouseReportedTo arkReportedTo : Talmud.Person → String)
    (home : kingsHouseReportedTo Catalog.nathan = "cedar")
    (tent : arkReportedTo Catalog.nathan = "skins") :
    kingsHouseReportedTo Catalog.nathan ≠ arkReportedTo Catalog.nathan := by
  rw [home,tent]
  decide

/-! 2Sa.7.4 2Sa.7.5 2Sa.7.6 2Sa.7.7 | nathan david israel egypt | Had the Lord asked for a house?
“Did ever I speak … saying: Why have you not built me a house of cedar?” -/
theorem neverAsked (tells : Talmud.Person → Talmud.Person → Prop)
    (requested : Talmud.Person → Catalog.Entry → Nat → Prop)
    (word : tells Catalog.nathan Catalog.david)
    (question : tells Catalog.nathan Catalog.david → ∀ stage, ¬requested Catalog.israel Catalog.egypt stage) :
    ¬∃ stage, requested Catalog.israel Catalog.egypt stage := by
  exact fun ⟨n,h⟩ => question word n h

/-! 2Sa.7.8 2Sa.7.9 2Sa.7.10 | david israel | Whence was David taken?
“I took thee out of the pastures from following the sheep.” -/
theorem fromThePastures (shepherd : Talmud.Person → Prop)
    (ruler : Talmud.Person → Talmud.Person → Prop)
    (flock : shepherd Catalog.david)
    (throne : ruler Catalog.david Catalog.israel) :
    ∃ p, shepherd p ∧ ruler p Catalog.israel := by
  exact ⟨_,flock,throne⟩

/-! 2Sa.7.8 2Sa.7.10 2Sa.7.11 2Sa.7.12 2Sa.7.13 | israel david | Who will build the house?
Israel receives a promise of settled dwelling. The promise to David concerns both the establishment of his house and a successor who will build a house. -/
theorem seedBuilds (successor : Talmud.Person → Talmud.Person)
    (settled builds reigns : Talmud.Person → Prop)
    (place : settled Catalog.israel)
    (promise : builds (successor Catalog.david) ∧ reigns (successor Catalog.david)) :
    settled Catalog.israel ∧ ∃ p, builds p ∧ reigns p := by
  exact ⟨place,_,promise⟩

/-! 2Sa.7.14 2Sa.7.15 2Sa.7.16 2Sa.7.17 | nathan david saul | What if the son sins?
Nathan reports the promise to David. The possibility of correction is joined to a promise that mercy will not be taken away as it was from Saul. -/
theorem mercyStays (tells : Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person)
    (removed : Talmud.Person → Prop)
    (report : tells Catalog.nathan Catalog.david)
    (saul : removed Catalog.saul)
    (promise : tells Catalog.nathan Catalog.david → ¬removed (son Catalog.david)) :
    son Catalog.david ≠ Catalog.saul := by
  intro h
  exact promise report (h.symm ▸ saul)

/-! 2Sa.7.18 2Sa.7.19 2Sa.7.20 2Sa.7.21 2Sa.7.22 | david | What can David say more?
David asks who he and his house are, then denies that there is another like the Lord. No alternative can meet both conditions of his confession. -/
theorem noneLike (similar other : Talmud.Person → Nat → Prop)
    (word : ∀ n, other Catalog.david n → ¬similar Catalog.david n) :
    ¬∃ n, other Catalog.david n ∧ similar Catalog.david n := by
  exact fun ⟨n,h,s⟩ => word n h s

/-! 2Sa.7.23 2Sa.7.24 2Sa.7.25 2Sa.7.26 | israel egypt david | What does David ask?
David describes Israel as redeemed from Egypt. He asks for the word concerning his house to stand for ever. A finite last year cannot satisfy a promise for every later year. -/
theorem forEver (redeemed : Talmud.Person → Catalog.Entry → Prop)
    (stands : Talmud.Person → Nat → Prop)
    (history : redeemed Catalog.israel Catalog.egypt)
    (petition : ∀ n, stands Catalog.david n) :
    redeemed Catalog.israel Catalog.egypt ∧ ¬∃ last, ∀ n, last < n → ¬stands Catalog.david n := by
  exact ⟨history,fun ⟨n,h⟩ => h (n+1) (Nat.lt_succ_self _) (petition _)⟩

/-! 2Sa.7.26 2Sa.7.27 2Sa.7.28 2Sa.7.29 | israel david | Why does David dare to pray?
“Thou hast revealed to the ear of thy servant … therefore hath thy servant found his heart to pray.” -/
theorem revealed (godOfRevealsTo : Talmud.Person → Talmud.Person → Prop)
    (asks : Talmud.Person → Prop)
    (word : godOfRevealsTo Catalog.israel Catalog.david)
    (therefore : godOfRevealsTo Catalog.israel Catalog.david → asks Catalog.david) :
    ∃ p, godOfRevealsTo Catalog.israel p ∧ asks p := by
  exact ⟨_,word,therefore word⟩

/-! 2Sa.8.1 1Ch.18.1 | david philistia gath | What did David take from the Philistines?
Samuel describes David taking the bridle of tribute from the Philistines. The parallel in Chronicles names Geth and its dependent towns. The texts agree on the defeated party without requiring the two expressions to mean the same thing. -/
theorem bridle (defeats : Bool → Talmud.Person → Catalog.Entry → Prop)
    (town : Talmud.Person → Catalog.Entry → Prop)
    (samuel : defeats false Catalog.david Catalog.philistia)
    (chronicles : defeats true Catalog.david Catalog.philistia ∧ town Catalog.david Catalog.gath) :
    town Catalog.david Catalog.gath ∧ ∀ account, defeats account Catalog.david Catalog.philistia := by
  exact ⟨chronicles.2,fun b => by cases b <;> simp [samuel,chronicles.1]⟩

/-! 2Sa.8.3 2Sa.8.4 2Sa.8.5 2Sa.8.6 1Ch.18.3 1Ch.18.4 1Ch.18.5 | hadadezer rehob-h7340i zobah david euphrates syria damascus | What did David take from Adarezer?
At the Euphrates David defeats Adarezer son of Rohob, king of Soba. Both accounts give twenty thousand footmen captured and twenty-two thousand Syrians of Damascus slain. The Douay horsemen totals differ by 5,300. -/
theorem adarezer (father : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (battle : Talmud.Person → Talmud.Person → Catalog.Entry)
    (captured : Bool → Talmud.Person → Nat × Nat)
    (slain : Bool → Catalog.Entry → Catalog.Entry → Nat)
    (family : father Catalog.hadadezer = Catalog.«rehob-h7340i»)
    (rule : king Catalog.zobah = Catalog.hadadezer)
    (action : battle Catalog.david Catalog.hadadezer = Catalog.euphrates)
    (samuel : captured false Catalog.david = (1700,20000))
    (chronicles : captured true Catalog.david = (7000,20000))
    (help : ∀ b, slain b Catalog.syria Catalog.damascus = 22000) :
    father (king Catalog.zobah) = Catalog.«rehob-h7340i» ∧ battle Catalog.david (king Catalog.zobah) = Catalog.euphrates ∧ (captured true Catalog.david).2 = (captured false Catalog.david).2 ∧ (captured true Catalog.david).1 - (captured false Catalog.david).1 = 5300 ∧ ∀ b, (captured b Catalog.david).2 + 2000 = slain b Catalog.syria Catalog.damascus := by
  rw [rule,family,action,chronicles,samuel]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro b
  cases b <;> simp [chronicles,samuel,help]

/-! 2Sa.8.7 2Sa.8.8 | david hadadezer jerusalem betah berothah | What did David bring to Jerusalem?
The arms of gold and exceeding much brass from Bete and Beroth. -/
theorem goldAndBrass (takes : Talmud.Person → Talmud.Person → Catalog.Entry)
    (bronze : Talmud.Person → List Catalog.Entry)
    (gold : takes Catalog.david Catalog.hadadezer = Catalog.jerusalem)
    (cities : bronze Catalog.david = [Catalog.betah,Catalog.berothah]) :
    (bronze Catalog.david).Nodup ∧ takes Catalog.david Catalog.hadadezer ∉ bronze Catalog.david := by
  rw [cities,gold]
  decide

/-! 2Sa.8.9 2Sa.8.10 2Sa.8.11 | hamath toi joram-h3141g hadadezer david | What did Thou send?
Thou, king of Hemath and opponent of Adarezer, sends his son Joram to David. The gifts include vessels of silver, gold and brass. -/
theorem threeMetals (king : Catalog.Entry → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (enemy : Talmud.Person → Talmud.Person → Prop)
    (brings : Talmud.Person → Talmud.Person → List String)
    (town : king Catalog.hamath = Catalog.toi)
    (line : father Catalog.«joram-h3141g» = Catalog.toi)
    (rival : enemy Catalog.toi Catalog.hadadezer)
    (vessels : brings Catalog.«joram-h3141g» Catalog.david = ["silver","gold","brass"]) :
    ∃ p, father p = king Catalog.hamath ∧ enemy (father p) Catalog.hadadezer ∧ (brings p Catalog.david).length = 3 := by
  refine ⟨Catalog.«joram-h3141g»,?_⟩
  rw [line,town,vessels]
  exact ⟨rfl,rival,rfl⟩

/-! 2Sa.8.12 2Sa.8.13 2Sa.8.14 | david syria moab ammon philistia amalek hadadezer rehob-h7340i zobah salt-valley edom | From whom was spoil dedicated?
The Douay of Samuel lists Syria first and places the garrisons in Edom. Adarezer of Soba, son of Rohob, concludes the list. Keep the victory in the Valley of Salt separate from the list of offerings. -/
theorem sixDedicated (spoils : Talmud.Person → List (Sum Catalog.Entry Talmud.Person))
    (father : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (valley : Catalog.Entry → Catalog.Entry)
    (guards : Talmud.Person → Catalog.Entry)
    (list : spoils Catalog.david = [.inl Catalog.syria,.inl Catalog.moab,.inl Catalog.ammon,.inl Catalog.philistia,.inl Catalog.amalek,.inr Catalog.hadadezer])
    (line : father Catalog.hadadezer = Catalog.«rehob-h7340i»)
    (reign : king Catalog.zobah = Catalog.hadadezer)
    (field : valley Catalog.syria = Catalog.«salt-valley»)
    (posts : guards Catalog.david = Catalog.edom) :
    (spoils Catalog.david).length = dedicatedFrom.length ∧ (spoils Catalog.david).getLast? = some (.inr (king Catalog.zobah)) ∧ father (king Catalog.zobah) = Catalog.«rehob-h7340i» ∧ Sum.inl (guards Catalog.david) ∉ spoils Catalog.david ∧ valley Catalog.syria ≠ guards Catalog.david := by
  rw [list,reign,line,posts,field]
  decide

/-! 2Sa.8.15 2Sa.8.16 2Sa.8.17 2Sa.8.18 | david israel joab jehoshaphat-h3092g zadok ahimelech-h0288i seraiah-h8304g benaiah zeruiah ahilud ahitub-h0285h abiathar jehoiada-h3077g cherethite pelethites | Who were David’s officers?
David rules Israel. Joab, Josaphat, the two priests, Saraias and Banaias fill five offices. Banaias son of Joiada is over both Cerethi and Phelethi. This Achimelech is called the son of Abiathar. -/
theorem officersNamed (roster : Talmud.Person → Talmud.Person → List (List Talmud.Person))
    (parent : Talmud.Person → Talmud.Person)
    (commands : Talmud.Person → List Catalog.Entry)
    (list : roster Catalog.david Catalog.israel = [[Catalog.joab],[Catalog.«jehoshaphat-h3092g»],[Catalog.zadok,Catalog.«ahimelech-h0288i»],[Catalog.«seraiah-h8304g»],[Catalog.benaiah]])
    (line : parent Catalog.joab = Catalog.zeruiah ∧ parent Catalog.«jehoshaphat-h3092g» = Catalog.ahilud ∧ parent Catalog.zadok = Catalog.«ahitub-h0285h» ∧ parent Catalog.«ahimelech-h0288i» = Catalog.abiathar ∧ parent Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (guards : commands Catalog.benaiah = [Catalog.cherethite,Catalog.pelethites]) :
    (roster Catalog.david Catalog.israel).length = officers.length ∧ (roster Catalog.david Catalog.israel).flatten.length = 6 ∧ ((roster Catalog.david Catalog.israel).flatten.map parent).take 4 = [Catalog.zeruiah,Catalog.ahilud,Catalog.«ahitub-h0285h»,Catalog.abiathar] ∧ ∃ p, parent p = Catalog.«jehoiada-h3077g» ∧ (commands p).length = 2 := by
  rw [list]
  refine ⟨rfl,rfl,?_,_,line.2.2.2.2,by rw [guards]; rfl⟩
  simp [line.1,line.2.1,line.2.2.1,line.2.2.2.1]

/-! 2Sa.9.1 2Sa.9.2 2Sa.9.3 2Sa.9.4 | david saul jonathan ziba machir-h4353h ammiel lo-debar | Was anyone left of Saul’s house?
David asks about the house of Saul for Jonathan’s sake. Siba tells him that a son of Jonathan lives with Machir son of Ammiel in Lodabar. -/
theorem oneLeft (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (reports : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (father host : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (question : asks Catalog.david Catalog.saul Catalog.jonathan)
    (answer : ∃ p, reports Catalog.ziba Catalog.david p ∧ father p = Catalog.jonathan ∧ host p = Catalog.«machir-h4353h»)
    (family : father Catalog.«machir-h4353h» = Catalog.ammiel)
    (place : home Catalog.«machir-h4353h» = Catalog.«lo-debar») :
    asks Catalog.david Catalog.saul Catalog.jonathan ∧ ∃ p, reports Catalog.ziba Catalog.david p ∧ father p = Catalog.jonathan ∧ father (host p) = Catalog.ammiel ∧ home (host p) = Catalog.«lo-debar» := by
  obtain ⟨p,r,f,h⟩ := answer
  exact ⟨question,p,r,f,by rw [h,family],by rw [h,place]⟩

/-! 2Sa.9.5 2Sa.9.6 2Sa.9.7 2Sa.9.8 | mephibosheth jonathan saul machir-h4353h ammiel lo-debar david | How did Miphiboseth answer?
Miphiboseth bows low before David. David has summoned him from the house of Machir son of Ammiel at Lodabar and promises him the land of Saul, his grandfather. -/
theorem deadDog (father : Talmud.Person → Talmud.Person)
    (host : Talmud.Person → Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (restores : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (family : father Catalog.mephibosheth = Catalog.jonathan ∧ father Catalog.jonathan = Catalog.saul)
    (house : host Catalog.mephibosheth = Catalog.«machir-h4353h» ∧ father Catalog.«machir-h4353h» = Catalog.ammiel)
    (origin : city Catalog.«machir-h4353h» = Catalog.«lo-debar»)
    (gift : restores Catalog.david Catalog.mephibosheth Catalog.saul) :
    father (host Catalog.mephibosheth) = Catalog.ammiel ∧ city (host Catalog.mephibosheth) = Catalog.«lo-debar» ∧ restores Catalog.david Catalog.mephibosheth (father (father Catalog.mephibosheth)) := by
  rw [family.1,family.2,house.1,house.2,origin]
  exact ⟨rfl,rfl,gift⟩

/-! 2Sa.9.9 2Sa.9.10 2Sa.9.11 2Sa.9.12 2Sa.9.13 | ziba saul micah-h4318h mephibosheth jerusalem | Who would till Saul’s land?
Siba has fifteen sons and twenty servants. Including Siba makes thirty-six for the work on Saul’s land. Miphiboseth, father of Micha, lives in Jerusalem and eats at the king’s table. -/
theorem sibaHouse (sons servants : Talmud.Person → Nat)
    (works : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (family : sons Catalog.ziba = 15)
    (staff : servants Catalog.ziba = 20)
    (charge : works Catalog.ziba Catalog.saul)
    (child : father Catalog.«micah-h4318h» = Catalog.mephibosheth)
    (city : home Catalog.mephibosheth = Catalog.jerusalem) :
    works Catalog.ziba Catalog.saul ∧ 1 + sons Catalog.ziba + servants Catalog.ziba = 36 ∧ home (father Catalog.«micah-h4318h») = Catalog.jerusalem := by
  rw [family,staff,child,city]
  exact ⟨charge,rfl,rfl⟩

/-! 2Sa.10.1 2Sa.10.2 2Sa.10.3 2Sa.10.4 | ammon hanun nahash-h5176h david | How were David’s servants shamed?
David sends men to console Hanon son of Naas, the new ruler of Ammon. Hanon cuts away half of each beard. On an equal division the removed and remaining parts match. -/
theorem halfBeards (king : Catalog.Entry → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (sends : Talmud.Person → Talmud.Person → Prop)
    (whole cut left : Nat)
    (office : king Catalog.ammon = Catalog.hanun)
    (line : father Catalog.hanun = Catalog.«nahash-h5176h»)
    (message : sends Catalog.david Catalog.hanun)
    (half : 2 * cut = whole)
    (split : cut + left = whole) :
    father (king Catalog.ammon) = Catalog.«nahash-h5176h» ∧ sends Catalog.david (king Catalog.ammon) ∧ left = cut := by
  rw [office,line]
  exact ⟨rfl,message,by omega⟩

/-! 2Sa.10.5 | david jericho | Where were they to wait?
“Stay at Jericho till your beard be grown.” -/
theorem jericho (waitAt : Talmud.Person → Catalog.Entry)
    (leave growth : Catalog.Entry → Nat)
    (order : waitAt Catalog.david = Catalog.jericho)
    (condition : growth Catalog.jericho ≤ leave Catalog.jericho) :
    ¬leave (waitAt Catalog.david) < growth Catalog.jericho := by
  rw [order]
  omega

/-! 2Sa.10.6 2Sa.10.7 2Sa.10.8 | ammon beth-rehob zobah syria maacah tob david joab | Whom did Ammon hire?
Ammon hires twenty thousand Syrians from Rohob and Soba together, one thousand from Maacha and twelve thousand from Istob. David sends Joab against a force of thirty-three thousand. -/
theorem hired (hires : Catalog.Entry → List Catalog.Entry → Nat)
    (region : Catalog.Entry → Catalog.Entry)
    (sends : Talmud.Person → Talmud.Person → Prop)
    (first : hires Catalog.ammon [Catalog.«beth-rehob»,Catalog.zobah] = 20000)
    (country : region Catalog.«beth-rehob» = Catalog.syria ∧ region Catalog.zobah = Catalog.syria)
    (second : hires Catalog.ammon [Catalog.maacah] = 1000)
    (third : hires Catalog.ammon [Catalog.tob] = 12000)
    (order : sends Catalog.david Catalog.joab) :
    sends Catalog.david Catalog.joab ∧ region Catalog.«beth-rehob» = region Catalog.zobah ∧ hires Catalog.ammon [Catalog.«beth-rehob»,Catalog.zobah] + hires Catalog.ammon [Catalog.maacah] + hires Catalog.ammon [Catalog.tob] = 33000 := by
  exact ⟨order,country.1.trans country.2.symm,by omega⟩

/-! 2Sa.10.9 2Sa.10.10 2Sa.10.11 2Sa.10.12 | joab israel syria abishai ammon | How did Joab divide the army?
Joab takes Israel’s picked men against the Syrians and gives the other front to Abisai against Ammon. Each promises help if the other is overmatched. The two clauses also cover the case in which both need it. -/
theorem twoFronts (defends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (tooStrong : Catalog.Entry → Prop)
    (helps : Talmud.Person → Talmud.Person → Prop)
    (fronts : defends Catalog.joab Catalog.israel Catalog.syria ∧ defends Catalog.abishai Catalog.israel Catalog.ammon)
    (first : tooStrong Catalog.syria → helps Catalog.abishai Catalog.joab)
    (second : tooStrong Catalog.ammon → helps Catalog.joab Catalog.abishai) :
    (∃ p q, p ≠ q ∧ defends p Catalog.israel Catalog.syria ∧ defends q Catalog.israel Catalog.ammon) ∧ (tooStrong Catalog.syria ∧ tooStrong Catalog.ammon → helps Catalog.abishai Catalog.joab ∧ helps Catalog.joab Catalog.abishai) := by
  exact ⟨⟨Catalog.joab,Catalog.abishai,by decide,fronts⟩,fun h => ⟨first h.1,second h.2⟩⟩

/-! 2Sa.10.13 2Sa.10.14 2Sa.10.15 | syria joab ammon abishai jerusalem israel | Who fled first?
The Syrians before Joab; then Ammon before Abisai. -/
theorem fledFirst (flees : Catalog.Entry → Talmud.Person → Nat)
    (returns : Talmud.Person → Catalog.Entry → Nat)
    (rallies : Catalog.Entry → Talmud.Person → Prop)
    (syrians : flees Catalog.syria Catalog.joab < flees Catalog.ammon Catalog.abishai)
    (withdraw : flees Catalog.ammon Catalog.abishai < returns Catalog.joab Catalog.jerusalem)
    (again : rallies Catalog.syria Catalog.israel) :
    flees Catalog.syria Catalog.joab < returns Catalog.joab Catalog.jerusalem ∧ rallies Catalog.syria Catalog.israel := by
  exact ⟨by omega,again⟩

/-! 2Sa.10.16 2Sa.10.17 2Sa.10.18 2Sa.10.19 | hadadezer shobach euphrates helam david israel jordan syria ammon | What were the Syrian losses?
Adarezer summons forces from beyond the river. Sobach leads them to Helam, and David crosses the Jordan with Israel. The Douay of Samuel gives the men of seven hundred chariots and forty thousand horsemen. After defeat the Syrians fear to help Ammon. -/
theorem syrianLoss (captain : Talmud.Person → Talmud.Person)
    (comes : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (crosses : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (loss : Catalog.Entry → Nat × Nat)
    (helps : Catalog.Entry → Catalog.Entry → Prop)
    (command : captain Catalog.hadadezer = Catalog.shobach)
    (army : comes Catalog.shobach Catalog.euphrates = Catalog.helam)
    (assembly : crosses Catalog.david Catalog.israel Catalog.jordan = Catalog.helam)
    (tally : loss Catalog.syria = (700,40000))
    (fear : ¬helps Catalog.syria Catalog.ammon) :
    comes (captain Catalog.hadadezer) Catalog.euphrates = crosses Catalog.david Catalog.israel Catalog.jordan ∧ (loss Catalog.syria).2 > (loss Catalog.syria).1 ∧ ¬helps Catalog.syria Catalog.ammon := by
  rw [command,army,assembly,tally]
  exact ⟨rfl,by decide,fear⟩

end Bible.TwoSamuelCovenant

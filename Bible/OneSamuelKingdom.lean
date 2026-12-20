import Bible.Catalog

namespace Bible.OneSamuelKingdom

-- What the king will take, in the order of Samuel's warning (8:11–17).
def kingTakes : List String := ["sons", "daughters", "fields", "tenth of corn", "servants", "tenth of flocks"]

-- The three signs given to Saul (10:2–6).
def signs : List String := ["two men at Rachel's sepulchre", "three men at the oak of Thabor", "prophets at the hill of God"]

/-! 1Sa.8.1 1Sa.8.2 1Sa.8.3 | samuel israel beersheba joel abijah-h0029g | Why did the people ask for a king?
Samuel’s sons Joel and Abia judged in Bersabee, but turned aside after lucre and took bribes. -/
theorem twoSons (judges : Talmud.Person → Talmud.Person → Catalog.Entry → List Talmud.Person)
    (takesBribes : Talmud.Person → Prop)
    (sons : judges Catalog.samuel Catalog.israel Catalog.beersheba = [Catalog.joel,Catalog.«abijah-h0029g»])
    (corrupt : takesBribes Catalog.joel ∧ takesBribes Catalog.«abijah-h0029g») :
    ∃ x y, x ≠ y ∧ judges Catalog.samuel Catalog.israel Catalog.beersheba = [x,y] ∧ takesBribes x ∧ takesBribes y := by
  exact ⟨Catalog.joel,Catalog.«abijah-h0029g»,by decide,sons,corrupt⟩

/-! 1Sa.8.4 1Sa.8.5 1Sa.8.6 1Sa.8.7 1Sa.8.8 1Sa.8.9 | israel samuel ramatha-samuel egypt | Whom had the people rejected?
Samuel hears Israel’s request at Ramatha. The answer traces the rejection back to the departure from Egypt and distinguishes the Lord from the prophet. -/
theorem notThee (rejects : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (refusesRuleSince : Talmud.Person → Catalog.Entry → Prop)
    (verdict : ¬rejects Catalog.israel Catalog.samuel Catalog.«ramatha-samuel»)
    (past : refusesRuleSince Catalog.israel Catalog.egypt) :
    ¬(rejects Catalog.israel Catalog.samuel Catalog.«ramatha-samuel» ↔ refusesRuleSince Catalog.israel Catalog.egypt) := by
  exact fun h => verdict (h.mpr past)

/-! 1Sa.8.10 1Sa.8.11 1Sa.8.12 1Sa.8.13 1Sa.8.14 | samuel | What will the king take first?
Your sons for chariots and captains, your daughters for ointments and cooks, your best fields and vineyards for his servants. -/
theorem firstThree (warning : Talmud.Person → List String)
    (order : warning Catalog.samuel = ["sons","daughters","fields and vineyards"]) :
    (warning Catalog.samuel).take 2 = ["sons","daughters"] ∧ (warning Catalog.samuel)[2]? = some "fields and vineyards" := by
  rw [order]
  decide

/-! 1Sa.8.15 1Sa.8.16 1Sa.8.17 | samuel | How much will the king tithe?
The tenth of corn and vineyards, your servants and asses, and the tenth of flocks: “and you shall be his servants.” -/
theorem twoTenths : kingTakes[3]? = some "tenth of corn" ∧ kingTakes.getLast? = some "tenth of flocks" := by decide

/-! 1Sa.8.18 1Sa.8.19 1Sa.8.20 1Sa.8.21 1Sa.8.22 | israel samuel | What did the people answer?
“Nay: but there shall be a king over us … like all nations.” The Lord said: Hearken to their voice. -/
theorem likeNations (demand : Talmud.Person → Prop)
    (reports : Talmud.Person → Talmud.Person → Prop)
    (hear : Talmud.Person → Prop)
    (people : demand Catalog.israel)
    (relay : demand Catalog.israel → reports Catalog.samuel Catalog.israel)
    (answer : reports Catalog.samuel Catalog.israel → hear Catalog.samuel) :
    reports Catalog.samuel Catalog.israel ∧ hear Catalog.samuel := by
  exact ⟨relay people,answer (relay people)⟩

/-! 1Sa.9.1 1Sa.9.2 | saul kish abiel zeror becorath aphiah benjamin israel | How tall was Saul?
Saul stands above the other Israelites from the shoulders up. Following the named fathers from Saul through Cis takes five steps to Aphia of Benjamin. -/
theorem taller (father tribe : Talmud.Person → Talmud.Person)
    (stature : Talmud.Person → Nat)
    (israelite : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.saul = Catalog.kish ∧ father Catalog.kish = Catalog.abiel ∧ father Catalog.abiel = Catalog.zeror ∧ father Catalog.zeror = Catalog.becorath ∧ father Catalog.becorath = Catalog.aphiah)
    (family : tribe Catalog.aphiah = Catalog.benjamin)
    (tall : ∀ p, israelite p Catalog.israel → p ≠ Catalog.saul → stature p < stature Catalog.saul) :
    tribe (father (father (father (father (father Catalog.saul))))) = Catalog.benjamin ∧ ∀ p, israelite p Catalog.israel → stature Catalog.saul ≤ stature p → p = Catalog.saul := by
  constructor
  · simp [line.1,line.2.1,line.2.2.1,line.2.2.2.1,line.2.2.2.2,family]
  · intro p i h
    exact Classical.byContradiction (fun n => Nat.not_lt_of_ge h (tall p i n))

/-! 1Sa.9.3 1Sa.9.4 1Sa.9.5 | ephraim ephraim-mount saul kish shalishah shaalim benjamin zuph-h6689h | Where did Saul search for the asses?
Through mount Ephraim, Salisa, Salim, the land of Jemini, and to the land of Suph. -/
theorem searched (land : Talmud.Person → Catalog.Entry)
    (searches : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (mount : land Catalog.ephraim = Catalog.«ephraim-mount»)
    (route : searches Catalog.saul Catalog.kish = [land Catalog.ephraim,Catalog.shalishah,Catalog.shaalim,land Catalog.benjamin,Catalog.«zuph-h6689h»]) :
    (searches Catalog.saul Catalog.kish).head? = some Catalog.«ephraim-mount» ∧ (searches Catalog.saul Catalog.kish).drop 3 = [land Catalog.benjamin,Catalog.«zuph-h6689h»] := by
  rw [route,mount]
  exact ⟨rfl,rfl⟩

/-! 1Sa.9.6 1Sa.9.7 1Sa.9.8 1Sa.9.9 1Sa.9.10 | saul israel | What could they give the man of God?
The servant has a quarter of a sicle of silver. In Israel, the one now called prophet was formerly called seer. -/
theorem quarterSicle (servantQuarters : Talmud.Person → Nat)
    (title : Talmud.Person → Bool → String)
    (coin : servantQuarters Catalog.saul = 1)
    (formerly : title Catalog.israel false = "seer")
    (now : title Catalog.israel true = "prophet") :
    servantQuarters Catalog.saul < 4 ∧ title Catalog.israel false ≠ title Catalog.israel true := by
  rw [coin,formerly,now]
  decide

/-! 1Sa.9.13 1Sa.9.14 1Sa.9.15 1Sa.9.16 1Sa.9.17 | saul samuel benjamin israel philistia | What had the Lord told Samuel the day before?
The Lord tells Samuel that a man of Benjamin will come the next day to deliver Israel from the Philistines. Samuel sees Saul on arrival. -/
theorem dayBefore (notice arrival : Talmud.Person → Nat)
    (fromTribe : Talmud.Person → Talmud.Person)
    (deliverer : Talmud.Person → Catalog.Entry → Talmud.Person)
    (nextDay : arrival Catalog.saul = notice Catalog.samuel + 1)
    (origin : fromTribe Catalog.saul = Catalog.benjamin)
    (chosen : deliverer Catalog.israel Catalog.philistia = Catalog.saul) :
    fromTribe (deliverer Catalog.israel Catalog.philistia) = Catalog.benjamin ∧ notice Catalog.samuel < arrival (deliverer Catalog.israel Catalog.philistia) := by
  rw [chosen,origin,nextDay]
  exact ⟨rfl,Nat.lt_succ_self _⟩

/-! 1Sa.9.18 1Sa.9.19 1Sa.9.20 1Sa.9.21 | saul samuel benjamin tribe-benjamin israel | What did Saul answer?
“Am not I a son of Jemini of the least tribe of Israel, and my kindred the last?” The asses lost three days ago were found. -/
theorem least (tribe : Talmud.Person → Catalog.Entry)
    (territory : Talmud.Person → Catalog.Entry)
    (leastOf : Talmud.Person → Catalog.Entry)
    (speaks : Talmud.Person → Talmud.Person → Prop)
    (reply : speaks Catalog.saul Catalog.samuel)
    (origin : tribe Catalog.saul = territory Catalog.benjamin)
    (borders : territory Catalog.benjamin = Catalog.«tribe-benjamin»)
    (rank : leastOf Catalog.israel = Catalog.«tribe-benjamin») :
    ∃ p, speaks p Catalog.samuel ∧ tribe p = leastOf Catalog.israel := by
  exact ⟨Catalog.saul,reply,by rw [origin,borders,rank]⟩

/-! 1Sa.9.22 1Sa.9.23 1Sa.9.24 | samuel saul | Where did Saul sit at the feast?
At the head among about thirty guests, and the shoulder set apart for him was set before him. -/
theorem thirtyGuests (guests : Talmud.Person → List Talmud.Person)
    (rest : List Talmud.Person)
    (seated : guests Catalog.samuel = List.cons Catalog.saul rest)
    (estimate : (guests Catalog.samuel).length = 30) :
    (guests Catalog.samuel).head? = some Catalog.saul ∧ rest.length = 29 := by
  rw [seated] at *
  simp only [List.length_cons] at estimate
  exact ⟨rfl,by omega⟩

/-! 1Sa.9.25 1Sa.9.26 1Sa.9.27 | saul samuel | When was Saul told the word of the Lord?
Samuel calls Saul on the housetop at dawn. At the edge of the town he asks Saul to let the servant go ahead and stay to hear the word. -/
theorem alone (call servantLeaves : Talmud.Person → Nat)
    (speak : Talmud.Person → Talmud.Person → Nat)
    (goesFirst : call Catalog.saul ≤ servantLeaves Catalog.saul)
    (wait : servantLeaves Catalog.saul < speak Catalog.samuel Catalog.saul) :
    call Catalog.saul < speak Catalog.samuel Catalog.saul := by
  omega

/-! 1Sa.10.1 1Sa.10.2 1Sa.10.3 1Sa.10.4 1Sa.10.5 1Sa.10.6 | rachel benjamin zelzah tabor bethel gibeah gibeath-elohim philistia | What three signs were given Saul?
Two men by Rachel’s sepulchre in Benjamin, then three bound for Bethel at Thabor, finally a company of prophets at the hill of God with its Philistine post. -/
theorem threeSigns (tomb : Talmud.Person → Talmud.Person → Catalog.Entry)
    (men : Catalog.Entry → Nat)
    (boundFor post : Catalog.Entry → Catalog.Entry)
    (hill : Catalog.Entry → Catalog.Entry)
    (first : tomb Catalog.rachel Catalog.benjamin = Catalog.zelzah ∧ men Catalog.zelzah = 2)
    (second : boundFor Catalog.tabor = Catalog.bethel ∧ men Catalog.tabor = 3)
    (third : hill Catalog.gibeah = Catalog.«gibeath-elohim» ∧ post Catalog.«gibeath-elohim» = Catalog.philistia) :
    men (tomb Catalog.rachel Catalog.benjamin) + men Catalog.tabor = 5 ∧ boundFor Catalog.tabor ≠ post (hill Catalog.gibeah) := by
  rw [first.1,first.2,second.2,second.1,third.1,third.2]
  decide

/-! 1Sa.10.7 1Sa.10.8 1Sa.10.9 | samuel gilgal saul | How long was Saul to wait at Galgal?
The signs occur that day. Samuel’s instruction for Galgal is to wait seven days until he comes and tells Saul what to do. -/
theorem sevenDays (waitFor : Talmud.Person → Catalog.Entry → Nat)
    (signs : Talmud.Person → Nat)
    (tarry : waitFor Catalog.samuel Catalog.gilgal = 7)
    (sameDay : signs Catalog.saul = 0) :
    signs Catalog.saul < waitFor Catalog.samuel Catalog.gilgal := by
  omega

/-! 1Sa.10.10 1Sa.10.11 1Sa.10.12 1Sa.10.13 | saul kish gibeah | What proverb began?
“Is Saul also among the prophets?” -/
theorem proverb (father : Talmud.Person → Talmud.Person)
    (prophesies : Talmud.Person → Catalog.Entry → Prop)
    (recognition : father Catalog.saul = Catalog.kish)
    (seen : prophesies Catalog.saul Catalog.gibeah) :
    ∃ p, father p = Catalog.kish ∧ prophesies p Catalog.gibeah ∧ p ≠ Catalog.kish := by
  exact ⟨Catalog.saul,recognition,seen,by decide⟩

/-! 1Sa.10.14 1Sa.10.15 1Sa.10.16 | samuel saul | What did Saul tell his uncle?
That the asses were found, but nothing of the kingdom. -/
theorem halfTold (said : Talmud.Person → String → Prop)
    (told : Talmud.Person → String → Prop)
    (messages : said Catalog.samuel "asses" ∧ said Catalog.samuel "kingdom")
    (report : told Catalog.saul "asses" ∧ ¬told Catalog.saul "kingdom") :
     (∃ m, said Catalog.samuel m ∧ told Catalog.saul m) ∧ ¬(∀ m, said Catalog.samuel m → told Catalog.saul m) := by
  exact ⟨⟨"asses",messages.1,report.1⟩,fun h => report.2 (h _ messages.2)⟩

/-! 1Sa.10.17 1Sa.10.18 1Sa.10.19 1Sa.10.20 1Sa.10.21 | samuel israel mizpah egypt benjamin tribe-benjamin matri saul kish | How was Saul chosen at Maspha?
Samuel gathers Israel at Maspha, recalls the departure from Egypt, then draws the tribe of Benjamin, the kindred of Metri and Saul son of Cis. -/
theorem lot (assembly : Talmud.Person → Talmud.Person → Catalog.Entry)
    (reminder : Talmud.Person → Catalog.Entry)
    (tribe : Talmud.Person → Catalog.Entry)
    (family chosen : Catalog.Entry → Talmud.Person)
    (individual father : Talmud.Person → Talmud.Person)
    (meeting : assembly Catalog.samuel Catalog.israel = Catalog.mizpah)
    (past : reminder Catalog.samuel = Catalog.egypt)
    (first : tribe Catalog.benjamin = Catalog.«tribe-benjamin» ∧ chosen Catalog.mizpah = Catalog.benjamin)
    (second : family Catalog.«tribe-benjamin» = Catalog.matri)
    (third : individual Catalog.matri = Catalog.saul ∧ father Catalog.saul = Catalog.kish) :
    reminder Catalog.samuel ≠ assembly Catalog.samuel Catalog.israel ∧ father (individual (family (tribe (chosen (assembly Catalog.samuel Catalog.israel))))) = Catalog.kish := by
  rw [meeting,past,first.2,first.1,second,third.1,third.2]
  decide

/-! 1Sa.10.22 1Sa.10.23 1Sa.10.24 | saul samuel | Where was Saul found?
The answer locates Saul at home in the Douay. Brought out, he stands taller than the rest. Samuel presents him to the people. -/
theorem hidden (tall : Talmud.Person → Prop)
    (presented : Talmud.Person → Talmud.Person → Prop)
    (hidden : Talmud.Person → Prop)
    (found : hidden Catalog.saul)
    (stature : tall Catalog.saul)
    (shown : presented Catalog.samuel Catalog.saul) :
    ∃ p, hidden p ∧ tall p ∧ presented Catalog.samuel p := by
  exact ⟨_,found,stature,shown⟩

/-! 1Sa.10.25 1Sa.10.26 1Sa.10.27 | samuel saul gibeah | How did the people receive Saul?
Some went with him to Gabaa; the children of Belial despised him: “Shall this fellow be able to save us?” But he dissembled. -/
theorem dissembled (dismissed : Talmud.Person → Prop)
    (goes : Talmud.Person → Catalog.Entry → Prop)
    (honour despise : Talmud.Person → Prop)
    (away : dismissed Catalog.samuel → goes Catalog.saul Catalog.gibeah)
    (sent : dismissed Catalog.samuel)
    (reaction : ∃ p, despise p)
    (incompatible : ∀ p, despise p → ¬honour p) :
    goes Catalog.saul Catalog.gibeah ∧ ¬∀ p, honour p := by
  obtain ⟨p,d⟩ := reaction
  exact ⟨away sent,fun h => incompatible p d (h p)⟩

/-! 1Sa.11.1 1Sa.11.2 1Sa.11.3 | ammon nahash jabesh gilead israel | What were Naas’s terms?
Naas the Ammonite demands the right eye of every man of Jabes Galaad as a reproach on Israel. The elders ask for seven days to seek help. -/
theorem rightEyes (king : Catalog.Entry → Talmud.Person)
    (region : Catalog.Entry → Catalog.Entry)
    (terms : Talmud.Person → Catalog.Entry → Nat → Prop)
    (shame : Talmud.Person → Prop)
    (eyes men : Nat)
    (who : king Catalog.ammon = Catalog.nahash)
    (whereAt : region Catalog.jabesh = Catalog.gilead)
    (demand : terms Catalog.nahash Catalog.jabesh eyes → eyes = men ∧ shame Catalog.israel) :
    region Catalog.jabesh = Catalog.gilead ∧ (eyes < men → ¬terms (king Catalog.ammon) Catalog.jabesh eyes) := by
  rw [who]
  exact ⟨whereAt,fun h t => (Nat.ne_of_lt h) (demand t).1⟩

/-! 1Sa.11.4 1Sa.11.5 1Sa.11.6 1Sa.11.7 | jabesh gibeah saul samuel israel | How did Saul hear?
Messengers from Jabes reach Gabaa. Saul comes from the field and hears the report. He sends the summons to Israel in his own name and Samuel’s. -/
theorem fromTheField (news : Catalog.Entry → Catalog.Entry → Prop)
    (hears : Talmud.Person → Catalog.Entry → Prop)
    (summons : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (message : news Catalog.jabesh Catalog.gibeah)
    (report : news Catalog.jabesh Catalog.gibeah → hears Catalog.saul Catalog.jabesh)
    (call : hears Catalog.saul Catalog.jabesh → summons Catalog.saul Catalog.samuel Catalog.israel) :
    hears Catalog.saul Catalog.jabesh ∧ summons Catalog.saul Catalog.samuel Catalog.israel := by
  exact ⟨report message,call (report message)⟩

/-! 1Sa.11.8 | bezek-h0966h israel judah | How many gathered at Bezec?
Three hundred thousand of Israel and thirty thousand of Juda. -/
theorem bezec (muster : Catalog.Entry → Talmud.Person → Nat)
    (israelCount : muster Catalog.«bezek-h0966h» Catalog.israel = 300000)
    (judahCount : muster Catalog.«bezek-h0966h» Catalog.judah = 30000) :
    muster Catalog.«bezek-h0966h» Catalog.israel + muster Catalog.«bezek-h0966h» Catalog.judah = 330000 ∧ muster Catalog.«bezek-h0966h» Catalog.israel = 10 * muster Catalog.«bezek-h0966h» Catalog.judah := by
  omega

/-! 1Sa.11.9 1Sa.11.10 1Sa.11.11 | jabesh gilead saul ammon | How was Jabes saved?
The messengers return to Jabes Galaad. Saul divides the people into three companies. He strikes Ammon at the morning watch and the survivors scatter. -/
theorem threeCompanies (district : Catalog.Entry → Catalog.Entry)
    (companies : Talmud.Person → Catalog.Entry → Nat)
    (companySize : Catalog.Entry → Nat)
    (city : district Catalog.jabesh = Catalog.gilead)
    (order : companies Catalog.saul Catalog.jabesh = 3)
    (scattered : companySize Catalog.ammon < 2) :
    ∃ town, district town = Catalog.gilead ∧ companySize Catalog.ammon < companies Catalog.saul town := by
  exact ⟨Catalog.jabesh,city,by omega⟩

/-! 1Sa.11.12 1Sa.11.13 1Sa.11.14 1Sa.11.15 | saul samuel israel gilgal | Were the scoffers killed?
“No man shall be killed this day, because the Lord this day hath wrought salvation.” The kingdom was renewed at Galgal. -/
theorem noneKilled (execution : Talmud.Person → Talmud.Person → Prop)
    (renew : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (clemency : ∀ p, ¬execution Catalog.saul p)
    (assembly : renew Catalog.samuel Catalog.israel Catalog.gilgal) :
    renew Catalog.samuel Catalog.israel Catalog.gilgal ∧ ¬∃ p, execution Catalog.saul p := by
  exact ⟨assembly,fun ⟨p,h⟩ => clemency p h⟩

/-! 1Sa.12.1 1Sa.12.2 1Sa.12.3 1Sa.12.4 1Sa.12.5 | samuel israel | Had Samuel taken anything?
“Whether I have taken any man’s ox, or ass … ” “Thou hast not wronged us.” The Lord and his anointed are witness. -/
theorem nothingTaken (taken : Talmud.Person → Talmud.Person → String → Nat)
    (answer : ∀ thing, taken Catalog.samuel Catalog.israel thing = 0) :
    taken Catalog.samuel Catalog.israel "ox" + taken Catalog.samuel Catalog.israel "ass" = 0 := by
  rw [answer,answer]

/-! 1Sa.12.6 1Sa.12.7 1Sa.12.8 1Sa.12.9 1Sa.12.10 1Sa.12.11 | israel egypt moses aaron hazor philistia moab sisera gideon bedan-samuel jephthah samuel | Whom did the Lord send?
Samuel names Moses and Aaron in Egypt, then recalls the enemies and four deliverers. The Douay’s Badan and the Hebrew Bedan are indexed under this speech. -/
theorem sentDeliverers (sent : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (hosts : Talmud.Person → List Catalog.Entry)
    (captain : Catalog.Entry → Talmud.Person)
    (later : Talmud.Person → List Talmud.Person)
    (first : sent Catalog.israel Catalog.egypt = [Catalog.moses,Catalog.aaron])
    (enemies : hosts Catalog.israel = [Catalog.hazor,Catalog.philistia,Catalog.moab])
    (commander : captain Catalog.hazor = Catalog.sisera)
    (list : later Catalog.israel = [Catalog.gideon,Catalog.«bedan-samuel»,Catalog.jephthah,Catalog.samuel]) :
    Catalog.sisera ∈ (hosts Catalog.israel).map captain ∧ (sent Catalog.israel Catalog.egypt ++ later Catalog.israel).Nodup ∧ (later Catalog.israel)[1]? = some Catalog.«bedan-samuel» := by
  rw [first,list,enemies]
  refine ⟨?_,by decide,rfl⟩
  simp [commander]

/-! 1Sa.12.12 1Sa.12.13 1Sa.12.14 1Sa.12.15 | nahash ammon israel | Whom did the people choose?
When Naas came, they said “a king shall reign over us,” though the Lord was their king. -/
theorem kingChosen (threat : Talmud.Person → Catalog.Entry → Prop)
    (demand lordRules : Talmud.Person → Prop)
    (comes : threat Catalog.nahash Catalog.ammon)
    (choice : threat Catalog.nahash Catalog.ammon → demand Catalog.israel)
    (already : lordRules Catalog.israel) :
    ¬(lordRules Catalog.israel → ¬ demand Catalog.israel) := by
  exact fun h => h already (choice comes)

/-! 1Sa.12.16 1Sa.12.17 1Sa.12.18 1Sa.12.19 | samuel | What sign was given at wheat harvest?
Thunder and rain, out of season, and the people greatly feared the Lord and Samuel. -/
theorem outOfSeason (prays : Talmud.Person → Prop)
    (thunder rain fear : Prop)
    (call : prays Catalog.samuel)
    (response : prays Catalog.samuel → thunder ∧ rain)
    (witness : thunder → rain → fear) :
    rain ∧ fear := by
  obtain ⟨t,r⟩ := response call
  exact ⟨r,witness t r⟩

/-! 1Sa.12.20 1Sa.12.21 1Sa.12.22 1Sa.12.23 1Sa.12.24 1Sa.12.25 | samuel | Will Samuel cease to pray?
“Far from me be this sin against the Lord, that I should cease to pray for you.” But if they do wickedly, they and their king perish. -/
theorem keepPraying (cease sin : Talmud.Person → Prop)
    (resolve : ¬sin Catalog.samuel)
    (offence : cease Catalog.samuel → sin Catalog.samuel) :
    ¬cease Catalog.samuel := by
  exact fun h => resolve (offence h)

end Bible.OneSamuelKingdom

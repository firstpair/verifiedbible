import Bible.Catalog

namespace Bible.TwoSamuelHouse

-- Only the poor man's flock has an exact size in Nathan's parable (12:2–4).
def poorFlock : Nat := 1

/-! 2Sa.11.1 2Sa.11.2 2Sa.11.3 2Sa.11.4 2Sa.11.5 | joab israel ammon rabbah david jerusalem bathsheba eliam uriah heth | What happened while Joab besieged Rabba?
Joab leads Israel against Ammon at Rabba while David stays in Jerusalem. The report identifies Bethsabee as Eliam’s daughter and the wife of Urias the Hethite. -/
theorem stayedHome (besieges : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (stays : Talmud.Person → Catalog.Entry)
    (father husband people : Talmud.Person → Talmud.Person)
    (campaign : besieges Catalog.joab Catalog.israel Catalog.ammon = Catalog.rabbah)
    (court : stays Catalog.david = Catalog.jerusalem)
    (line : father Catalog.bathsheba = Catalog.eliam ∧ husband Catalog.bathsheba = Catalog.uriah)
    (origin : people Catalog.uriah = Catalog.heth) :
    stays Catalog.david ≠ besieges Catalog.joab Catalog.israel Catalog.ammon ∧ ∃ p, father p = Catalog.eliam ∧ people (husband p) = Catalog.heth := by
  rw [court,campaign]
  exact ⟨by decide,_,line.1,by rw [line.2,origin]⟩

/-! 2Sa.11.6 2Sa.11.7 2Sa.11.8 2Sa.11.9 | joab uriah david heth | Did Urias go down to his house?
“Go into thy house, and wash thy feet.” Urias slept before the gate of the king’s house. -/
theorem atGate (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (people : Talmud.Person → Talmud.Person)
    (home gate : Talmud.Person → Prop)
    (order : sends Catalog.joab Catalog.uriah Catalog.david)
    (hittite : people Catalog.uriah = Catalog.heth)
    (sleep : gate Catalog.uriah)
    (exclusiveLocation : ∀ p, gate p → ¬home p) :
    ∃ p, sends Catalog.joab p Catalog.david ∧ people p = Catalog.heth ∧ ¬home p := by
  exact ⟨_,order,hittite,exclusiveLocation _ sleep⟩

/-! 2Sa.11.10 2Sa.11.11 2Sa.11.12 2Sa.11.13 | israel judah joab david jerusalem uriah | Why would Urias not go home?
“The ark of God and Israel and Juda dwell in tents … and shall I go into my house?” Even drunk he did not go. -/
theorem notEvenDrunk (inTents : Talmud.Person → Prop)
    (stays : Talmud.Person → Catalog.Entry)
    (drunk wentHome : Talmud.Person → Prop)
    (troops : inTents Catalog.israel ∧ inTents Catalog.judah ∧ inTents Catalog.joab)
    (court : stays Catalog.david = Catalog.jerusalem)
    (night : drunk Catalog.uriah ∧ ¬wentHome Catalog.uriah) :
    (∀ p ∈ [Catalog.israel,Catalog.judah,Catalog.joab], inTents p) ∧ stays Catalog.david = Catalog.jerusalem ∧ ¬∀ p, drunk p → wentHome p := by
  exact ⟨by simp [troops.1,troops.2.1,troops.2.2],court,fun h => night.2 (h _ night.1)⟩

/-! 2Sa.11.14 2Sa.11.15 2Sa.11.16 2Sa.11.17 | david joab uriah heth | What did the letter say?
“Set ye Urias in the front of the battle … and leave ye him, that he may be wounded and die.” Urias carried his own sentence. -/
theorem ownLetter (carrier target : Talmud.Person → Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Talmud.Person)
    (sent : carrier Catalog.david Catalog.joab = Catalog.uriah)
    (order : target Catalog.david Catalog.joab = Catalog.uriah)
    (origin : people Catalog.uriah = Catalog.heth) :
    carrier Catalog.david Catalog.joab = target Catalog.david Catalog.joab ∧ people (target Catalog.david Catalog.joab) = Catalog.heth := by
  rw [sent,order,origin]
  exact ⟨rfl,rfl⟩

/-! 2Sa.11.18 2Sa.11.19 2Sa.11.20 2Sa.11.21 | abimelech gideon thebez joab david uriah heth | What precedent did Joab expect David to cite?
Joab expects David to recall how Abimelech son of Jerobaal died at the wall of Thebes. The messenger is to add the death of Urias the Hethite. -/
theorem thebes (father people : Talmud.Person → Talmud.Person)
    (fellAt : Talmud.Person → Catalog.Entry)
    (reports : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.abimelech = Catalog.gideon)
    (wall : fellAt Catalog.abimelech = Catalog.thebez)
    (news : reports Catalog.joab Catalog.david Catalog.uriah)
    (origin : people Catalog.uriah = Catalog.heth) :
    ∃ p q, p ≠ q ∧ father p = Catalog.gideon ∧ fellAt p = Catalog.thebez ∧ reports Catalog.joab Catalog.david q ∧ people q = Catalog.heth := by
  exact ⟨Catalog.abimelech,Catalog.uriah,by decide,line,wall,news,origin⟩

/-! 2Sa.11.22 2Sa.11.23 2Sa.11.24 2Sa.11.25 | uriah heth david joab | What did David answer the messenger?
After the report of Urias the Hethite’s death, David sends a message of encouragement to Joab and directs him to press the assault. -/
theorem variousEvent (people : Talmud.Person → Talmud.Person)
    (news : Talmud.Person → Talmud.Person → Prop)
    (reply : Talmud.Person → Talmud.Person → List String)
    (origin : people Catalog.uriah = Catalog.heth)
    (report : news Catalog.david Catalog.uriah)
    (order : news Catalog.david Catalog.uriah → reply Catalog.david Catalog.joab = ["encourage","press the attack"]) :
    people Catalog.uriah = Catalog.heth ∧ "press the attack" ∈ reply Catalog.david Catalog.joab := by
  rw [order report]
  exact ⟨origin,by decide⟩

/-! 2Sa.11.26 2Sa.11.27 | uriah david | When did David take her?
After the mourning; she bore him a son, “and this thing which David had done, was displeasing to the Lord.” -/
theorem afterMourning (mournsUntil takes : Talmud.Person → Nat)
    (sequence : mournsUntil Catalog.uriah < takes Catalog.david) :
    ¬takes Catalog.david ≤ mournsUntil Catalog.uriah := by
  omega

/-! 2Sa.12.1 2Sa.12.2 2Sa.12.3 2Sa.12.4 | nathan david | What did the rich man take?
Nathan tells David that the poor man had one lamb and the rich man many. Removing one from the poor man leaves none. Removing one from any flock larger than one leaves some. -/
theorem oneLamb (tells : Talmud.Person → Talmud.Person → Prop)
    (story : tells Catalog.nathan Catalog.david)
    (rich : Nat)
    (many : poorFlock < rich) :
    tells Catalog.nathan Catalog.david ∧ poorFlock - 1 = 0 ∧ 0 < rich - 1 ∧ rich - 1 < rich := by
  unfold poorFlock at *
  exact ⟨story,by omega,by omega,by omega⟩

/-! 2Sa.12.5 2Sa.12.6 2Sa.12.7 2Sa.12.8 2Sa.12.9 | nathan david israel saul | What did David pronounce?
David judges the rich man liable for four lambs. Nathan identifies David himself and reminds him of his anointing over Israel and his rescue from Saul. -/
theorem fourfold (inStory : Talmud.Person → Talmud.Person)
    (owes : Talmud.Person → Nat)
    (king : Talmud.Person → Talmud.Person)
    (rescuedFrom : Talmud.Person → Talmud.Person → Prop)
    (verdict : owes (inStory Catalog.nathan) = 4 * poorFlock)
    (charge : inStory Catalog.nathan = Catalog.david)
    (office : king Catalog.israel = Catalog.david)
    (deliverance : rescuedFrom Catalog.david Catalog.saul) :
    owes (king Catalog.israel) = 4 ∧ rescuedFrom (king Catalog.israel) Catalog.saul := by
  rw [charge] at verdict
  rw [office,verdict]
  exact ⟨rfl,deliverance⟩

/-! 2Sa.12.9 2Sa.12.10 2Sa.12.11 2Sa.12.12 | uriah heth ammon israel | How is the judgment measured?
Nathan charges David with using the sword of Ammon against Urias the Hethite. The speech contrasts a secret act with judgment in the sight of Israel. -/
theorem openly (people : Talmud.Person → Talmud.Person)
    (bySword : Talmud.Person → Catalog.Entry → Prop)
    (seen : Talmud.Person → Bool → Prop)
    (man : people Catalog.uriah = Catalog.heth)
    (death : bySword Catalog.uriah Catalog.ammon)
    (hidden : ¬seen Catalog.israel false)
    (openly : seen Catalog.israel true) :
    (∃ p, people p = Catalog.heth ∧ bySword p Catalog.ammon) ∧ ¬(seen Catalog.israel false ↔ seen Catalog.israel true) := by
  exact ⟨⟨_,man,death⟩,fun h => hidden (h.mpr openly)⟩

/-! 2Sa.12.13 2Sa.12.14 | nathan david | Did David die?
Nathan tells David that he will live and that the child will die. The statement about David cannot be extended to both. -/
theorem notDie (answers : Talmud.Person → Talmud.Person → Prop)
    (dies : Talmud.Person → Prop)
    (childDies : Prop)
    (word : answers Catalog.nathan Catalog.david)
    (judgment : answers Catalog.nathan Catalog.david → ¬dies Catalog.david ∧ childDies) :
    ¬(dies Catalog.david ↔ childDies) := by
  exact fun h => (judgment word).1 (h.mpr (judgment word).2)

/-! 2Sa.12.15 2Sa.12.16 2Sa.12.17 2Sa.12.18 | david uriah nathan | How did David plead for the child?
After Nathan leaves, the child born to David by the wife of Urias falls ill. David fasts and spends the night on the ground. -/
theorem fasted (left : Talmud.Person → Nat)
    (fasting : Talmud.Person → Nat)
    (motherWasWifeOf : Talmud.Person → Talmud.Person → Prop)
    (child : motherWasWifeOf Catalog.david Catalog.uriah)
    (order : left Catalog.nathan < fasting Catalog.david) :
    ∃ p, motherWasWifeOf p Catalog.uriah ∧ left Catalog.nathan < fasting p := by
  exact ⟨_,child,order⟩

/-! 2Sa.12.18 2Sa.12.19 2Sa.12.20 2Sa.12.21 2Sa.12.22 2Sa.12.23 | david | How did David know the child was dead?
On the seventh day David sees his servants whispering, asks whether the child has died and receives confirmation. He rises and eats. The fast was for the child’s possible recovery. -/
theorem whispering (death : Nat)
    (asks eats : Talmud.Person → Nat)
    (day : death = 7)
    (question : asks Catalog.david = death)
    (meal : asks Catalog.david ≤ eats Catalog.david) :
    7 ≤ eats Catalog.david ∧ ¬eats Catalog.david < death := by
  omega

/-! 2Sa.12.24 2Sa.12.25 | david bathsheba solomon nathan | What name did Nathan give?
David and Bethsabee’s son is Solomon. Nathan conveys the name rendered “Amiable to the Lord.” Both designations concern one child. -/
theorem amiable (son : Talmud.Person → Talmud.Person → Talmud.Person)
    (names : Talmud.Person → Talmud.Person → String)
    (child : son Catalog.david Catalog.bathsheba = Catalog.solomon)
    (word : names Catalog.nathan Catalog.solomon = "Amiable to the Lord") :
    names Catalog.nathan (son Catalog.david Catalog.bathsheba) = "Amiable to the Lord" := by
  rw [child,word]

/-! 2Sa.12.26 2Sa.12.27 2Sa.12.28 2Sa.12.29 2Sa.12.30 2Sa.12.31 | joab david rabbah ammon jerusalem | What was taken from Rabbath?
Joab sends word that the city of waters at Rabbath is about to fall. David comes, takes the crown weighing a talent of gold, and returns to Jerusalem. -/
theorem crown (reports : Talmud.Person → Talmud.Person → Catalog.Entry)
    (city : Catalog.Entry → Catalog.Entry)
    (crown : Talmud.Person → Catalog.Entry → Nat)
    (returns : Talmud.Person → Catalog.Entry)
    (message : reports Catalog.joab Catalog.david = Catalog.rabbah)
    (capital : city Catalog.ammon = Catalog.rabbah)
    (gold : crown Catalog.david Catalog.rabbah = 1)
    (home : returns Catalog.david = Catalog.jerusalem) :
    reports Catalog.joab Catalog.david = city Catalog.ammon ∧ crown Catalog.david (city Catalog.ammon) = 1 ∧ returns Catalog.david ≠ city Catalog.ammon := by
  rw [message,capital,gold,home]
  decide

/-! 2Sa.13.1 2Sa.13.2 2Sa.13.3 2Sa.13.4 | jonadab-h3122g shimeah david amnon tamar absalom | Who counselled Amnon?
Jonadab is the son of Semmaa, David’s brother, and a friend of Amnon. Thamar is introduced as Absalom’s sister. These are different family relationships in the account. -/
theorem jonadab (father brother : Talmud.Person → Talmud.Person)
    (friend sister : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.«jonadab-h3122g» = Catalog.shimeah ∧ brother Catalog.shimeah = Catalog.david)
    (advice : friend Catalog.«jonadab-h3122g» Catalog.amnon)
    (kin : sister Catalog.tamar Catalog.absalom) :
    sister Catalog.tamar Catalog.absalom ∧ ∃ p, friend p Catalog.amnon ∧ brother (father p) = Catalog.david := by
  exact ⟨kin,_,advice,by rw [line.1,line.2]⟩

/-! 2Sa.13.5 2Sa.13.6 2Sa.13.7 2Sa.13.8 2Sa.13.9 2Sa.13.10 | jonadab-h3122g amnon david tamar | What was the pretext?
Jonadab advises Amnon to feign illness. Amnon asks David to send Thamar to prepare two cakes. -/
theorem twoMesses (advises : Talmud.Person → Talmud.Person → Prop)
    (asks : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (plan : advises Catalog.«jonadab-h3122g» Catalog.amnon)
    (request : asks Catalog.amnon Catalog.david Catalog.tamar = 2) :
    ∃ p, advises Catalog.«jonadab-h3122g» p ∧ asks p Catalog.david Catalog.tamar = 2 := by
  exact ⟨_,plan,request⟩

/-! 2Sa.13.10 2Sa.13.11 2Sa.13.12 2Sa.13.13 2Sa.13.14 2Sa.13.15 2Sa.13.19 | tamar amnon israel | What did Thamar ask?
Thamar explicitly refuses and invokes what is forbidden in Israel. Amnon disregards her refusal and forces her. His action violates the prohibition she has stated. -/
theorem notHeard (refuses : Talmud.Person → Talmud.Person → Prop)
    (forces : Talmud.Person → Talmud.Person → Prop)
    (allowed : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (plea : refuses Catalog.tamar Catalog.amnon)
    (rule : ∀ p q, refuses q p → ¬allowed Catalog.israel p q)
    (violation : forces Catalog.amnon Catalog.tamar) :
    ∃ p q, forces p q ∧ ¬allowed Catalog.israel p q := by
  exact ⟨_,_,violation,rule _ _ plea⟩

/-! 2Sa.13.11 2Sa.13.12 2Sa.13.13 2Sa.13.14 2Sa.13.16 2Sa.13.17 2Sa.13.18 | tamar amnon | What was the second wrong?
Thamar judges being driven out a further and greater wrong. The account records her protest and Amnon’s failure to listen a second time. -/
theorem greaterEvil (says : Talmud.Person → Talmud.Person → Nat → Prop)
    (heeds : Talmud.Person → Talmud.Person → Nat → Prop)
    (both : ∀ n ∈ [1,2], says Catalog.tamar Catalog.amnon n ∧ ¬heeds Catalog.amnon Catalog.tamar n) :
    says Catalog.tamar Catalog.amnon 2 ∧ ¬∃ n ∈ [1,2], heeds Catalog.amnon Catalog.tamar n := by
  exact ⟨(both 2 (by decide)).1,fun ⟨n,h,y⟩ => (both n h).2 y⟩

/-! 2Sa.13.20 2Sa.13.21 2Sa.13.22 | tamar absalom david amnon | What did Absalom do?
Thamar stays with Absalom. David hears of the assault. Absalom says nothing to Amnon, good or bad, though he hates him. His silence is compatible with hostility. -/
theorem neither (stays : Talmud.Person → Talmud.Person → Prop)
    (hears : Talmud.Person → Prop)
    (hates : Talmud.Person → Talmud.Person → Prop)
    (speaks : Talmud.Person → Talmud.Person → Bool → Prop)
    (refuge : stays Catalog.tamar Catalog.absalom)
    (news : hears Catalog.david)
    (anger : hates Catalog.absalom Catalog.amnon)
    (silent : ∀ b, ¬speaks Catalog.absalom Catalog.amnon b) :
    hears Catalog.david ∧ ∃ p, stays Catalog.tamar p ∧ hates p Catalog.amnon ∧ ¬∃ b, speaks p Catalog.amnon b := by
  exact ⟨news,_,refuge,anger,fun ⟨b,h⟩ => silent b h⟩

/-! 2Sa.13.23 2Sa.13.24 2Sa.13.25 2Sa.13.26 2Sa.13.27 | absalom baal-hazor ephraim-h0669l amnon | When did Absalom act?
After two full years Absalom holds a shearing at Baalhasor near Ephraim. He asks that Amnon be sent with him. -/
theorem twoYears (feast : Talmud.Person → Catalog.Entry)
    (near : Catalog.Entry → Catalog.Entry)
    (years : Talmud.Person → Talmud.Person → Nat)
    (shearing : feast Catalog.absalom = Catalog.«baal-hazor»)
    (place : near Catalog.«baal-hazor» = Catalog.«ephraim-h0669l»)
    (interval : years Catalog.absalom Catalog.amnon = 2) :
    near (feast Catalog.absalom) = Catalog.«ephraim-h0669l» ∧ 12 * years Catalog.absalom Catalog.amnon = 24 := by
  rw [shearing,place,interval]
  decide

/-! 2Sa.13.28 2Sa.13.29 2Sa.13.30 2Sa.13.31 | david amnon absalom | What rumour came to David?
David hears that Absalom has killed all the king’s sons. The report would include a second victim beyond Amnon as soon as one other son is in view. -/
theorem rumour (sons : Talmud.Person → Talmud.Person → Prop)
    (reported : Talmud.Person → Talmud.Person → Prop)
    (first : sons Catalog.david Catalog.amnon)
    (other : ∃ p, sons Catalog.david p ∧ p ≠ Catalog.amnon)
    (allSons : ∀ p, sons Catalog.david p → reported Catalog.absalom p) :
    reported Catalog.absalom Catalog.amnon ∧ ∃ p, p ≠ Catalog.amnon ∧ reported Catalog.absalom p := by
  obtain ⟨p,h,n⟩ := other
  exact ⟨allSons _ first,p,n,allSons _ h⟩

/-! 2Sa.13.32 2Sa.13.33 2Sa.13.34 2Sa.13.35 2Sa.13.36 | jonadab-h3122g shimeah david amnon absalom tamar horon-road | What did Jonadab correct?
Jonadab son of Semmaa tells David only Amnon is dead. He traces Absalom’s decision to the wrong done to Thamar. The watchman’s added report in Russian names the road of Horon. -/
theorem onlyAmnon (father : Talmud.Person → Talmud.Person)
    (report : Talmud.Person → Talmud.Person → List Talmud.Person)
    (reason : Talmud.Person → Talmud.Person → Prop)
    (road : Bool → Option Catalog.Entry)
    (son : father Catalog.«jonadab-h3122g» = Catalog.shimeah)
    (correction : report Catalog.«jonadab-h3122g» Catalog.david = [Catalog.amnon])
    (motive : reason Catalog.absalom Catalog.tamar)
    (addition : road true = some Catalog.«horon-road» ∧ road false = none) :
    ∃ p, father p = Catalog.shimeah ∧ Catalog.absalom ∉ report p Catalog.david ∧ (report p Catalog.david).length = 1 ∧ reason Catalog.absalom Catalog.tamar ∧ road true ≠ road false := by
  refine ⟨_,son,?_⟩
  rw [correction,addition.1,addition.2]
  exact ⟨by decide,rfl,motive,by decide⟩

/-! 2Sa.13.37 2Sa.13.38 2Sa.13.39 | talmai ammihud-h5989j geshur absalom david amnon | How long was Absalom in Gessur?
Absalom flees to Tholomai son of Ammiud, king of Gessur, and stays three years. David is consoled over Amnon’s death. -/
theorem threeYears (father : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (years : Talmud.Person → Talmud.Person → Nat)
    (comforted : Talmud.Person → Talmud.Person → Prop)
    (family : father Catalog.talmai = Catalog.«ammihud-h5989j»)
    (rule : king Catalog.geshur = Catalog.talmai)
    (exile : years Catalog.absalom Catalog.talmai = 3)
    (grief : comforted Catalog.david Catalog.amnon) :
    father (king Catalog.geshur) = Catalog.«ammihud-h5989j» ∧ years Catalog.absalom (king Catalog.geshur) * 12 = 36 ∧ comforted Catalog.david Catalog.amnon := by
  rw [rule,family,exile]
  exact ⟨rfl,rfl,grief⟩

/-! 2Sa.14.1 2Sa.14.2 2Sa.14.3 | joab zeruiah tekoa absalom | Whom did Joab send?
A wise woman of Thecua, feigning to be a mourner. -/
theorem wiseWoman (mother : Talmud.Person → Talmud.Person)
    (fetches : Talmud.Person → Catalog.Entry → Prop)
    (forWhom : Talmud.Person → Talmud.Person)
    (son : mother Catalog.joab = Catalog.zeruiah)
    (plan : fetches Catalog.joab Catalog.tekoa)
    (cause : forWhom Catalog.joab = Catalog.absalom) :
    ∃ p, mother p = Catalog.zeruiah ∧ fetches p Catalog.tekoa ∧ forWhom p = Catalog.absalom := by
  exact ⟨_,son,plan,cause⟩

/-! 2Sa.14.4 2Sa.14.5 2Sa.14.6 2Sa.14.7 | tekoa | What was the widow’s story?
Two sons quarrelled and one slew the other; the kindred would kill the survivor and quench her last spark. -/
theorem lastSpark (sons lost : Catalog.Entry → Nat)
    (story : sons Catalog.tekoa = 2)
    (death : lost Catalog.tekoa = 1) :
    sons Catalog.tekoa - lost Catalog.tekoa = 1 ∧ sons Catalog.tekoa - (lost Catalog.tekoa + 1) = 0 := by
  omega

/-! 2Sa.14.8 2Sa.14.9 2Sa.14.10 2Sa.14.11 | tekoa | What did the king swear?
The king’s oath to the woman of Thecua excludes even a single hair of her son being lost. -/
theorem oneHair (lost : Catalog.Entry → Nat)
    (oath : lost Catalog.tekoa = 0) :
    ¬∃ n : Nat, 0 < n ∧ n ≤ lost Catalog.tekoa := by
  omega

/-! 2Sa.14.12 2Sa.14.13 2Sa.14.15 2Sa.14.16 2Sa.14.17 | david absalom | How did she turn the case?
“Why hast thou thought such a thing against the people of God … that he will not bring home again his own exile?” -/
theorem turned (sonSpared absalomBanished : Bool) (h1 : sonSpared = true) (h2 : absalomBanished = true) :
    (sonSpared && absalomBanished) = true := by rw [h1, h2]; rfl

/-! 2Sa.14.2 2Sa.14.18 2Sa.14.19 2Sa.14.20 | joab tekoa | Who was behind it?
The king asks whether Joab directed the woman’s speech. She credits him with giving her the words. -/
theorem joabsHand (directs : Talmud.Person → Catalog.Entry → Prop)
    (givesWords : Talmud.Person → Catalog.Entry → Prop)
    (admission : givesWords Catalog.joab Catalog.tekoa)
    (rule : ∀ p, givesWords p Catalog.tekoa → directs p Catalog.tekoa) :
    ∃ p, givesWords p Catalog.tekoa ∧ directs p Catalog.tekoa := by
  exact ⟨_,admission,rule _ admission⟩

/-! 2Sa.14.21 2Sa.14.22 2Sa.14.23 2Sa.14.24 | joab absalom geshur jerusalem | Did Absalom see the king?
Brought to Jerusalem, “let him not see my face.” -/
theorem notSeen (brings : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (seesKing : Talmud.Person → Prop)
    (returning : brings Catalog.joab Catalog.absalom = (Catalog.geshur,Catalog.jerusalem))
    (order : ¬seesKing Catalog.absalom) :
    ¬∀ p, (brings Catalog.joab p).2 = Catalog.jerusalem → seesKing p := by
  exact fun h => order (h _ (by rw [returning]))

/-! 2Sa.13.1 2Sa.14.25 2Sa.14.26 2Sa.14.27 | israel absalom tamar-h8559i tamar | How heavy was Absalom’s hair?
The annual cutting of Absalom’s hair gives a weight of two hundred sicles. He has three sons and one daughter, Thamar, who shares a name with his sister. -/
theorem hair (weight sons : Talmud.Person → Nat)
    (daughters : Talmud.Person → List Talmud.Person)
    (admired : Talmud.Person → Talmud.Person → Prop)
    (kingdom : admired Catalog.israel Catalog.absalom)
    (annual : weight Catalog.absalom = 200)
    (boys : sons Catalog.absalom = 3)
    (girl : daughters Catalog.absalom = [Catalog.«tamar-h8559i»]) :
    admired Catalog.israel Catalog.absalom ∧ weight Catalog.absalom = 200 ∧ sons Catalog.absalom + (daughters Catalog.absalom).length = 4 ∧ Catalog.tamar ∉ daughters Catalog.absalom := by
  rw [annual,boys,girl]
  exact ⟨kingdom,rfl,rfl,by decide⟩

/-! 2Sa.14.28 2Sa.14.29 2Sa.14.30 2Sa.14.31 2Sa.14.32 2Sa.14.33 | absalom geshur jerusalem joab | How did Absalom summon Joab?
After his return from Gessur, Absalom spends two years in Jerusalem without seeing the king. Joab ignores two summonses before coming about the burned field. -/
theorem twoRefusals (years : Talmud.Person → Catalog.Entry → Nat)
    (ignored : Talmud.Person → Talmud.Person → Nat)
    (returnFrom : Talmud.Person → Catalog.Entry)
    (exile : returnFrom Catalog.absalom = Catalog.geshur)
    (interval : years Catalog.absalom Catalog.jerusalem = 2)
    (calls : ignored Catalog.joab Catalog.absalom = 2) :
    returnFrom Catalog.absalom ≠ Catalog.jerusalem ∧ 12 * years Catalog.absalom Catalog.jerusalem = 24 ∧ ignored Catalog.joab Catalog.absalom + 1 = 3 := by
  rw [exile,interval,calls]
  decide

end Bible.TwoSamuelHouse

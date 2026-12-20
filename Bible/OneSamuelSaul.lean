import Bible.Catalog

namespace Bible.OneSamuelSaul

-- Saul's household named in 14:49–51.
def sauls : List String := ["Jonathan", "Jessui", "Melchisua"]
def daughters : List String := ["Merob", "Michol"]

/-! 1Sa.13.1 1Sa.13.2 1Sa.13.3 1Sa.13.4 | israel saul michmash bethel jonathan benjamin gibeah philistia geba hebrews gilgal | How did Saul divide his men?
The two forces total the three thousand chosen from Israel. The Douay writes Gabaa for Jonathan’s camp in Benjamin and for the garrison he strikes. The Hebrew distinguishes the two names. -/
theorem threeThousand (muster : Talmud.Person → Nat)
    (forces : Talmud.Person → List Catalog.Entry → Nat)
    (town : Talmud.Person → Catalog.Entry)
    (raid : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (call : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (size : muster Catalog.israel = 3000)
    (first : forces Catalog.saul [Catalog.michmash,Catalog.bethel] = 2000)
    (second : forces Catalog.jonathan [town Catalog.benjamin] = 1000)
    (camp : town Catalog.benjamin = Catalog.gibeah)
    (blow : raid Catalog.jonathan Catalog.philistia Catalog.geba)
    (summons : raid Catalog.jonathan Catalog.philistia Catalog.geba → call Catalog.saul Catalog.hebrews Catalog.gilgal) :
    forces Catalog.saul [Catalog.michmash,Catalog.bethel] + forces Catalog.jonathan [Catalog.gibeah] = muster Catalog.israel ∧ town Catalog.benjamin ≠ Catalog.geba ∧ call Catalog.saul Catalog.hebrews Catalog.gilgal := by
  rw [camp] at second
  rw [camp,first,second,size]
  exact ⟨rfl,by decide,summons blow⟩

/-! 1Sa.13.5 1Sa.13.6 1Sa.13.7 | philistia israel michmash beth-aven hebrews jordan gad gilead saul gilgal | What army came against Israel?
At Machmas, east of Bethaven, the Philistines muster five chariots for every horseman in the Douay count. Some Hebrews cross the Jordan to Gad and Galaad while Saul is still at Galgal. -/
theorem chariots (army : Catalog.Entry → Talmud.Person → Nat × Nat)
    (camp : Catalog.Entry → Catalog.Entry)
    (eastOf : Catalog.Entry → Catalog.Entry → Prop)
    (crosses : Catalog.Entry → Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (stays : Talmud.Person → Catalog.Entry)
    (strength : army Catalog.philistia Catalog.israel = (30000,6000))
    (station : camp Catalog.philistia = Catalog.michmash)
    (position : eastOf Catalog.michmash Catalog.«beth-aven»)
    (escape : crosses Catalog.hebrews Catalog.jordan Catalog.gad Catalog.gilead)
    (waiting : stays Catalog.saul = Catalog.gilgal) :
    (army Catalog.philistia Catalog.israel).1 = 5 * (army Catalog.philistia Catalog.israel).2 ∧ eastOf (camp Catalog.philistia) Catalog.«beth-aven» ∧ ∃ dest, crosses Catalog.hebrews Catalog.jordan Catalog.gad dest ∧ dest ≠ stays Catalog.saul := by
  rw [strength,station,waiting]
  exact ⟨rfl,position,Catalog.gilead,escape,by decide⟩

/-! 1Sa.13.8 1Sa.13.9 1Sa.13.10 | saul gilgal samuel | Did Saul wait the seven days?
He waited seven days; Samuel had not come, and as he finished the holocaust Samuel arrived. -/
theorem sevenDays (waited : Talmud.Person → Catalog.Entry → Nat)
    (arrival finish : Talmud.Person → Nat)
    (days : waited Catalog.saul Catalog.gilgal = 7)
    (ordering : finish Catalog.saul ≤ arrival Catalog.samuel) :
    waited Catalog.saul Catalog.gilgal = 7 ∧ ¬arrival Catalog.samuel < finish Catalog.saul := by
  omega

/-! 1Sa.13.11 1Sa.13.12 1Sa.13.13 1Sa.13.14 | philistia michmash saul gilgal samuel israel | Why was the kingdom not to continue?
Saul points to the Philistines at Machmas and the danger at Galgal. Samuel rules that Saul has failed to keep the command and his kingdom over Israel will not last. -/
theorem notContinue (camp : Catalog.Entry → Catalog.Entry)
    (offered : Talmud.Person → Catalog.Entry → Prop)
    (rebuke : Talmud.Person → Talmud.Person → Prop)
    (lasts : Talmud.Person → Talmud.Person → Prop)
    (enemy : camp Catalog.philistia = Catalog.michmash)
    (act : offered Catalog.saul Catalog.gilgal)
    (judgment : rebuke Catalog.samuel Catalog.saul)
    (sentence : ∀ p, rebuke Catalog.samuel p → ¬lasts p Catalog.israel) :
    ∃ p, offered p Catalog.gilgal ∧ camp Catalog.philistia ≠ Catalog.gilgal ∧ ¬lasts p Catalog.israel := by
  rw [enemy]
  exact ⟨_,act,by decide,sentence _ judgment⟩

/-! 1Sa.13.15 1Sa.13.16 1Sa.13.17 1Sa.13.18 | samuel gilgal gibeah benjamin saul jonathan geba philistia michmash ophrah-h6084g shual-h7777a beth-horon-lower zeboim-valley | How many remained with Saul?
About six hundred. Samuel goes up from Galgal. The Philistine companies from Machmas take three routes, the first towards Ephra in Sual, the next towards Beth-horon, the last above the valley of Seboim. -/
theorem sixHundred (went : Talmud.Person → Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (count : Talmud.Person → Nat)
    (withSon : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (routes : Catalog.Entry → Catalog.Entry → List (List Catalog.Entry))
    (trip : went Catalog.samuel Catalog.gilgal Catalog.gibeah Catalog.benjamin)
    (estimate : count Catalog.saul = 600)
    (station : withSon Catalog.saul Catalog.jonathan Catalog.geba)
    (raid : routes Catalog.philistia Catalog.michmash = [[Catalog.«ophrah-h6084g»,Catalog.«shual-h7777a»],[Catalog.«beth-horon-lower»],[Catalog.«zeboim-valley»]]) :
    ∃ town, went Catalog.samuel Catalog.gilgal town Catalog.benjamin ∧ town ≠ Catalog.geba ∧ withSon Catalog.saul Catalog.jonathan Catalog.geba ∧ count Catalog.saul = 600 ∧ (routes Catalog.philistia Catalog.michmash).length = 3 ∧ (routes Catalog.philistia Catalog.michmash).flatten.Nodup := by
  rw [raid]
  exact ⟨_,trip,by decide,station,estimate,rfl,by decide⟩

/-! 1Sa.13.19 1Sa.13.20 1Sa.13.21 1Sa.13.22 1Sa.13.23 | philistia hebrews israel michmash saul jonathan | Why had Israel no swords?
The Philistines sought to prevent the Hebrews from making arms. At the pass of Machmas only Saul and Jonathan are named with sword or spear. -/
theorem twoSwords (armed : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (ban : Catalog.Entry → Catalog.Entry → Prop)
    (control : ban Catalog.philistia Catalog.hebrews)
    (weapons : armed Catalog.israel Catalog.michmash = [Catalog.saul,Catalog.jonathan]) :
    ban Catalog.philistia Catalog.hebrews ∧ (armed Catalog.israel Catalog.michmash).Nodup ∧ ∀ p, p ∈ armed Catalog.israel Catalog.michmash ↔ p = Catalog.saul ∨ p = Catalog.jonathan := by
  rw [weapons]
  exact ⟨control,by decide,by simp⟩

/-! 1Sa.14.1 1Sa.14.2 1Sa.14.3 | saul gibeah migron jonathan philistia ahijah-ahitub ahitub ichabod phinehas-h6372h eli shiloh | Who was with Saul under the pomegranate tree?
Saul stays near Gabaa. Jonathan has gone to the Philistine post. Achias wears the ephod. Following his father Achitob and his father’s brother Ichabod leads back to Phinees and Heli. -/
theorem achias (station : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (goesTo : Talmud.Person → Catalog.Entry)
    (father brother : Talmud.Person → Talmud.Person)
    (priest : Talmud.Person → Catalog.Entry)
    (camp : station Catalog.saul = (Catalog.gibeah,Catalog.migron))
    (absent : goesTo Catalog.jonathan = Catalog.philistia)
    (line : father Catalog.«ahijah-ahitub» = Catalog.ahitub ∧ brother Catalog.ahitub = Catalog.ichabod ∧ father Catalog.ichabod = Catalog.«phinehas-h6372h» ∧ father Catalog.«phinehas-h6372h» = Catalog.eli)
    (office : priest Catalog.eli = Catalog.shiloh) :
    goesTo Catalog.jonathan ≠ (station Catalog.saul).2 ∧ priest (father (father (brother (father Catalog.«ahijah-ahitub»)))) = Catalog.shiloh := by
  rw [camp,absent,line.1,line.2.1,line.2.2.1,line.2.2.2,office]
  decide

/-! 1Sa.14.4 1Sa.14.5 | jonathan philistia bozez seneh michmash geba | What lay between the passes?
Two sharp rocks, Boses and Sene, one toward Machmas on the north, one toward Gabaa on the south. -/
theorem twoRocks (cliffs : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (faces : List Catalog.Entry)
    (passage : cliffs Catalog.jonathan Catalog.philistia = [Catalog.bozez,Catalog.seneh])
    (sides : faces = [Catalog.michmash,Catalog.geba]) :
    (cliffs Catalog.jonathan Catalog.philistia).Nodup ∧ faces.Nodup ∧ (cliffs Catalog.jonathan Catalog.philistia).length = faces.length := by
  rw [passage,sides]
  decide

/-! 1Sa.14.6 1Sa.14.7 1Sa.14.8 1Sa.14.9 1Sa.14.10 | jonathan philistia | What sign did Jonathan set?
“It is easy for the Lord to save either by many, or by few.” If they say “come up,” we go up. -/
theorem sign (comeUp : Bool) : (if comeUp then "go up" else "stand still") = "go up" ↔ comeUp = true := by cases comeUp <;> decide

/-! 1Sa.14.11 1Sa.14.12 1Sa.14.13 1Sa.14.14 1Sa.14.15 | philistia hebrews jonathan israel | How many fell in the first slaughter?
The Philistines take the two men for Hebrews coming out of hiding. Jonathan and his armourbearer strike about twenty in half an acre. Jonathan has told his companion the enemy is given into Israel’s hands. -/
theorem twenty (identify : Catalog.Entry → Catalog.Entry → Prop)
    (fallen : Talmud.Person → Catalog.Entry → Nat)
    (promise : Talmud.Person → Talmud.Person → Prop)
    (seen : identify Catalog.philistia Catalog.hebrews)
    (estimate : fallen Catalog.jonathan Catalog.philistia = 20)
    (assurance : promise Catalog.jonathan Catalog.israel) :
    ∃ force, identify force Catalog.hebrews ∧ fallen Catalog.jonathan force = 20 ∧ promise Catalog.jonathan Catalog.israel := by
  exact ⟨_,seen,estimate,assurance⟩

/-! 1Sa.14.16 1Sa.14.17 1Sa.14.18 1Sa.14.19 | benjamin gibeah philistia jonathan saul ahijah-ahitub israel | Who was found missing?
Jonathan and his armourbearer; Saul called for the ark, then said to the priest: “Draw in thy hand.” -/
theorem missing (watch : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (there : Talmud.Person → Prop)
    (orders : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (seen : watch Catalog.benjamin Catalog.gibeah Catalog.philistia)
    (roll : ¬there Catalog.jonathan)
    (ark : orders Catalog.saul Catalog.«ahijah-ahitub» Catalog.israel)
    (attending : there Catalog.«ahijah-ahitub») :
    watch Catalog.benjamin Catalog.gibeah Catalog.philistia ∧ ∃ p, orders Catalog.saul p Catalog.israel ∧ there p ∧ ∃ q, q ≠ p ∧ ¬there q := by
  exact ⟨seen,_,ark,attending,Catalog.jonathan,by decide,roll⟩

/-! 1Sa.14.20 1Sa.14.21 1Sa.14.22 1Sa.14.23 | hebrews philistia israel saul jonathan ephraim ephraim-mount beth-aven | Who turned against the Philistines?
Every man’s sword was against his neighbour; the Hebrews with the Philistines turned, and those hidden in mount Ephraim pursued. -/
theorem turned (leaves : Catalog.Entry → Catalog.Entry → Prop)
    (joins : Catalog.Entry → Talmud.Person → List Talmud.Person)
    (mount pursuit : Talmud.Person → Catalog.Entry)
    (back : leaves Catalog.hebrews Catalog.philistia)
    (returning : joins Catalog.hebrews Catalog.israel = [Catalog.saul,Catalog.jonathan])
    (place : mount Catalog.ephraim = Catalog.«ephraim-mount»)
    (endPoint : pursuit Catalog.israel = Catalog.«beth-aven») :
    ∃ people, leaves people Catalog.philistia ∧ Catalog.jonathan ∈ joins people Catalog.israel ∧ Catalog.saul ∈ joins people Catalog.israel ∧ pursuit Catalog.israel ≠ mount Catalog.ephraim := by
  refine ⟨_,back,?_⟩
  rw [returning,endPoint,place]
  decide

/-! 1Sa.14.24 1Sa.14.25 1Sa.14.26 1Sa.14.27 1Sa.14.28 | saul israel jonathan | What was Saul’s oath?
“Cursed be the man that shall eat food till evening.” Jonathan did not hear, and tasted honey with the end of his rod. -/
theorem didNotHear (oath : Talmud.Person → Talmud.Person → Prop)
    (heard eats : Talmud.Person → Prop)
    (charged : oath Catalog.saul Catalog.israel)
    (absent : ¬heard Catalog.jonathan)
    (honey : eats Catalog.jonathan) :
    oath Catalog.saul Catalog.israel ∧ ¬∀ p, eats p → heard p := by
  exact ⟨charged,fun h => absent (h _ honey)⟩

/-! 1Sa.14.29 1Sa.14.30 1Sa.14.31 1Sa.14.32 | philistia michmash aijalon jonathan | What did Jonathan say of the oath?
“My father hath troubled the land … how much more if the people had eaten.” They smote from Machmas to Ailon and fell upon the spoil. -/
theorem howMuchMore (route : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (estimate : Talmud.Person → Bool → Nat)
    (chase : route Catalog.philistia = (Catalog.michmash,Catalog.aijalon))
    (more : estimate Catalog.jonathan false < estimate Catalog.jonathan true) :
    (route Catalog.philistia).1 ≠ (route Catalog.philistia).2 ∧ 0 < estimate Catalog.jonathan true - estimate Catalog.jonathan false := by
  rw [chase]
  exact ⟨by decide,by omega⟩

/-! 1Sa.14.33 1Sa.14.34 1Sa.14.35 | saul | Which altar was Saul’s first?
Saul orders a stone brought for slaughter before the account of his first altar. The two instructions have different purposes. -/
theorem firstAltar (stone altar : Talmud.Person → Nat)
    (first : stone Catalog.saul < altar Catalog.saul) :
    stone Catalog.saul ≠ altar Catalog.saul ∧ 0 < altar Catalog.saul := by
  omega

/-! 1Sa.14.36 1Sa.14.37 1Sa.14.38 1Sa.14.39 | saul philistia israel jonathan | Why did God not answer?
Saul proposes pursuing the Philistines but receives no answer concerning Israel. He vows death even for Jonathan, if found guilty. -/
theorem noAnswer (answers : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (guilty sentence : Talmud.Person → Prop)
    (silence : ¬answers Catalog.saul Catalog.philistia Catalog.israel)
    (vow : guilty Catalog.jonathan → sentence Catalog.jonathan) :
    ¬(guilty Catalog.jonathan ∧ (answers Catalog.saul Catalog.philistia Catalog.israel ∨ ¬sentence Catalog.jonathan)) := by
  grind

/-! 1Sa.14.40 1Sa.14.41 1Sa.14.42 | israel saul jonathan | How did the lot fall?
Saul and Jonathan on one side, the people on the other; Saul and Jonathan were taken, then Jonathan. -/
theorem lots (selected : Talmud.Person → List Talmud.Person)
    (finalist : Talmud.Person)
    (first : selected Catalog.israel = [Catalog.saul,Catalog.jonathan])
    (second : finalist = Catalog.jonathan) :
    finalist ∈ selected Catalog.israel ∧ (selected Catalog.israel).erase finalist = [Catalog.saul] := by
  rw [first,second]
  decide

/-! 1Sa.14.43 1Sa.14.44 1Sa.14.45 1Sa.14.46 | saul jonathan israel philistia | Was Jonathan put to death?
“Shall Jonathan then die, who hath wrought this great salvation?” The people delivered him. -/
theorem delivered (condemns rescues : Talmud.Person → Talmud.Person → Prop)
    (died : Talmud.Person → Prop)
    (leaves : Talmud.Person → Catalog.Entry → Prop)
    (sentence : condemns Catalog.saul Catalog.jonathan)
    (rescue : rescues Catalog.israel Catalog.jonathan)
    (stops : leaves Catalog.saul Catalog.philistia)
    (saved : ∀ p, rescues Catalog.israel p → ¬died p) :
    leaves Catalog.saul Catalog.philistia ∧ ¬∀ p, condemns Catalog.saul p → died p := by
  exact ⟨stops,fun h => saved _ rescue (h _ sentence)⟩

/-! 1Sa.14.47 1Sa.14.48 | saul israel moab ammon edom zobah philistia amalek | Against whom did Saul fight?
Moab, Ammon, Edom, the kings of Soba, the Philistines, and Amalec. -/
theorem enemies (campaigns : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (battles : campaigns Catalog.saul Catalog.israel = [Catalog.moab,Catalog.ammon,Catalog.edom,Catalog.zobah,Catalog.philistia,Catalog.amalek]) :
    (campaigns Catalog.saul Catalog.israel).Nodup ∧ (campaigns Catalog.saul Catalog.israel).length = 6 := by
  rw [battles]
  decide

/-! 1Sa.9.1 1Sa.14.49 1Sa.14.50 1Sa.14.51 1Sa.14.52 | saul jonathan abinadab malchi-shua merab michal ahinoam-h0293g ahimaaz-h0290g abner ner abiel kish | Who were Saul’s household?
The five children listed here include Jessui, indexed with Abinadab. Saul’s wife is the daughter of Achimaas. His captain Abner and Saul have the same grandfather in this account and 1 Samuel 9:1. -/
theorem household (children : Talmud.Person → List Talmud.Person)
    (father wife captain : Talmud.Person → Talmud.Person)
    (family : children Catalog.saul = [Catalog.jonathan,Catalog.abinadab,Catalog.«malchi-shua»,Catalog.merab,Catalog.michal])
    (queen : wife Catalog.saul = Catalog.«ahinoam-h0293g» ∧ father Catalog.«ahinoam-h0293g» = Catalog.«ahimaaz-h0290g»)
    (leader : captain Catalog.saul = Catalog.abner ∧ father Catalog.abner = Catalog.ner)
    (uncle : father Catalog.ner = Catalog.abiel)
    (king : father Catalog.saul = Catalog.kish ∧ father Catalog.kish = Catalog.abiel) :
    (children Catalog.saul).length = 5 ∧ father (wife Catalog.saul) = Catalog.«ahimaaz-h0290g» ∧ father (captain Catalog.saul) ≠ father Catalog.saul ∧ father (father (captain Catalog.saul)) = father (father Catalog.saul) := by
  rw [family,queen.1,queen.2,leader.1,leader.2,uncle,king.1,king.2]
  decide

/-! 1Sa.15.1 1Sa.15.2 1Sa.15.3 | amalek israel egypt samuel saul | What was the charge against Amalec?
“I have reckoned up all that Amalec hath done to Israel … spare him not.” -/
theorem spareNot (opposes : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (commands : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (spare : Catalog.Entry → Prop)
    (act : opposes Catalog.amalek Catalog.israel Catalog.egypt)
    (order : commands Catalog.samuel Catalog.saul Catalog.amalek)
    (meaning : ∀ e, commands Catalog.samuel Catalog.saul e → ¬spare e) :
    ∃ e, opposes e Catalog.israel Catalog.egypt ∧ ¬spare e := by
  exact ⟨_,act,meaning _ order⟩

/-! 1Sa.15.6 1Sa.15.7 | kenite israel amalek saul havilah-h2341j shur egypt | Why did the Cinite depart?
The Cinite departs before Saul strikes Amalec. The blow extends from Hevila to Sur opposite Egypt. -/
theorem kindness (kind : Catalog.Entry → Talmud.Person → Prop)
    (departs : Catalog.Entry → Catalog.Entry → Prop)
    (strikes : Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (opposite : Catalog.Entry → Catalog.Entry → Prop)
    (help : kind Catalog.kenite Catalog.israel)
    (warning : kind Catalog.kenite Catalog.israel → departs Catalog.kenite Catalog.amalek)
    (range : strikes Catalog.saul Catalog.amalek = (Catalog.«havilah-h2341j»,Catalog.shur))
    (border : opposite Catalog.shur Catalog.egypt) :
    departs Catalog.kenite Catalog.amalek ∧ opposite (strikes Catalog.saul Catalog.amalek).2 Catalog.egypt := by
  rw [range]
  exact ⟨warning help,border⟩

/-! 1Sa.15.8 1Sa.15.9 | amalek agag saul | What did Saul spare?
Agag and the best of the flocks; what was vile they destroyed. -/
theorem spared (king : Catalog.Entry → Talmud.Person)
    (spares : Talmud.Person → Talmud.Person → Prop)
    (crown : king Catalog.amalek = Catalog.agag)
    (kept : spares Catalog.saul Catalog.agag) :
    ¬∀ k, k = king Catalog.amalek → ¬spares Catalog.saul k := by
  exact fun h => h _ crown.symm kept

/-! 1Sa.15.10 1Sa.15.11 1Sa.15.12 1Sa.15.13 1Sa.15.14 1Sa.15.15 | saul carmel gilgal samuel amalek | What betrayed Saul?
Saul has gone from Carmel to Galgal. Samuel hears the animals that Saul says came from Amalec, evidence against complete destruction. -/
theorem bleating (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (hears : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (eliminated : Catalog.Entry → Prop)
    (trip : route Catalog.saul = (Catalog.carmel,Catalog.gilgal))
    (noise : hears Catalog.samuel Catalog.gilgal Catalog.amalek)
    (evidence : ∀ e, hears Catalog.samuel (route Catalog.saul).2 e → ¬eliminated e) :
    ¬eliminated Catalog.amalek := by
  apply evidence
  rw [trip]
  exact noise

/-! 1Sa.15.16 1Sa.15.17 1Sa.15.18 1Sa.15.19 1Sa.15.20 1Sa.15.21 | saul samuel agag israel amalek gilgal | What did Saul plead?
Saul claims obedience and blames the people for taking animals from Amalec for sacrifice at Galgal. His own answer acknowledges bringing back Agag. -/
theorem people (claims : Talmud.Person → Talmud.Person → Prop)
    (returnsWith : Talmud.Person → Talmud.Person → Prop)
    (spoils : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (defence : claims Catalog.saul Catalog.samuel)
    (king : returnsWith Catalog.saul Catalog.agag)
    (animals : spoils Catalog.israel Catalog.amalek Catalog.gilgal) :
    spoils Catalog.israel Catalog.amalek Catalog.gilgal ∧ ∃ p, claims p Catalog.samuel ∧ returnsWith p Catalog.agag := by
  exact ⟨animals,_,defence,king⟩

/-! 1Sa.15.22 1Sa.15.23 | samuel | Does the Lord desire holocausts?
“Obedience is better than sacrifices”: to rebel is like witchcraft, to refuse to obey like idolatry. -/
theorem obedienceBetter (rank : Talmud.Person → String → Nat)
    (better : rank Catalog.samuel "sacrifice" < rank Catalog.samuel "obedience") :
    ¬rank Catalog.samuel "obedience" ≤ rank Catalog.samuel "sacrifice" := by
  omega

/-! 1Sa.15.24 1Sa.15.25 1Sa.15.26 1Sa.15.27 1Sa.15.28 1Sa.15.29 | saul samuel israel | What did the torn mantle mean?
“The Lord hath rent the kingdom of Israel from thee this day, and hath given it to thy neighbour.” -/
theorem rent (sign : Talmud.Person → Talmud.Person → Prop)
    (keeps : Talmud.Person → Talmud.Person → Prop)
    (torn : sign Catalog.saul Catalog.samuel)
    (interpretation : sign Catalog.saul Catalog.samuel → ¬keeps Catalog.saul Catalog.israel) :
    ¬keeps Catalog.saul Catalog.israel := by
  exact interpretation torn

/-! 1Sa.15.30 1Sa.15.31 1Sa.15.32 1Sa.15.33 | saul israel amalek agag samuel gilgal | What became of Agag?
Saul worships before Israel. At Galgal Samuel calls for Agag, king of Amalec, and answers him in terms of the mothers bereaved by his sword. -/
theorem measure (king : Catalog.Entry → Talmud.Person)
    (beforePeople : Talmud.Person → Talmud.Person → Prop)
    (summons : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (worship : beforePeople Catalog.saul Catalog.israel)
    (royal : king Catalog.amalek = Catalog.agag)
    (call : summons Catalog.samuel Catalog.agag Catalog.gilgal) :
    beforePeople Catalog.saul Catalog.israel ∧ summons Catalog.samuel (king Catalog.amalek) Catalog.gilgal := by
  rw [royal]
  exact ⟨worship,call⟩

/-! 1Sa.15.34 1Sa.15.35 | samuel ramatha-samuel saul gibeah israel | Did Samuel see Saul again?
Samuel goes to Ramatha and Saul to Gabaa. Samuel mourns for the king of Israel despite their separation. -/
theorem mourned (home : Talmud.Person → Catalog.Entry)
    (king : Talmud.Person → Talmud.Person)
    (grieves : Talmud.Person → Talmud.Person → Prop)
    (parting : home Catalog.samuel = Catalog.«ramatha-samuel» ∧ home Catalog.saul = Catalog.gibeah)
    (office : king Catalog.israel = Catalog.saul)
    (loss : grieves Catalog.samuel Catalog.saul) :
    home Catalog.samuel ≠ home (king Catalog.israel) ∧ grieves Catalog.samuel (king Catalog.israel) := by
  rw [office,parting.1,parting.2]
  exact ⟨by decide,loss⟩

end Bible.OneSamuelSaul

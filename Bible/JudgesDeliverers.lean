import Bible.Catalog

namespace Bible.JudgesDeliverers

-- The tribes in Debbora's song: those who came and those who stayed away.
def came : List String := ["Ephraim", "Benjamin", "Machir", "Zabulon", "Issachar", "Nephtali"]
def stayed : List String := ["Ruben", "Galaad", "Dan", "Aser"]

-- Gedeon's army as it is reduced in Judges 7.
def army : List Nat := [32000, 10000, 300]

/-! Jdg.4.1 Jdg.4.2 Jdg.4.3 Jdg.4.13 Jdg.5.32 | canaan jabin sisera hazor harosheth-hagoyim ehud israel | What did Israel face after Aod’s death?
Jabin rules Chanaan from Asor. His general Sisara musters the nine hundred chariots at Haroseth. Compare the general’s base with the king’s and the duration of the oppression with the forty years of rest. -/
theorem nineHundred (king : Catalog.Entry → Talmud.Person)
    (lord : king Catalog.canaan = Catalog.jabin)
    (commands : Talmud.Person → Talmud.Person)
    (captain : commands Catalog.jabin = Catalog.sisera)
    (seat : Talmud.Person → Catalog.Entry)
    (city : seat Catalog.jabin = Catalog.hazor)
    (base : seat Catalog.sisera = Catalog.«harosheth-hagoyim»)
    (chariots : Talmud.Person → Nat)
    (force : chariots Catalog.sisera = 900)
    (after : Talmud.Person → Talmud.Person → Nat)
    (term : after Catalog.ehud Catalog.israel = 20) :
    seat (king Catalog.canaan) ≠ seat (commands (king Catalog.canaan)) ∧
  chariots (commands (king Catalog.canaan)) = 900 ∧ 2 * after Catalog.ehud Catalog.israel = 40 := by
  rw [lord,captain,city,base,force,term]
  decide

/-! Jdg.4.4 Jdg.4.5 Jdg.4.6 | israel deborah lappidoth barak abinoam ephraim ramah bethel ephraim-mount kedesh tabor-mount naphtali zebulun | Where did Debbora judge?
Debbora wife of Lapidoth judges Israel between Rama and Bethel. She summons Barac son of Abinoem from Cedes in Nephtali. The command concerns Thabor and includes men of Zabulon as well as Nephtali. -/
theorem palmTree (judge : Talmud.Person → Talmud.Person)
    (who : judge Catalog.israel = Catalog.deborah)
    (husband father : Talmud.Person → Talmud.Person)
    (wife : husband Catalog.deborah = Catalog.lappidoth)
    (son : father Catalog.barak = Catalog.abinoam)
    (seat : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (palm : seat Catalog.deborah Catalog.ephraim = [Catalog.ramah,Catalog.bethel,Catalog.«ephraim-mount»])
    (order : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (army : order Catalog.deborah Catalog.barak Catalog.kedesh Catalog.«tabor-mount» = [Catalog.naphtali,Catalog.zebulun]) :
    husband (judge Catalog.israel) ≠ father Catalog.barak ∧
  Catalog.kedesh ∉ seat (judge Catalog.israel) Catalog.ephraim ∧
  (order (judge Catalog.israel) Catalog.barak Catalog.kedesh Catalog.«tabor-mount»).Nodup := by
  rw [who,wife,son,palm,army]
  decide

/-! Jdg.4.8 Jdg.4.9 Jdg.4.10 Jdg.4.21 Jdg.4.22 | barak deborah sisera jael naphtali kedesh zebulun | To whom would the victory go?
Barac will go with Debbora. Sisara is to fall by a woman’s hand. Barac’s ten thousand at Cedes come from two tribes. One of the two supplies at least half the force. -/
theorem tenThousand (go : Talmud.Person → Prop)
    (together : go Catalog.barak ↔ go Catalog.deborah)
    (yes : go Catalog.deborah)
    (fall : Talmud.Person → Talmud.Person)
    (victor : fall Catalog.sisera = Catalog.jael)
    (n : Talmud.Person → Catalog.Entry → Nat)
    (total : n Catalog.naphtali Catalog.kedesh + n Catalog.zebulun Catalog.kedesh = 10000) :
    go Catalog.barak ∧ fall Catalog.sisera ≠ Catalog.barak ∧
  (5000 ≤ n Catalog.naphtali Catalog.kedesh ∨ 5000 ≤ n Catalog.zebulun Catalog.kedesh) := by
  rw [victor]
  exact ⟨together.mpr yes,by decide,by omega⟩

/-! Jdg.4.7 Jdg.4.11 Jdg.4.12 Jdg.4.13 Jdg.4.14 Jdg.4.15 Jdg.4.16 | kenite moses hobab heber-h2268h kedesh zaanannim barak abinoam deborah tabor-mount harosheth-hagoyim jabin sisera kishon | Who survived of Sisara’s army?
Haber camps near Cedes apart from his Kenite kin. Barac comes down from Thabor. Sisara gathers his forces at the Cison. The pursuit ends back at Haroseth. No soldier survives in the defeated force, while Sisara himself flees on foot. -/
theorem noneLeft (kin : Catalog.Entry → Talmud.Person → Talmud.Person)
    (house : kin Catalog.kenite Catalog.moses = Catalog.hobab)
    (camp : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (tent : camp Catalog.«heber-h2268h» Catalog.kedesh = Catalog.zaanannim)
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.barak = Catalog.abinoam)
    (path : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (advance : path Catalog.deborah Catalog.barak = [Catalog.«tabor-mount»,Catalog.«harosheth-hagoyim»])
    (summon : path Catalog.jabin Catalog.sisera = [Catalog.«harosheth-hagoyim»,Catalog.kishon])
    (survivors : Talmud.Person → Nat)
    (lost : survivors Catalog.sisera = 0) :
    (path Catalog.deborah Catalog.barak).getLast? = (path Catalog.jabin Catalog.sisera).head? ∧
  camp Catalog.«heber-h2268h» Catalog.kedesh ∉ path Catalog.jabin Catalog.sisera ∧
  kin Catalog.kenite Catalog.moses ≠ father Catalog.barak ∧ ¬ 0 < survivors Catalog.sisera := by
  rw [advance,summon,tent,house,son,lost]
  decide

/-! Jdg.4.17 Jdg.4.18 Jdg.4.19 Jdg.4.20 Jdg.4.21 Jdg.4.22 | hazor jabin kenite heber-h2268h jael sisera barak | Who killed Sisara?
Peace between Jabin and Haber explains Sisara’s flight to the tent. Jahel kills him and shows him to Barac. Peace with the household head did not ensure the fugitive’s safety. -/
theorem byAWoman (king : Catalog.Entry → Talmud.Person)
    (seat : king Catalog.hazor = Catalog.jabin)
    (head : Catalog.Entry → Talmud.Person)
    (family : head Catalog.kenite = Catalog.«heber-h2268h»)
    (peace : Talmud.Person → Talmud.Person → Prop)
    (treaty : peace Catalog.jabin Catalog.«heber-h2268h»)
    (wife killer : Talmud.Person → Talmud.Person)
    (jael : wife Catalog.«heber-h2268h» = Catalog.jael)
    (death : killer Catalog.sisera = Catalog.jael) :
    peace (king Catalog.hazor) (head Catalog.kenite) ∧
  killer Catalog.sisera = wife (head Catalog.kenite) ∧ killer Catalog.sisera ≠ Catalog.barak := by
  rw [seat,family,death,jael]
  exact ⟨treaty,rfl,by decide⟩

/-! Jdg.4.23 Jdg.4.24 | canaan jabin israel | How was Jabin brought down?
Israel grows stronger after Jabin is humbled. A strict gain on every day before the end gives a lower bound on the total increase. -/
theorem grewStronger (king : Catalog.Entry → Talmud.Person)
    (seat : king Catalog.canaan = Catalog.jabin)
    (power : Talmud.Person → Talmud.Person → Nat → Nat)
    (days : Nat)
    (gain : ∀ n,n < days → power Catalog.israel Catalog.jabin n < power Catalog.israel Catalog.jabin (n+1)) :
    power Catalog.israel (king Catalog.canaan) 0 + days ≤ power Catalog.israel (king Catalog.canaan) days := by
  rw [seat]
  induction days with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => gain i (Nat.lt_succ_of_lt hi))
    have k := gain n (Nat.lt_succ_self n)
    omega

/-! Jdg.5.1 Jdg.5.2 Jdg.5.3 Jdg.5.4 Jdg.5.5 Jdg.5.6 Jdg.5.7 | shamgar anath barak abinoam deborah jael israel seir edom sinai | What had ceased before Debbora?
Debbora and Barac sing of Seir, Edom and Sinai. In the days of Samgar and Jahel travellers turn to byways. The song names a mother in Israel among its two singers. -/
theorem motherArose (father : Talmud.Person → Talmud.Person)
    (s : father Catalog.shamgar = Catalog.anath)
    (b : father Catalog.barak = Catalog.abinoam)
    (voices : List Talmud.Person)
    (song : voices = [Catalog.deborah,Catalog.barak])
    (days : List Talmud.Person)
    (before : days = [Catalog.shamgar,Catalog.jael])
    (mother : Talmud.Person → Talmud.Person)
    (role : mother Catalog.israel = Catalog.deborah)
    (places : List Catalog.Entry)
    (opening : places = [Catalog.seir,Catalog.edom,Catalog.sinai]) :
    voices.head? = some (mother Catalog.israel) ∧ (days ++ voices).Nodup ∧
  father Catalog.shamgar ≠ father Catalog.barak ∧ places.length = voices.length + 1 := by
  rw [s,b,song,before,role,opening]
  decide

/-! Jdg.5.8 Jdg.5.9 Jdg.5.10 Jdg.5.11 | israel | Who are called to speak?
The song names riders, those sitting in judgment and walkers. None of the forty thousand is seen with shield or spear. Thus a claim to have seen even one such weapon in a subgroup fails under the song’s description. -/
theorem threeSpeak (men : Talmud.Person → List Nat)
    (many : (men Catalog.israel).length = 40000)
    (shield spear : Nat → Prop)
    (none : ∀ p,p ∈ men Catalog.israel → ¬ (shield p ∨ spear p))
    (riders : List Nat)
    (included : ∀ p,p ∈ riders → p ∈ men Catalog.israel) :
    (men Catalog.israel) ≠ [] ∧ ¬ (∃ p,p ∈ riders ∧ spear p) := by
  constructor
  · intro h; simp [h] at many
  · rintro ⟨p,r,s⟩
    exact none p (included p r) (Or.inr s)

/-! Jdg.5.12 Jdg.5.13 Jdg.5.14 Jdg.5.15 Jdg.5.18 | deborah barak ephraim benjamin machir zebulun issachar naphtali abinoam amalek reuben | Which tribes came to the battle?
The song goes from Ephraim and Benjamin to Machir, Zabulon, Issachar and finally Nephtali. Issachar accompanies Debbora and follows Barac. Ruben is mentioned separately for his divided counsel. -/
theorem sixCame (called : Talmud.Person → Talmud.Person → List (Talmud.Person × String))
    (song : called Catalog.deborah Catalog.barak = [(Catalog.ephraim,"Ephraim"),(Catalog.benjamin,"Benjamin"),(Catalog.machir,"Machir"),(Catalog.zebulun,"Zabulon"),(Catalog.issachar,"Issachar"),(Catalog.naphtali,"Nephtali")])
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.barak = Catalog.abinoam)
    (against : Talmud.Person → Catalog.Entry)
    (battle : against Catalog.ephraim = Catalog.amalek) :
    let roster := called Catalog.deborah Catalog.barak
  roster.map Prod.snd = came ∧ (roster.map Prod.fst).Nodup ∧
  Catalog.reuben ∉ roster.map Prod.fst ∧ father Catalog.barak ∉ roster.map Prod.fst ∧
  roster.head?.map (fun p => against p.1) = some Catalog.amalek := by
  rw [song,son]
  exact ⟨rfl,by decide,by decide,by decide,congrArg some battle⟩

/-! Jdg.5.16 Jdg.5.17 Jdg.5.18 | reuben gilead dan asher jordan merome-heights zebulun naphtali | Who stayed among the sheepfolds?
Galaad stays beyond the Jordan. Dan attends to ships and Aser remains by the shore and havens. The maritime images belong to two of the four groups reproached. Zabulon and Nephtali risk their lives at Merome. -/
theorem rubenStayed (whereabouts : List (Sum Talmud.Person Catalog.Entry × String))
    (roll : whereabouts = [(.inl Catalog.reuben,"flocks"),(.inr Catalog.gilead,"Jordan"),(.inr Catalog.dan,"ships"),(.inl Catalog.asher,"havens")])
    (farSide : Catalog.Entry → Catalog.Entry)
    (across : farSide Catalog.gilead = Catalog.jordan)
    (offered : Catalog.Entry → List Talmud.Person)
    (hazard : offered Catalog.«merome-heights» = [Catalog.zebulun,Catalog.naphtali]) :
    let maritime := whereabouts.filter (fun p => decide (p.2 = "ships" ∨ p.2 = "havens"))
  (maritime.map Prod.fst = [.inr Catalog.dan,.inl Catalog.asher]) ∧ 2 * maritime.length = stayed.length ∧
  farSide Catalog.gilead = Catalog.jordan ∧ Catalog.asher ∉ offered Catalog.«merome-heights» ∧ Catalog.reuben ∉ offered Catalog.«merome-heights» := by
  rw [roll,across,hazard]
  decide

/-! Jdg.5.22 Jdg.5.23 Jdg.5.24 Jdg.5.25 Jdg.5.26 | kenite heber-h2268h jael meroz | Who is blessed among women?
The four who stayed away and the six who came form disjoint lists. The song separately curses Meroz and blesses Jahel, wife of Haber. No one verdict can describe both. -/
theorem noOverlap (wife : Talmud.Person → Talmud.Person)
    (house : Catalog.Entry → Talmud.Person)
    (tent : house Catalog.kenite = Catalog.«heber-h2268h»)
    (name : wife Catalog.«heber-h2268h» = Catalog.jael)
    (praise : Sum Talmud.Person Catalog.Entry → Bool)
    (curse : praise (.inr Catalog.meroz) = false)
    (blessed : praise (.inl Catalog.jael) = true) :
    (∀ t ∈ stayed,t ∉ came) ∧ praise (.inr Catalog.meroz) ≠ praise (.inl (wife (house Catalog.kenite))) := by
  rw [tent,name,curse,blessed]
  decide

/-! Jdg.5.19 Jdg.5.27 Jdg.5.28 Jdg.5.29 Jdg.5.30 | canaan sisera | What does Sisara’s mother imagine?
Sisara’s mother wonders about his delay. The suggested division of spoils conflicts with the song’s earlier report that the kings took no spoil. Test that explanation using the premise that distribution requires something to distribute. -/
theorem delayed (share : Talmud.Person → Nat)
    (booty : Catalog.Entry → Nat)
    (empty : booty Catalog.canaan = 0)
    (part : share Catalog.sisera ≤ booty Catalog.canaan)
    (delayed : Talmud.Person → Prop)
    (late : delayed Catalog.sisera) :
    delayed Catalog.sisera ∧ ¬ (∀ p,delayed p → 0 < share p) := by
  exact ⟨late,fun f => by have h := f _ late; omega⟩

/-! Jdg.4.3 Jdg.5.31 Jdg.5.32 | jabin israel deborah barak | How long did the land rest after Debbora?
Compare the forty years of rest after Debbora and Barac with the twenty of oppression under Jabin. -/
theorem forty (rule : Talmud.Person → Talmud.Person → Nat)
    (years : rule Catalog.jabin Catalog.israel = 20)
    (rest : Talmud.Person → Talmud.Person → Nat)
    (peace : rest Catalog.deborah Catalog.barak = 40) :
    rest Catalog.deborah Catalog.barak = 2 * rule Catalog.jabin Catalog.israel ∧ rule Catalog.jabin Catalog.israel + rest Catalog.deborah Catalog.barak = 60 := by
  omega

/-! Jdg.6.1 Jdg.6.2 Jdg.6.3 Jdg.6.4 Jdg.6.5 Jdg.6.6 Jdg.6.33 | gaza midian amalek east jezreel-valley jordan israel | How did Madian oppress Israel?
Madian, Amalec and the eastern peoples ruin Israel’s crops as far as Gaza. The same groups later cross the Jordan into the valley of Jezrael. The recorded oppression lasts seven years. -/
theorem sevenYears (attacks : Catalog.Entry → List Catalog.Entry)
    (raids : attacks Catalog.gaza = [Catalog.midian,Catalog.amalek,Catalog.east])
    (camp : attacks Catalog.«jezreel-valley» = [Catalog.midian,Catalog.amalek,Catalog.east])
    (cross : Catalog.Entry → Catalog.Entry → Prop)
    (movement : ∀ p,p ∈ attacks Catalog.«jezreel-valley» → cross p Catalog.jordan)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (term : years Catalog.israel Catalog.midian = 7) :
    attacks Catalog.gaza = attacks Catalog.«jezreel-valley» ∧
  (∀ p,p ∈ attacks Catalog.gaza → cross p Catalog.jordan) ∧ years Catalog.israel Catalog.midian > (attacks Catalog.gaza).length := by
  have h := raids.trans camp.symm
  rw [h]
  exact ⟨rfl,movement,by rw [term,camp]; decide⟩

/-! Jdg.6.7 Jdg.6.8 Jdg.6.9 Jdg.6.10 | israel midian egypt amorites | What did the prophet recall?
Israel cries out under Madian. The prophet recalls deliverance from Egypt and the command about the Amorites’ gods. Hearing a command and keeping it are distinct. -/
theorem wouldNotHear (cry told kept : Talmud.Person → Catalog.Entry → Prop)
    (need : cry Catalog.israel Catalog.midian)
    (rescue : told Catalog.israel Catalog.egypt)
    (charge : told Catalog.israel Catalog.amorites)
    (ignored : ¬ kept Catalog.israel Catalog.amorites) :
    cry Catalog.israel Catalog.midian ∧ told Catalog.israel Catalog.egypt ∧ ¬ (∀ t,told Catalog.israel t → kept Catalog.israel t) := by
  exact ⟨need,rescue,fun h => ignored (h _ charge)⟩

/-! Jdg.6.11 Jdg.6.12 Jdg.6.13 Jdg.6.14 Jdg.6.15 Jdg.6.16 | gideon joash-h3101g abiezer ophrah manasseh egypt israel midian | What did Gedeon object?
Gedeon recalls the departure from Egypt and asks about Madian. His objection appeals to two rankings, the family in Manasses and his place in Joas’s house at Ephra. Neither ranking excludes the commission to save Israel. -/
theorem least (father family : Talmud.Person → Talmud.Person)
    (son : father Catalog.gideon = Catalog.«joash-h3101g»)
    (line : family Catalog.«joash-h3101g» = Catalog.abiezer)
    (home : Talmud.Person → Catalog.Entry)
    (town : home Catalog.abiezer = Catalog.ophrah)
    (rank : Talmud.Person → Talmud.Person → Nat)
    (low : rank Catalog.abiezer Catalog.manasseh = 0)
    (last : rank Catalog.gideon Catalog.«joash-h3101g» = 0)
    (remembers : Talmud.Person → Catalog.Entry)
    (past : remembers Catalog.gideon = Catalog.egypt)
    (sent : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (call : sent Catalog.gideon Catalog.israel Catalog.midian) :
    home (family (father Catalog.gideon)) = Catalog.ophrah ∧ remembers Catalog.gideon ≠ Catalog.midian ∧
  ¬ (∀ x,sent x Catalog.israel Catalog.midian → 0 < rank x (father x) + rank (family (father x)) Catalog.manasseh) := by
  rw [past]
  refine ⟨by rw [son,line,town],by decide,?_⟩
  intro f
  have h := f _ call
  rw [son,line,low,last] at h
  contradiction

/-! Jdg.6.17 Jdg.6.18 Jdg.6.19 Jdg.6.20 Jdg.6.21 | gideon | What sign did Gedeon receive?
Gedeon brings flesh, loaves and broth. The broth is poured out. The fire from the rock consumes the other two. -/
theorem fireFromRock (basket : Talmud.Person → List String)
    (food : basket Catalog.gideon = ["flesh","loaves","broth"])
    (burned : List String)
    (fire : burned = ["flesh","loaves"]) :
    ((basket Catalog.gideon).erase "broth" = burned) ∧ "broth" ∉ burned ∧ burned.length = 2 := by
  rw [food,fire]
  decide

/-! Jdg.6.22 Jdg.6.23 Jdg.6.24 | ophrah abiezer gideon | What is the altar called?
At Ephra of Abiezer the man who feared death survives to build an altar. The words of peace are recalled in its name. -/
theorem peace (clan : Catalog.Entry → Talmud.Person)
    (family : clan Catalog.ophrah = Catalog.abiezer)
    (built : Talmud.Person → Catalog.Entry → Prop)
    (altar : built Catalog.gideon Catalog.ophrah)
    (alive : Talmud.Person → Prop)
    (building : ∀ p s,built p s → alive p)
    (name : Talmud.Person → Catalog.Entry → String)
    (title : name Catalog.gideon Catalog.ophrah = "The Lord’s peace") :
    ∃ x,clan x = Catalog.abiezer ∧ alive Catalog.gideon ∧ name Catalog.gideon x = "The Lord’s peace" := by
  exact ⟨_,family,building _ _ altar,title⟩

/-! Jdg.6.25 Jdg.6.26 Jdg.6.27 Jdg.6.28 | gideon asherah baal | How many helped Gedeon at night?
Gedeon takes ten servants to pull down Baal’s altar and cut down the grove at night. Including the leader gives eleven participants. -/
theorem tenMen (servants : Talmud.Person → List Talmud.Person)
    (ten : (servants Catalog.gideon).length = 10)
    (once : (servants Catalog.gideon).Nodup)
    (exceptLeader : Catalog.gideon ∉ servants Catalog.gideon)
    (cut : Talmud.Person → Catalog.Entry → Prop)
    (grove : cut Catalog.gideon Catalog.asherah)
    (altar : cut Catalog.gideon Catalog.baal) :
    let team := List.cons Catalog.gideon (servants Catalog.gideon)
  team.Nodup ∧ team.length = 11 ∧ cut Catalog.gideon Catalog.baal ∧ cut Catalog.gideon Catalog.asherah := by
  exact ⟨List.nodup_cons.mpr ⟨exceptLeader,once⟩,by simp [ten],altar,grove⟩

/-! Jdg.6.29 Jdg.6.30 Jdg.6.31 Jdg.6.32 | gideon joash-h3101g baal | Why was he called Jerobaal?
Joas refuses to avenge Baal on Gedeon’s account. Take the father’s challenge as a conditional. If Baal is a god, he can plead for himself. On that premise a need for human defence defeats the claim. -/
theorem letBaalPlead (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.gideon = Catalog.«joash-h3101g»)
    (god defends : Catalog.Entry → Prop)
    (claim : Talmud.Person → Prop)
    (rule : claim Catalog.«joash-h3101g» ↔ (god Catalog.baal → defends Catalog.baal))
    (says : claim (father Catalog.gideon)) :
    ¬ defends Catalog.baal → ¬ god Catalog.baal := by
  rw [son] at says
  exact fun h g => h (rule.mp says g)

/-! Jdg.6.34 Jdg.6.35 Jdg.6.36 Jdg.6.37 Jdg.6.38 Jdg.6.39 Jdg.6.40 | gideon abiezer manasseh asher zebulun naphtali israel | Whom did Gedeon summon?
Abiezer answers Gedeon’s trumpet. He sends messengers to four more groups. His two requests for Israel reverse which surface carries the dew. -/
theorem summoned (heard : Talmud.Person → List Talmud.Person)
    (first : heard Catalog.gideon = [Catalog.abiezer])
    (sent : Talmud.Person → List Talmud.Person)
    (rest : sent Catalog.gideon = [Catalog.manasseh,Catalog.asher,Catalog.zebulun,Catalog.naphtali])
    (dew : Talmud.Person → Talmud.Person → List (Bool × Bool))
    (sign : dew Catalog.gideon Catalog.israel = [(true,false),(false,true)]) :
    (heard Catalog.gideon ++ sent Catalog.gideon).Nodup ∧ (sent Catalog.gideon).length = 4 ∧
  (dew Catalog.gideon Catalog.israel).map Prod.swap = (dew Catalog.gideon Catalog.israel).reverse := by
  rw [first,rest,sign]
  decide

/-! Jdg.7.1 Jdg.7.2 Jdg.7.3 Jdg.7.4 Jdg.7.5 Jdg.7.6 Jdg.7.7 Jdg.7.8 | gideon harod midian moreh-h4176h israel gilead | Why were the people too many?
The armies camp near the well of Harod and the hill of Moreh. Twenty-two thousand leave after the call at Galaad. Ten thousand remain for the water test and three hundred are selected. Compute both reductions. -/
theorem reduced (camp : Sum Talmud.Person Catalog.Entry → Catalog.Entry)
    (well : camp (.inl Catalog.gideon) = Catalog.harod)
    (hill : camp (.inr Catalog.midian) = Catalog.«moreh-h4176h»)
    (sent : Talmud.Person → Catalog.Entry → Nat)
    (leave : sent Catalog.israel Catalog.gilead = 22000)
    (start tried kept : Nat)
    (one : start = sent Catalog.israel Catalog.gilead + tried)
    (two : tried = 10000)
    (three : kept = 300) :
    camp (.inl Catalog.gideon) ≠ camp (.inr Catalog.midian) ∧ [start,tried,kept] = army ∧
  tried - kept = 9700 ∧ start - kept = 31700 := by
  have h : start = 32000 := by omega
  rw [well,hill,h,two,three]
  decide

/-! Jdg.7.9 Jdg.7.10 Jdg.7.11 Jdg.7.12 Jdg.7.13 Jdg.7.14 Jdg.7.15 | midian gideon purah amalek east joash-h3101g israel | What did the dream show?
Gedeon goes down with Phara and hears the dream in the enemy camp. The speaker identifies the sword with Gedeon son of Joas, a man of Israel. That man is one of the two listeners. -/
theorem barleyCake (visit : Catalog.Entry → List Talmud.Person)
    (pair : visit Catalog.midian = [Catalog.gideon,Catalog.purah])
    (camp : List Catalog.Entry)
    (allies : camp = [Catalog.midian,Catalog.amalek,Catalog.east])
    (sword : Talmud.Person → Talmud.Person → Talmud.Person)
    (report : sword Catalog.«joash-h3101g» Catalog.israel = Catalog.gideon) :
    sword Catalog.«joash-h3101g» Catalog.israel ∈ visit Catalog.midian ∧
  sword Catalog.«joash-h3101g» Catalog.israel ≠ Catalog.purah ∧ camp.head? = some Catalog.midian := by
  rw [pair,allies,report]
  decide

/-! Jdg.7.16 Jdg.7.17 Jdg.7.18 Jdg.7.19 Jdg.7.20 Jdg.7.21 | gideon | How did the three hundred attack?
Divide three hundred into three equal companies. With one trumpet and one pitcher per man, a company uses a hundred of each. The later cry names Gedeon. -/
theorem threeCompanies (total : Talmud.Person → Nat)
    (men : total Catalog.gideon = 300)
    (size : Nat)
    (equal : 3 * size = total Catalog.gideon)
    (trumpets pitchers : Nat)
    (one : trumpets = size)
    (two : pitchers = size) :
    size = 100 ∧ trumpets + pitchers = 200 ∧ 3 * (trumpets + pitchers) = 600 := by
  omega

/-! Jdg.7.22 Jdg.7.23 | midian beth-shittah abel-meholah tabbath zarethan israel naphtali asher manasseh | How was Madian routed?
The swords turn against the camp. The flight to Bethsetta and the border of Abelmahula lies in the next Douay verse. The Hebrew also gives the direction of Serera. Three groups of Israel take up the pursuit. -/
theorem selfRout (flight : Catalog.Entry → List Catalog.Entry)
    (road : flight Catalog.midian = [Catalog.«beth-shittah»,Catalog.«abel-meholah»,Catalog.tabbath])
    (direction : Catalog.Entry → Catalog.Entry)
    (east : direction Catalog.«beth-shittah» = Catalog.zarethan)
    (followed : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (tribes : followed Catalog.israel Catalog.midian = [Catalog.naphtali,Catalog.asher,Catalog.manasseh]) :
    (flight Catalog.midian).head?.map direction = some Catalog.zarethan ∧ Catalog.zarethan ∉ flight Catalog.midian ∧
  (followed Catalog.israel Catalog.midian).length = 3 ∧ (followed Catalog.israel Catalog.midian).Nodup := by
  rw [road,tribes]
  exact ⟨congrArg some east,by decide,rfl,by decide⟩

/-! Jdg.7.24 Jdg.7.25 Jdg.8.1 Jdg.8.2 Jdg.8.3 | ephraim ephraim-mount gideon beth-barah jordan midian oreb zeeb abiezer | How did Gedeon calm Ephraim?
Gedeon calls Ephraim to the waters as far as Bethbera and the Jordan. Ephraim takes Oreb and Zeb. In Gedeon’s answer the gleaning of Ephraim exceeds the vintage of Abiezer. -/
theorem grapes (hill : Talmud.Person → Catalog.Entry)
    (mount : hill Catalog.ephraim = Catalog.«ephraim-mount»)
    (seize : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (order : seize Catalog.gideon Catalog.«ephraim-mount» = [Catalog.«beth-barah»,Catalog.jordan])
    (taken : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (two : taken Catalog.ephraim Catalog.midian = [Catalog.oreb,Catalog.zeeb])
    (worth : Talmud.Person → Nat)
    (reply : worth Catalog.abiezer < worth Catalog.ephraim) :
    (seize Catalog.gideon (hill Catalog.ephraim)).getLast? = some Catalog.jordan ∧
  (taken Catalog.ephraim Catalog.midian).Nodup ∧ ¬ worth Catalog.ephraim ≤ worth Catalog.abiezer := by
  rw [mount,order,two]
  exact ⟨rfl,by decide,by omega⟩

/-! Jdg.8.4 Jdg.8.5 Jdg.8.6 Jdg.8.7 Jdg.8.8 Jdg.8.9 | gideon jordan midian zebah zalmunna succoth peniel | What did Soccoth and Phanuel refuse?
Gedeon crosses the Jordan with three hundred in pursuit of the kings of Madian. The two towns give the same answer. Neither supplies the requested bread on the outward journey. -/
theorem refusedBread (cross : Talmud.Person → Catalog.Entry → Nat)
    (team : cross Catalog.gideon Catalog.jordan = 300)
    (kings : Catalog.Entry → List Talmud.Person)
    (pair : kings Catalog.midian = [Catalog.zebah,Catalog.zalmunna])
    (bread : Catalog.Entry → List Talmud.Person → Nat)
    (first : bread Catalog.succoth (kings Catalog.midian) = 0)
    (second : bread Catalog.peniel (kings Catalog.midian) = bread Catalog.succoth (kings Catalog.midian)) :
    bread Catalog.succoth [Catalog.zebah,Catalog.zalmunna] + bread Catalog.peniel [Catalog.zebah,Catalog.zalmunna] < cross Catalog.gideon Catalog.jordan := by
  rw [← pair,second,first,team]
  decide

/-! Jdg.8.10 Jdg.8.11 Jdg.8.12 | gideon kenath jogbehah karkor midian zebah zalmunna east | How many were left of Madian?
Gedeon passes east of Nobe and Jegbaa to attack the two kings. The eastern text names Carcor. Taking the reported numbers of sword bearers together, one man remains for every eight who fell. -/
theorem eastern (way : Talmud.Person → List Catalog.Entry)
    (route : way Catalog.gideon = [Catalog.kenath,Catalog.jogbehah,Catalog.karkor])
    (kings : Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (two : kings Catalog.midian Catalog.karkor = [Catalog.zebah,Catalog.zalmunna])
    (lost left : Catalog.Entry → Nat)
    (dead : lost Catalog.east = 120000)
    (live : left Catalog.east = 15000) :
    (way Catalog.gideon).getLast?.map (kings Catalog.midian) = some [Catalog.zebah,Catalog.zalmunna] ∧
  lost Catalog.east = 8 * left Catalog.east ∧ lost Catalog.east + left Catalog.east = 135000 := by
  exact ⟨by rw [route]; exact congrArg some two,by omega,by omega⟩

/-! Jdg.8.13 Jdg.8.14 Jdg.8.15 Jdg.8.16 Jdg.8.17 | gideon joash-h3101g heres succoth peniel zebah zalmunna | What did Gedeon do on returning?
On Gedeon’s return the Hebrew names the ascent of Heres. He shows the captured kings to Soccoth. The boy’s list of seventy-seven men belongs there. The demolished tower belongs to Phanuel. -/
theorem asSaid (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.gideon = Catalog.«joash-h3101g»)
    (back : Talmud.Person → List Catalog.Entry)
    (route : back Catalog.gideon = [Catalog.heres,Catalog.succoth,Catalog.peniel])
    (shown : Catalog.Entry → List Talmud.Person)
    (kings : shown Catalog.succoth = [Catalog.zebah,Catalog.zalmunna])
    (roll : Catalog.Entry → List Talmud.Person)
    (names : (roll Catalog.succoth).length = 77)
    (tower : Talmud.Person → Catalog.Entry)
    (place : tower Catalog.gideon = Catalog.peniel) :
    (back Catalog.gideon).getLast? = some (tower Catalog.gideon) ∧
  (roll Catalog.succoth).length - (shown Catalog.succoth).length = 75 ∧
  father Catalog.gideon ∉ shown Catalog.succoth := by
  rw [route,place,names,kings,son]
  decide

/-! Jdg.8.18 Jdg.8.19 Jdg.8.20 Jdg.8.21 | jether-h3500g gideon tabor-mount zebah zalmunna | Why were Zebee and Salmana slain?
The captives acknowledge the killings on Thabor. Gedeon identifies the dead as his brothers. Jether does not draw his sword. Compare the actual slayer of both kings with the son whom Gedeon had addressed. -/
theorem jetherAfraid (father killer : Talmud.Person → Talmud.Person)
    (son : father Catalog.«jether-h3500g» = Catalog.gideon)
    (slain : Catalog.Entry → List Talmud.Person)
    (brothers : slain Catalog.«tabor-mount» ≠ [])
    (a : killer Catalog.zebah = Catalog.gideon)
    (b : killer Catalog.zalmunna = Catalog.gideon) :
    (∃ p,p ∈ slain Catalog.«tabor-mount») ∧ killer Catalog.zebah = father Catalog.«jether-h3500g» ∧ killer Catalog.zalmunna ≠ Catalog.«jether-h3500g» := by
  rw [a,b,son]
  exact ⟨List.exists_mem_of_ne_nil _ brothers,rfl,by decide⟩

/-! Jdg.8.22 Jdg.8.23 | gideon israel midian | Who shall rule?
Israel proposes the rule of Gedeon, his son and his grandson because he delivered them from Madian. Gedeon declines for himself and his son. This already excludes the three-generation proposal. -/
theorem theLordRules (rescued : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (win : rescued Catalog.gideon Catalog.israel Catalog.midian)
    (rules : Talmud.Person → Talmud.Person → Nat → Prop)
    (decline : ¬ rules Catalog.gideon Catalog.israel 0)
    (son : ¬ rules Catalog.gideon Catalog.israel 1) :
    rescued Catalog.gideon Catalog.israel Catalog.midian ∧
  ¬ (∀ i,i < 3 → rules Catalog.gideon Catalog.israel i) ∧ ¬ rules Catalog.gideon Catalog.israel 1 := by
  exact ⟨win,fun h => decline (h 0 (by decide)),son⟩

/-! Jdg.8.24 Jdg.8.25 Jdg.8.26 Jdg.8.27 Jdg.8.28 | gideon ishmael ophrah israel midian | How much gold did the earlets weigh?
The earlets weigh seventeen hundred sicles. The ornaments are additional. Gedeon sets up the ephod in Ephra. Compare the earlets alone with the weight including any further gold. -/
theorem gold (weight : Talmud.Person → Talmud.Person → Nat)
    (earlets : weight Catalog.gideon Catalog.ishmael = 1700)
    (extra : Catalog.Entry → Nat)
    (site : Talmud.Person → Catalog.Entry)
    (town : site Catalog.gideon = Catalog.ophrah)
    (rest : Talmud.Person → Catalog.Entry → Nat)
    (peace : rest Catalog.israel Catalog.midian = 40) :
    site Catalog.gideon = Catalog.ophrah ∧ rest Catalog.israel Catalog.midian = 40 ∧
  (weight Catalog.gideon Catalog.ishmael + extra Catalog.midian > 1700 ↔ 0 < extra Catalog.midian) := by
  exact ⟨town,peace,by omega⟩

/-! Jdg.8.29 Jdg.8.30 Jdg.8.31 Jdg.8.32 | gideon joash-h3101g abiezer ophrah shechem abimelech | How many sons had Gedeon?
The account names seventy sons and separately mentions Abimelech born at Sichem. The total is seventy-one exactly when the latter is counted outside the seventy. Gedeon is buried in Joas’s tomb at Ephra. -/
theorem seventyOne (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.gideon = Catalog.«joash-h3101g»)
    (tomb : Talmud.Person → Talmud.Person → Catalog.Entry)
    (place : tomb Catalog.abiezer Catalog.«joash-h3101g» = Catalog.ophrah)
    (born : Catalog.Entry → Talmud.Person)
    (child : born Catalog.shechem = Catalog.abimelech)
    (sons : Talmud.Person → List Talmud.Person)
    (many : (sons Catalog.gideon).length = 70) :
    tomb Catalog.abiezer (father Catalog.gideon) = Catalog.ophrah ∧
  (((sons Catalog.gideon).insert (born Catalog.shechem)).length = 71 ↔ Catalog.abimelech ∉ sons Catalog.gideon) := by
  rw [son,place,child]
  by_cases h : Catalog.abimelech ∈ sons Catalog.gideon <;> simp [List.insert,h,many]

/-! Jdg.8.33 Jdg.8.34 Jdg.8.35 | gideon israel baal-berith | Was Gedeon’s house remembered?
After Gedeon dies Israel turns to Baal-berith. The house of its former deliverer receives no corresponding kindness. The reported benefit alone does not imply gratitude. -/
theorem forgotten (benefit gratitude : Talmud.Person → Talmud.Person → Prop)
    (did : benefit Catalog.gideon Catalog.israel)
    (failed : ¬ gratitude Catalog.israel Catalog.gideon)
    (served : Talmud.Person → Catalog.Entry)
    (god : served Catalog.israel = Catalog.«baal-berith») :
    served Catalog.israel = Catalog.«baal-berith» ∧ ¬ (∀ p,benefit p Catalog.israel → gratitude Catalog.israel p) := by
  exact ⟨god,fun f => failed (f _ did)⟩

end Bible.JudgesDeliverers

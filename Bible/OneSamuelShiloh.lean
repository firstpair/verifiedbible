import Bible.Catalog

namespace Bible.OneSamuelShiloh

-- The five lords of the Philistines and the gold returned for each (1 Samuel 6:17).
def lords : List String := ["Azotus", "Gaza", "Ascalon", "Geth", "Accaron"]

-- The circuit on which Samuel judged Israel (7:16–17).
def circuit : List String := ["Bethel", "Galgal", "Masphath", "Ramatha"]

/-! 1Sa.1.2 1Sa.1.3 1Sa.1.4 1Sa.1.5 1Sa.1.6 1Sa.1.7 1Sa.1.8 | elkanah hannah peninnah shiloh hophni phinehas-h6372h | Why did Anna weep?
Elcana goes to Silo, where Ophni and Phinees are priests. Phenenna has children and Anna has none. On that count the two wives occupy different positions in the same house. -/
theorem betterThanTen (children : Talmud.Person → Nat)
    (wife : Talmud.Person → Talmud.Person → Prop)
    (priests : Catalog.Entry → List Talmud.Person)
    (house : ∀ w, wife Catalog.elkanah w ↔ w = Catalog.hannah ∨ w = Catalog.peninnah)
    (silo : priests Catalog.shiloh = [Catalog.hophni,Catalog.«phinehas-h6372h»])
    (none : children Catalog.hannah = 0)
    (someChildren : 0 < children Catalog.peninnah) :
    ((∀ w, wife Catalog.elkanah w → (children w = 0 ↔ w = Catalog.hannah)) ∧ (priests Catalog.shiloh).length = 2) ∧ children Catalog.hannah < 10 := by
  rw [silo,none]
  refine ⟨⟨?_,rfl⟩,by decide⟩
  grind

/-! 1Sa.1.9 1Sa.1.10 1Sa.1.11 1Sa.1.12 1Sa.1.13 1Sa.1.14 | eli hannah shiloh | What did Anna vow?
If the Lord gives her a man child, she will give him to the Lord all the days of his life, and no razor shall come upon his head. -/
theorem vow (granted : Talmud.Person → Prop)
    (dedicated unshorn : Talmud.Person → Nat → Prop)
    (prays : Talmud.Person → Catalog.Entry → Prop)
    (witness : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (seen : witness Catalog.eli Catalog.hannah Catalog.shiloh)
    (watched : ∀ p w s, witness p w s → prays w s)
    (promise : prays Catalog.hannah Catalog.shiloh → granted Catalog.hannah → ∀ day, dedicated Catalog.hannah day ∧ unshorn Catalog.hannah day) :
    ((∃ day, ¬dedicated Catalog.hannah day ∨ ¬unshorn Catalog.hannah day) → ¬granted Catalog.hannah) := by
  intro failure gift
  obtain ⟨day,h⟩ := failure
  exact h.elim (fun n => n (promise (watched _ _ _ seen) gift day).1) (fun n => n (promise (watched _ _ _ seen) gift day).2)

/-! 1Sa.1.15 1Sa.1.16 1Sa.1.17 1Sa.1.18 1Sa.1.19 | hannah eli israel elkanah ramatha-samuel | Was Anna drunk?
Anna denies drinking wine or strong drink. Heli sends her away in peace, asking the God of Israel to give what she sought. She returns home with Elcana. -/
theorem notDrunk (wine strongDrink drunk : Talmud.Person → Prop)
    (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (denial : ¬wine Catalog.hannah ∧ ¬strongDrink Catalog.hannah)
    (cause : ∀ w, drunk w → wine w ∨ strongDrink w)
    (peace : sends Catalog.eli Catalog.hannah Catalog.israel)
    (home : returns Catalog.hannah Catalog.elkanah Catalog.«ramatha-samuel») :
    ∃ w, sends Catalog.eli w Catalog.israel ∧ returns w Catalog.elkanah Catalog.«ramatha-samuel» ∧ ¬drunk w := by
  refine ⟨Catalog.hannah,peace,home,?_⟩
  grind

/-! 1Sa.1.20 1Sa.1.21 1Sa.1.22 1Sa.1.23 | samuel hannah elkanah | When did Anna go up again?
Not until the child was weaned, so that she might present him and he abide there for ever. -/
theorem afterWeaning (journey : Talmud.Person → Nat)
    (weaning : Talmud.Person → Nat)
    (vow : weaning Catalog.samuel ≤ journey Catalog.hannah)
    (yearly : journey Catalog.elkanah < weaning Catalog.samuel) :
    journey Catalog.elkanah < journey Catalog.hannah := by
  omega

/-! 1Sa.1.24 1Sa.1.25 1Sa.1.26 1Sa.1.27 1Sa.1.28 | hannah shiloh eli | What did Anna bring with the child?
Three calves, three bushels of flour and a bottle of wine. One of the three calves is killed before Anna presents the child to Heli at Silo. -/
theorem threeCalves (brings : Talmud.Person → Catalog.Entry → Nat)
    (used : Talmud.Person → Nat)
    (silo : brings Catalog.hannah Catalog.shiloh = 3)
    (offering : used Catalog.hannah = 1)
    (presented : Talmud.Person → Talmud.Person → Nat)
    (child : presented Catalog.hannah Catalog.eli = 1) :
    brings Catalog.hannah Catalog.shiloh - used Catalog.hannah = 2 * presented Catalog.hannah Catalog.eli := by
  omega

/-! 1Sa.2.2 1Sa.2.3 1Sa.2.4 1Sa.2.6 1Sa.2.7 1Sa.2.8 1Sa.2.9 1Sa.2.10 | hannah | What does Anna’s canticle reverse?
The bow of the mighty is overcome and the weak girt; he killeth and maketh alive, maketh poor and maketh rich, humbleth and exalteth. -/
theorem reversals (pairs : List (String × String))
    (h : pairs = [("mighty", "weak"), ("kill", "make alive"), ("poor", "rich"), ("humble", "exalt")]) : pairs.length = 4 := by
  rw [h]; rfl

/-! 1Sa.2.11 1Sa.2.12 1Sa.2.13 1Sa.2.14 | elkanah ramatha-samuel eli shiloh israel | What was the priests’ custom at Silo?
Elcana returns to Ramatha and the child ministers before Heli. At Silo the priests’ servant takes from the pot whatever comes up on the three-pronged hook. -/
theorem threePronged (home : Talmud.Person → Catalog.Entry)
    (ministers : Talmud.Person → Catalog.Entry → Prop)
    (hook : Catalog.Entry → Talmud.Person → Nat)
    (house : home Catalog.elkanah = Catalog.«ramatha-samuel»)
    (priest : ministers Catalog.eli Catalog.shiloh)
    (custom : ∀ p s, ministers p s → hook s Catalog.israel = 3) :
    home Catalog.elkanah ≠ Catalog.shiloh ∧ ∃ p, ministers p Catalog.shiloh ∧ hook Catalog.shiloh Catalog.israel = 3 := by
  rw [house]
  exact ⟨by decide,Catalog.eli,priest,custom _ _ priest⟩

/-! 1Sa.2.15 1Sa.2.16 1Sa.2.17 | eli | What was the sin of the young men?
Taking raw flesh before the fat was burnt: “Thou shalt give it now, or else I will take it by force.” -/
theorem beforeFat (fatBurnt taken : Bool) (h1 : fatBurnt = false) (h2 : taken = true) : fatBurnt ≠ taken := by rw [h1, h2]; decide

/-! 1Sa.2.18 1Sa.2.19 1Sa.2.20 1Sa.2.21 | hannah samuel eli elkanah | What did Anna bring each year?
Anna brings Samuel a little coat every year. After Heli blesses Elcana and his wife, Anna bears three more sons and two daughters. -/
theorem fiveMore (blesses : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (sons daughters : Talmud.Person → Nat)
    (coat : Talmud.Person → Talmud.Person → Prop)
    (yearly : coat Catalog.hannah Catalog.samuel)
    (prayer : blesses Catalog.eli Catalog.elkanah Catalog.hannah)
    (births : sons Catalog.hannah = 3 ∧ daughters Catalog.hannah = 2) :
    ∃ w, coat w Catalog.samuel ∧ blesses Catalog.eli Catalog.elkanah w ∧ sons w + daughters w + 1 = 6 := by
  exact ⟨Catalog.hannah,yearly,prayer,by omega⟩

/-! 1Sa.2.22 1Sa.2.23 1Sa.2.24 1Sa.2.25 1Sa.2.26 | eli samuel | Who will pray for one who sins against the Lord?
“If a man shall sin against the Lord, who shall pray for him?” Heli’s sons did not hear, but Samuel grew in favour. -/
theorem noIntercessor (againstMan : Bool) : (if againstMan then "God may be appeased" else "who shall pray") = "who shall pray" ↔ againstMan = false := by
  cases againstMan <;> decide

/-! 1Sa.2.27 1Sa.2.28 1Sa.2.29 1Sa.2.30 | eli egypt pharaoh | Why was Heli’s house rejected?
“Them that glorify me, I will glorify: but they that despise me, shall be despised.” -/
theorem glorify (g : Bool) : (if g then "glorified" else "despised") = "glorified" ↔ g = true := by cases g <;> decide

/-! 1Sa.2.31 1Sa.2.32 1Sa.2.33 1Sa.2.34 | israel hophni phinehas-h6372h | What sign was given Heli?
Both sons, Ophni and Phinees, will die in a single day. One death within Israel would leave the sign incomplete. -/
theorem oneDay (day : Talmud.Person → Nat)
    (sign : Talmud.Person → Nat → Prop)
    (test : ∀ d, sign Catalog.israel d ↔ day Catalog.hophni = d ∧ day Catalog.«phinehas-h6372h» = d) :
    (∃ d, sign Catalog.israel d) ↔ day Catalog.hophni = day Catalog.«phinehas-h6372h» := by
  constructor
  · rintro ⟨d,h⟩
    exact ((test d).mp h).1.trans ((test d).mp h).2.symm
  · exact fun h => ⟨_,(test _).mpr ⟨h,rfl⟩⟩

/-! 1Sa.2.35 1Sa.2.36 | eli | Who will replace Heli’s house?
A faithful priest; any who remain of his house will beg for a piece of silver and a morsel of bread. -/
theorem faithful (faithfulPriest elisHouse : String) (h : faithfulPriest ≠ elisHouse) : elisHouse ≠ faithfulPriest := fun e => h e.symm

/-! 1Sa.3.1 1Sa.3.2 1Sa.3.3 1Sa.3.4 1Sa.3.5 1Sa.3.6 1Sa.3.7 1Sa.3.8 1Sa.3.9 1Sa.3.10 | samuel eli | Why did Samuel go to Heli?
Three times Samuel goes to Heli. Only after the third does Heli understand who calls the child and teach him how to answer. -/
theorem threeCalls (visits : Talmud.Person → List Talmud.Person)
    (awakened : visits Catalog.samuel = [Catalog.eli,Catalog.eli,Catalog.eli]) :
    (visits Catalog.samuel).length = 3 ∧ (visits Catalog.samuel).eraseDups = [Catalog.eli] ∧ Catalog.samuel ∉ visits Catalog.samuel := by
  rw [awakened]
  decide

/-! 1Sa.3.11 1Sa.3.12 1Sa.3.13 1Sa.3.14 | samuel israel eli | Can the iniquity be expiated?
The warning to Samuel concerns Heli’s house. No year brings a victim or offering that can expiate the iniquity. -/
theorem notExpiated (warningFor : Talmud.Person → Talmud.Person → Prop)
    (atoned : Talmud.Person → Nat → Prop)
    (message : warningFor Catalog.samuel Catalog.israel)
    (judgment : warningFor Catalog.samuel Catalog.israel → ∀ year, ¬atoned Catalog.eli year) :
    ¬∃ year, atoned Catalog.eli year := by
  rintro ⟨year,h⟩
  exact judgment message year h

/-! 1Sa.3.15 1Sa.3.16 1Sa.3.17 1Sa.3.18 | samuel eli | Did Samuel hide the vision?
He feared to tell it, but when asked told him all: “It is the Lord: let him do what is good in his sight.” -/
theorem toldAll (vision : Nat → Prop)
    (tells : Talmud.Person → Talmud.Person → Nat → Prop)
    (allWords : ∀ word, vision word → tells Catalog.samuel Catalog.eli word) :
    ¬∃ word, vision word ∧ ¬tells Catalog.samuel Catalog.eli word := by
  rintro ⟨w,v,h⟩
  exact h (allWords w v)

/-! 1Sa.3.19 1Sa.3.20 1Sa.3.21 | israel dan beersheba shiloh samuel | How far was Samuel known?
From Dan to Bersabee, a faithful prophet; not one of his words fell to the ground. -/
theorem noneFell (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (word : Catalog.Entry → Talmud.Person → Nat → Prop)
    (known : Talmud.Person → Catalog.Entry → Prop)
    (extent : bounds Catalog.israel = (Catalog.dan,Catalog.beersheba))
    (heard : ∃ n, word Catalog.shiloh Catalog.samuel n)
    (recognized : ∀ n, word Catalog.shiloh Catalog.samuel n → known Catalog.samuel (bounds Catalog.israel).1 ∧ known Catalog.samuel (bounds Catalog.israel).2) :
    known Catalog.samuel Catalog.dan ∧ known Catalog.samuel Catalog.beersheba := by
  obtain ⟨n,h⟩ := heard
  rw [extent] at recognized
  exact recognized n h

/-! 1Sa.4.1 1Sa.4.2 1Sa.4.3 1Sa.4.4 | samuel israel ebenezer philistia aphek eli hophni phinehas-h6372h shiloh | How many fell at the first battle?
Samuel’s word reaches Israel. Near the Stone of help Israel loses about four thousand facing the Philistines at Aphec. The two sons of Heli accompany the ark from Silo after this defeat. -/
theorem fourThousand (speaks : Talmud.Person → Talmud.Person → Prop)
    (loss : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Nat)
    (sons : Talmud.Person → List Talmud.Person)
    (escort : Catalog.Entry → List Talmud.Person)
    (word : speaks Catalog.samuel Catalog.israel)
    (count : loss Catalog.israel Catalog.ebenezer Catalog.philistia Catalog.aphek = 4000)
    (house : sons Catalog.eli = [Catalog.hophni,Catalog.«phinehas-h6372h»])
    (sent : escort Catalog.shiloh = sons Catalog.eli) :
    ∃ host, speaks Catalog.samuel host ∧ loss host Catalog.ebenezer Catalog.philistia Catalog.aphek = 4000 ∧ (escort Catalog.shiloh).length = 2 ∧ Catalog.hophni ∈ escort Catalog.shiloh ∧ Catalog.«phinehas-h6372h» ∈ escort Catalog.shiloh := by
  refine ⟨Catalog.israel,word,?_⟩
  rw [count,sent,house]
  decide

/-! 1Sa.4.5 1Sa.4.6 1Sa.4.7 1Sa.4.8 1Sa.4.9 | philistia israel egypt hebrews | What did the Philistines fear?
Hearing Israel shout, the Philistines remember Egypt. They exhort one another to fight so that they will not become servants of the Hebrews. -/
theorem afraid (heard : Catalog.Entry → Talmud.Person → Prop)
    (recalls : Catalog.Entry → Catalog.Entry → Prop)
    (fear : Catalog.Entry → Prop)
    (fight serve : Catalog.Entry → Catalog.Entry → Prop)
    (shout : heard Catalog.philistia Catalog.israel)
    (memory : recalls Catalog.philistia Catalog.egypt)
    (alarm : ∀ p, heard p Catalog.israel → recalls p Catalog.egypt → fear p)
    (warning : ∀ p, fear p → ¬fight p Catalog.hebrews → serve p Catalog.hebrews) :
    ¬serve Catalog.philistia Catalog.hebrews → fight Catalog.philistia Catalog.hebrews := by
  grind

/-! 1Sa.4.10 1Sa.4.11 | israel philistia eli hophni phinehas-h6372h | How many fell at the second battle?
Thirty thousand footmen. Ophni and Phinees are also named as dead. The account gives no warrant here for adding two to the total. -/
theorem thirtyThousand (loss : Talmud.Person → Catalog.Entry → Nat)
    (sons : Talmud.Person → List Talmud.Person)
    (dead : Talmud.Person → Prop)
    (count : loss Catalog.israel Catalog.philistia = 30000)
    (house : sons Catalog.eli = [Catalog.hophni,Catalog.«phinehas-h6372h»])
    (two : dead Catalog.hophni ∧ dead Catalog.«phinehas-h6372h») :
    loss Catalog.israel Catalog.philistia > 7 * 4000 ∧ ∀ p ∈ sons Catalog.eli, dead p := by
  rw [count,house]
  simp [two.1,two.2]

/-! 1Sa.4.12 1Sa.4.13 1Sa.4.14 1Sa.4.15 1Sa.4.16 | eli benjamin shiloh | How old was Heli?
Ninety-eight years, his eyes dim; a man of Benjamin ran from the army the same day. -/
theorem ninetyEight (age : Talmud.Person → Nat)
    (report : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (old : age Catalog.eli = 98)
    (arrival : report Catalog.benjamin Catalog.shiloh Catalog.eli) :
    ∃ judge, report Catalog.benjamin Catalog.shiloh judge ∧ age judge + 2 = 100 := by
  exact ⟨Catalog.eli,arrival,by omega⟩

/-! 1Sa.4.19 1Sa.4.20 1Sa.4.21 1Sa.4.22 | ichabod phinehas-h6372h israel | Why was the child named Ichabod?
“The glory is departed from Israel, because the ark of God was taken,” and because of her father-in-law and husband. -/
theorem threeLosses (father : Talmud.Person → Talmud.Person)
    (dead : Talmud.Person → Prop)
    (gloryGone arkTaken : Talmud.Person → Prop)
    (line : father Catalog.ichabod = Catalog.«phinehas-h6372h»)
    (loss : dead Catalog.«phinehas-h6372h»)
    (capture : arkTaken Catalog.israel)
    (explanation : arkTaken Catalog.israel → gloryGone Catalog.israel) :
    dead (father Catalog.ichabod) ∧ gloryGone Catalog.israel := by
  rw [line]
  exact ⟨loss,explanation capture⟩

/-! 1Sa.5.1 1Sa.5.2 1Sa.5.3 1Sa.5.4 1Sa.5.5 1Sa.5.6 | philistia ebenezer ashdod dagon | What happened to Dagon?
The Philistines bring the ark from the Stone of help to Azotus. Dagon lies fallen on both mornings, with the head and hands severed on the second. -/
theorem twoMornings (route : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (fallen broken : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (trip : route Catalog.philistia = (Catalog.ebenezer,Catalog.ashdod))
    (first : fallen Catalog.dagon Catalog.ashdod 1 ∧ ¬broken Catalog.dagon Catalog.ashdod 1)
    (second : fallen Catalog.dagon Catalog.ashdod 2 ∧ broken Catalog.dagon Catalog.ashdod 2) :
    ∃ d, route Catalog.philistia = (Catalog.ebenezer,d) ∧ ∃ m n, m < n ∧ fallen Catalog.dagon d m ∧ fallen Catalog.dagon d n ∧ ¬broken Catalog.dagon d m ∧ broken Catalog.dagon d n := by
  exact ⟨Catalog.ashdod,trip,1,2,by decide,first.1,second.1,first.2,second.2⟩

/-! 1Sa.5.7 1Sa.5.8 1Sa.5.9 1Sa.5.10 1Sa.5.11 1Sa.5.12 | israel philistia ashdod gath ekron | Through how many cities did the ark pass?
The ark of the God of Israel passes from Azotus to Geth, then to Accaron. These are three different cities, each within the Philistine territory. -/
theorem threeCities (route : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (towns : route Catalog.israel Catalog.philistia = [Catalog.ashdod,Catalog.gath,Catalog.ekron]) :
    (route Catalog.israel Catalog.philistia).Nodup ∧ (route Catalog.israel Catalog.philistia).length = 3 := by
  rw [towns]
  decide

/-! 1Sa.6.1 1Sa.6.2 1Sa.6.3 1Sa.6.4 1Sa.6.5 1Sa.6.6 | pharaoh egypt philistia israel | What did the diviners advise?
Seven months later: do not harden your hearts as Pharao did; send it with five golden emerods and five golden mice. -/
theorem fiveAndFive (lords : Catalog.Entry → Nat)
    (gift : Catalog.Entry → Talmud.Person → Nat × Nat)
    (hardened : Talmud.Person → Catalog.Entry → Prop)
    (precedent : hardened Catalog.pharaoh Catalog.egypt)
    (five : lords Catalog.philistia = 5)
    (rule : gift Catalog.philistia Catalog.israel = (lords Catalog.philistia,lords Catalog.philistia)) :
    ∃ king, hardened king Catalog.egypt ∧ (gift Catalog.philistia Catalog.israel).1 + (gift Catalog.philistia Catalog.israel).2 = 10 := by
  rw [rule,five]
  exact ⟨Catalog.pharaoh,precedent,rfl⟩

/-! 1Sa.6.7 1Sa.6.8 1Sa.6.9 1Sa.6.10 1Sa.6.11 1Sa.6.12 | philistia beth-shemesh | How was the test made?
Two milch kine never yoked, their calves shut up at home: if they go straight up to Bethsames, it was the Lord. -/
theorem straightOn (path : Catalog.Entry → List Catalog.Entry)
    (byHand : Prop)
    (test : (path Catalog.philistia).getLast? = some Catalog.«beth-shemesh» → byHand)
    (straight : path Catalog.philistia = [Catalog.philistia,Catalog.«beth-shemesh»]) :
    byHand := by
  apply test
  rw [straight]
  rfl

/-! 1Sa.6.13 1Sa.6.14 1Sa.6.15 1Sa.6.16 | beth-shemesh joshua-h3091h levi philistia ekron | Where did the cart stop?
In the field of Josue of Bethsames. The Levites take down the ark and the Philistine lords return that day to Accaron. -/
theorem greatStone (field : Catalog.Entry → Talmud.Person)
    (unloads : Talmud.Person → Talmud.Person → Prop)
    (returnTo : Catalog.Entry → Catalog.Entry)
    (land : field Catalog.«beth-shemesh» = Catalog.«joshua-h3091h»)
    (stone : unloads Catalog.levi Catalog.«joshua-h3091h»)
    (home : returnTo Catalog.philistia = Catalog.ekron) :
    unloads Catalog.levi (field Catalog.«beth-shemesh») ∧ returnTo Catalog.philistia ≠ Catalog.«beth-shemesh» := by
  rw [land,home]
  exact ⟨stone,by decide⟩

/-! 1Sa.6.17 1Sa.6.18 | philistia ashdod gaza ashkelon gath ekron joshua-h3091h beth-shemesh abel-h0059g | For which cities were the emerods given?
One each for Azotus, Gaza, Ascalon, Geth and Accaron. The great stone in Josue’s field at Bethsames has a separate place in the account. -/
theorem fiveCities (cities : Catalog.Entry → List Catalog.Entry)
    (stone : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (five : cities Catalog.philistia = [Catalog.ashdod,Catalog.gaza,Catalog.ashkelon,Catalog.gath,Catalog.ekron])
    (site : stone Catalog.«joshua-h3091h» Catalog.«beth-shemesh» = Catalog.«abel-h0059g») :
    (cities Catalog.philistia).Nodup ∧ (cities Catalog.philistia).length = lords.length ∧ stone Catalog.«joshua-h3091h» Catalog.«beth-shemesh» ∉ cities Catalog.philistia := by
  rw [site,five]
  decide

/-! 1Sa.6.19 1Sa.6.20 1Sa.6.21 | philistia beth-shemesh kiriath-jearim | Where was the ark sent next?
The Philistines return the ark to Bethsames. The men there send word to Cariathiarim to come down and take it up. -/
theorem sentOn (next : Catalog.Entry → Catalog.Entry)
    (returned : next Catalog.philistia = Catalog.«beth-shemesh»)
    (request : next Catalog.«beth-shemesh» = Catalog.«kiriath-jearim») :
    next (next Catalog.philistia) = Catalog.«kiriath-jearim» ∧ next (next Catalog.philistia) ≠ Catalog.«beth-shemesh» := by
  rw [returned,request]
  decide

/-! 1Sa.7.1 1Sa.7.2 1Sa.7.3 1Sa.7.4 | eleazar-h0499h abinadab-h0041g hill-abinadab kiriath-jearim samuel israel baal ashtaroth-h6252g philistia | How long was the ark at Cariathiarim?
Eleazar guards the ark in his father Abinadab’s house on the hill above Cariathiarim. Twenty years have elapsed at this point. Samuel calls Israel to put away Baalim and Astaroth and seek deliverance from the Philistines. -/
theorem twentyYears (house : Talmud.Person → Talmud.Person × Catalog.Entry × Catalog.Entry)
    (years : Catalog.Entry → Nat)
    (remove : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (deliver : Talmud.Person → Catalog.Entry → Prop)
    (guard : house Catalog.«eleazar-h0499h» = (Catalog.«abinadab-h0041g»,Catalog.«hill-abinadab»,Catalog.«kiriath-jearim»))
    (elapsed : years Catalog.«kiriath-jearim» = 20)
    (obedience : remove Catalog.samuel Catalog.israel = [Catalog.baal,Catalog.«ashtaroth-h6252g»])
    (promise : remove Catalog.samuel Catalog.israel = [Catalog.baal,Catalog.«ashtaroth-h6252g»] → deliver Catalog.israel Catalog.philistia) :
    (house Catalog.«eleazar-h0499h»).1 = Catalog.«abinadab-h0041g» ∧ (house Catalog.«eleazar-h0499h»).2.1 = Catalog.«hill-abinadab» ∧ years (house Catalog.«eleazar-h0499h»).2.2 = 20 ∧ deliver Catalog.israel Catalog.philistia := by
  rw [guard]
  exact ⟨rfl,rfl,elapsed,promise obedience⟩

/-! 1Sa.7.5 1Sa.7.6 1Sa.7.7 1Sa.7.8 1Sa.7.9 1Sa.7.10 1Sa.7.11 | samuel israel mizpah philistia beth-car | How was the battle at Masphath won?
Samuel offered a sucking lamb; the Lord thundered with a great thunder and the Philistines were routed to Bethchar. -/
theorem thunder (assembled : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (thunder : Catalog.Entry → Prop)
    (fled : Catalog.Entry → Catalog.Entry → Prop)
    (fast : assembled Catalog.samuel Catalog.israel Catalog.mizpah)
    (answered : assembled Catalog.samuel Catalog.israel Catalog.mizpah → thunder Catalog.mizpah)
    (defeat : thunder Catalog.mizpah → fled Catalog.philistia Catalog.«beth-car») :
    thunder Catalog.mizpah ∧ fled Catalog.philistia Catalog.«beth-car» := by
  exact ⟨answered fast,defeat (answered fast)⟩

/-! 1Sa.7.12 1Sa.7.13 1Sa.7.14 | samuel ebenezer mizpah shen israel philistia ekron gath amorites | What is the Stone of help?
Samuel sets up the stone between Masphath and Sen. The bounds Accaron and Geth describe the returned towns. Israel also has peace with the Amorrhites. -/
theorem stoneOfHelp (marker : Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (restored : Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (peace : Talmud.Person → Catalog.Entry → Prop)
    (help : marker Catalog.samuel Catalog.ebenezer = (Catalog.mizpah,Catalog.shen))
    (territory : restored Catalog.israel Catalog.philistia = (Catalog.ekron,Catalog.gath))
    (accord : peace Catalog.israel Catalog.amorites) :
    ∃ nation, peace nation Catalog.amorites ∧ restored nation Catalog.philistia ≠ marker Catalog.samuel Catalog.ebenezer := by
  refine ⟨Catalog.israel,accord,?_⟩
  rw [help,territory]
  decide

/-! 1Sa.7.15 1Sa.7.16 1Sa.7.17 | samuel israel bethel gilgal mizpah ramatha-samuel | Where did Samuel judge?
Every year at Bethel, Galgal and Masphath, then home to Ramatha, where he built an altar. -/
theorem fourPlaces (judges : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (route : judges Catalog.samuel Catalog.israel = [Catalog.bethel,Catalog.gilgal,Catalog.mizpah,Catalog.«ramatha-samuel»]) :
    (judges Catalog.samuel Catalog.israel).Nodup ∧ (judges Catalog.samuel Catalog.israel).length = circuit.length ∧ (judges Catalog.samuel Catalog.israel).getLast? = some Catalog.«ramatha-samuel» := by
  rw [route]
  decide

end Bible.OneSamuelShiloh

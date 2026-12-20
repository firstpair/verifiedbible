import Bible.Catalog

namespace Bible.TwoChroniclesAsa

-- Roboam’s fortified cities (11:6–10).
def fencedCities : List String :=
  ["Bethlehem", "Etam", "Thecue", "Bethsur", "Socho", "Odollam", "Geth", "Maresa", "Ziph",
   "Aduram", "Lachis", "Azecha", "Saraa", "Aialon", "Hebron"]

-- The armies at mount Semeron (13:3).
def abiaArmy : Nat := 400000
def jeroboamArmy : Nat := 800000

/-! 2Ch.10.1 2Ch.10.2 2Ch.10.3 2Ch.10.4 2Ch.10.5 | israel shechem jeroboam solomon egypt nebat rehoboam | What did Israel ask of Roboam?
Israel gathers at Sichem. Jeroboam son of Nabat returns from Egypt after fleeing Solomon. The request to Roboam is for a smaller burden. A heavier one cannot satisfy it. -/
theorem lighter (met : Talmud.Person → Catalog.Entry)
    (fled : Talmud.Person → Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (burden : Talmud.Person → Nat)
    (requested : Nat)
    (reply : Talmud.Person → Nat)
    (a : met Catalog.israel = Catalog.shechem ∧ fled Catalog.jeroboam Catalog.solomon = Catalog.egypt ∧ father Catalog.jeroboam = Catalog.nebat)
    (b : requested < burden Catalog.solomon ∧ reply Catalog.rehoboam = 3) :
    ∃ p, father p = Catalog.nebat ∧ fled p Catalog.solomon ≠ met Catalog.israel ∧ reply Catalog.rehoboam = 3 ∧
    (burden Catalog.solomon ≤ burden Catalog.rehoboam → requested ≠ burden Catalog.rehoboam) := by
  refine ⟨_,a.2.2,?_,b.2,?_⟩
  · rw [a.1,a.2.1]; decide
  · intro h; omega

/-! 2Ch.10.6 2Ch.10.7 2Ch.10.8 2Ch.10.9 2Ch.10.10 2Ch.10.11 2Ch.10.14 | solomon rehoboam | Whose counsel did Roboam take?
The elders who served Solomon recommend a kind response. The younger companions recommend increasing the burden. By following the latter Roboam declines any reduction. -/
theorem youngMen (eldersServed : Talmud.Person → Prop)
    (gentler : Talmud.Person → Prop)
    (burden : Talmud.Person → Nat)
    (a : eldersServed Catalog.solomon ∧ ¬ gentler Catalog.rehoboam)
    (b : burden Catalog.solomon < burden Catalog.rehoboam) :
    eldersServed Catalog.solomon ∧ ¬ gentler Catalog.rehoboam ∧ ¬ burden Catalog.rehoboam ≤ burden Catalog.solomon := by
  exact ⟨a.1,a.2,Nat.not_le_of_lt b⟩

/-! 2Ch.10.12 2Ch.10.13 2Ch.10.14 2Ch.10.15 | jeroboam rehoboam nebat ahijah shiloh | Why did he not condescend?
Jeroboam returns to Roboam on the appointed third day. The narrative connects the refusal with the earlier word of Ahias of Silo to Jeroboam, son of Nabat. -/
theorem fulfilled (day : Talmud.Person → Talmud.Person → Nat)
    (father : Talmud.Person → Talmud.Person)
    (fromTown : Talmud.Person → Catalog.Entry)
    (refuses : Talmud.Person → Prop)
    (fulfilled : Talmud.Person → Talmud.Person → Prop)
    (a : day Catalog.jeroboam Catalog.rehoboam = 3 ∧ father Catalog.jeroboam = Catalog.nebat)
    (b : fromTown Catalog.ahijah = Catalog.shiloh ∧ refuses Catalog.rehoboam)
    (c : refuses Catalog.rehoboam → fulfilled Catalog.ahijah Catalog.jeroboam) :
    ∃ p k, fromTown p = Catalog.shiloh ∧ father k = Catalog.nebat ∧ day k Catalog.rehoboam = 3 ∧ fulfilled p k := by
  exact ⟨_,_,b.1,a.2,a.1,c b.2⟩

/-! 2Ch.10.16 2Ch.10.17 2Ch.10.18 2Ch.10.19 | david jesse israel rehoboam judah adoram jerusalem | What did Israel answer?
Israel rejects the house of David son of Isai. Roboam’s continued rule in the towns of Juda coexists with that refusal. His tribute officer Aduram is stoned and Roboam escapes to Jerusalem. -/
theorem noPart (father : Talmud.Person → Talmud.Person)
    (rejects reigns : Talmud.Person → Talmud.Person → Prop)
    (sent : Talmud.Person → Talmud.Person)
    (stoned : Talmud.Person → Talmud.Person → Prop)
    (fled : Talmud.Person → Catalog.Entry)
    (a : father Catalog.david = Catalog.jesse ∧ rejects Catalog.israel Catalog.david)
    (b : reigns Catalog.rehoboam Catalog.judah ∧ sent Catalog.rehoboam = Catalog.adoram)
    (c : stoned Catalog.israel Catalog.adoram ∧ fled Catalog.rehoboam = Catalog.jerusalem) :
    (∃ p, father p = Catalog.jesse ∧ rejects Catalog.israel p) ∧
    ∃ k, reigns k Catalog.judah ∧ stoned Catalog.israel (sent k) ∧ sent k ≠ k ∧ fled k = Catalog.jerusalem := by
  refine ⟨⟨_,a⟩,Catalog.rehoboam,b.1,?_⟩
  rw [b.2]
  exact ⟨c.1,by decide,c.2⟩

/-! 2Ch.11.1 2Ch.11.2 2Ch.11.3 2Ch.11.4 | rehoboam solomon jerusalem judah benjamin shemaiah israel jeroboam | Why did Roboam not fight?
Roboam son of Solomon musters 180,000 in Jerusalem from Juda and Benjamin. The word of Semeias stops the proposed march against Jeroboam. The muster therefore does not establish that the fighting took place. -/
theorem turnedBack (father : Talmud.Person → Talmud.Person)
    (inCity : Talmud.Person → Catalog.Entry)
    (troops : Talmud.Person → List Talmud.Person)
    (number : Talmud.Person → Nat)
    (warns marches : Talmud.Person → Talmud.Person → Prop)
    (a : father Catalog.rehoboam = Catalog.solomon ∧ inCity Catalog.rehoboam = Catalog.jerusalem)
    (b : troops Catalog.rehoboam = [Catalog.judah,Catalog.benjamin] ∧ number Catalog.rehoboam = 180000)
    (c : warns Catalog.shemaiah Catalog.israel)
    (d : warns Catalog.shemaiah Catalog.israel → ¬ marches Catalog.rehoboam Catalog.jeroboam) :
    ∃ k, father k = Catalog.solomon ∧ inCity k = Catalog.jerusalem ∧ (troops k).length = 2 ∧
    number k = 180*1000 ∧ ¬ marches k Catalog.jeroboam := by
  exact ⟨_,a.1,a.2,by rw [b.1]; rfl,b.2,d c⟩

/-! 2Ch.11.5 2Ch.11.6 2Ch.11.7 2Ch.11.8 2Ch.11.9 2Ch.11.10 2Ch.11.11 2Ch.11.12 | rehoboam jerusalem judah benjamin bethlehem etam-h5862i tekoa beth-zur socoh adullam gath mareshah ziph adoraim lachish azekah zorah aijalon hebron | How many cities did Roboam fortify?
Roboam resides in Jerusalem and holds Juda and Benjamin. Five groups of three fortified places begin with Bethlehem and end with Hebron. The residence is outside that list. -/
theorem fifteen (stays : Talmud.Person → Catalog.Entry)
    (territory : Talmud.Person → List Talmud.Person)
    (forts : Talmud.Person → List Catalog.Entry)
    (a : stays Catalog.rehoboam = Catalog.jerusalem ∧ territory Catalog.rehoboam = [Catalog.judah,Catalog.benjamin])
    (b : forts Catalog.rehoboam = [Catalog.bethlehem,Catalog.«etam-h5862i»,Catalog.tekoa,Catalog.«beth-zur»,Catalog.socoh,
       Catalog.adullam,Catalog.gath,Catalog.mareshah,Catalog.ziph,Catalog.adoraim,
       Catalog.lachish,Catalog.azekah,Catalog.zorah,Catalog.aijalon,Catalog.hebron]) :
    let towns := forts Catalog.rehoboam
    towns.Nodup ∧ towns.length = 5*3 ∧ fencedCities.length = towns.length ∧ fencedCities.Nodup ∧
    (fencedCities.zip towns).head? = some ("Bethlehem",Catalog.bethlehem) ∧
    (fencedCities.zip towns).getLast? = some ("Hebron",Catalog.hebron) ∧
    stays Catalog.rehoboam ∉ towns ∧ (territory Catalog.rehoboam).length = 2 := by
  rw [a.1,a.2,b]
  decide

/-! 2Ch.11.13 2Ch.11.14 2Ch.11.15 2Ch.11.16 2Ch.11.17 | jeroboam levi israel judah jerusalem rehoboam david solomon | Why did the priests come to Juda?
Jeroboam excludes the Levites from office. They leave their holdings for Juda and Jerusalem. The strengthening of Roboam’s rule and the adherence to the ways of David and Solomon are each measured at three years. -/
theorem priestsCame (excludes : Talmud.Person → Talmud.Person → Prop)
    (fromLand : Talmud.Person → Talmud.Person)
    (moves : Talmud.Person → Talmud.Person × Catalog.Entry)
    (strengthening : Talmud.Person → Nat)
    (ways : Talmud.Person → Talmud.Person → Nat)
    (a : excludes Catalog.jeroboam Catalog.levi ∧ fromLand Catalog.levi = Catalog.israel)
    (b : excludes Catalog.jeroboam Catalog.levi → moves Catalog.levi = (Catalog.judah,Catalog.jerusalem))
    (c : strengthening Catalog.rehoboam = 3 ∧ ways Catalog.david Catalog.solomon = 3) :
    fromLand Catalog.levi ≠ (moves Catalog.levi).1 ∧ (moves Catalog.levi).2 = Catalog.jerusalem ∧
    strengthening Catalog.rehoboam = ways Catalog.david Catalog.solomon ∧ strengthening Catalog.rehoboam = 3 := by
  rw [a.2,b a.1,c.1,c.2]
  decide

/-! 2Ch.11.18 2Ch.11.19 2Ch.11.20 2Ch.11.21 2Ch.11.22 2Ch.11.23 | mahalath-h4258h jerimoth-h3406n david abihail-h0032j eliab jesse maacah-h4601k absalom jeush-h3266k shemariah-h8114h zaham abijah attai-h6262i ziza-h2124h shelomith-h8019g rehoboam judah benjamin | How many wives and children had Roboam?
The first marriage notice names three sons. Four follow under Maacha, with Abia first and marked for rule. The household figures count 28 sons and 60 daughters. Twenty-one sons lie outside the seven just named. -/
theorem roboamHouse (line : Talmud.Person → Talmud.Person)
    (early : List Talmud.Person)
    (later lands : Talmud.Person → List Talmud.Person)
    (appointed : Talmud.Person → Talmud.Person)
    (wives concubines sons daughters : Talmud.Person → Nat)
    (a : line Catalog.«mahalath-h4258h» = Catalog.«jerimoth-h3406n» ∧ line Catalog.«jerimoth-h3406n» = Catalog.david)
    (b : line Catalog.«abihail-h0032j» = Catalog.eliab ∧ line Catalog.eliab = Catalog.jesse ∧ line Catalog.«maacah-h4601k» = Catalog.absalom)
    (c : early = [Catalog.«jeush-h3266k»,Catalog.«shemariah-h8114h»,Catalog.zaham])
    (d : later Catalog.«maacah-h4601k» = [Catalog.abijah,Catalog.«attai-h6262i»,Catalog.«ziza-h2124h»,Catalog.«shelomith-h8019g»])
    (e : appointed Catalog.rehoboam = Catalog.abijah ∧ lands Catalog.rehoboam = [Catalog.judah,Catalog.benjamin])
    (f : wives Catalog.rehoboam = 18 ∧ concubines Catalog.rehoboam = 60)
    (g : sons Catalog.rehoboam = 28 ∧ daughters Catalog.rehoboam = 60) :
    let names := early ++ later Catalog.«maacah-h4601k»
    [line (line Catalog.«mahalath-h4258h»),line (line Catalog.«abihail-h0032j»),line Catalog.«maacah-h4601k»].Nodup ∧
    names.Nodup ∧ (later Catalog.«maacah-h4601k»).head? = some (appointed Catalog.rehoboam) ∧
    (lands Catalog.rehoboam).length = 2 ∧ wives Catalog.rehoboam + concubines Catalog.rehoboam = 78 ∧
    sons Catalog.rehoboam + daughters Catalog.rehoboam = 88 ∧ sons Catalog.rehoboam = names.length + 21 := by
  rw [a.1,a.2,b.1,b.2.1,b.2.2,c,d,e.1,e.2,f.1,f.2,g.1,g.2]
  decide

/-! 2Ch.12.1 2Ch.12.2 2Ch.12.3 2Ch.12.4 | rehoboam israel egypt shishak judah jerusalem libya sukkiim cush | With what did Sesac come?
In Roboam’s fifth year Sesac advances from Egypt through Juda to Jerusalem. His 60,000 horsemen are fifty times the number of chariots. No total for the accompanying people is given. -/
theorem sesac (abandonedLawWith : Talmud.Person → Talmud.Person → Prop)
    (king : Catalog.Entry → Talmud.Person)
    (target : Talmud.Person → Talmud.Person → Catalog.Entry)
    (year : Talmud.Person → Nat)
    (army : Talmud.Person → Nat × Nat)
    (peoples : Talmud.Person → List Catalog.Entry)
    (a : abandonedLawWith Catalog.rehoboam Catalog.israel ∧ year Catalog.rehoboam = 5)
    (b : king Catalog.egypt = Catalog.shishak ∧ target Catalog.shishak Catalog.judah = Catalog.jerusalem)
    (c : army Catalog.shishak = (1200,60000) ∧ peoples Catalog.shishak = [Catalog.libya,Catalog.sukkiim,Catalog.cush]) :
    let k := king Catalog.egypt
    abandonedLawWith Catalog.rehoboam Catalog.israel ∧ year Catalog.rehoboam = 5 ∧ target k Catalog.judah = Catalog.jerusalem ∧
    (army k).2 = 50*(army k).1 ∧ (peoples k).length = 3 ∧ Catalog.egypt ∉ peoples k := by
  dsimp only
  rw [b.1,b.2,c.1,c.2]
  exact ⟨a.1,a.2,by decide⟩

/-! 2Ch.12.5 2Ch.12.6 2Ch.12.7 2Ch.12.8 | shemaiah rehoboam judah jerusalem israel shishak | Why were they not destroyed?
Semeias addresses Roboam and the princes of Juda at Jerusalem. Their humility secures a measure of relief. Continued service to Sesac is compatible with the city being spared. -/
theorem humbled (addresses : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (humble : Talmud.Person → Prop)
    (destroyed : Catalog.Entry → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (a : addresses Catalog.shemaiah Catalog.rehoboam Catalog.judah = Catalog.jerusalem)
    (b : humble Catalog.israel)
    (c : humble Catalog.israel → ¬ destroyed Catalog.jerusalem ∧ serves Catalog.israel Catalog.shishak) :
    ¬ destroyed (addresses Catalog.shemaiah Catalog.rehoboam Catalog.judah) ∧
    serves Catalog.israel Catalog.shishak ∧ ¬ (serves Catalog.israel Catalog.shishak → destroyed Catalog.jerusalem) := by
  rw [a]
  obtain ⟨n,s⟩ := c b
  exact ⟨n,s,fun h => n (h s)⟩

/-! 2Ch.12.9 2Ch.12.10 2Ch.12.11 2Ch.12.12 | egypt shishak jerusalem solomon rehoboam judah | What replaced the golden shields?
Sesac takes Solomon’s gold shields from Jerusalem. Roboam makes substitutes of brass. The account says that Juda is spared complete destruction despite the loss of treasure. -/
theorem brazen (king : Catalog.Entry → Talmud.Person)
    (took : Talmud.Person → Catalog.Entry → Talmud.Person)
    (shields : Talmud.Person → String)
    (spared : Talmud.Person → Prop)
    (a : king Catalog.egypt = Catalog.shishak ∧ took Catalog.shishak Catalog.jerusalem = Catalog.solomon)
    (b : shields Catalog.solomon = "gold" ∧ shields Catalog.rehoboam = "brass")
    (c : spared Catalog.judah) :
    shields (took (king Catalog.egypt) Catalog.jerusalem) ≠ shields Catalog.rehoboam ∧ spared Catalog.judah := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,c⟩

/-! 2Ch.12.13 2Ch.12.14 2Ch.12.15 2Ch.12.16 | israel jerusalem rehoboam naamah ammon shemaiah iddo-h5714i jeroboam david abijah | How long did Roboam reign?
Roboam is forty-one at accession and reigns seventeen years in Jerusalem. His mother is Naama of Ammon. War with Jeroboam continues, and the notice names two writers before the burial and Abia’s succession. -/
theorem roboam (mother buried successor : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (city : Talmud.Person → Catalog.Entry)
    (years : Talmud.Person → Nat × Nat)
    (books : Talmud.Person → List Talmud.Person)
    (war : Talmud.Person → Talmud.Person → Prop)
    (a : city Catalog.israel = Catalog.jerusalem ∧ mother Catalog.rehoboam = Catalog.naamah ∧ origin Catalog.naamah = Catalog.ammon)
    (b : years Catalog.rehoboam = (41,17) ∧ books Catalog.rehoboam = [Catalog.shemaiah,Catalog.«iddo-h5714i»])
    (c : war Catalog.rehoboam Catalog.jeroboam ∧ buried Catalog.rehoboam = Catalog.david ∧ successor Catalog.rehoboam = Catalog.abijah) :
    origin (mother Catalog.rehoboam) ≠ city Catalog.israel ∧ (years Catalog.rehoboam).1 + (years Catalog.rehoboam).2 = 58 ∧
    (books Catalog.rehoboam).length = 2 ∧ war Catalog.rehoboam Catalog.jeroboam ∧
    [buried Catalog.rehoboam,Catalog.rehoboam,successor Catalog.rehoboam].Nodup := by
  rw [a.2.1,a.2.2,a.1,b.1,b.2,c.2.1,c.2.2]
  exact ⟨by decide,rfl,rfl,c.1,by decide⟩

/-! 2Ch.13.1 2Ch.13.2 2Ch.13.3 | judah abijah jerusalem jeroboam maacah-h4601k uriel-h0222i gibeah-h1390g | How large were the two armies?
Abia begins his three years in Jerusalem in Jeroboam’s eighteenth year. Here his mother is called Michaia, daughter of Uriel of Gabaa. The opposing forces together number 1,200,000 and Jeroboam has twice Abia’s force. -/
theorem armies (king mother father : Talmud.Person → Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (time : Talmud.Person → Talmud.Person → Nat × Nat)
    (army : Talmud.Person → Nat)
    (a : king Catalog.judah = Catalog.abijah ∧ town Catalog.abijah = Catalog.jerusalem ∧ time Catalog.abijah Catalog.jeroboam = (18,3))
    (b : mother Catalog.abijah = Catalog.«maacah-h4601k» ∧ father Catalog.«maacah-h4601k» = Catalog.«uriel-h0222i» ∧ town Catalog.«uriel-h0222i» = Catalog.«gibeah-h1390g»)
    (c : army Catalog.abijah = abiaArmy ∧ army Catalog.jeroboam = jeroboamArmy) :
    let k := king Catalog.judah
    town (father (mother k)) ≠ town k ∧ (time k Catalog.jeroboam).2 = 3 ∧
    army Catalog.jeroboam = 2*army k ∧ army k + army Catalog.jeroboam = 1200000 := by
  dsimp only
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,c.1,c.2]
  decide

/-! 2Ch.13.4 2Ch.13.5 2Ch.13.6 2Ch.13.7 2Ch.13.8 2Ch.13.9 2Ch.13.10 2Ch.13.11 2Ch.13.12 | abijah zemaraim ephraim israel david solomon rehoboam jeroboam nebat aaron levi | What did Abia say from mount Semeron?
Abia speaks on Semeron in Ephraim. He contrasts David’s covenant and the service of Aaron and Levi with the rule of Jeroboam, who had served Solomon. David is the father of Solomon and grandfather of Roboam in this speech. -/
theorem covenantOfSalt (speaks : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Talmud.Person)
    (grant : Talmud.Person → String → Talmud.Person)
    (father master : Talmud.Person → Talmud.Person)
    (service : Talmud.Person → List Talmud.Person)
    (a : speaks Catalog.abijah = Catalog.zemaraim ∧ region Catalog.zemaraim = Catalog.ephraim)
    (b : grant Catalog.israel "salt" = Catalog.david ∧ father Catalog.solomon = Catalog.david ∧ father Catalog.rehoboam = Catalog.solomon)
    (c : father Catalog.jeroboam = Catalog.nebat ∧ master Catalog.jeroboam = Catalog.solomon)
    (d : service Catalog.abijah = [Catalog.aaron,Catalog.levi]) :
    region (speaks Catalog.abijah) = Catalog.ephraim ∧ grant Catalog.israel "salt" = father (father Catalog.rehoboam) ∧
    master Catalog.jeroboam = father Catalog.rehoboam ∧ father Catalog.jeroboam ≠ grant Catalog.israel "salt" ∧
    (service Catalog.abijah).length = 2 ∧ Catalog.jeroboam ∉ service Catalog.abijah := by
  rw [a.1,a.2,b.1,b.2.2,b.2.1,c.1,c.2,d]
  decide

/-! 2Ch.13.3 2Ch.13.13 2Ch.13.14 2Ch.13.15 2Ch.13.16 2Ch.13.17 2Ch.13.18 | jeroboam judah abijah israel | How many of Israel fell?
Despite the ambush against Juda the reported loss is Israel’s. The 500,000 exceed the size of Abia’s original muster by 100,000. Deducting that figure from Jeroboam’s force leaves 300,000 arithmetically, with no assertion about the fate of each remaining man. -/
theorem fell (ambush : Talmud.Person → Talmud.Person → Prop)
    (army : Talmud.Person → Nat)
    (fell : Talmud.Person → Talmud.Person → Nat)
    (a : ambush Catalog.jeroboam Catalog.judah ∧ army Catalog.jeroboam = jeroboamArmy)
    (b : army Catalog.abijah = abiaArmy ∧ fell Catalog.israel Catalog.abijah = 500000) :
    ambush Catalog.jeroboam Catalog.judah ∧ fell Catalog.israel Catalog.abijah = army Catalog.abijah + 100000 ∧
    army Catalog.jeroboam - fell Catalog.israel Catalog.abijah = 300000 := by
  rw [a.2,b.1,b.2]
  exact ⟨a.1,rfl,rfl⟩

/-! 2Ch.13.19 2Ch.13.20 2Ch.13.21 2Ch.13.22 | abijah jeroboam bethel jeshanah ephron-bethel iddo-h5714i | What did Abia take?
The three towns taken from Jeroboam are Bethel, Jesana and Ephron with their dependent villages. The separate household numbers give thirty-eight children. Addo is the authority named for Abia’s acts. -/
theorem abia (took : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (family : Talmud.Person → Nat × Nat × Nat)
    (writer : Talmud.Person → Talmud.Person)
    (a : took Catalog.abijah Catalog.jeroboam = [Catalog.bethel,Catalog.jeshanah,Catalog.«ephron-bethel»])
    (b : family Catalog.abijah = (14,22,16) ∧ writer Catalog.abijah = Catalog.«iddo-h5714i») :
    let towns := took Catalog.abijah Catalog.jeroboam
    let counts := family Catalog.abijah
    towns.Nodup ∧ towns.length = 3 ∧ counts.2.1 + counts.2.2 = 38 ∧
    counts.1 < counts.2.2 ∧ writer Catalog.abijah ≠ Catalog.jeroboam := by
  rw [a,b.1,b.2]
  decide

/-! 2Ch.14.1 2Ch.14.2 2Ch.14.3 2Ch.14.4 2Ch.14.5 2Ch.14.6 2Ch.14.7 | abijah david asa asherah judah | How long was the land quiet?
Abia is buried in the city of David. Asa’s first ten years of quiet allow work on the defenses in Juda. The removal of groves is recorded among the reforms. -/
theorem quiet (buried successor : Talmud.Person → Talmud.Person)
    (quiet : Talmud.Person → Nat)
    (removed : Talmud.Person → Catalog.Entry → Prop)
    (builds : Talmud.Person → Talmud.Person → Prop)
    (a : buried Catalog.abijah = Catalog.david ∧ successor Catalog.abijah = Catalog.asa)
    (b : quiet Catalog.asa = 10 ∧ removed Catalog.asa Catalog.asherah)
    (c : quiet Catalog.asa > 0 → builds Catalog.asa Catalog.judah) :
    let k := successor Catalog.abijah
    k ≠ buried Catalog.abijah ∧ quiet k = 10 ∧ removed k Catalog.asherah ∧ builds k Catalog.judah := by
  dsimp only
  rw [a.1,a.2]
  exact ⟨by decide,b.1,b.2,c (by rw [b.1]; decide)⟩

/-! 2Ch.14.8 2Ch.14.9 2Ch.14.10 | asa judah benjamin zerah-h2226k cush mareshah zephathah-valley | What came against Asa?
The two forces of Juda and Benjamin together number 580,000. Zara’s million exceeds that sum by 420,000. The 300 chariots are counted separately. Asa draws up near Maresa. -/
theorem zara (force : Talmud.Person → Talmud.Person → Nat)
    (fromLand : Talmud.Person → Catalog.Entry)
    (army : Talmud.Person → Nat × Nat)
    (camp : Talmud.Person → Catalog.Entry)
    (near : Catalog.Entry → Catalog.Entry)
    (a : force Catalog.asa Catalog.judah = 300000 ∧ force Catalog.asa Catalog.benjamin = 280000)
    (b : fromLand Catalog.«zerah-h2226k» = Catalog.cush ∧ army Catalog.«zerah-h2226k» = (1000000,300))
    (c : camp Catalog.«zerah-h2226k» = Catalog.mareshah ∧ camp Catalog.asa = Catalog.«zephathah-valley» ∧ near Catalog.«zephathah-valley» = Catalog.mareshah) :
    let number := force Catalog.asa Catalog.judah + force Catalog.asa Catalog.benjamin
    number = 580000 ∧ (army Catalog.«zerah-h2226k»).1 = number + 420000 ∧ (army Catalog.«zerah-h2226k»).2 = 300 ∧
    near (camp Catalog.asa) = camp Catalog.«zerah-h2226k» ∧ camp Catalog.«zerah-h2226k» ≠ fromLand Catalog.«zerah-h2226k» := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1,c.2.1,c.2.2]
  decide

/-! 2Ch.14.8 2Ch.14.9 2Ch.14.10 2Ch.14.11 2Ch.14.12 2Ch.14.13 2Ch.14.14 2Ch.14.15 | asa judah cush gerar jerusalem | What did Asa pray?
Asa appeals for help despite the unequal numbers. Juda pursues the Ethiopians as far as Gerara and returns to Jerusalem. The outcome is a counterexample to numerical superiority guaranteeing victory. -/
theorem fewOrMany (ours : Talmud.Person → Talmud.Person → Nat)
    (theirs : Catalog.Entry → Nat)
    (defeated : Talmud.Person → Catalog.Entry → Prop)
    (pursuit : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (returned : Talmud.Person → Catalog.Entry)
    (a : ours Catalog.asa Catalog.judah < theirs Catalog.cush ∧ defeated Catalog.asa Catalog.cush)
    (b : pursuit Catalog.asa Catalog.cush = Catalog.gerar ∧ returned Catalog.asa = Catalog.jerusalem) :
    pursuit Catalog.asa Catalog.cush ≠ returned Catalog.asa ∧ ¬ ∀ p t, ours p Catalog.judah < theirs t → ¬ defeated p t := by
  rw [b.1,b.2]
  exact ⟨by decide,fun h => h _ _ a.1 a.2⟩

/-! 2Ch.15.1 2Ch.15.2 2Ch.15.3 2Ch.15.4 2Ch.15.5 2Ch.15.6 2Ch.15.7 | azariah-h5838m oded asa judah benjamin israel | What did Azarias son of Oded say?
Azarias son of Oded addresses Asa, Juda and Benjamin. The example of Israel in distress gives the same implication from seeking to finding as the charge to the present hearers. -/
theorem seek (father : Talmud.Person → Talmud.Person)
    (addresses : Talmud.Person → List Talmud.Person)
    (seeks finds : Talmud.Person → Prop)
    (a : father Catalog.«azariah-h5838m» = Catalog.oded ∧ addresses Catalog.«azariah-h5838m» = [Catalog.asa,Catalog.judah,Catalog.benjamin])
    (b : ∀ p ∈ addresses Catalog.«azariah-h5838m», seeks p → finds p)
    (c : seeks Catalog.israel → finds Catalog.israel) :
    ∃ prophet, father prophet = Catalog.oded ∧ ∀ p ∈ [Catalog.asa,Catalog.judah,Catalog.benjamin,Catalog.israel], seeks p → finds p := by
  refine ⟨_,a.1,?_⟩
  rw [a.2] at b
  intro p h
  by_cases e : p = Catalog.israel
  · exact e.symm ▸ c
  · apply b
    simp at h ⊢
    exact h.imp_right (fun k => k.imp_right (fun t => t.resolve_right e))

/-! 2Ch.15.8 2Ch.15.9 2Ch.15.10 2Ch.15.11 2Ch.15.12 2Ch.15.13 2Ch.15.14 2Ch.15.15 | asa azariah-h5838m oded ephraim-mount judah benjamin israel ephraim manasseh simeon jerusalem | What covenant did Asa make?
Asa acts after hearing the prophecy. Those who come from Israel join Juda and Benjamin in Jerusalem in year fifteen. Seven thousand rams are ten times the seven hundred oxen. The oath concerns seeking with the whole heart. -/
theorem covenant (heard : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (cleared : Talmud.Person → Catalog.Entry)
    (hosts : Talmud.Person → List Talmud.Person)
    (joined : Talmud.Person → List Talmud.Person)
    (assembly : Talmud.Person → Catalog.Entry × Nat × Nat)
    (offer : Talmud.Person → Nat × Nat)
    (a : heard Catalog.asa Catalog.«azariah-h5838m» ∧ father Catalog.«azariah-h5838m» = Catalog.oded ∧ cleared Catalog.asa = Catalog.«ephraim-mount»)
    (b : hosts Catalog.asa = [Catalog.judah,Catalog.benjamin] ∧ joined Catalog.israel = [Catalog.ephraim,Catalog.manasseh,Catalog.simeon])
    (c : assembly Catalog.asa = (Catalog.jerusalem,15,3) ∧ offer Catalog.asa = (700,7000)) :
    (∃ p, heard Catalog.asa p ∧ father p = Catalog.oded) ∧ cleared Catalog.asa ≠ (assembly Catalog.asa).1 ∧
    (hosts Catalog.asa ++ joined Catalog.israel).Nodup ∧ (hosts Catalog.asa ++ joined Catalog.israel).length = 5 ∧
    (assembly Catalog.asa).2 = (15,3) ∧ (offer Catalog.asa).2 = 10*(offer Catalog.asa).1 ∧
    (offer Catalog.asa).1 + (offer Catalog.asa).2 = 7700 := by
  rw [a.2.2,b.1,b.2,c.1,c.2]
  exact ⟨⟨_,a.1,a.2.1⟩,by decide⟩

/-! 2Ch.15.16 2Ch.15.17 2Ch.15.18 2Ch.15.19 | asa maacah-h4601k priapus asherah kidron israel | What was done to Maacha?
Asa removes Maacha’s royal authority and burns the object at the torrent Cedron. Priapus is Douay’s designation and the Hebrew index uses Asherah. The act coexists with high places remaining in Israel. -/
theorem maacha (deposes : Talmud.Person → Talmud.Person → Prop)
    (called : Catalog.Entry → Catalog.Entry)
    (burned : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (remain : Talmud.Person → Prop)
    (quietUntil : Talmud.Person → Nat)
    (a : deposes Catalog.asa Catalog.«maacah-h4601k» ∧ called Catalog.priapus = Catalog.asherah)
    (b : burned Catalog.asa Catalog.asherah = Catalog.kidron ∧ remain Catalog.israel)
    (c : quietUntil Catalog.asa = 35) :
    deposes Catalog.asa Catalog.«maacah-h4601k» ∧ burned Catalog.asa (called Catalog.priapus) = Catalog.kidron ∧
    quietUntil Catalog.asa = 35 ∧ ¬ (deposes Catalog.asa Catalog.«maacah-h4601k» → ¬ remain Catalog.israel) := by
  rw [a.2,b.1]
  exact ⟨a.1,rfl,c,fun h => h a.1 b.2⟩

/-! 2Ch.16.1 2Ch.16.2 2Ch.16.3 2Ch.16.4 2Ch.16.5 2Ch.16.6 | israel baasha judah asa ramah syria ben-hadad damascus naphtali ijon dan abel-beth-maacah geba mizpah | What did Asa send to Benadad?
Asa sends silver and gold to Benadad in Damascus. The Syrian attack reaches three named towns and the fortified towns of Nephtali. Baasa stops building Rama and the materials go to Gabaa and Maspha in Juda. -/
theorem league (king : Talmud.Person → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (court work : Talmud.Person → Catalog.Entry)
    (sent : Talmud.Person → Talmud.Person → List String)
    (took : Talmud.Person → List Catalog.Entry)
    (targets : Talmud.Person → Talmud.Person)
    (used : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (a : king Catalog.israel = Catalog.baasha ∧ king Catalog.judah = Catalog.asa ∧ work Catalog.baasha = Catalog.ramah)
    (b : rules Catalog.syria = Catalog.«ben-hadad» ∧ court Catalog.«ben-hadad» = Catalog.damascus)
    (c : sent Catalog.asa Catalog.«ben-hadad» = ["silver","gold"] ∧ targets Catalog.«ben-hadad» = Catalog.naphtali)
    (d : took Catalog.«ben-hadad» = [Catalog.ijon,Catalog.dan,Catalog.«abel-beth-maacah»])
    (e : used Catalog.asa Catalog.ramah = [Catalog.geba,Catalog.mizpah]) :
    let k := rules Catalog.syria
    let building := used (king Catalog.judah) (work (king Catalog.israel))
    (sent (king Catalog.judah) k).length = 2 ∧ targets k = Catalog.naphtali ∧ court k ∉ took k ∧
    (took k).length = 3 ∧ building.length = 2 ∧ building.filter (· ∈ took k) = [] := by
  dsimp only
  rw [a.1,a.2.1,a.2.2,b.1,b.2,c.1,c.2,d,e]
  decide

/-! 2Ch.16.7 2Ch.16.8 2Ch.16.9 2Ch.16.10 | judah asa hanani cush libya syria | Why did Hanani rebuke Asa?
Hanani cites the earlier defeat of the Ethiopians and Libyans. In relying on Syria, Asa has let the Syrian army escape. Asa’s order to imprison the seer falls on the very man who warned him. -/
theorem trusted (king : Talmud.Person → Talmud.Person)
    (warns imprisons : Talmud.Person → Talmud.Person → Prop)
    (earlier : Talmud.Person → List Catalog.Entry)
    (trusts escaped : Talmud.Person → Catalog.Entry → Prop)
    (a : king Catalog.judah = Catalog.asa ∧ warns Catalog.hanani Catalog.asa)
    (b : earlier Catalog.asa = [Catalog.cush,Catalog.libya] ∧ trusts Catalog.asa Catalog.syria)
    (c : trusts Catalog.asa Catalog.syria → escaped Catalog.asa Catalog.syria)
    (d : imprisons Catalog.asa Catalog.hanani) :
    let k := king Catalog.judah
    (∃ p, warns p k ∧ imprisons k p) ∧ Catalog.syria ∉ earlier k ∧ escaped k Catalog.syria := by
  dsimp only
  rw [a.1,b.1]
  exact ⟨⟨_,a.2,d⟩,by decide,c b.2⟩

/-! 2Ch.16.11 2Ch.16.12 2Ch.16.13 2Ch.16.14 | asa judah israel david | Whom did Asa seek in his sickness?
The account of Juda and Israel dates Asa’s illness to year thirty-nine and his death to year forty-one. It records his reliance on physicians and his burial in the city of David. The two-year difference is between regnal labels. -/
theorem asa (record : Talmud.Person → List Talmud.Person)
    (ill died : Talmud.Person → Nat)
    (physicians sought : Talmud.Person → Prop)
    (buried : Talmud.Person → Talmud.Person)
    (a : record Catalog.asa = [Catalog.judah,Catalog.israel] ∧ ill Catalog.asa = 39 ∧ died Catalog.asa = 41)
    (b : physicians Catalog.asa ∧ ¬ sought Catalog.asa ∧ buried Catalog.asa = Catalog.david) :
    (record Catalog.asa).length = 2 ∧ died Catalog.asa = ill Catalog.asa + 2 ∧
    physicians Catalog.asa ∧ ¬ sought Catalog.asa ∧ buried Catalog.asa ≠ Catalog.asa := by
  rw [a.1,a.2.1,a.2.2,b.2.2]
  exact ⟨rfl,rfl,b.1,b.2.1,by decide⟩

end Bible.TwoChroniclesAsa

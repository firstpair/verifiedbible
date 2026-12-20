import Bible.Catalog

namespace Bible.JoshuaCovenant

-- Levitical cities by family as Joshua 21 states them.
def levitical : List (String × Nat) := [("sons of Aaron", 13), ("rest of Caath", 10), ("Gerson", 13), ("Merari", 12)]

-- The cities of refuge named in Joshua 20.
def refuge : List String := ["Cedes", "Sichem", "Hebron", "Bosor", "Ramoth", "Gaulon"]

/-! Jos.20.1 Jos.20.2 Jos.20.3 Jos.20.4 Jos.20.5 Jos.20.6 | joshua israel moses | Who may flee to a city of refuge?
Josue receives for Israel the rule given through Moses. A killing unawares permits flight. Distinguish admission to the city from return home. In the case described, judgment and the high priest’s death must both precede the return. -/
theorem unawares (rule : Talmud.Person → Talmud.Person → Prop)
    (relay : rule Catalog.joshua Catalog.israel ↔ rule Catalog.moses Catalog.israel)
    (law : rule Catalog.moses Catalog.israel)
    (accident admitted tried death home : Prop)
    (gate : rule Catalog.joshua Catalog.israel → accident → admitted)
    (stay : home → tried ∧ death)
    (case : accident) :
    admitted ∧ (¬ tried ∨ ¬ death → ¬ home) := by
  refine ⟨gate (relay.mpr law) case,?_⟩
  intro missing returns
  exact missing.elim (fun h => h (stay returns).1) (fun h => h (stay returns).2)

/-! Jos.20.7 Jos.20.8 Jos.20.9 | israel naphtali kedesh ephraim shechem judah hebron reuben bezer gad ramoth manasseh golan galilee ephraim-mount gilead bashan jordan jericho tribe-reuben tribe-gad tribe-manasseh | How many cities of refuge?
Three western and three eastern cities are set apart for Israel and the stranger. The eastern list across the Jordan opposite Jericho runs in tribal order from Ruben through Gad to Manasses. Recover the six printed names and verify that no city occurs on both sides. -/
theorem sixRefuge (sites : Talmud.Person → List (Talmud.Person × Catalog.Entry × String))
    (roll : sites Catalog.israel = [(Catalog.naphtali,Catalog.kedesh,"Cedes"),(Catalog.ephraim,Catalog.shechem,"Sichem"),(Catalog.judah,Catalog.hebron,"Hebron"),(Catalog.reuben,Catalog.bezer,"Bosor"),(Catalog.gad,Catalog.ramoth,"Ramoth"),(Catalog.manasseh,Catalog.golan,"Gaulon")])
    (area : Catalog.Entry → Catalog.Entry)
    (k : area Catalog.kedesh = Catalog.galilee)
    (s : area Catalog.shechem = Catalog.«ephraim-mount»)
    (r : area Catalog.ramoth = Catalog.gilead)
    (g : area Catalog.golan = Catalog.bashan)
    (east : Catalog.Entry → Catalog.Entry → List (Talmud.Person × Catalog.Entry))
    (line : east Catalog.jordan Catalog.jericho = [(Catalog.reuben,Catalog.«tribe-reuben»),(Catalog.gad,Catalog.«tribe-gad»),(Catalog.manasseh,Catalog.«tribe-manasseh»)]) :
    let l := sites Catalog.israel
  l.map (fun x => x.2.2) = refuge ∧ (l.map fun x => x.2.1).Nodup ∧ l.length = 6 ∧
  (l.drop 3).map Prod.fst = (east Catalog.jordan Catalog.jericho).map Prod.fst ∧
  [area Catalog.kedesh,area Catalog.shechem,area Catalog.ramoth,area Catalog.golan].Nodup := by
  rw [roll,line,k,s,r,g]
  decide

/-! Jos.21.1 Jos.21.2 Jos.21.3 Jos.21.4 Jos.21.5 Jos.21.6 Jos.21.7 Jos.21.8 | levi eleazar joshua shiloh canaan nun moses israel tribe-levi aaron kohath gershon merari | How many cities did each family receive?
The heads of Levi approach Eleazar and Josue son of Nun at Silo in Chanaan. The division commanded through Moses assigns thirteen to Aaron’s house, ten to the other Caathites, thirteen to Gerson and twelve to Merari. The two grants of thirteen have distinct recipients. -/
theorem byFamily (meet : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (place : meet Catalog.levi Catalog.eleazar Catalog.joshua = (Catalog.shiloh,Catalog.canaan))
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (grant : Talmud.Person → Talmud.Person → Catalog.Entry → List (Talmud.Person × Nat))
    (lots : grant Catalog.moses Catalog.israel Catalog.«tribe-levi» = [(Catalog.aaron,13),(Catalog.kohath,10),(Catalog.gershon,13),(Catalog.merari,12)]) :
    let l := grant Catalog.moses Catalog.israel Catalog.«tribe-levi»
  (meet Catalog.levi Catalog.eleazar Catalog.joshua).1 = Catalog.shiloh ∧ father Catalog.joshua ≠ Catalog.eleazar ∧
  l.map Prod.snd = levitical.map Prod.snd ∧ (l.map Prod.fst).Nodup ∧
  ((l.filter fun p => p.2 == 13).map Prod.fst) = [Catalog.aaron,Catalog.gershon] := by
  rw [lots,place,son]
  decide

/-! Jos.21.9 Jos.21.10 Jos.21.11 Jos.21.12 Jos.21.13 Jos.21.14 Jos.21.15 Jos.21.16 | levi kohath aaron joshua judah simeon hebron libnah jattir eshtemoa holon debir ain juttah beth-shemesh anak arba caleb jephunneh | How many cities from Juda and Simeon?
The first lot of Aaron’s line in Caath contains nine towns from Juda and Simeon. Arbe, the father of Enac, gives his name to Hebron. The separate grant of its fields and villages to Caleb son of Jephone leaves the city in the Levitical list. -/
theorem nineFromTwo (family : List Talmud.Person)
    (line : family = [Catalog.levi,Catalog.kohath,Catalog.aaron])
    (gives : Talmud.Person → Talmud.Person → Talmud.Person → List Catalog.Entry)
    (list : gives Catalog.joshua Catalog.judah Catalog.simeon = [Catalog.hebron,Catalog.libnah,Catalog.jattir,Catalog.eshtemoa,Catalog.holon,Catalog.debir,Catalog.ain,Catalog.juttah,Catalog.«beth-shemesh»])
    (father : Talmud.Person → Talmud.Person)
    (names : father Catalog.anak = Catalog.arba ∧ father Catalog.caleb = Catalog.jephunneh)
    (fields : Catalog.Entry → Talmud.Person)
    (owner : fields Catalog.hebron = Catalog.caleb) :
    let l := gives Catalog.joshua Catalog.judah Catalog.simeon
  family.getLast? = some Catalog.aaron ∧ l.length = 9 ∧ l.Nodup ∧ l.head? = some Catalog.hebron ∧
  father (fields Catalog.hebron) ≠ father Catalog.anak := by
  rw [list,line,owner,names.1,names.2]
  decide

/-! Jos.21.17 Jos.21.18 Jos.21.19 | benjamin aaron gibeon geba anathoth alemeth-h5964g | Do Aaron’s cities add up?
Benjamin adds four more towns to the nine in Aaron’s first group. Gabam and Gabae have distinct keys. Pairing the two totals recovers the figure given for the whole house. -/
theorem aaronThirteen (towns : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (four : towns Catalog.benjamin Catalog.aaron = [Catalog.gibeon,Catalog.geba,Catalog.anathoth,Catalog.«alemeth-h5964g»]) :
    (towns Catalog.benjamin Catalog.aaron).Nodup ∧ (towns Catalog.benjamin Catalog.aaron).length = 4 ∧
  levitical.head?.map Prod.snd = some (9 + (towns Catalog.benjamin Catalog.aaron).length) := by
  rw [four]
  decide

/-! Jos.21.20 Jos.21.21 Jos.21.22 Jos.21.23 Jos.21.24 Jos.21.25 Jos.21.26 | levi kohath ephraim tribe-ephraim dan-h1835h tribe-dan manasseh tribe-manasseh shechem gezer kibzaim beth-horon-lower ephraim-mount dan eltekeh gibbethon aijalon gath-rimmon taanach ibleam | Do the rest of Caath’s cities add up?
The other sons of Caath receive four cities from Ephraim, four from Dan and two from half Manasses. Gethremmon occurs in the last two groups. The directory distinguishes the Danite city from the one in Manasses associated with Ibleam. -/
theorem caathTen (houses : Talmud.Person → Talmud.Person → List (Talmud.Person × Catalog.Entry))
    (two : houses Catalog.levi Catalog.kohath = [(Catalog.ephraim,Catalog.«tribe-ephraim»),(Catalog.«dan-h1835h»,Catalog.«tribe-dan»),(Catalog.manasseh,Catalog.«tribe-manasseh»)])
    (sites : Catalog.Entry → List Catalog.Entry)
    (eph : sites Catalog.«tribe-ephraim» = [Catalog.shechem,Catalog.gezer,Catalog.kibzaim,Catalog.«beth-horon-lower»])
    (district : Catalog.Entry → Catalog.Entry)
    (hill : district Catalog.shechem = Catalog.«ephraim-mount»)
    (d : district Catalog.dan = Catalog.«tribe-dan»)
    (dan : sites Catalog.«tribe-dan» = [Catalog.eltekeh,Catalog.gibbethon,Catalog.aijalon,Catalog.«gath-rimmon»])
    (man : sites Catalog.«tribe-manasseh» = [Catalog.taanach,Catalog.ibleam]) :
    let l := sites Catalog.«tribe-ephraim» ++ sites (district Catalog.dan) ++ sites Catalog.«tribe-manasseh»
  (houses Catalog.levi Catalog.kohath).map Prod.snd = [Catalog.«tribe-ephraim»,Catalog.«tribe-dan»,Catalog.«tribe-manasseh»] ∧
  l.Nodup ∧ l.length = 10 ∧ district Catalog.shechem ∉ l ∧ Catalog.«gath-rimmon» ≠ Catalog.ibleam := by
  rw [two,d,eph,dan,man,hill]
  decide

/-! Jos.21.27 Jos.21.28 Jos.21.29 Jos.21.30 Jos.21.31 Jos.21.32 Jos.21.33 | levi gershon manasseh tribe-manasseh issachar tribe-issachar asher tribe-asher naphtali tribe-naphtali golan ashtaroth kishion daberath jarmuth-h3412h en-gannim mishal abdon helkath rehob kedesh hammath kartan bashan galilee | Do Gerson’s cities add up?
The four groups assigned to Gerson are two from Manasses, four from Issachar, four from Aser and three from Nephtali. Gaulon in Basan and Cedes in Galilee are the two cities of refuge in the list. -/
theorem gersonThirteen (houses : Talmud.Person → Talmud.Person → List (Talmud.Person × Catalog.Entry))
    (link : houses Catalog.levi Catalog.gershon = [(Catalog.manasseh,Catalog.«tribe-manasseh»),(Catalog.issachar,Catalog.«tribe-issachar»),(Catalog.asher,Catalog.«tribe-asher»),(Catalog.naphtali,Catalog.«tribe-naphtali»)])
    (sons : Talmud.Person → List Catalog.Entry)
    (m : sons Catalog.manasseh = [Catalog.golan,Catalog.ashtaroth])
    (i : sons Catalog.issachar = [Catalog.kishion,Catalog.daberath,Catalog.«jarmuth-h3412h»,Catalog.«en-gannim»])
    (a : sons Catalog.asher = [Catalog.mishal,Catalog.abdon,Catalog.helkath,Catalog.rehob])
    (n : sons Catalog.naphtali = [Catalog.kedesh,Catalog.hammath,Catalog.kartan])
    (refuges : Catalog.Entry → Catalog.Entry)
    (east : refuges Catalog.bashan = Catalog.golan)
    (west : refuges Catalog.galilee = Catalog.kedesh) :
    let l := sons Catalog.manasseh ++ sons Catalog.issachar ++ sons Catalog.asher ++ sons Catalog.naphtali
  (houses Catalog.levi Catalog.gershon).length = 4 ∧ l.length = 13 ∧ l.Nodup ∧
  refuges Catalog.bashan ∈ l ∧ refuges Catalog.galilee ∈ l := by
  rw [link,m,i,a,n,east,west]
  decide

/-! Jos.21.34 Jos.21.35 Jos.21.36 Jos.21.37 Jos.21.38 | levi merari zebulun tribe-zebulun reuben tribe-reuben gad tribe-gad jokneam kitron dimnah nahalol bezer jahaz kedemoth mephaath ramoth mahanaim heshbon jazer jordan jericho misor-plain gilead | Do Merari’s cities add up?
The Merarites receive four towns each from Zabulon, Ruben and Gad. Reading Misor as the plain of Bosor gives four in Ruben. Hebrew and Russian give the two eastern lists in four verses where Douay uses two. -/
theorem merariTwelve (donors : Talmud.Person → Talmud.Person → List (Talmud.Person × Catalog.Entry))
    (who : donors Catalog.levi Catalog.merari = [(Catalog.zebulun,Catalog.«tribe-zebulun»),(Catalog.reuben,Catalog.«tribe-reuben»),(Catalog.gad,Catalog.«tribe-gad»)])
    (lots : Catalog.Entry → List Catalog.Entry)
    (z : lots Catalog.«tribe-zebulun» = [Catalog.jokneam,Catalog.kitron,Catalog.dimnah,Catalog.nahalol])
    (r : lots Catalog.«tribe-reuben» = [Catalog.bezer,Catalog.jahaz,Catalog.kedemoth,Catalog.mephaath])
    (g : lots Catalog.«tribe-gad» = [Catalog.ramoth,Catalog.mahanaim,Catalog.heshbon,Catalog.jazer])
    (east : Catalog.Entry → Catalog.Entry → List Catalog.Entry)
    (place : east Catalog.jordan Catalog.jericho = [Catalog.«misor-plain»,Catalog.gilead]) :
    let l := (donors Catalog.levi Catalog.merari).map fun d => lots d.2
  l.map List.length = [4,4,4] ∧ l.flatten.length = 12 ∧ l.flatten.Nodup ∧
  (east Catalog.jordan Catalog.jericho ++ l.flatten).Nodup := by
  rw [who,place]
  change [lots Catalog.«tribe-zebulun»,lots Catalog.«tribe-reuben»,lots Catalog.«tribe-gad»].map List.length = _ ∧ _
  simp only [List.map_cons,List.map_nil,z,r,g]
  decide

/-! Num.35.6 Jos.21.39 Jos.21.40 Jos.21.41 Jos.21.42 Jos.21.43 | israel levi | How many Levitical cities in all?
The family totals in the land of Israel are thirteen, ten, thirteen and twelve. Six of the forty-eight Levitical cities serve as cities of refuge. Subtracting these recovers the other forty-two in Numbers. -/
theorem fortyEight (numbers : Talmud.Person → Talmud.Person → List Nat)
    (four : numbers Catalog.israel Catalog.levi = levitical.map Prod.snd) :
    (numbers Catalog.israel Catalog.levi).sum = 48 ∧ (numbers Catalog.israel Catalog.levi).sum - refuge.length = 42 := by
  rw [four]
  decide

/-! Jos.22.1 Jos.22.2 Jos.22.3 Jos.22.4 Jos.22.5 Jos.22.6 Jos.22.7 Jos.22.8 Jos.22.9 Jos.22.11 | moses tribe-manasseh bashan joshua canaan israel shiloh jordan gilead reuben gad manasseh tribe-gad | With what did the eastern tribes go home?
The two sides of Manasses have different grants. Josue sends those from beyond the Jordan back with a charge to share the spoil. The calculation checks a division into two portions. It assumes no rule of equal halves. -/
theorem divideSpoil (grant : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (east : grant Catalog.moses Catalog.«tribe-manasseh» = Catalog.bashan)
    (west : grant Catalog.joshua Catalog.«tribe-manasseh» = Catalog.canaan)
    (outward : Talmud.Person → List Catalog.Entry)
    (way : outward Catalog.israel = [Catalog.shiloh,Catalog.jordan,Catalog.gilead])
    (returning : List Talmud.Person)
    (tribes : returning = [Catalog.reuben,Catalog.gad,Catalog.manasseh])
    (clan : Talmud.Person → Catalog.Entry)
    (g : clan Catalog.gad = Catalog.«tribe-gad»)
    (prey kept : Nat)
    (bound : kept ≤ prey) :
    grant Catalog.moses Catalog.«tribe-manasseh» ≠ grant Catalog.joshua Catalog.«tribe-manasseh» ∧
  (outward Catalog.israel)[1]? = some Catalog.jordan ∧ returning[1]?.map clan = some Catalog.«tribe-gad» ∧
  kept + (prey - kept) = prey := by
  rw [east,west,way,tribes]
  exact ⟨by decide,rfl,congrArg some g,by omega⟩

/-! Jos.22.12 Jos.22.13 Jos.22.14 Jos.22.15 Jos.22.16 | phinehas israel shiloh gilead eleazar reuben gad manasseh tribe-manasseh | Who was sent about the altar?
Ten princes accompany Phinees son of Eleazar from the assembly at Silo to Galaad. Counting the priest separately gives eleven envoys. The three groups they address are distinct from that count. -/
theorem tenPrinces (travel : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (road : travel Catalog.phinehas Catalog.israel = (Catalog.shiloh,Catalog.gilead))
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.phinehas = Catalog.eleazar)
    (hearers : List Talmud.Person)
    (there : hearers = [Catalog.reuben,Catalog.gad,Catalog.manasseh])
    (clan : Talmud.Person → Catalog.Entry)
    (half : clan Catalog.manasseh = Catalog.«tribe-manasseh»)
    (chiefs : List Talmud.Person)
    (ten : chiefs.length = 10)
    (separate : Catalog.phinehas ∉ chiefs)
    (distinct : chiefs.Nodup) :
    (List.cons Catalog.phinehas chiefs).length = 11 ∧ (List.cons Catalog.phinehas chiefs).Nodup ∧
  (travel Catalog.phinehas Catalog.israel).1 ≠ (travel Catalog.phinehas Catalog.israel).2 ∧
  hearers.getLast?.map clan = some Catalog.«tribe-manasseh» ∧ father Catalog.phinehas ∉ hearers := by
  rw [road,there,son]
  exact ⟨by simp [ten],List.nodup_cons.mpr ⟨separate,distinct⟩,by decide,congrArg some half,by decide⟩

/-! Jos.22.17 Jos.22.18 Jos.22.19 Jos.22.20 | israel peor achan zerah | What precedents were named?
The delegation remembers Peor and the offence of Achan of the line of Zare. The second case is evidence against the suggestion that a single person’s action can have consequences only for that person. -/
theorem precedents (memory : Talmud.Person → Catalog.Entry)
    (place : memory Catalog.israel = Catalog.peor)
    (line : Talmud.Person → Talmud.Person)
    (family : line Catalog.achan = Catalog.zerah)
    (harm : Talmud.Person → Talmud.Person → Prop)
    (people : harm Catalog.achan Catalog.israel) :
    memory Catalog.israel = Catalog.peor ∧ line Catalog.achan ≠ Catalog.israel ∧ ¬ (∀ a b,harm a b → a = b) := by
  rw [place,family]
  exact ⟨rfl,by decide,fun h => (by decide : Catalog.achan ≠ Catalog.israel) (h _ _ people)⟩

/-! Jos.22.10 Jos.22.11 Jos.22.21 Jos.22.22 Jos.22.23 Jos.22.24 Jos.22.25 Jos.22.26 Jos.22.27 Jos.22.28 Jos.22.29 | banks-jordan jordan canaan reuben gad manasseh tribe-manasseh israel | Was the altar for sacrifice?
The report is of a very large altar on the banks of the Jordan in Chanaan. Ruben, Gad and half Manasses say it will be a witness for their children. On that account an altar need not be intended for offerings. -/
theorem notForSacrifice (site : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (land : site Catalog.«banks-jordan» = (Catalog.jordan,Catalog.canaan))
    (builders : List Talmud.Person)
    (tribes : builders = [Catalog.reuben,Catalog.gad,Catalog.manasseh])
    (clan : Talmud.Person → Catalog.Entry)
    (half : clan Catalog.manasseh = Catalog.«tribe-manasseh»)
    (witness : Catalog.Entry → Talmud.Person → Prop)
    (altar sacrifice : Catalog.Entry → Prop)
    (built : altar Catalog.«banks-jordan»)
    (intent : witness Catalog.«banks-jordan» Catalog.israel ∧ ¬ sacrifice Catalog.«banks-jordan») :
    (site Catalog.«banks-jordan»).1 = Catalog.jordan ∧ builders.getLast?.map clan = some Catalog.«tribe-manasseh» ∧
  witness Catalog.«banks-jordan» Catalog.israel ∧ ¬ (∀ p,altar p → sacrifice p) := by
  rw [land,tribes]
  exact ⟨rfl,congrArg some half,intent.1,fun h => intent.2 (h _ built)⟩

/-! Jos.22.30 Jos.22.31 Jos.22.32 Jos.22.33 Jos.22.34 | phinehas eleazar israel gilead canaan reuben gad manasseh tribe-gad tribe-manasseh | What was the altar named?
Phinees son of Eleazar reports back from Galaad to Israel in Chanaan. The answer involves three groups but the final naming clause mentions Ruben and Gad. The two named there occur among those who gave the answer. -/
theorem testimony (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.phinehas = Catalog.eleazar)
    (reports : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (road : reports Catalog.phinehas Catalog.israel = (Catalog.gilead,Catalog.canaan))
    (speakers : List Talmud.Person)
    (reply : speakers = [Catalog.reuben,Catalog.gad,Catalog.manasseh])
    (clan : Talmud.Person → Catalog.Entry)
    (g : clan Catalog.gad = Catalog.«tribe-gad»)
    (m : clan Catalog.manasseh = Catalog.«tribe-manasseh»)
    (name : List Talmud.Person → String)
    (title : name [Catalog.reuben,Catalog.gad] = "Our testimony") :
    name (speakers.take 2) = "Our testimony" ∧ (speakers.drop 2).map clan = [Catalog.«tribe-manasseh»] ∧
  clan Catalog.gad ≠ clan Catalog.manasseh ∧ (reports Catalog.phinehas Catalog.israel).1 ≠ (reports Catalog.phinehas Catalog.israel).2 ∧
  father Catalog.phinehas ∉ speakers := by
  rw [reply,g,m,road,son]
  exact ⟨title,by change [clan Catalog.manasseh] = _; rw [m],by decide,by decide,by decide⟩

/-! Jos.23.1 Jos.23.2 Jos.23.3 Jos.23.4 Jos.23.5 Jos.23.6 Jos.23.7 Jos.23.8 Jos.23.9 | israel jordan great-sea joshua moses gentile | What does Josue ask before his death?
Josue recalls a grant from the Jordan to the great sea. Among the remaining Gentiles, fidelity means keeping to the law of Moses without turning either way. A choice to serve other gods violates the stated condition. -/
theorem cleave (borders : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (gift : borders Catalog.israel = (Catalog.jordan,Catalog.«great-sea»))
    (keep : Talmud.Person → Talmud.Person → Prop)
    (serve : Talmud.Person → Catalog.Entry → Prop)
    (warn : Talmud.Person → Prop)
    (address : warn Catalog.joshua)
    (law : warn Catalog.joshua → keep Catalog.israel Catalog.moses → ¬ serve Catalog.israel Catalog.gentile) :
    (borders Catalog.israel).1 ≠ (borders Catalog.israel).2 ∧ (serve Catalog.israel Catalog.gentile → ¬ keep Catalog.israel Catalog.moses) := by
  rw [gift]
  exact ⟨by decide,fun other obey => law address obey other⟩

/-! Jos.23.10 Jos.23.11 | israel | How many shall one chase?
Josue describes a single pursuer against a thousand. Compare the two sides in this example without extrapolating a rule to larger forces. -/
theorem oneChasesThousand (count : Talmud.Person → Nat × Nat)
    (promise : count Catalog.israel = (1,1000)) :
    (count Catalog.israel).1 < (count Catalog.israel).2 ∧ (count Catalog.israel).2 - (count Catalog.israel).1 = 999 := by
  rw [promise]
  decide

/-! Jos.23.12 Jos.23.13 Jos.23.14 Jos.23.15 Jos.23.16 | israel joshua | What happens if they join the nations?
The speaker draws a comparison between past fulfilment and the warning of future loss. The loss is conditional on breach. Given that condition and the stated warning, past benefits are compatible with losing the land. -/
theorem bothKept (given breach lost : Talmud.Person → Prop)
    (past : given Catalog.israel)
    (warn : Talmud.Person → Talmud.Person → Prop)
    (words : warn Catalog.joshua Catalog.israel)
    (law : warn Catalog.joshua Catalog.israel → breach Catalog.israel → lost Catalog.israel) :
    breach Catalog.israel → given Catalog.israel ∧ lost Catalog.israel := by
  exact fun h => ⟨past,law words h⟩

/-! Jos.24.1 Jos.24.2 Jos.24.3 Jos.24.4 Jos.24.5 | joshua shechem abraham terah nahor isaac israel esau euphrates mesopotamia canaan seir egypt moses aaron | How is the history retold?
At Sichem Josue traces Abraham from beyond the Euphrates through Isaac to Jacob and Esau. Thare is the father of Abraham and of the younger Nachor. The account distinguishes Esau’s possession in Seir from Jacob’s descent to Egypt before Moses and Aaron are sent. -/
theorem retold (meeting : Talmud.Person → Catalog.Entry)
    (call : meeting Catalog.joshua = Catalog.shechem)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.abraham = Catalog.terah ∧ father Catalog.nahor = Catalog.terah ∧ father Catalog.isaac = Catalog.abraham ∧ father Catalog.israel = Catalog.isaac ∧ father Catalog.esau = Catalog.isaac)
    (across : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (way : across Catalog.euphrates = (Catalog.mesopotamia,Catalog.canaan))
    (dest : Talmud.Person → Catalog.Entry)
    (mount : dest Catalog.esau = Catalog.seir)
    (down : dest Catalog.israel = Catalog.egypt)
    (sent : Catalog.Entry → List Talmud.Person)
    (pair : sent Catalog.egypt = [Catalog.moses,Catalog.aaron]) :
    father Catalog.nahor = father Catalog.abraham ∧ father (father Catalog.israel) = Catalog.abraham ∧
  father Catalog.israel = father Catalog.esau ∧ dest Catalog.israel ≠ dest Catalog.esau ∧
  (sent (dest Catalog.israel)).Nodup ∧ meeting Catalog.joshua ≠ (across Catalog.euphrates).1 := by
  obtain ⟨a,b,c,d,e⟩ := line
  rw [a,b,d,e,c,down,mount,pair,call,way]
  decide

/-! Jos.24.9 Jos.24.10 Jos.24.11 Jos.24.12 Jos.24.13 | balak zippor balaam beor moab israel jordan jericho amorites perizzites canaan heth girgashite hivites jebusites | What was given without labour?
King Balac and Balaam have different fathers. The speech contrasts an intended curse with the blessing received by Israel. After the Jordan crossing and Jericho it lists seven peoples and three examples of goods received without producing them. -/
theorem notLaboured (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.balak = Catalog.zippor ∧ father Catalog.balaam = Catalog.beor)
    (king : Catalog.Entry → Talmud.Person)
    (moab : king Catalog.moab = Catalog.balak)
    (passage : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (cross : passage Catalog.israel = (Catalog.jordan,Catalog.jericho))
    (faced : List (Sum Talmud.Person Catalog.Entry))
    (seven : faced = [.inr Catalog.amorites,.inr Catalog.perizzites,.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.girgashite,.inr Catalog.hivites,.inr Catalog.jebusites])
    (earned : Talmud.Person → String → Bool)
    (gifts : ∀ x,x ∈ ["land","cities","vineyards"] → earned Catalog.israel x = false) :
    father (king Catalog.moab) ≠ father Catalog.balaam ∧ (passage Catalog.israel).1 ≠ (passage Catalog.israel).2 ∧
  faced.length = 7 ∧ earned Catalog.israel "cities" = false ∧ earned Catalog.israel "vineyards" = false := by
  rw [moab,line.1,line.2,cross,seven]
  exact ⟨by decide,by decide,rfl,gifts _ (by decide),gifts _ (by decide)⟩

/-! Jos.24.14 Jos.24.15 Jos.24.16 Jos.24.17 Jos.24.18 Jos.24.19 Jos.24.20 Jos.24.21 | israel joshua euphrates mesopotamia egypt amorites | Can they serve the Lord?
Josue asks for a choice in view of the worship beyond the river, in Egypt and among the Amorites. Israel recalls deliverance and maintains its answer after the warning. The repeated pledge does not itself settle future obedience. -/
theorem willServe (answer : Talmud.Person → Nat → Prop)
    (warn : Talmud.Person → Prop)
    (first : answer Catalog.israel 1)
    (challenge : warn Catalog.joshua)
    (again : warn Catalog.joshua → answer Catalog.israel 2)
    (lands : Catalog.Entry → List Catalog.Entry)
    (options : lands Catalog.euphrates = [Catalog.mesopotamia,Catalog.egypt,Catalog.amorites]) :
    answer Catalog.israel 1 ∧ answer Catalog.israel 2 ∧ (lands Catalog.euphrates).Nodup := by
  rw [options]
  exact ⟨first,again challenge,by decide⟩

/-! Jos.24.22 Jos.24.23 Jos.24.24 | israel joshua | Who are the witnesses?
Josue calls the people witnesses to their own choice and they accept that role. When the chooser and the one who heard the commitment are both Israel, the testimony is about the witness’s own decision. -/
theorem selfWitness (chose : Talmud.Person → Prop)
    (attest : Talmud.Person → Talmud.Person → Prop)
    (pledge : chose Catalog.israel)
    (accept : Talmud.Person → Talmud.Person → Prop)
    (yes : accept Catalog.israel Catalog.joshua)
    (rule : ∀ p,accept p Catalog.joshua → chose p → attest p p) :
    ∃ p,chose p ∧ attest p Catalog.israel ∧ p = Catalog.israel := by
  exact ⟨Catalog.israel,pledge,rule _ yes pledge,rfl⟩

/-! Jos.24.25 Jos.24.26 Jos.24.27 Jos.24.28 | joshua shechem | What stone bears witness?
The account at Sichem places the covenant before the writing, and the stone after both. The material witness and the written record thus occupy different places in the sequence. -/
theorem stoneWitness (order : Talmud.Person → Catalog.Entry → List String)
    (sequence : order Catalog.joshua Catalog.shechem = ["covenant","writing","stone","dismissal"]) :
    let l := order Catalog.joshua Catalog.shechem
  l.idxOf "covenant" < l.idxOf "writing" ∧ l.idxOf "writing" < l.idxOf "stone" ∧
  l.idxOf "stone" < l.idxOf "dismissal" := by
  rw [sequence]
  decide

/-! Jos.24.29 Jos.24.30 Jos.24.31 Jos.24.32 Jos.24.33 | joshua nun eleazar aaron phinehas timnath-heres joseph shechem hill-phinehas gaash israel hamor egypt ephraim ephraim-mount | Which three burials close the book?
After the death of Josue son of Nun at 110, the account places his burial north of Gaas. The bones of Joseph come from Egypt to the land bought from the sons of Hemor at Sichem. Eleazar son of Aaron is buried on the hill of his son Phinees in mount Ephraim. -/
theorem threeBurials (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.joshua = Catalog.nun ∧ father Catalog.eleazar = Catalog.aaron ∧ father Catalog.phinehas = Catalog.eleazar)
    (burial : Talmud.Person → Catalog.Entry)
    (sites : burial Catalog.joshua = Catalog.«timnath-heres» ∧ burial Catalog.joseph = Catalog.shechem ∧ burial Catalog.eleazar = Catalog.«hill-phinehas»)
    (atAge : Talmud.Person → Nat)
    (years : atAge Catalog.joshua = 110)
    (above : Catalog.Entry → Catalog.Entry)
    (north : above Catalog.gaash = Catalog.«timnath-heres»)
    (purchase : Talmud.Person → Talmud.Person → Catalog.Entry)
    (plot : purchase Catalog.israel Catalog.hamor = Catalog.shechem)
    (fromLand : Talmud.Person → Catalog.Entry)
    (carried : fromLand Catalog.joseph = Catalog.egypt)
    (hill : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (estate : hill Catalog.ephraim = (Catalog.«hill-phinehas»,Catalog.«ephraim-mount»)) :
    ([Catalog.joshua,Catalog.joseph,Catalog.eleazar].map burial).Nodup ∧ atAge Catalog.joshua = 110 ∧
  burial Catalog.joshua = above Catalog.gaash ∧ burial Catalog.joseph = purchase Catalog.israel Catalog.hamor ∧
  fromLand Catalog.joseph ≠ burial Catalog.joseph ∧ burial (father Catalog.phinehas) = (hill Catalog.ephraim).1 ∧
  father Catalog.joshua ≠ father Catalog.eleazar := by
  obtain ⟨a,b,c⟩ := sites
  simp only [List.map_cons,List.map_nil,line.1,line.2.1,line.2.2,a,b,c,years,north,plot,carried,estate]
  decide

end Bible.JoshuaCovenant

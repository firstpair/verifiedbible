import Bible.Catalog

namespace Bible.ExodusBondage

-- The sons of Israel named in Exodus 1:2–4, in Douay’s order.
def sons : List String :=
  ["Ruben", "Simeon", "Levi", "Juda", "Issachar", "Zabulon", "Benjamin", "Dan", "Nephtali", "Gad", "Aser"]

/-! Exo.1.1 Exo.1.2 Exo.1.3 Exo.1.4 Exo.1.5 Exo.1.6 | israel reuben simeon levi judah issachar zebulun benjamin dan-h1835h naphtali gad asher joseph egypt | How many sons go down with Israel by name?
The opening register lists eleven sons who went down with Jacob. Joseph was already in Egypt. Adding him gives twelve different sons. Dan in this list is the son of Bala. -/
theorem elevenAndJoseph (travels : Talmud.Person → List Talmud.Person)
    (roll : travels Catalog.israel = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun,Catalog.benjamin,Catalog.«dan-h1835h»,Catalog.naphtali,Catalog.gad,Catalog.asher])
    (place : Talmud.Person → Catalog.Entry)
    (earlier : place Catalog.joseph = Catalog.egypt) :
    let family := travels Catalog.israel ++ [Catalog.joseph]
    place Catalog.joseph = Catalog.egypt ∧ Catalog.joseph ∉ travels Catalog.israel ∧ (travels Catalog.israel).length = sons.length ∧ family.length = 12 ∧ family.Nodup := by
  rw [roll]
  exact ⟨earlier,by decide,rfl,rfl,by decide⟩

/-! Exo.1.7 Exo.1.8 Exo.1.9 Exo.1.10 Exo.1.11 Exo.1.12 Exo.1.13 Exo.1.14 | egypt pharaoh-h6547i joseph israel pithom raamses | Did oppression reduce their number?
The new king of Egypt has no knowledge of Joseph. The building of Phithom and Ramesses is part of a policy meant to restrain the growth of Israel. An increase under that policy defeats its stated purpose. -/
theorem moreOppressed (king : Catalog.Entry → Talmud.Person)
    (royal : king Catalog.egypt = Catalog.«pharaoh-h6547i»)
    (knows : Talmud.Person → Talmud.Person → Prop)
    (newKing : ¬ knows Catalog.«pharaoh-h6547i» Catalog.joseph)
    (builds : Talmud.Person → List Catalog.Entry)
    (work : builds Catalog.israel = [Catalog.pithom,Catalog.raamses])
    (before after : Talmud.Person → Nat)
    (increase : before Catalog.israel < after Catalog.israel) :
    ¬ knows (king Catalog.egypt) Catalog.joseph ∧ (builds Catalog.israel).Nodup ∧ ¬ after Catalog.israel ≤ before Catalog.israel := by
  rw [royal,work]
  exact ⟨newKing,by decide,by omega⟩

/-! Exo.1.15 Exo.1.16 Exo.1.17 Exo.1.18 Exo.1.19 Exo.1.20 Exo.1.21 Exo.2.21 | egypt pharaoh-h6547i hebrews shiphrah puah-h6326 zipporah | Did the midwives obey the king?
In the list of Hebrew midwives Sephora is the woman paired with Phua. The same English spelling occurs later for Moses’ wife. Saving the boys breaches the order given to these two midwives. -/
theorem midwives (commands : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (reign : king Catalog.egypt = Catalog.«pharaoh-h6547i»)
    (called : commands Catalog.«pharaoh-h6547i» Catalog.hebrews = [Catalog.shiphrah,Catalog.«puah-h6326»])
    (saved obeyed : Prop)
    (order : obeyed → ¬ saved)
    (act : saved) :
    let pair := commands (king Catalog.egypt) Catalog.hebrews
    pair.Nodup ∧ Catalog.zipporah ∉ pair ∧ pair.length = 2 ∧ ¬ obeyed := by
  rw [reign,called]
  exact ⟨by decide,by decide,rfl,fun h => order h act⟩

/-! Exo.2.11 Exo.2.12 Exo.2.13 Exo.2.14 | moses egypt hebrews | Did Moses think himself unseen?
Moses looks around before striking the Egyptian. The next day one of two Hebrews invokes that act. The absence of a witness in his field of view does not imply that the act stays unknown. -/
theorem known (saw : Talmud.Person → Catalog.Entry → Prop)
    (heard : Catalog.Entry → Talmud.Person → Prop)
    (alone : ¬ saw Catalog.moses Catalog.egypt)
    (answer : heard Catalog.hebrews Catalog.moses) :
    ¬ (¬ saw Catalog.moses Catalog.egypt → ¬ heard Catalog.hebrews Catalog.moses) := by
  exact fun h => h alone answer

/-! Exo.2.15 Exo.2.21 Exo.2.22 Exo.18.2 Exo.18.3 Exo.18.4 | moses gershom eliezer zipporah pharaoh-h6547i | How many sons are named here?
Douay names Gersam and Eliezer at the birth notice. The Hebrew account here names only Gersam. Exodus 18 supplies both names and connects Eliezer with deliverance from the sword of the earlier Pharao. Compare the lists and their first entries. -/
theorem twoSons (douay hebrew reunion : Talmud.Person → List Talmud.Person)
    (a : douay Catalog.moses = [Catalog.gershom,Catalog.eliezer])
    (b : hebrew Catalog.moses = [Catalog.gershom])
    (c : reunion Catalog.zipporah = [Catalog.gershom,Catalog.eliezer])
    (deliverance : Talmud.Person → Talmud.Person)
    (story : deliverance Catalog.eliezer = Catalog.«pharaoh-h6547i») :
    douay Catalog.moses = reunion Catalog.zipporah ∧ (douay Catalog.moses).take 1 = hebrew Catalog.moses ∧ Catalog.eliezer ∉ hebrew Catalog.moses ∧
    (reunion Catalog.zipporah).getLast?.map deliverance = some Catalog.«pharaoh-h6547i» := by
  rw [a,b,c]
  exact ⟨rfl,rfl,by decide,congrArg some story⟩

/-! Exo.2.23 Exo.2.24 Exo.2.25 | egypt abraham isaac israel | Whose covenant is remembered?
After the king of Egypt dies the people cry out. The covenant recalled names Abraham, Isaac and Jacob. Jacob and Israel point to the same patriarch in this count. -/
theorem threeFathers (recalled : Catalog.Entry → List Talmud.Person)
    (list : recalled Catalog.egypt = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (name : String → Talmud.Person)
    (father : name "Jacob" = Catalog.israel) :
    (recalled Catalog.egypt).Nodup ∧ (recalled Catalog.egypt).length = 3 ∧ (recalled Catalog.egypt).getLast? = some (name "Jacob") := by
  rw [list,father]
  decide

/-! Exo.3.1 Exo.3.2 Exo.3.3 Exo.3.4 Exo.3.5 Exo.3.6 Exo.3.7 Exo.3.8 Exo.3.9 Exo.3.10 | moses jethro midian sinai pharaoh egypt | Where does Moses meet God?
Moses leads Jethro’s flock beyond the desert to Horeb, indexed with Sinai. In the call, the mountain where the commission is given differs from Egypt, the place to which he is sent, and from Jethro’s country of Madian. -/
theorem horeb (flock : Talmud.Person → Talmud.Person)
    (master : flock Catalog.moses = Catalog.jethro)
    (country : Talmud.Person → Catalog.Entry)
    (priest : country Catalog.jethro = Catalog.midian)
    (call : Talmud.Person → Catalog.Entry)
    (place : call Catalog.moses = Catalog.sinai)
    (sent : Talmud.Person → Talmud.Person × Catalog.Entry)
    (royal : sent Catalog.moses = (Catalog.pharaoh,Catalog.egypt)) :
    [country (flock Catalog.moses),call Catalog.moses,(sent Catalog.moses).2].Nodup ∧ (sent Catalog.moses).1 ≠ flock Catalog.moses := by
  rw [master,priest,place,royal]
  decide

-- The peoples of the land, as Exodus 3:17 lists them.
def peoples : List String := ["Chanaanite", "Hethite", "Amorrhite", "Pherezite", "Hevite", "Jebusite"]

/-! Exo.3.8 Exo.3.17 | canaan heth amorites perizzites hivites jebusites egypt | How many peoples hold the land?
The destination is described by the same six names on two occasions. Keep the Hethites under Heth, the ancestor used by the directory. The land from which the people come is outside this list. -/
theorem sixPeoples (list : List (Sum Talmud.Person Catalog.Entry))
    (order : list = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites]) :
    list.length = peoples.length ∧ list.length = 6 ∧ list.Nodup ∧ .inr Catalog.egypt ∉ list := by
  rw [order]
  decide

/-! Exo.2.24 Exo.3.6 Exo.3.11 Exo.3.12 Exo.3.13 Exo.3.14 Exo.3.15 Exo.3.16 Exo.4.5 | moses abraham isaac israel egypt | What name is Moses to give?
The answer to Moses’ question about the name repeats the three fathers at the bush. Compare the names in the message to the children of Israel with those in the account of the covenant. -/
theorem name (says : Talmud.Person → List Talmud.Person)
    (heard : says Catalog.moses = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (remembers : List Talmud.Person)
    (old : remembers = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (goes : Talmud.Person → Catalog.Entry)
    (mission : goes Catalog.moses = Catalog.egypt) :
    says Catalog.moses = remembers ∧ Catalog.moses ∉ remembers ∧ goes Catalog.moses = Catalog.egypt := by
  rw [heard,old]
  exact ⟨rfl,by decide,mission⟩

/-! Exo.3.10 Exo.3.11 Exo.3.18 Exo.3.19 Exo.3.20 Exo.3.21 Exo.3.22 | egypt pharaoh israel hebrews | When will the king let them go?
Israel’s elders are to accompany the request to the king of Egypt in the name of the God of the Hebrews. Taking a mighty hand as a necessary condition for release, the absence of that intervention rules out release under the premise. -/
theorem mightyHand (king : Catalog.Entry → Talmud.Person)
    (throne : king Catalog.egypt = Catalog.pharaoh)
    (lets : Talmud.Person → Talmud.Person → Prop)
    (hand : Catalog.Entry → Prop)
    (only : lets Catalog.pharaoh Catalog.israel → hand Catalog.hebrews) :
    ¬ hand Catalog.hebrews → ¬ lets (king Catalog.egypt) Catalog.israel := by
  rw [throne]
  exact fun no h => no (only h)

/-! Exo.4.1 Exo.4.2 Exo.4.3 Exo.4.4 Exo.4.5 Exo.4.6 Exo.4.7 Exo.4.8 Exo.4.9 | moses nile | Do the signs return to what they were?
The rod and hand are restored. The further sign takes water from the river onto dry land. Compare the two complete three-stage sequences with that last instruction, which ends with blood and gives no reverse step. -/
theorem signsReturn (signs : Talmud.Person → List (List String))
    (actions : signs Catalog.moses = [["rod","serpent","rod"],["hand","leprous","hand"],["water","blood"]])
    (draws : Talmud.Person → Catalog.Entry)
    (source : draws Catalog.moses = Catalog.nile) :
    draws Catalog.moses = Catalog.nile ∧ ((signs Catalog.moses).map (fun s => decide (s.head? = s.getLast?))) = [true,true,false] := by
  rw [actions]
  exact ⟨source,by decide⟩

/-! Exo.4.10 Exo.4.11 Exo.4.12 Exo.4.13 Exo.4.14 Exo.4.15 Exo.4.16 Exo.4.17 | moses aaron israel levi | Who speaks for Moses?
Aaron the Levite speaks to the people for Moses. There are two transitions from Moses to the audience. The appointed intermediary belongs to a separate generation from the ancestor Levi. -/
theorem mouth (speaks : Talmud.Person → Talmud.Person)
    (mouth : speaks Catalog.moses = Catalog.aaron)
    (audience : speaks Catalog.aaron = Catalog.israel)
    (line : Talmud.Person → Talmud.Person)
    (house : line Catalog.aaron = Catalog.levi) :
    speaks (speaks Catalog.moses) = Catalog.israel ∧ speaks Catalog.moses ≠ Catalog.israel ∧ line (speaks Catalog.moses) ≠ Catalog.aaron := by
  rw [mouth,audience,house]
  decide

/-! Exo.4.18 Exo.4.19 Exo.4.20 Exo.4.21 Exo.4.22 Exo.4.23 | moses midian egypt jethro pharaoh israel | Whose firstborn answers for whose?
Moses leaves Jethro in Madian and returns to Egypt. The message to Pharao calls Israel the firstborn and warns of a consequence for Pharao’s son. The two positions in the warning are distinct. -/
theorem firstborn (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (way : route Catalog.moses = (Catalog.midian,Catalog.egypt))
    (takesLeaveOf : Talmud.Person → Talmud.Person)
    (leave : takesLeaveOf Catalog.moses = Catalog.jethro)
    (addresses : Talmud.Person → Talmud.Person)
    (message : addresses Catalog.moses = Catalog.pharaoh)
    (called : Talmud.Person)
    (first : called = Catalog.israel) :
    (route Catalog.moses).1 ≠ (route Catalog.moses).2 ∧ addresses Catalog.moses ≠ takesLeaveOf Catalog.moses ∧ called ≠ addresses Catalog.moses := by
  rw [way,message,leave,first]
  decide

/-! Exo.4.24 Exo.4.25 Exo.4.26 | zipporah | Why was he let go?
Sephora takes the stone and circumcises her son. The following release comes after the act in the account. The argument compares order without choosing a referent for each pronoun. -/
theorem circumcision (cut : Talmud.Person → Nat)
    (taken released : Nat)
    (a : taken < cut Catalog.zipporah)
    (b : cut Catalog.zipporah < released) :
    taken < released ∧ 2 ≤ released - taken := by
  omega

/-! Exo.4.27 Exo.4.28 Exo.4.29 Exo.4.30 Exo.4.31 | moses aaron israel | Did the people believe?
Moses gives Aaron the words. Aaron speaks before Israel and the signs are performed. Belief and worship follow. Separate the relay of the words from the reported response. -/
theorem believed (speaks : Talmud.Person → Talmud.Person → Nat)
    (receive : Talmud.Person → Nat)
    (first : speaks Catalog.moses Catalog.aaron ≤ speaks Catalog.aaron Catalog.israel)
    (last : speaks Catalog.aaron Catalog.israel < receive Catalog.israel) :
    speaks Catalog.moses Catalog.aaron < receive Catalog.israel := by
  omega

/-! Exo.5.1 Exo.5.2 Exo.5.3 Exo.5.4 | israel moses aaron egypt pharaoh hebrews | Does Pharao know the Lord?
Moses and Aaron speak for Israel, invoking the God of the Hebrews. Pharao replies that he does not know the Lord and refuses release. The two parts are both in the reply. A rule joining them for all rulers would be a further premise. -/
theorem knowNot (speakers : Talmud.Person → List Talmud.Person)
    (party : speakers Catalog.israel = [Catalog.moses,Catalog.aaron])
    (king : Catalog.Entry → Talmud.Person)
    (office : king Catalog.egypt = Catalog.pharaoh)
    (acknowledgesGodOf releases : Talmud.Person → Catalog.Entry → Prop)
    (answer : ¬ acknowledgesGodOf Catalog.pharaoh Catalog.hebrews ∧ ¬ releases Catalog.pharaoh Catalog.hebrews) :
    (speakers Catalog.israel).Nodup ∧ ∃ p, king Catalog.egypt = p ∧ ¬ acknowledgesGodOf p Catalog.hebrews ∧ ¬ releases p Catalog.hebrews := by
  rw [party]
  exact ⟨by decide,_,office,answer⟩

/-! Exo.5.5 Exo.5.6 Exo.5.7 Exo.5.8 Exo.5.9 Exo.5.10 Exo.5.11 Exo.5.12 Exo.5.13 Exo.5.14 | pharaoh israel egypt | Is the task of bricks diminished without straw?
Pharao retains Israel’s quota but stops providing straw. Even with the same brick count, positive additional work to gather straw throughout Egypt raises the total burden in a common unit of labor. -/
theorem noStraw (quota : Talmud.Person → Talmud.Person → Nat)
    (old gathering : Nat)
    (work : gathering > 0)
    (unchanged : quota Catalog.pharaoh Catalog.israel = old)
    (whereGathered : Talmud.Person → Catalog.Entry)
    (country : whereGathered Catalog.israel = Catalog.egypt) :
    whereGathered Catalog.israel = Catalog.egypt ∧ old < quota Catalog.pharaoh Catalog.israel + gathering := by
  exact ⟨country,by omega⟩

/-! Exo.5.15 Exo.5.16 Exo.5.17 Exo.5.18 Exo.5.19 Exo.5.20 Exo.5.21 | israel pharaoh moses aaron | Whom do the officers blame?
The officers of Israel first appeal to Pharao. After he insists on the quota they reproach Moses and Aaron. The addressee of the first appeal is outside the pair they blame. -/
theorem blame (appeal : Talmud.Person → Talmud.Person)
    (blame : Talmud.Person → List Talmud.Person)
    (first : appeal Catalog.israel = Catalog.pharaoh)
    (later : blame Catalog.israel = [Catalog.moses,Catalog.aaron]) :
    appeal Catalog.israel ∉ blame Catalog.israel ∧ (blame Catalog.israel).Nodup ∧ (blame Catalog.israel).length = 2 := by
  rw [first,later]
  decide

/-! Exo.5.22 Exo.5.23 Exo.6.1 Exo.6.2 Exo.6.3 Exo.6.4 Exo.6.5 Exo.6.6 Exo.6.7 Exo.6.8 Exo.6.9 | moses pharaoh israel egypt canaan abraham isaac | What does the Lord promise in answer?
Moses complains about the effect of speaking to Pharao. The reply promises to bring out, deliver, redeem and take Israel as a people, then to bring them to the land promised to Abraham, Isaac and Jacob. Compare the two ends of the movement. -/
theorem promises (speaks : Talmud.Person → Talmud.Person)
    (complaint : speaks Catalog.moses = Catalog.pharaoh)
    (path : Talmud.Person → List Catalog.Entry)
    (way : path Catalog.israel = [Catalog.egypt,Catalog.canaan])
    (heirs : Catalog.Entry → List Talmud.Person)
    (word : heirs Catalog.canaan = [Catalog.abraham,Catalog.isaac,Catalog.israel]) :
    (path Catalog.israel).head? ≠ (path Catalog.israel).getLast? ∧ Catalog.israel ∈ heirs Catalog.canaan ∧ speaks Catalog.moses ∉ heirs Catalog.canaan := by
  rw [complaint,way,word]
  decide

/-! Exo.6.10 Exo.6.11 Exo.6.12 Exo.6.13 Exo.6.26 Exo.6.27 Exo.6.28 Exo.6.29 Exo.6.30 | moses pharaoh aaron israel egypt | Does Moses give the same objection twice?
The objection about uncircumcised lips is made both before and after the genealogy. The first argument points to Israel’s failure to listen. The second asks again about Pharao. The intervening names locate the same Moses and Aaron in both orders. -/
theorem twice (says : Talmud.Person → Nat → Talmud.Person × String)
    (first : says Catalog.moses 12 = (Catalog.pharaoh,"uncircumcised lips"))
    (last : says Catalog.moses 30 = (Catalog.pharaoh,"uncircumcised lips"))
    (pair : Nat → List Talmud.Person)
    (a : pair 26 = [Catalog.aaron,Catalog.moses])
    (b : pair 27 = [Catalog.moses,Catalog.aaron])
    (exitFrom : Talmud.Person → Catalog.Entry)
    (task : exitFrom Catalog.israel = Catalog.egypt) :
    says Catalog.moses 12 = says Catalog.moses 30 ∧ pair 26 = (pair 27).reverse ∧ pair 26 ≠ pair 27 ∧ exitFrom Catalog.israel = Catalog.egypt := by
  rw [first,last,a,b]
  exact ⟨rfl,rfl,by decide,task⟩

-- The heads of the first three tribes in Exodus 6:14–16.
def reubenSons : List String := ["Henoch", "Phallu", "Hesron", "Charmi"]
def simeonSons : List String := ["Jamuel", "Jamin", "Ahod", "Jachin", "Soar", "Saul"]
def leviSons : List String := ["Gerson", "Caath", "Merari"]

/-! Exo.6.14 Exo.6.15 Exo.6.16 | israel reuben simeon levi hanoch pallu hezron-h2696g carmi jemuel jamin ohad jachin zerah-h2226l shaul-h7586h gershon kohath merari canaanite-woman | Why does the genealogy stop at Levi?
The register begins with Israel’s first three sons and reaches Levi, whose descendants include Moses and Aaron. Count the three initial groups of sons. The mother of Saul is mentioned separately from Simeon’s six sons. -/
theorem genealogy (first : Talmud.Person → List Talmud.Person)
    (heads : first Catalog.israel = [Catalog.reuben,Catalog.simeon,Catalog.levi])
    (r : first Catalog.reuben = [Catalog.hanoch,Catalog.pallu,Catalog.«hezron-h2696g»,Catalog.carmi])
    (s : first Catalog.simeon = [Catalog.jemuel,Catalog.jamin,Catalog.ohad,Catalog.jachin,Catalog.«zerah-h2226l»,Catalog.«shaul-h7586h»])
    (l : first Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (mother : Talmud.Person → Talmud.Person)
    (last : mother Catalog.«shaul-h7586h» = Catalog.«canaanite-woman») :
    ((first Catalog.israel).map first).map List.length = [4,6,3] ∧ (first Catalog.simeon).getLast?.map mother = some Catalog.«canaanite-woman» ∧
    [reubenSons.length,simeonSons.length,leviSons.length] = [4,6,3] ∧ Catalog.levi ∈ first Catalog.israel := by
  rw [heads,s]
  refine ⟨?_,congrArg some last,by decide,by decide⟩
  simp [r,s,l]

/-! Exo.6.16 Exo.6.18 Exo.6.20 | levi kohath amram aaron jochebed moses | How long did Levi, Caath and Amram live?
Levi and Amram each live 137 years, four more than Caath. The sum of these durations is 407, which need not be an elapsed chronology because the generations overlap. Amram and Jochabed are named as parents of the two brothers. -/
theorem threeLives (life : Talmud.Person → Nat)
    (l : life Catalog.levi = 137)
    (k : life Catalog.kohath = 133)
    (a : life Catalog.amram = 137)
    (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (one : parents Catalog.aaron = (Catalog.amram,Catalog.jochebed))
    (two : parents Catalog.moses = (Catalog.amram,Catalog.jochebed)) :
    parents Catalog.aaron = parents Catalog.moses ∧ life Catalog.levi = life Catalog.amram ∧ life Catalog.levi - life Catalog.kohath = 4 ∧
    life Catalog.levi + life Catalog.kohath + life Catalog.amram = 407 := by
  rw [l,k,a,one,two]
  decide

/-! Exo.6.17 Exo.6.18 Exo.6.19 Exo.6.21 Exo.6.22 Exo.6.24 | levi gershon kohath merari libni shimei-h8096g amram izhar hebron-h2275b uzziel mahli mushi korah nepheg-h5298g zichri-h2147g mishael-h4332g elizaphan sithri assir-h0617g elkanah-h0511g ebiasaph | How many grandsons of Levi are named?
The sons of Gerson, Caath and Merari form three groups of two, four and two. The sons of Isaar and Oziel are a generation farther on. The sons listed under Core are farther still, so they do not enter the first eight. -/
theorem grandsons (line : Talmud.Person → List Talmud.Person)
    (heads : line Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (a : line Catalog.gershon = [Catalog.libni,Catalog.«shimei-h8096g»])
    (b : line Catalog.kohath = [Catalog.amram,Catalog.izhar,Catalog.«hebron-h2275b»,Catalog.uzziel])
    (c : line Catalog.merari = [Catalog.mahli,Catalog.mushi])
    (d : line Catalog.izhar = [Catalog.korah,Catalog.«nepheg-h5298g»,Catalog.«zichri-h2147g»])
    (e : line Catalog.uzziel = [Catalog.«mishael-h4332g»,Catalog.elizaphan,Catalog.sithri])
    (f : line Catalog.korah = [Catalog.«assir-h0617g»,Catalog.«elkanah-h0511g»,Catalog.ebiasaph]) :
    let eight := ((line Catalog.levi).map line).flatten
    eight.Nodup ∧ eight.length = 8 ∧ Catalog.izhar ∈ eight ∧ Catalog.uzziel ∈ eight ∧
    Catalog.korah ∈ line Catalog.izhar ∧ Catalog.korah ∉ eight ∧ (line Catalog.uzziel).length = 3 ∧ (line Catalog.korah).length = 3 := by
  simp only [heads,List.map,a,b,c,d,e,f]
  decide

/-! Exo.6.23 Exo.6.25 | elisheba amminadab nahshon aaron nadab abihu eleazar ithamar phinehas daughter-of-putiel putiel levi | How many generations from Aaron to Phinees?
Elizabeth is a daughter of Aminadab and sister of Nahason. Among her four sons with Aaron, Eleazar and a daughter of Phutiel have Phinees. Trace the two sides of the family separately. -/
theorem toPhinees (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.elisheba = Catalog.amminadab)
    (two : father Catalog.nahshon = Catalog.amminadab)
    (sons : Talmud.Person → Talmud.Person → List Talmud.Person)
    (four : sons Catalog.aaron Catalog.elisheba = [Catalog.nadab,Catalog.abihu,Catalog.eleazar,Catalog.ithamar])
    (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (child : parents Catalog.phinehas = (Catalog.eleazar,Catalog.«daughter-of-putiel»))
    (line : father Catalog.«daughter-of-putiel» = Catalog.putiel)
    (ancestor : Talmud.Person → Talmud.Person)
    (tribe : ancestor Catalog.aaron = Catalog.levi) :
    father Catalog.elisheba = father Catalog.nahshon ∧ Catalog.elisheba ≠ Catalog.nahshon ∧ (sons Catalog.aaron Catalog.elisheba).length = 4 ∧
    (parents Catalog.phinehas).1 ∈ sons Catalog.aaron Catalog.elisheba ∧ father (parents Catalog.phinehas).2 = Catalog.putiel ∧ ancestor Catalog.aaron = Catalog.levi := by
  rw [one,two,four,child]
  exact ⟨rfl,by decide,rfl,by decide,line,tribe⟩

/-! Exo.7.1 Exo.7.2 Exo.7.3 Exo.7.4 Exo.7.5 Exo.7.6 Exo.7.7 | moses pharaoh aaron israel egypt | How old were Moses and Aaron?
Moses is eighty and Aaron eighty-three when they speak to Pharao. The command to bring Israel out of Egypt gives the setting for the comparison. The order of the speakers in the passage does not follow their ages. -/
theorem ages (age : Talmud.Person → Talmud.Person → Nat)
    (a : age Catalog.moses Catalog.pharaoh = 80)
    (b : age Catalog.aaron Catalog.pharaoh = 83)
    (leave : Talmud.Person → Catalog.Entry)
    (task : leave Catalog.israel = Catalog.egypt) :
    leave Catalog.israel = Catalog.egypt ∧ age Catalog.moses Catalog.pharaoh < age Catalog.aaron Catalog.pharaoh ∧ age Catalog.aaron Catalog.pharaoh - age Catalog.moses Catalog.pharaoh = 3 := by
  rw [a,b]
  exact ⟨task,by decide,rfl⟩

/-! Exo.7.8 Exo.7.9 Exo.7.10 Exo.7.11 Exo.7.12 Exo.7.13 Exo.7.14 | egypt aaron moses pharaoh | Did the magicians’ copy change Pharao?
Aaron’s rod swallows the rods of the wise men of Egypt. The imitation of the sign and the swallowing of the rods precede Pharao’s refusal. The episode is a counterexample to a rule that a sign always wins assent. -/
theorem copied (imitates : Catalog.Entry → Talmud.Person → Prop)
    (act : imitates Catalog.egypt Catalog.aaron)
    (sign : Talmud.Person → Talmud.Person → Prop)
    (witness : sign Catalog.moses Catalog.pharaoh)
    (hears : Talmud.Person → Prop)
    (refusal : ¬ hears Catalog.pharaoh) :
    imitates Catalog.egypt Catalog.aaron ∧ ¬ ∀ p q, sign p q → hears q := by
  exact ⟨act,fun all => refusal (all _ _ witness)⟩

end Bible.ExodusBondage

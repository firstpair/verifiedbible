import Bible.Catalog

namespace Bible.GenesisJoseph

-- A dream and its interpretation: how many things it shows and how many days or years they stand for.
structure Dream where
  dreamer : String
  things : Nat
  span : Nat
  good : Bool
  deriving DecidableEq

def dreams : List Dream :=
  [⟨"butler", 3, 3, true⟩, ⟨"baker", 3, 3, false⟩, ⟨"Pharao: kine", 7, 7, true⟩, ⟨"Pharao: lean kine", 7, 7, false⟩,
   ⟨"Pharao: ears", 7, 7, true⟩, ⟨"Pharao: thin ears", 7, 7, false⟩]

/-! Gen.37.1 Gen.37.2 Gen.37.3 Gen.37.4 | israel canaan joseph bilhah zilpah | Why did the brothers hate Joseph?
Israel lives in Chanaan. Joseph tends the flock with the sons of Bala and Zelpha. Restrict the comparison of affection to the sons. If Joseph is preferred to every other son, no other son can attain his level in that ordering. -/
theorem aboveAll (dwells : Talmud.Person → Catalog.Entry)
    (home : dwells Catalog.israel = Catalog.canaan)
    (withSonsOf : Talmud.Person → List Talmud.Person)
    (flock : withSonsOf Catalog.joseph = [Catalog.bilhah,Catalog.zilpah])
    (son : Talmud.Person → Prop)
    (love : Talmud.Person → Talmud.Person → Nat)
    (more : ∀ p, son p → p ≠ Catalog.joseph → love Catalog.israel p < love Catalog.israel Catalog.joseph) :
    dwells Catalog.israel = Catalog.canaan ∧ (withSonsOf Catalog.joseph).Nodup ∧ ∀ p, son p → love Catalog.israel Catalog.joseph ≤ love Catalog.israel p → p = Catalog.joseph := by
  rw [flock]
  exact ⟨home,by decide,fun p h ge => Classical.byContradiction (fun ne => Nat.not_lt_of_ge ge (more p h ne))⟩

/-! Gen.35.22 Gen.35.23 Gen.35.24 Gen.35.25 Gen.35.26 Gen.37.5 Gen.37.6 Gen.37.7 Gen.37.8 Gen.37.9 Gen.37.10 | reuben simeon levi judah issachar zebulun joseph benjamin dan-h1835h naphtali gad asher | What did the two dreams show?
Joseph tells of the sheaves and then of the sun, moon and eleven stars. Read the stars as the brothers in the father’s question. Removing Joseph from the list of twelve leaves eleven, distinct from counting all thirteen heavenly bodies. -/
theorem elevenStars (sons : List Talmud.Person)
    (list : sons = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun,Catalog.joseph,Catalog.benjamin,Catalog.«dan-h1835h»,Catalog.naphtali,Catalog.gad,Catalog.asher]) :
    sons.Nodup ∧ (sons.erase Catalog.joseph).length = 11 ∧ 1 + 1 + (sons.erase Catalog.joseph).length = 13 := by
  rw [list]
  decide

/-! Gen.37.11 Gen.37.12 Gen.37.13 Gen.37.14 Gen.37.15 Gen.37.16 Gen.37.17 | israel joseph shechem hebron-valley dothan | Where were the brothers found?
Israel sends Joseph from the valley of Hebron to Sichem. The first destination differs from the place where he actually finds the brothers. The man’s directions account for the last leg. -/
theorem dothain (sent : Talmud.Person → Talmud.Person → Catalog.Entry)
    (way : Talmud.Person → List Catalog.Entry)
    (order : sent Catalog.israel Catalog.joseph = Catalog.shechem)
    (route : way Catalog.joseph = [Catalog.«hebron-valley»,Catalog.shechem,Catalog.dothan]) :
    sent Catalog.israel Catalog.joseph ∈ way Catalog.joseph ∧ (way Catalog.joseph).getLast? = some Catalog.dothan ∧ (way Catalog.joseph).getLast? ≠ some (sent Catalog.israel Catalog.joseph) := by
  rw [order,route]
  decide

/-! Gen.37.18 Gen.37.19 Gen.37.20 Gen.37.21 Gen.37.22 Gen.37.23 Gen.37.24 | reuben joseph | What did the brothers plan?
The brothers plot to kill the dreamer. Ruben proposes casting Joseph into the pit to rescue him later. If completion of that rescue requires him to remain alive, the rescue and the killing cannot both succeed. -/
theorem dreamer (rescue : Talmud.Person → Talmud.Person → Prop)
    (killed : Talmud.Person → Prop)
    (requires : rescue Catalog.reuben Catalog.joseph → ¬ killed Catalog.joseph) :
    ¬ (killed Catalog.joseph ∧ rescue Catalog.reuben Catalog.joseph) := by
  exact fun h => requires h.2 h.1

/-! Gen.37.25 Gen.37.26 Gen.37.27 Gen.37.28 | ishmael gilead egypt judah joseph midian | For how much was Joseph sold?
The caravan comes from Galaad heading for Egypt. Juda urges a sale. The notice names Madianite merchants and Ismaelites, and gives a price of twenty pieces of silver. An equal division among ten would give two each. The text supplies no such division. -/
theorem twentyPieces (caravan : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (travel : caravan Catalog.ishmael = (Catalog.gilead,Catalog.egypt))
    (sale : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (price : sale Catalog.judah Catalog.joseph Catalog.midian = 20)
    (share : Nat) :
    (caravan Catalog.ishmael).1 ≠ (caravan Catalog.ishmael).2 ∧ (10 * share = sale Catalog.judah Catalog.joseph Catalog.midian ↔ share = 2) := by
  rw [travel,price]
  exact ⟨by decide,by omega⟩

/-! Gen.37.29 Gen.37.30 Gen.37.31 Gen.37.32 Gen.37.33 Gen.37.34 Gen.37.35 Gen.37.36 Gen.39.1 | reuben joseph israel | What did Ruben find?
Ruben finds Joseph gone. Israel later recognizes the bloody garment and infers death by a beast. Absence from the pit and a recognized coat by themselves leave a case in which Joseph lives, as the Egyptian narrative goes on to show. -/
theorem emptyPit (missing coat : Talmud.Person → Talmud.Person → Prop)
    (absent : missing Catalog.reuben Catalog.joseph)
    (known : coat Catalog.israel Catalog.joseph)
    (alive : Talmud.Person → Prop)
    (later : alive Catalog.joseph) :
    ¬ ∀ p, missing Catalog.reuben p → coat Catalog.israel p → ¬ alive p := by
  exact fun all => all _ absent known later

/-! Gen.37.28 Gen.37.36 Gen.39.1 | joseph potiphar midian ishmael pharaoh-h6547h egypt | Who bought Joseph in Egypt?
Genesis 37 names Madianites as sellers in Egypt. The next notice at the start of chapter 39 names Ismaelites. The buyer, an officer of Pharao, is the same in both accounts. The pair of notices alone does not determine how many intermediate sales occurred. -/
theorem soldTwice (buyer : Nat → Talmud.Person → Talmud.Person)
    (seller : Nat → Sum Talmud.Person Catalog.Entry)
    (one : buyer 37 Catalog.joseph = Catalog.potiphar)
    (two : buyer 39 Catalog.joseph = Catalog.potiphar)
    (a : seller 37 = .inr Catalog.midian)
    (b : seller 39 = .inl Catalog.ishmael)
    (office : Talmud.Person → Talmud.Person × Catalog.Entry)
    (rank : office Catalog.potiphar = (Catalog.«pharaoh-h6547h»,Catalog.egypt)) :
    buyer 37 Catalog.joseph = buyer 39 Catalog.joseph ∧ seller 37 ≠ seller 39 ∧ office (buyer 39 Catalog.joseph) = (Catalog.«pharaoh-h6547h»,Catalog.egypt) := by
  rw [one,two,a,b]
  exact ⟨rfl,by decide,rank⟩

/-! Gen.38.1 Gen.38.2 Gen.38.3 Gen.38.4 Gen.38.5 Gen.38.6 Gen.38.7 Gen.38.8 Gen.38.9 Gen.38.10 | judah hirah adullam bath-shua shua canaan er onan shelah-h7956 tamar-h8559g achzib | Why was Onan to take Thamar?
Juda visits his friend of Odollam and takes the daughter of Sue, a Chanaanite. Her three sons are given in birth order. The duty stated for Onan concerns the first son Her and his widow Thamar. The Hebrew place name at Sela’s birth is carried in the index. -/
theorem raiseSeed (visits : Talmud.Person → Talmud.Person × Catalog.Entry)
    (friend : visits Catalog.judah = (Catalog.hirah,Catalog.adullam))
    (family : Talmud.Person → Talmud.Person × Catalog.Entry)
    (origin : family Catalog.«bath-shua» = (Catalog.shua,Catalog.canaan))
    (sons : Talmud.Person → List Talmud.Person)
    (list : sons Catalog.«bath-shua» = [Catalog.er,Catalog.onan,Catalog.«shelah-h7956»])
    (widow : Talmud.Person → Talmud.Person)
    (wife : widow Catalog.er = Catalog.«tamar-h8559g»)
    (place : Talmud.Person → Catalog.Entry)
    (third : place Catalog.«shelah-h7956» = Catalog.achzib) :
    (visits Catalog.judah).2 ≠ (family Catalog.«bath-shua»).2 ∧ (sons Catalog.«bath-shua»)[1]? = some Catalog.onan ∧
    ((sons Catalog.«bath-shua»).head?).map widow = some Catalog.«tamar-h8559g» ∧ ((sons Catalog.«bath-shua»).getLast?).map place = some Catalog.achzib := by
  rw [friend,origin,list]
  exact ⟨by decide,rfl,congrArg some wife,congrArg some third⟩

/-! Gen.38.11 Gen.38.12 Gen.38.13 Gen.38.14 | shelah-h7956 tamar-h8559g judah enaim timnah hirah adullam shua | Why was Thamar sent home?
Thamar is told to wait for Sela to grow up. The condition is met but the marriage has not followed. The journey of Juda and his friend to Thamnas brings her to the road identified by the Enaim entry. -/
theorem notGiven (grown : Talmud.Person → Prop)
    (married : Talmud.Person → Talmud.Person → Prop)
    (now : grown Catalog.«shelah-h7956»)
    (delay : ¬ married Catalog.«tamar-h8559g» Catalog.«shelah-h7956»)
    (road : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (trip : road Catalog.judah = (Catalog.enaim,Catalog.timnah))
    (companion : Talmud.Person → Talmud.Person × Catalog.Entry)
    (friend : companion Catalog.judah = (Catalog.hirah,Catalog.adullam))
    (fatherOfLateWife : Talmud.Person → Talmud.Person)
    (family : fatherOfLateWife Catalog.judah = Catalog.shua) :
    ¬ (grown Catalog.«shelah-h7956» → married Catalog.«tamar-h8559g» Catalog.«shelah-h7956») ∧
    (road Catalog.judah).2 ≠ (companion Catalog.judah).2 ∧ fatherOfLateWife Catalog.judah ≠ (companion Catalog.judah).1 := by
  rw [trip,friend,family]
  exact ⟨fun h => delay (h now),by decide,by decide⟩

/-! Gen.38.15 Gen.38.16 Gen.38.17 Gen.38.18 Gen.38.25 Gen.38.26 | judah tamar-h8559g | What pledge did Juda give?
Juda leaves a ring, bracelet and staff. When Thamar sends these objects back for identification they form a three-part pledge. A proper subset of two of the objects would leave one token unaccounted for. -/
theorem threeTokens (pledge : Talmud.Person → Talmud.Person → List String)
    (gift : pledge Catalog.judah Catalog.«tamar-h8559g» = ["ring","bracelet","staff"]) :
    let items := pledge Catalog.judah Catalog.«tamar-h8559g»
    items.length = 3 ∧ items.Nodup ∧ items.drop 2 = ["staff"] ∧ "staff" ∉ items.take 2 := by
  rw [gift]
  decide

/-! Gen.38.19 Gen.38.20 Gen.38.21 Gen.38.22 Gen.38.23 | judah adullam enaim | Was the pledge redeemed?
Juda sends the promised kid through his friend from Odollam. A failed search leaves the pledge unredeemed. The attempt is distinct from taking the objects back. -/
theorem unredeemed (sendsThroughManOf : Talmud.Person → Catalog.Entry → Prop)
    (order : sendsThroughManOf Catalog.judah Catalog.adullam)
    (found : Catalog.Entry → Prop)
    (missing : ¬ found Catalog.enaim)
    (recovered : Talmud.Person → Prop)
    (needed : recovered Catalog.judah → found Catalog.enaim) :
    sendsThroughManOf Catalog.judah Catalog.adullam ∧ ¬ recovered Catalog.judah := by
  exact ⟨order,fun h => missing (needed h)⟩

/-! Gen.38.24 Gen.38.25 Gen.38.26 Gen.38.27 Gen.38.28 Gen.38.29 Gen.38.30 | judah shelah-h7956 tamar-h8559g zerah perez | Who came out first?
Juda acknowledges that Sela was withheld from Thamar. At the twins’ birth Zara’s hand appears and is marked first, while Phares is the first child delivered. Order of marking and order of delivery answer different questions. -/
theorem pharesFirst (withheld : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (admission : withheld Catalog.judah Catalog.«shelah-h7956» Catalog.«tamar-h8559g»)
    (marked : Talmud.Person → Talmud.Person)
    (first : marked Catalog.«tamar-h8559g» = Catalog.zerah)
    (born : Talmud.Person → List Talmud.Person)
    (delivery : born Catalog.«tamar-h8559g» = [Catalog.perez,Catalog.zerah]) :
    withheld Catalog.judah Catalog.«shelah-h7956» Catalog.«tamar-h8559g» ∧ (born Catalog.«tamar-h8559g»).head? ≠ some (marked Catalog.«tamar-h8559g») ∧ (born Catalog.«tamar-h8559g»).getLast? = some (marked Catalog.«tamar-h8559g») := by
  rw [first,delivery]
  exact ⟨admission,by decide,rfl⟩

/-! Gen.39.1 Gen.39.2 Gen.39.3 Gen.39.4 Gen.39.5 Gen.39.6 | joseph egypt potiphar | Why did Putiphar trust Joseph?
In Egypt Putiphar sees that Joseph’s work prospers and places his household in Joseph’s hands. An exception for what the master eats limits how the phrase about everything can be used. -/
theorem allInHisHand (works : Talmud.Person → Catalog.Entry)
    (there : works Catalog.joseph = Catalog.egypt)
    (property : Talmud.Person → List String)
    (oversees : Talmud.Person → String → Prop)
    (rule : ∀ x ∈ property Catalog.potiphar, x ≠ "bread" → oversees Catalog.joseph x) :
    works Catalog.joseph = Catalog.egypt ∧ ∀ x ∈ property Catalog.potiphar, ¬ oversees Catalog.joseph x → x = "bread" := by
  exact ⟨there,fun x hx hn => Classical.byContradiction (fun ne => hn (rule x hx ne))⟩

/-! Gen.39.7 Gen.39.8 Gen.39.9 Gen.39.10 Gen.39.11 Gen.39.12 Gen.39.13 Gen.39.14 Gen.39.15 | joseph hebrews | What did the garment prove?
Joseph leaves his garment as he flees. The same possession of the garment fits the account of his refusal and the accusation against the Hebrew servant. A garment left behind by flight provides a counterexample to the inference from possession alone. -/
theorem garment (group : Talmud.Person → Catalog.Entry)
    (called : group Catalog.joseph = Catalog.hebrews)
    (flees leaves doesWrong : Talmud.Person → Prop)
    (act : flees Catalog.joseph)
    (coat : flees Catalog.joseph → leaves Catalog.joseph)
    (refusal : ¬ doesWrong Catalog.joseph) :
    ∃ p, group p = Catalog.hebrews ∧ leaves p ∧ ¬ doesWrong p := by
  exact ⟨_,called,coat act,refusal⟩

/-! Gen.39.16 Gen.39.17 Gen.39.18 Gen.39.19 Gen.39.20 Gen.40.1 Gen.40.2 Gen.40.3 | joseph hebrews pharaoh-h6547h | Where was Joseph put?
The accusation concerns the Hebrew servant. Joseph is confined where the king’s prisoners are kept. The identification concerns the place where the prisoners are confined. It does not make the prisoner the king. -/
theorem kingsPrison (prison : Talmud.Person → Nat)
    (royal : Talmud.Person → Nat)
    (group : Talmud.Person → Catalog.Entry)
    (accused : group Catalog.joseph = Catalog.hebrews)
    (locked : prison Catalog.joseph = royal Catalog.«pharaoh-h6547h») :
    group Catalog.joseph = Catalog.hebrews ∧ ∃ p, prison p = royal Catalog.«pharaoh-h6547h» ∧ p ≠ Catalog.«pharaoh-h6547h» := by
  exact ⟨accused,_,locked,by decide⟩

/-! Gen.39.1 Gen.39.2 Gen.39.3 Gen.39.4 Gen.39.5 Gen.39.6 Gen.39.21 Gen.39.22 Gen.39.23 Gen.40.1 Gen.40.2 Gen.40.3 Gen.40.4 | potiphar joseph pharaoh-h6547h | Who kept the prison?
In both Putiphar’s house and the prison, responsibility passes to Joseph. The appointments identify a single steward in two settings. Equality of the steward does not identify the institutions. -/
theorem setOverTwice (over : Talmud.Person → String → Talmud.Person)
    (first : over Catalog.potiphar "house" = Catalog.joseph)
    (next : over Catalog.«pharaoh-h6547h» "prison" = Catalog.joseph) :
    over Catalog.potiphar "house" = over Catalog.«pharaoh-h6547h» "prison" ∧ ("house" : String) ≠ "prison" := by
  rw [first,next]
  decide

/-! Gen.40.1 Gen.40.2 Gen.40.3 Gen.40.4 Gen.40.5 Gen.40.6 Gen.40.7 Gen.40.8 | egypt pharaoh-h6547h joseph | Whose dreams came in prison?
Two officers of Pharao in Egypt each have a dream in the same night. Joseph asks why both look sad. Their roles and the outcomes differ, while the interpreted interval agrees. -/
theorem oneNight (king : Catalog.Entry → Talmud.Person)
    (crown : king Catalog.egypt = Catalog.«pharaoh-h6547h»)
    (hears : Talmud.Person → Talmud.Person → List Dream)
    (pair : hears Catalog.joseph Catalog.«pharaoh-h6547h» = dreams.take 2) :
    (hears Catalog.joseph (king Catalog.egypt)).map Dream.dreamer = ["butler","baker"] ∧
    (hears Catalog.joseph (king Catalog.egypt)).map Dream.span = [3,3] ∧ (hears Catalog.joseph (king Catalog.egypt)).map Dream.good = [true,false] := by
  rw [crown,pair]
  decide

/-! Gen.40.9 Gen.40.10 Gen.40.11 Gen.40.12 Gen.40.13 Gen.40.14 Gen.40.15 | joseph pharaoh-h6547h hebrews | What did the three branches mean?
The three branches represent three days before restoration to the cup. Joseph, who describes being taken from the land of the Hebrews, asks to be mentioned to Pharao. The interval concerns the butler’s restoration, leaving the time of that request’s fulfillment open. -/
theorem threeBranches (asks : Talmud.Person → Talmud.Person → Prop)
    (request : asks Catalog.joseph Catalog.«pharaoh-h6547h»)
    (origin : Talmud.Person → Catalog.Entry)
    (land : origin Catalog.joseph = Catalog.hebrews) :
    origin Catalog.joseph = Catalog.hebrews ∧ asks Catalog.joseph Catalog.«pharaoh-h6547h» ∧ dreams.head?.map (fun d => (d.things,d.span,d.good)) = some (3,3,true) := by
  exact ⟨land,request,by decide⟩

/-! Gen.40.16 Gen.40.17 Gen.40.18 Gen.40.19 | joseph pharaoh-h6547h | What did the three baskets mean?
Joseph also reads the baker’s three baskets as days to Pharao’s decision. The same number in the two interpretations cannot determine the two different outcomes. -/
theorem threeBaskets (explains : Talmud.Person → Talmud.Person → List Dream)
    (pair : explains Catalog.joseph Catalog.«pharaoh-h6547h» = dreams.take 2) :
    let rows := explains Catalog.joseph Catalog.«pharaoh-h6547h»
    rows.map Dream.things = [3,3] ∧ rows.map Dream.span = [3,3] ∧ rows.map Dream.good = [true,false] ∧
    ¬ ∃ f : Nat → Bool, (rows.map Dream.span).map f = rows.map Dream.good := by
  rw [pair]
  refine ⟨by decide,by decide,by decide,?_⟩
  change ¬ ∃ f : Nat → Bool, [f 3,f 3] = [true,false]
  simp

/-! Gen.40.20 Gen.40.21 Gen.40.22 Gen.40.23 | pharaoh-h6547h joseph | Was the interpretation fulfilled?
On his birthday Pharao restores the butler and executes the baker. Compare the two entries with the outcomes in that order. The butler’s forgetting Joseph is a separate event. -/
theorem everyDreamCounts (result : Talmud.Person → List Bool)
    (events : result Catalog.«pharaoh-h6547h» = [true,false])
    (remembered : Talmud.Person → Prop)
    (forgot : ¬ remembered Catalog.joseph) :
    result Catalog.«pharaoh-h6547h» = (dreams.take 2).map Dream.good ∧ dreams.all (fun d => d.things = d.span) = true ∧ ¬ remembered Catalog.joseph := by
  rw [events]
  exact ⟨by decide,by decide,forgot⟩

/-! Gen.41.1 Gen.41.2 Gen.41.3 Gen.41.4 Gen.41.5 Gen.41.6 Gen.41.7 Gen.41.8 Gen.41.17 Gen.41.18 Gen.41.19 Gen.41.20 Gen.41.21 | pharaoh-h6547h egypt nile | Could the wise men interpret?
The first dream begins at the river of Egypt. Pharao sees seven well-fed cattle followed by seven lean ones. The second pair of groups consists of ears of corn. The trouble of the interpreters at court is consistent with having already counted all the objects. -/
theorem sevenAndSeven (scene : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (river : scene Catalog.«pharaoh-h6547h» = (Catalog.egypt,Catalog.nile))
    (offered : Talmud.Person → List Dream)
    (report : offered Catalog.«pharaoh-h6547h» = dreams.drop 2)
    (explained : Catalog.Entry → Prop)
    (failure : ¬ explained Catalog.egypt) :
    (scene Catalog.«pharaoh-h6547h»).2 = Catalog.nile ∧ (offered Catalog.«pharaoh-h6547h»).map Dream.things = [7,7,7,7] ∧ ¬ explained Catalog.egypt := by
  rw [river,report]
  exact ⟨rfl,by decide,failure⟩

/-! Gen.40.20 Gen.40.21 Gen.40.22 Gen.40.23 Gen.41.1 Gen.41.9 Gen.41.10 Gen.41.11 Gen.41.12 Gen.41.13 Gen.41.14 Gen.41.15 Gen.41.16 | pharaoh-h6547h joseph hebrews | How long was Joseph forgotten?
The butler recalls the young Hebrew when Pharao seeks an interpreter. Two full years have passed since the prison episode. The three days in the butler’s dream precede this interval. No length of a calendar year in days is required. -/
theorem twoYears (dreamYear : Talmud.Person → Nat)
    (release : Nat)
    (gap : dreamYear Catalog.«pharaoh-h6547h» = release + 2)
    (appears : Talmud.Person → Nat)
    (called : appears Catalog.joseph = dreamYear Catalog.«pharaoh-h6547h»)
    (group : Talmud.Person → Catalog.Entry)
    (origin : group Catalog.joseph = Catalog.hebrews) :
    group Catalog.joseph = Catalog.hebrews ∧ release < appears Catalog.joseph ∧ appears Catalog.joseph - release = 2 := by
  exact ⟨origin,by omega,by omega⟩

/-! Gen.41.17 Gen.41.18 Gen.41.19 Gen.41.20 Gen.41.21 Gen.41.22 Gen.41.23 Gen.41.24 Gen.41.25 Gen.41.26 Gen.41.27 Gen.41.28 Gen.41.29 Gen.41.30 Gen.41.31 Gen.41.32 | joseph pharaoh-h6547h egypt | Are the two dreams one?
The two dreams repeat one forecast of plenty and famine in Egypt. Each pair corresponds to fourteen years. Counting both pairs as successive periods would double the interval. -/
theorem oneMeaning (tells : Talmud.Person → Talmud.Person → Catalog.Entry)
    (meaning : tells Catalog.joseph Catalog.«pharaoh-h6547h» = Catalog.egypt) :
    let cattle := (dreams.drop 2).take 2
    let grain := dreams.drop 4
    tells Catalog.joseph Catalog.«pharaoh-h6547h» = Catalog.egypt ∧ cattle.map (fun d => (d.span,d.good)) = grain.map (fun d => (d.span,d.good)) ∧
    (cattle.map Dream.span).sum = 14 ∧ ((cattle ++ grain).map Dream.span).sum = 28 := by
  exact ⟨meaning,by decide,by decide,by decide⟩

/-! Gen.41.33 Gen.41.34 Gen.41.35 Gen.41.36 Gen.41.37 Gen.41.38 Gen.41.39 Gen.41.40 Gen.41.41 Gen.41.42 Gen.41.43 Gen.41.44 Gen.41.45 | egypt joseph pharaoh-h6547h | What was given Joseph?
Pharao places Joseph over the land, reserving superiority on the throne. The proposed levy is one fifth during plenty. With integral units the remainder after five equal shares is less than five. -/
theorem secondOnly (governor : Catalog.Entry → Talmud.Person)
    (rule : governor Catalog.egypt = Catalog.joseph)
    (rank : Talmud.Person → Nat)
    (king : rank Catalog.«pharaoh-h6547h» = 1)
    (next : rank Catalog.joseph = 2)
    (harvest : Nat) :
    rank Catalog.«pharaoh-h6547h» < rank (governor Catalog.egypt) ∧ harvest - 5 * (harvest / 5) < 5 := by
  rw [rule,king,next]
  exact ⟨by decide,by omega⟩

/-! Gen.37.2 Gen.41.46 | joseph pharaoh-h6547h egypt | How do Joseph’s reported ages compare across editions?
At the first notice of the flock, Douay, Latin and Italian give sixteen, while Hebrew and Russian give seventeen. All five give thirty at Pharao’s court in Egypt. Subtraction of the stated ages yields two intervals. No date is assigned here to a particular dream. -/
theorem fourteenYears (first : Bool → Talmud.Person → Nat)
    (west : first false Catalog.joseph = 16)
    (east : first true Catalog.joseph = 17)
    (court : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (standing : court Catalog.joseph Catalog.«pharaoh-h6547h» Catalog.egypt = 30) :
    let age := court Catalog.joseph Catalog.«pharaoh-h6547h» Catalog.egypt
    age - first false Catalog.joseph = 14 ∧ age - first true Catalog.joseph = 13 ∧
    (∀ e, age - first e Catalog.joseph = 14 ↔ e = false) := by
  rw [standing]
  exact ⟨by omega,by omega,fun e => by cases e <;> simp [west,east]⟩

/-! Gen.39.1 Gen.41.45 Gen.41.50 Gen.41.51 Gen.41.52 | joseph manasseh ephraim asenath potiphera on potiphar | Why were the sons so named?
Aseneth, daughter of Putiphare priest of Heliopolis, bears Manasses and Ephraim before the famine. Joseph associates the first name with forgetting his labors and the second with fruitfulness. Distinguish the priest from Putiphar who earlier bought Joseph. -/
theorem twoSons (mother : Talmud.Person → Talmud.Person)
    (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.joseph = [Catalog.manasseh,Catalog.ephraim])
    (a : mother Catalog.manasseh = Catalog.asenath)
    (b : mother Catalog.ephraim = Catalog.asenath)
    (father : Talmud.Person → Talmud.Person)
    (c : father Catalog.asenath = Catalog.potiphera)
    (priest : Catalog.Entry → Talmud.Person)
    (temple : priest Catalog.on = Catalog.potiphera) :
    mother Catalog.manasseh = mother Catalog.ephraim ∧ father (mother Catalog.manasseh) = priest Catalog.on ∧ priest Catalog.on ≠ Catalog.potiphar ∧
    (sons Catalog.joseph).head? = some Catalog.manasseh ∧ (sons Catalog.joseph).getLast? = some Catalog.ephraim := by
  rw [a,b,c,temple,line]
  decide

/-! Gen.41.47 Gen.41.48 Gen.41.49 Gen.41.53 Gen.41.54 Gen.41.55 Gen.41.56 Gen.41.57 | egypt joseph pharaoh-h6547h | Where did the countries go for corn?
During plenty Joseph stores grain by city. When Egypt is hungry Pharao directs the petitioners to Joseph. That transition connects the same administrator to storage and distribution through both seven-year periods. -/
theorem storedFor (stores sells : Catalog.Entry → Talmud.Person)
    (first : stores Catalog.egypt = Catalog.joseph)
    (second : sells Catalog.egypt = Catalog.joseph)
    (orders : Talmud.Person → Talmud.Person)
    (voice : orders Catalog.«pharaoh-h6547h» = Catalog.joseph)
    (plenty famine : Nat)
    (a : plenty = 7)
    (b : famine = 7) :
    stores Catalog.egypt = sells Catalog.egypt ∧ orders Catalog.«pharaoh-h6547h» = sells Catalog.egypt ∧ plenty = famine ∧ plenty + famine = 14 := by
  rw [first,second,voice,a,b]
  decide

end Bible.GenesisJoseph

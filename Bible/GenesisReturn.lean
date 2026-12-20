import Bible.Catalog

namespace Bible.GenesisReturn

-- Jacob's present to Esau in Douay's numbers.
def present : List (String × Nat) :=
  [("she goats", 200), ("he goats", 20), ("ewes", 200), ("rams", 20), ("milch camels", 30), ("kine", 40),
   ("bulls", 20), ("she asses", 20), ("foals", 10)]

-- The kings who reigned in Edom before Israel had a king.
def edomKings : List String := ["Bela", "Jobab", "Husam", "Adad", "Semla", "Saul", "Balanan", "Adar"]

-- The dukes of Edom by their places, at the end of chapter 36.
def edomDukes : List String :=
  ["Thamna", "Alva", "Jetheth", "Oolibama", "Ela", "Phinon", "Cenez", "Theman", "Mabsar", "Magdiel", "Hiram"]

/-! Gen.32.1 Gen.32.2 Gen.32.3 Gen.32.4 Gen.32.5 Gen.32.6 Gen.33.1 | israel mahanaim esau seir edom laban | What news did the messengers bring?
From the place called Camps Jacob sends to Esau in Seir, in the country of Edom, reporting his stay with Laban. The messengers return with a figure of four hundred men. Repeating that report at the encounter gives the same number. -/
theorem fourHundredMen (camp : Talmud.Person → Catalog.Entry)
    (place : camp Catalog.israel = Catalog.mahanaim)
    (area : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (region : area Catalog.esau = (Catalog.seir,Catalog.edom))
    (stayed : Talmud.Person → Talmud.Person)
    (past : stayed Catalog.israel = Catalog.laban)
    (reported seen : Talmud.Person → Nat)
    (a : reported Catalog.esau = 400)
    (b : seen Catalog.esau = 400) :
    camp Catalog.israel ≠ (area Catalog.esau).1 ∧ stayed Catalog.israel ≠ Catalog.esau ∧ reported Catalog.esau = seen Catalog.esau ∧ seen Catalog.esau = 4 * 100 := by
  rw [place,region,past,a,b]
  decide

/-! Gen.32.13 Gen.32.14 Gen.32.15 Gen.32.16 | israel esau | How large was the present?
The nine numbered entries in the Douay text total 560. It also mentions colts with the milch camels without giving their number. If those colts are additional, 560 is a lower bound. Equality would require no extra count. -/
theorem presentTotal (herd : Talmud.Person → Talmud.Person → Nat)
    (colts : Nat)
    (account : herd Catalog.israel Catalog.esau = (present.map Prod.snd).sum + colts) :
    (present.map Prod.snd).sum = 560 ∧ 560 ≤ herd Catalog.israel Catalog.esau ∧ (herd Catalog.israel Catalog.esau = 560 ↔ colts = 0) := by
  have n : (present.map Prod.snd).sum = 560 := by decide
  rw [account,n]
  omega

/-! Gen.32.17 Gen.32.18 Gen.32.19 Gen.32.20 Gen.32.21 | esau israel | Why send the droves apart?
Each servant is to give Esau the same account of who sent the present. Separate arrival times need not change the sender. The nine numbered animal classes do not specify the number of droves. -/
theorem droveByDrove (report : Nat → Talmud.Person → Talmud.Person)
    (units : Nat)
    (rule : ∀ i, i < units → report i Catalog.esau = Catalog.israel)
    (i j : Nat)
    (one : i < units)
    (two : j < units) :
    present.length = 9 ∧ present.all (fun p => 0 < p.2) = true ∧ report i Catalog.esau = report j Catalog.esau := by
  exact ⟨by decide,by decide,(rule _ one).trans (rule _ two).symm⟩

/-! Gen.33.1 Gen.33.2 Gen.33.3 Gen.33.7 | israel esau bilhah zilpah leah rachel joseph | How did Jacob order his family?
As Esau approaches, Jacob places the handmaids and their children first and Lia and hers next. Rachel and Joseph come last. Jacob himself goes ahead of all the groups. -/
theorem rachelLast (faces : Talmud.Person → Talmud.Person)
    (brother : faces Catalog.israel = Catalog.esau)
    (order : Talmud.Person → List (List Talmud.Person))
    (groups : order Catalog.israel = [[Catalog.bilhah,Catalog.zilpah],[Catalog.leah],[Catalog.rachel,Catalog.joseph]]) :
    faces Catalog.israel ∉ (order Catalog.israel).flatten ∧ (order Catalog.israel).getLast? = some [Catalog.rachel,Catalog.joseph] ∧ Catalog.joseph ∉ ((order Catalog.israel).take 2).flatten := by
  rw [brother,groups]
  decide

/-! Gen.33.4 Gen.33.5 Gen.33.6 Gen.33.7 Gen.33.8 Gen.33.9 Gen.33.10 Gen.33.11 | esau israel | Did Esau take the gift?
After the family approaches, Esau first declines the goods. Jacob presses him and Esau accepts. The two answers would conflict only if forced to describe one unchanging response. -/
theorem pressed (accepts : Talmud.Person → Talmud.Person → Nat → Prop)
    (first : ¬ accepts Catalog.esau Catalog.israel 1)
    (last : accepts Catalog.esau Catalog.israel 2) :
    ∃ a b, a < b ∧ ¬ accepts Catalog.esau Catalog.israel a ∧ accepts Catalog.esau Catalog.israel b := by
  exact ⟨1,2,by decide,first,last⟩

/-! Gen.33.12 Gen.33.13 Gen.33.15 Gen.33.16 Gen.33.17 | esau seir israel succoth | Why did Jacob not go with Esau?
Jacob objects that driving the flocks too hard would destroy them. Esau returns that day to Seir. The next camp actually reported for Jacob is Socoth. Distinguish the invitation from the two next stops. -/
theorem overdriven (pace limit : Nat)
    (danger : limit < pace)
    (next : Talmud.Person → Catalog.Entry)
    (first : next Catalog.esau = Catalog.seir)
    (second : next Catalog.israel = Catalog.succoth) :
    ¬ pace ≤ limit ∧ next Catalog.esau ≠ next Catalog.israel := by
  rw [first,second]
  exact ⟨by omega,by decide⟩

/-! Gen.14.18 Gen.33.18 Gen.33.19 Gen.33.20 | israel paddan canaan salem-shechem mesopotamia shechem shechem-h7927h hamor jerusalem | What did Jacob buy?
Jacob buys the field from the children of Hemor for a hundred lambs in Douay. The arrival calls the town Salem of the Sichemites. Keep that reading separate from Salem in the account of Melchisedech, and from Sichem the son of Hemor. -/
theorem hundredLambs (route : Talmud.Person → List Catalog.Entry)
    (journey : route Catalog.israel = [Catalog.paddan,Catalog.canaan,Catalog.«salem-shechem»])
    (region : Catalog.Entry → Catalog.Entry)
    (a : region Catalog.paddan = Catalog.mesopotamia)
    (b : region Catalog.«salem-shechem» = Catalog.shechem)
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.«shechem-h7927h» = Catalog.hamor)
    (priceToHouseOf : Talmud.Person → Talmud.Person → Nat)
    (paid : priceToHouseOf Catalog.israel Catalog.hamor = 100) :
    (route Catalog.israel).getLast? ≠ some Catalog.jerusalem ∧ region Catalog.paddan ≠ region Catalog.«salem-shechem» ∧ priceToHouseOf Catalog.israel (father Catalog.«shechem-h7927h») = 10 * 10 := by
  rw [journey,a,b,son,paid]
  decide

/-! Gen.34.1 Gen.34.2 Gen.34.3 Gen.34.4 Gen.34.5 Gen.34.6 Gen.34.7 | dinah israel leah shechem-h7927h hamor hivites | Who came to speak with Jacob?
After Sichem’s assault on Dina, his father Hemor comes to speak with Jacob. The two families and the direction of the approach identify the speakers. -/
theorem hemorSpeaks (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (daughter : parents Catalog.dinah = (Catalog.israel,Catalog.leah))
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.«shechem-h7927h» = Catalog.hamor)
    (people : Talmud.Person → Catalog.Entry)
    (group : people Catalog.hamor = Catalog.hivites)
    (comes : Talmud.Person → Talmud.Person → Prop)
    (visit : comes Catalog.hamor Catalog.israel) :
    comes (father Catalog.«shechem-h7927h») (parents Catalog.dinah).1 ∧ people (father Catalog.«shechem-h7927h») = Catalog.hivites ∧ father Catalog.«shechem-h7927h» ≠ (parents Catalog.dinah).1 := by
  rw [daughter,son]
  exact ⟨visit,group,by decide⟩

/-! Gen.34.8 Gen.34.9 Gen.34.10 Gen.34.11 Gen.34.12 Gen.34.13 Gen.34.14 Gen.34.15 Gen.34.16 Gen.34.17 | israel dinah shechem-h7927h hamor | What condition did the sons set?
The sons of Jacob reply deceitfully to Hemor and Sichem. They make circumcision of every male a stated condition for giving Dina. One exception defeats that condition. Their words give no warrant for assuming the marriage will occur. -/
theorem condition (offers : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (belongs : Talmud.Person → Talmud.Person → Prop)
    (marked : Talmud.Person → Prop)
    (term : offers Catalog.israel Catalog.dinah Catalog.«shechem-h7927h» → ∀ p, belongs p Catalog.hamor → marked p) :
    (∃ p, belongs p Catalog.hamor ∧ ¬ marked p) → ¬ offers Catalog.israel Catalog.dinah Catalog.«shechem-h7927h» := by
  exact fun ⟨p,h,n⟩ gift => n (term gift p h)

/-! Gen.34.18 Gen.34.19 Gen.34.20 Gen.34.21 Gen.34.22 Gen.34.23 Gen.34.24 | hamor shechem-h7927h | What follows for the men at the gate?
Hemor and Sichem appeal to the men at the gate. The townsmen accept. Restrict the resulting universal statement to those who passed through the gate. It yields a conclusion for each speaker given his inclusion. -/
theorem everyMale (atGate marked : Talmud.Person → Prop)
    (one : atGate Catalog.hamor)
    (two : atGate Catalog.«shechem-h7927h»)
    (all : ∀ p, atGate p → marked p) :
    marked Catalog.hamor ∧ marked Catalog.«shechem-h7927h» ∧ ¬ ∃ p, atGate p ∧ ¬ marked p := by
  exact ⟨all _ one,all _ two,fun ⟨p,g,n⟩ => n (all p g)⟩

/-! Gen.34.25 Gen.34.26 Gen.34.27 Gen.34.28 Gen.34.29 Gen.34.30 Gen.34.31 | dinah simeon levi hamor shechem-h7927h israel canaan perizzites | What did Jacob fear?
Simeon and Levi kill Hemor and Sichem and take Dina out. Jacob fears a coalition of the Chanaanites and Pherezites. His numerical comparison is conditional on the local groups joining forces. -/
theorem few (avengers : Talmud.Person → List Talmud.Person)
    (a : avengers Catalog.dinah = [Catalog.simeon,Catalog.levi])
    (killed : List Talmud.Person)
    (b : killed = [Catalog.hamor,Catalog.«shechem-h7927h»])
    (size : Catalog.Entry → Nat)
    (house : Talmud.Person → Nat)
    (fear : house Catalog.israel < size Catalog.canaan + size Catalog.perizzites) :
    Catalog.dinah ∉ killed ∧ (avengers Catalog.dinah ++ killed).Nodup ∧ ¬ size Catalog.canaan + size Catalog.perizzites ≤ house Catalog.israel := by
  rw [a,b]
  exact ⟨by decide,by decide,by omega⟩

/-! Gen.35.1 Gen.35.2 Gen.35.3 Gen.35.4 Gen.35.5 Gen.35.6 Gen.35.7 | israel esau shechem bethel canaan | What was put away before Bethel?
Jacob tells his household to put away strange gods before going up to Bethel. The objects are buried by Sichem. The command recalls his flight from Esau. Distinguish the place of burial from the altar site in Chanaan. -/
theorem putAway (fromWhom : Talmud.Person → Talmud.Person)
    (flight : fromWhom Catalog.israel = Catalog.esau)
    (burial altar : Talmud.Person → Catalog.Entry)
    (first : burial Catalog.israel = Catalog.shechem)
    (second : altar Catalog.israel = Catalog.bethel)
    (region : Catalog.Entry → Catalog.Entry)
    (land : region Catalog.bethel = Catalog.canaan)
    (old carried : List Nat)
    (leftBehind : ∀ x ∈ old, x ∉ carried) :
    fromWhom Catalog.israel ≠ Catalog.israel ∧ burial Catalog.israel ≠ altar Catalog.israel ∧ region (altar Catalog.israel) = Catalog.canaan ∧ ¬ ∃ x ∈ old, x ∈ carried := by
  rw [flight,first,second]
  exact ⟨by decide,by decide,land,fun ⟨x,a,b⟩ => leftBehind x a b⟩

/-! Gen.32.27 Gen.32.28 Gen.35.8 Gen.35.9 Gen.35.10 | rebekah deborah-h1683g allon-bacuth bethel israel paddan mesopotamia | Where was Debora buried?
Debora, Rebecca’s nurse, dies and is buried under the oak of weeping at the foot of Bethel. The renewed naming on the return from Paddan refers to the same man as the earlier naming at the river. -/
theorem israelConfirmed (nurse : Talmud.Person → Talmud.Person)
    (service : nurse Catalog.rebekah = Catalog.«deborah-h1683g»)
    (grave : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (here : grave Catalog.«deborah-h1683g» = (Catalog.«allon-bacuth»,Catalog.bethel))
    (homeward : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (fromEast : homeward Catalog.israel = (Catalog.paddan,Catalog.mesopotamia))
    (bearer : String → Talmud.Person)
    (a : bearer "Jacob" = Catalog.israel)
    (b : bearer "Israel" = Catalog.israel) :
    grave (nurse Catalog.rebekah) = (Catalog.«allon-bacuth»,Catalog.bethel) ∧ bearer "Jacob" = bearer "Israel" ∧ (homeward (bearer "Jacob")).1 ≠ Catalog.bethel := by
  rw [service,here,a,b,fromEast]
  decide

/-! Gen.35.12 Gen.35.13 Gen.35.14 Gen.35.15 | israel bethel abraham isaac | To whom is the land given?
The promise given to Abraham and Isaac is repeated to Jacob. At Bethel he pours a libation on the stone. The pronoun of the present grant thus adds a third recipient to the two names recalled. -/
theorem threeGenerations (place : Talmud.Person → Catalog.Entry)
    (stone : place Catalog.israel = Catalog.bethel)
    (land : Talmud.Person → Catalog.Entry)
    (first : land Catalog.abraham = land Catalog.isaac)
    (renewed : land Catalog.israel = land Catalog.abraham) :
    place Catalog.israel = Catalog.bethel ∧ [Catalog.abraham,Catalog.isaac,Catalog.israel].Nodup ∧ land Catalog.israel = land Catalog.isaac := by
  exact ⟨stone,by decide,renewed.trans first⟩

/-! Gen.35.16 Gen.35.17 Gen.35.18 Gen.35.19 Gen.35.20 Gen.35.21 | rachel benjamin israel bethel bethlehem tower-of-eder | What were Benjamin’s two names?
On the road to Ephrata, identified with Bethlehem, Rachel calls her son Benoni. His father calls him Benjamin. Compare these names before Jacob moves beyond the tower of Eder. -/
theorem twoNames (name : Talmud.Person → Talmud.Person → String)
    (one : name Catalog.rachel Catalog.benjamin = "Benoni")
    (two : name Catalog.israel Catalog.benjamin = "Benjamin")
    (way : Talmud.Person → List Catalog.Entry)
    (route : way Catalog.israel = [Catalog.bethel,Catalog.bethlehem,Catalog.«tower-of-eder»]) :
    name Catalog.rachel Catalog.benjamin ≠ name Catalog.israel Catalog.benjamin ∧ (way Catalog.israel)[1]? = some Catalog.bethlehem ∧ (way Catalog.israel).Nodup := by
  rw [one,two,route]
  decide

/-! Gen.25.26 Gen.35.27 Gen.35.28 Gen.35.29 | isaac esau israel abraham mamre hebron | How old was Isaac at death?
Isaac dies at 180. On the ages given at the birth of the twins, the elapsed interval is 120 years. Both sons bury him. The return to Mambre at Hebron recalls Abraham’s sojourn there. -/
theorem isaacDeath (age : Talmud.Person → Nat)
    (death : age Catalog.isaac = 180)
    (sons : Talmud.Person → List Talmud.Person)
    (burial : sons Catalog.isaac = [Catalog.esau,Catalog.israel])
    (place : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (a : place Catalog.abraham = (Catalog.mamre,Catalog.hebron))
    (b : place Catalog.isaac = (Catalog.mamre,Catalog.hebron)) :
    age Catalog.isaac - 60 = 120 ∧ (sons Catalog.isaac).Nodup ∧ Catalog.israel ∈ sons Catalog.isaac ∧ place Catalog.isaac = place Catalog.abraham := by
  rw [death,burial,a,b]
  decide

/-! Gen.28.9 Gen.36.1 Gen.36.2 Gen.36.3 Gen.36.4 Gen.36.5 Gen.36.14 | adah eliphaz mahalath reuel oholibamah jeush jalam korah-h7141g ishmael nebaioth elon anah zibeon esau canaan | How many sons did Esau have in Chanaan?
The three mothers in Chanaan have one, one and three sons respectively. The parent relation leaves open how to reconcile the wording about Ana with the sons of Sebeon in verse 24. The daughter of Ismael is identified by Nabajoth, her brother. Use the directory’s link to Maheleth in chapter twenty-eight. -/
theorem esauFive (sons : Talmud.Person → List Talmud.Person)
    (a : sons Catalog.adah = [Catalog.eliphaz])
    (b : sons Catalog.mahalath = [Catalog.reuel])
    (c : sons Catalog.oholibamah = [Catalog.jeush,Catalog.jalam,Catalog.«korah-h7141g»])
    (parent : Talmud.Person → Talmud.Person)
    (d : parent Catalog.mahalath = Catalog.ishmael)
    (e : parent Catalog.nebaioth = Catalog.ishmael)
    (f : parent Catalog.adah = Catalog.elon)
    (g : parent Catalog.oholibamah = Catalog.anah)
    (h : parent Catalog.anah = Catalog.zibeon)
    (birthplaceOfSons : Talmud.Person → Catalog.Entry)
    (birth : birthplaceOfSons Catalog.esau = Catalog.canaan) :
    let group := sons Catalog.adah ++ sons Catalog.mahalath ++ sons Catalog.oholibamah
    birthplaceOfSons Catalog.esau = Catalog.canaan ∧ group.length = 5 ∧ group.Nodup ∧ parent Catalog.nebaioth = parent Catalog.mahalath ∧ parent Catalog.adah ≠ parent (parent Catalog.oholibamah) := by
  rw [a,b,c,d,e,f,g,h]
  exact ⟨birth,rfl,by decide,rfl,by decide⟩

/-! Gen.36.6 Gen.36.7 Gen.36.8 | esau israel canaan seir | Why did Esau move to Seir?
Esau removes his household from Chanaan to Seir. The combined possessions exceed what the land can support. That inequality gives the minimum increase in capacity needed if both households were to stay. -/
theorem tooRich (needs : Talmud.Person → Nat)
    (capacity extra : Nat)
    (small : capacity < needs Catalog.esau + needs Catalog.israel)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (move : route Catalog.esau = (Catalog.canaan,Catalog.seir)) :
    (route Catalog.esau).1 ≠ (route Catalog.esau).2 ∧ (needs Catalog.esau + needs Catalog.israel ≤ capacity + extra ↔ 0 < extra ∧ needs Catalog.esau + needs Catalog.israel - capacity ≤ extra) := by
  rw [move]
  exact ⟨by decide,by omega⟩

/-! Gen.36.9 Gen.36.10 Gen.36.11 Gen.36.12 Gen.36.13 Gen.36.14 Gen.36.15 | eliphaz esau adah a-wife-of-eliphaz teman omar zepho gatam kenaz-h7073g timna amalek-h6002h seir edom | Who was the son of the concubine?
Eliphaz is the son of Esau by Ada. After five sons come Thamna and her son Amalec. For the first group the register supplies an unnamed mother. The distinction between the two groups does not depend on giving her a name. -/
theorem amalek (line : Talmud.Person → Talmud.Person × Talmud.Person)
    (father : line Catalog.eliphaz = (Catalog.esau,Catalog.adah))
    (sons : Talmud.Person → Talmud.Person → List Talmud.Person)
    (first : sons Catalog.eliphaz Catalog.«a-wife-of-eliphaz» = [Catalog.teman,Catalog.omar,Catalog.zepho,Catalog.gatam,Catalog.«kenaz-h7073g»])
    (last : sons Catalog.eliphaz Catalog.timna = [Catalog.«amalek-h6002h»])
    (land : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (region : land Catalog.esau = (Catalog.seir,Catalog.edom)) :
    let group := sons Catalog.eliphaz Catalog.«a-wife-of-eliphaz» ++ sons Catalog.eliphaz Catalog.timna
    land (line Catalog.eliphaz).1 = (Catalog.seir,Catalog.edom) ∧ group.Nodup ∧ group.length = 6 ∧ group.getLast? = some Catalog.«amalek-h6002h» ∧ Catalog.«amalek-h6002h» ∉ sons Catalog.eliphaz Catalog.«a-wife-of-eliphaz» := by
  rw [father,first,last]
  exact ⟨region,by decide,rfl,rfl,by decide⟩

/-! Gen.36.13 Gen.36.15 Gen.36.16 Gen.36.17 Gen.36.18 Gen.36.19 | eliphaz teman omar zepho kenaz-h7073g korah-h7141h gatam amalek-h6002h reuel nahath zerah-h2226g shammah mizzah oholibamah jeush jalam korah-h7141g esau adah mahalath edom | How many dukes came from Esau’s sons?
The ranks of dukes are grouped under Eliphaz, Rahuel and Oolibama. The first group includes a Core with a separate directory entry from the son of Oolibama. These are fourteen positions even before deciding whether a spelling repeats. -/
theorem fourteenDukes (dukes : Talmud.Person → List Talmud.Person)
    (a : dukes Catalog.eliphaz = [Catalog.teman,Catalog.omar,Catalog.zepho,Catalog.«kenaz-h7073g»,Catalog.«korah-h7141h»,Catalog.gatam,Catalog.«amalek-h6002h»])
    (b : dukes Catalog.reuel = [Catalog.nahath,Catalog.«zerah-h2226g»,Catalog.shammah,Catalog.mizzah])
    (c : dukes Catalog.oholibamah = [Catalog.jeush,Catalog.jalam,Catalog.«korah-h7141g»])
    (line : Talmud.Person → Talmud.Person × Talmud.Person)
    (d : line Catalog.eliphaz = (Catalog.esau,Catalog.adah))
    (e : line Catalog.reuel = (Catalog.esau,Catalog.mahalath))
    (district : Talmud.Person → Catalog.Entry)
    (area : district Catalog.esau = Catalog.edom) :
    let group := dukes Catalog.eliphaz ++ dukes Catalog.reuel ++ dukes Catalog.oholibamah
    group.length = 14 ∧ group.Nodup ∧ Catalog.«korah-h7141g» ∉ dukes Catalog.eliphaz ∧
    (line Catalog.eliphaz).2 ≠ (line Catalog.reuel).2 ∧ district (line Catalog.reuel).1 = Catalog.edom := by
  rw [a,b,c,d,e]
  exact ⟨rfl,by decide,by decide,by decide,area⟩

/-! Gen.36.20 Gen.36.21 Gen.36.23 Gen.36.24 Gen.36.26 Gen.36.27 Gen.36.28 Gen.36.29 Gen.36.30 | seir-h8165b lotan shobal zibeon ana-seir dishon ezer dishan aiah-h0345g anah | How many sons are in Seir’s two-part list?
The list starts with Lotan, Sobal, Sebeon and Ana. Dison, Eser and Disan complete it. The following list of Sebeon’s sons is a new generation. Its Ana does not supply an eighth item in the first list. -/
theorem seirSeven (children : Talmud.Person → List Talmud.Person)
    (roll : children Catalog.«seir-h8165b» = [Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.«ana-seir»] ++ [Catalog.dishon,Catalog.ezer,Catalog.dishan])
    (nextRoll : children Catalog.zibeon = [Catalog.«aiah-h0345g»,Catalog.anah]) :
    (children Catalog.«seir-h8165b»).length = 7 ∧ (children Catalog.«seir-h8165b»).Nodup ∧ Catalog.anah ∈ children Catalog.zibeon ∧ Catalog.anah ∉ children Catalog.«seir-h8165b» := by
  rw [roll,nextRoll]
  decide

/-! Gen.36.31 Gen.36.32 Gen.36.33 Gen.36.34 Gen.36.35 Gen.36.36 Gen.36.37 Gen.36.38 Gen.36.39 | edom bela-h1106g jobab husham hadad-h1908g samlah shaul baal-hanan hadad-h1908h israel masrekah rehoboth euphrates | How many kings reigned in Edom?
Eight rulers are named before the notice of Israel’s monarchy. The fourth and eighth bear related names but have separate records. The sixth is Saul of Rohoboth by the river, distinguished by place from the later king of Israel. -/
theorem eightKings (kings : Catalog.Entry → List Talmud.Person)
    (order : kings Catalog.edom = [Catalog.«bela-h1106g»,Catalog.jobab,Catalog.husham,Catalog.«hadad-h1908g»,Catalog.samlah,Catalog.shaul,Catalog.«baal-hanan»,Catalog.«hadad-h1908h»])
    (earlier : Catalog.Entry → Talmud.Person → Prop)
    (heading : earlier Catalog.edom Catalog.israel)
    (home : Talmud.Person → Catalog.Entry)
    (fifth : home Catalog.samlah = Catalog.masrekah)
    (sixth : home Catalog.shaul = Catalog.rehoboth)
    (river : Catalog.Entry → Catalog.Entry)
    (bank : river Catalog.rehoboth = Catalog.euphrates) :
    earlier Catalog.edom Catalog.israel ∧ (kings Catalog.edom).Nodup ∧ (kings Catalog.edom).length = 8 ∧ (kings Catalog.edom).length = edomKings.length ∧
    ((kings Catalog.edom)[5]?).map (river ∘ home) = some Catalog.euphrates ∧ home Catalog.samlah ≠ home Catalog.shaul := by
  rw [order]
  refine ⟨heading,by decide,rfl,rfl,?_,?_⟩
  · change some (river (home Catalog.shaul)) = some Catalog.euphrates
    rw [sixth,bank]
  · rw [fifth,sixth]
    decide

/-! Gen.36.38 Gen.36.39 | baal-hanan hadad-h1908h achbor-h5907g pau mehetabel husband-of-matred matred mezahab | Who was the last king named?
The final two names are Balanan son of Achobor and Adar of Phau. The details about Meetabel, Matred and Mezaab belong to the last king’s wife. The unnamed husband in the directory comes from the family reconstruction. -/
theorem lastKing (last : List Talmud.Person)
    (pair : last = [Catalog.«baal-hanan»,Catalog.«hadad-h1908h»])
    (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.«baal-hanan» = Catalog.«achbor-h5907g»)
    (court : Talmud.Person → Catalog.Entry × Talmud.Person)
    (finalCourt : court Catalog.«hadad-h1908h» = (Catalog.pau,Catalog.mehetabel))
    (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (line : parents Catalog.mehetabel = (Catalog.«husband-of-matred»,Catalog.matred))
    (parent : Talmud.Person → Talmud.Person)
    (next : parent Catalog.matred = Catalog.mezahab) :
    last.getLast? = some Catalog.«hadad-h1908h» ∧ father Catalog.«baal-hanan» ∉ last ∧ (court Catalog.«hadad-h1908h»).1 = Catalog.pau ∧
    parent (parents (court Catalog.«hadad-h1908h»).2).2 = Catalog.mezahab := by
  rw [pair,one,finalCourt]
  simp only [line,next]
  decide

/-! Gen.36.18 Gen.36.40 Gen.36.41 Gen.36.42 Gen.36.43 | esau edom timna alvah jetheth oholibamah elah-h0425g pinon kenaz-h7073g teman mibzar magdiel iram | How many dukes by their places?
The final register uses names of dukes according to their places in Edom. Count the eleven headings in their own list. A repeated name from an earlier lineage need not designate the same individual here. -/
theorem elevenDukes (headings : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (list : headings Catalog.esau Catalog.edom = [Catalog.timna,Catalog.alvah,Catalog.jetheth,Catalog.oholibamah,Catalog.«elah-h0425g»,Catalog.pinon,Catalog.«kenaz-h7073g»,Catalog.teman,Catalog.mibzar,Catalog.magdiel,Catalog.iram]) :
    (headings Catalog.esau Catalog.edom).Nodup ∧ (headings Catalog.esau Catalog.edom).length = edomDukes.length ∧
    (headings Catalog.esau Catalog.edom).length = 11 ∧ (headings Catalog.esau Catalog.edom).getLast? = some Catalog.iram := by
  rw [list]
  decide

end Bible.GenesisReturn

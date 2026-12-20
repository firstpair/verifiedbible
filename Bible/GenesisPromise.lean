import Bible.Catalog

namespace Bible.GenesisPromise

-- Nachor's sons: eight by Melcha and four by the concubine Roma.
def melchaSons : List String := ["Hus", "Buz", "Camuel", "Cased", "Azau", "Pheldas", "Jedlaph", "Bathuel"]
def romaSons : List String := ["Tabee", "Gaham", "Tahas", "Maacha"]

/-! Gen.20.1 Gen.20.2 Gen.20.3 Gen.20.4 Gen.20.5 Gen.20.6 Gen.20.7 | abraham negeb kadesh shur gerar abimelech-h0040g sarah | Did Abimelech sin knowingly?
At Gerara, between Cades and Sur in the south, Abimelech pleads innocence. The reply grants integrity of heart and says that contact with Sara was prevented. The two claims together exclude knowing contact in this account. -/
theorem withheld (camp : Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (route : camp Catalog.abraham = (Catalog.negeb,Catalog.kadesh,Catalog.shur,Catalog.gerar))
    (king : Catalog.Entry → Talmud.Person)
    (seat : king Catalog.gerar = Catalog.«abimelech-h0040g»)
    (knew touched : Talmud.Person → Talmud.Person → Prop)
    (innocent : ¬ knew Catalog.«abimelech-h0040g» Catalog.sarah)
    (withheld : ¬ touched Catalog.«abimelech-h0040g» Catalog.sarah) :
    let p := king (camp Catalog.abraham).2.2.2
    ¬ (knew p Catalog.sarah ∨ touched p Catalog.sarah) := by
  rw [route]
  simp only [seat]
  exact fun h => h.elim innocent withheld

/-! Gen.20.8 Gen.20.9 Gen.20.10 Gen.20.11 | abraham abimelech-h0040g | Why did Abraham hide the truth?
Abraham explains his fear of being killed. Abimelech’s servants themselves fear when he tells them the dream. A fear expressed before the disclosure does not establish how the men responded afterward. -/
theorem fearOfGod (expects tells : Talmud.Person → Prop)
    (servantsFear : Talmud.Person → Prop)
    (thought : expects Catalog.abraham)
    (dream : tells Catalog.«abimelech-h0040g»)
    (effect : tells Catalog.«abimelech-h0040g» → servantsFear Catalog.«abimelech-h0040g») :
    expects Catalog.abraham ∧ ¬ (expects Catalog.abraham → ¬ servantsFear Catalog.«abimelech-h0040g») := by
  exact ⟨thought,fun h => h thought (effect dream)⟩

/-! Gen.20.12 Gen.20.13 | sarah abraham | Was Sara truly his sister?
Take Abraham’s description literally for this argument. The parents he names give one common parent and exclude a second common parent in the same role. The argument concerns the words he uses to explain himself. -/
theorem halfSister (father mother : Talmud.Person → Talmud.Person)
    (one : father Catalog.sarah = father Catalog.abraham)
    (other : mother Catalog.sarah ≠ mother Catalog.abraham) :
    (father Catalog.sarah,mother Catalog.sarah) ≠ (father Catalog.abraham,mother Catalog.abraham) ∧ ∃ p, father Catalog.sarah = p ∧ father Catalog.abraham = p := by
  exact ⟨fun h => other (congrArg Prod.snd h),_,one,rfl⟩

/-! Gen.20.14 Gen.20.15 Gen.20.16 | abimelech-h0040g abraham sarah | What did Abimelech give?
The king returns Sara and gives Abraham sheep, oxen, servants and handmaids. His statement to Sara separately mentions a thousand pieces of silver. Four categories are no count of individual gifts. -/
theorem gifts (gives : Talmud.Person → Talmud.Person → List String)
    (returns : Talmud.Person → Talmud.Person)
    (items : gives Catalog.«abimelech-h0040g» Catalog.abraham = ["sheep","oxen","servants","handmaids"])
    (wife : returns Catalog.«abimelech-h0040g» = Catalog.sarah) :
    (gives Catalog.«abimelech-h0040g» Catalog.abraham).Nodup ∧ (gives Catalog.«abimelech-h0040g» Catalog.abraham).length = 4 ∧ returns Catalog.«abimelech-h0040g» ≠ Catalog.abraham := by
  rw [items,wife]
  decide

/-! Gen.21.1 Gen.21.2 Gen.21.3 Gen.21.4 Gen.21.5 Gen.21.6 Gen.21.7 Gen.21.8 | isaac abraham sarah | When was Isaac circumcised?
Sara bears Isaac to Abraham. The order for an eighth-day circumcision counts birth as day one. Isaac’s weaning feast belongs to another occasion. -/
theorem eighthDay (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (child : parents Catalog.isaac = (Catalog.abraham,Catalog.sarah))
    (birth circumcision : Talmud.Person → Nat)
    (day : circumcision Catalog.isaac = birth Catalog.isaac + 7)
    (age : Talmud.Person → Nat)
    (year : age Catalog.abraham = 100) :
    age (parents Catalog.isaac).1 = 100 ∧ circumcision Catalog.isaac - birth Catalog.isaac + 1 = 8 := by
  rw [child,day]
  exact ⟨year,by omega⟩

/-! Gen.21.9 Gen.21.10 Gen.21.11 Gen.21.12 Gen.21.13 | ishmael hagar isaac sarah egypt abraham | Why was Ismael sent away?
Sara objects to the son of Agar the Egyptian sharing Isaac’s inheritance. Both boys are described as Abraham’s seed, while the line to be called by name passes through Isaac. The two relations cannot be identified. -/
theorem oneHeir (mother : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (first : mother Catalog.ishmael = Catalog.hagar)
    (second : mother Catalog.isaac = Catalog.sarah)
    (origin : home Catalog.hagar = Catalog.egypt)
    (line : Talmud.Person → Talmud.Person)
    (promise : line Catalog.abraham = Catalog.isaac)
    (seed : Talmud.Person → Talmud.Person → Prop)
    (also : seed Catalog.abraham Catalog.ishmael) :
    mother (line Catalog.abraham) = Catalog.sarah ∧ ∃ p, seed Catalog.abraham p ∧ home (mother p) = Catalog.egypt ∧ p ≠ line Catalog.abraham := by
  rw [promise]
  exact ⟨second,⟨_,also,by rw [first]; exact origin,by decide⟩⟩

/-! Gen.21.22 Gen.21.23 Gen.21.24 | abimelech-h0040g phicol abraham | Why did Abimelech seek an oath?
Abimelech comes with the commander Phicol. He asks Abraham to extend the oath beyond the present generation. Take a son and a grandson as two cases of the posterity mentioned in the request. The resulting undertaking covers someone two steps down the line. -/
theorem oath (party : List Talmud.Person)
    (arrive : party = [Catalog.«abimelech-h0040g»,Catalog.phicol])
    (son : Talmud.Person → Talmud.Person)
    (protect : Talmud.Person → Talmud.Person → Prop)
    (pledge : ∀ p ∈ [Catalog.«abimelech-h0040g»,son Catalog.«abimelech-h0040g»,son (son Catalog.«abimelech-h0040g»)], protect Catalog.abraham p) :
    ∃ p ∈ party, p ≠ Catalog.phicol ∧ protect Catalog.abraham (son (son p)) := by
  rw [arrive]
  exact ⟨Catalog.«abimelech-h0040g»,by decide,by decide,pledge _ (by simp)⟩

/-! Gen.21.31 Gen.21.32 Gen.21.33 Gen.21.34 | abimelech-h0040g philistia phicol abraham beersheba | Where did Abraham stay?
The return of Abimelech and Phicol and the planting of the grove share one verse in Douay. The place of the planting is Bersabee. Abraham’s longer sojourn is described at the scale of the land of the Palestines. -/
theorem grove (returns plants dwells : Talmud.Person → Catalog.Entry)
    (king : returns Catalog.«abimelech-h0040g» = Catalog.philistia)
    (chief : returns Catalog.phicol = Catalog.philistia)
    (grove : plants Catalog.abraham = Catalog.beersheba)
    (land : dwells Catalog.abraham = Catalog.philistia) :
    returns Catalog.«abimelech-h0040g» = returns Catalog.phicol ∧ returns Catalog.phicol = dwells Catalog.abraham ∧ plants Catalog.abraham ≠ dwells Catalog.abraham := by
  rw [king,chief,grove,land]
  decide

/-! Gen.22.1 Gen.22.2 Gen.22.3 Gen.22.4 Gen.22.5 | abraham isaac moriah-mount | How long was the journey?
Abraham sees the place from afar on the third day of the journey with Isaac. The destination is identified by the Moriah entry, called the land of vision in Douay. Count days inclusively. -/
theorem thirdDay (route : Talmud.Person → Talmud.Person → Catalog.Entry)
    (go : route Catalog.abraham Catalog.isaac = Catalog.«moriah-mount»)
    (start : Nat)
    (seen : Catalog.Entry → Nat)
    (third : seen Catalog.«moriah-mount» = start + 2) :
    seen (route Catalog.abraham Catalog.isaac) - start + 1 = 3 ∧ start < seen (route Catalog.abraham Catalog.isaac) := by
  rw [go,third]
  omega

/-! Gen.22.6 Gen.22.7 Gen.22.8 | abraham isaac | What did each carry?
Isaac carries the wood and asks about the victim. The items named in Abraham’s hands and on Isaac’s shoulders account for three objects without supplying a victim in that inventory. -/
theorem whereIsTheVictim (load : Talmud.Person → List String)
    (father : load Catalog.abraham = ["fire","sword"])
    (son : load Catalog.isaac = ["wood"]) :
    let tools := load Catalog.isaac ++ load Catalog.abraham
    tools.Nodup ∧ tools.length = 3 ∧ "victim" ∉ tools := by
  rw [father,son]
  decide

/-! Gen.22.9 Gen.22.10 Gen.22.11 Gen.22.12 Gen.22.13 Gen.22.14 | abraham isaac | What was offered in Isaac’s place?
The call stops Abraham, who then offers a ram in the place of Isaac. The distinction between a bound son and an offered animal can be represented by two kinds of object. -/
theorem instead (bound offered : Talmud.Person → Sum Talmud.Person String)
    (son : bound Catalog.abraham = .inl Catalog.isaac)
    (ram : offered Catalog.abraham = .inr "ram") :
    offered Catalog.abraham ≠ bound Catalog.abraham ∧ offered Catalog.abraham ≠ .inl Catalog.isaac := by
  rw [son,ram]
  decide

/-! Gen.22.15 Gen.22.16 Gen.22.17 Gen.22.18 Gen.22.19 | abraham beersheba | Why is the blessing sworn?
The second call connects the blessing of the nations with obedience. The close of the episode places Abraham back at Bersabee. An inference in the stated direction gives the blessing, with no converse assumed. -/
theorem becauseObeyed (obeys blessed : Talmud.Person → Prop)
    (ends : Talmud.Person → Catalog.Entry)
    (word : obeys Catalog.abraham → blessed Catalog.abraham)
    (done : obeys Catalog.abraham)
    (back : ends Catalog.abraham = Catalog.beersheba) :
    ∃ p, ends p = Catalog.beersheba ∧ obeys p ∧ blessed p := by
  exact ⟨_,back,done,word done⟩

/-! Gen.22.20 Gen.22.21 Gen.22.22 Gen.22.23 Gen.22.24 | abraham nahor milcah uz-h5780h buz-h0938g kemuel-h7055g chesed hazo pildash jidlaph bethuel reumah tebah gaham tahash maacah-h4601g aram-h0758h rebekah | How many sons had Nachor?
Abraham hears of eight sons through Melcha and four through Roma. The notices of Aram under Camuel and Rebecca under Bathuel take the genealogy a generation further. Counting those two as sons of Nachor would overstate the reported total. -/
theorem nachorTwelve (news : Talmud.Person → Talmud.Person)
    (brother : news Catalog.abraham = Catalog.nahor)
    (sons : Talmud.Person → Talmud.Person → List Talmud.Person)
    (first : sons Catalog.nahor Catalog.milcah = [Catalog.«uz-h5780h»,Catalog.«buz-h0938g»,Catalog.«kemuel-h7055g»,Catalog.chesed,Catalog.hazo,Catalog.pildash,Catalog.jidlaph,Catalog.bethuel])
    (later : sons Catalog.nahor Catalog.reumah = [Catalog.tebah,Catalog.gaham,Catalog.tahash,Catalog.«maacah-h4601g»])
    (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.«aram-h0758h» = Catalog.«kemuel-h7055g»)
    (two : father Catalog.rebekah = Catalog.bethuel) :
    let group := sons (news Catalog.abraham) Catalog.milcah ++ sons (news Catalog.abraham) Catalog.reumah
    group.Nodup ∧ group.length = melchaSons.length + romaSons.length ∧ group.length = 12 ∧
    father Catalog.«aram-h0758h» ∈ group ∧ father Catalog.rebekah ∈ group ∧ Catalog.«aram-h0758h» ∉ group ∧ Catalog.rebekah ∉ group := by
  rw [brother,first,later,one,two]
  decide

/-! Gen.17.17 Gen.23.1 Gen.23.2 | abraham hebron canaan sarah isaac | How old was Isaac when Sara died?
Sara lives 127 years and Abraham mourns for her at Hebron in Chanaan. Taking ninety as her age at the birth of Isaac yields an interval of thirty-seven years by the given ages. -/
theorem isaacThirtySeven (place : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (age : Talmud.Person → Nat)
    (atBirth : Talmud.Person → Talmud.Person → Nat)
    (here : place Catalog.abraham = Catalog.hebron)
    (there : region Catalog.hebron = Catalog.canaan)
    (lived : age Catalog.sarah = 127)
    (year : atBirth Catalog.sarah Catalog.isaac = 90) :
    region (place Catalog.abraham) = Catalog.canaan ∧ age Catalog.sarah - atBirth Catalog.sarah Catalog.isaac = 37 := by
  rw [here,lived,year]
  exact ⟨there,rfl⟩

/-! Gen.23.3 Gen.23.4 Gen.23.5 Gen.23.6 Gen.23.7 Gen.23.8 Gen.23.9 | machpelah ephron zohar abraham heth | What did Abraham ask of the children of Heth?
Abraham asks the children of Heth to intercede with Ephron son of Seor about the double cave. The offer is for its full value. Any lower payment would fall short of that offer. -/
theorem fullPrice (seller : Catalog.Entry → Talmud.Person)
    (owner : seller Catalog.machpelah = Catalog.ephron)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.ephron = Catalog.zohar)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (appeal : asks Catalog.abraham Catalog.heth)
    (value offer : Nat)
    (terms : offer = value) :
    asks Catalog.abraham Catalog.heth ∧ father (seller Catalog.machpelah) = Catalog.zohar ∧ ∀ n, n < value → n < offer := by
  rw [owner,terms]
  exact ⟨appeal,line,fun _ h => h⟩

/-! Gen.23.10 Gen.23.11 Gen.23.12 Gen.23.13 Gen.23.14 Gen.23.15 Gen.23.16 | ephron abraham heth | What was the field worth?
Ephron names four hundred sicles. Abraham weighs the sum before the children of Heth. This leaves no balance due on that price. -/
theorem fourHundred (price : Talmud.Person → Nat)
    (paid : Talmud.Person → Talmud.Person → Nat)
    (before : Talmud.Person → Talmud.Person → Prop)
    (quoted : price Catalog.ephron = 400)
    (weighed : paid Catalog.abraham Catalog.ephron = price Catalog.ephron)
    (hear : before Catalog.abraham Catalog.heth) :
    before Catalog.abraham Catalog.heth ∧ paid Catalog.abraham Catalog.ephron = 400 ∧ price Catalog.ephron - paid Catalog.abraham Catalog.ephron = 0 := by
  rw [weighed,quoted]
  exact ⟨hear,rfl,rfl⟩

/-! Gen.23.17 Gen.23.18 Gen.23.19 Gen.23.20 | ephron abraham heth machpelah sarah mamre hebron canaan | Who witnessed the purchase?
Ephron’s field and cave at Machpelah pass to Abraham in view of the children of Heth. The burial of Sara is located by Mambre, Hebron and Chanaan. Follow those nested descriptions to the region. -/
theorem madeSure (deed : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (terms : deed Catalog.ephron Catalog.abraham Catalog.heth = Catalog.machpelah)
    (grave : Talmud.Person → Catalog.Entry)
    (burial : grave Catalog.sarah = Catalog.machpelah)
    (facing town land : Catalog.Entry → Catalog.Entry)
    (a : facing Catalog.machpelah = Catalog.mamre)
    (b : town Catalog.mamre = Catalog.hebron)
    (c : land Catalog.hebron = Catalog.canaan) :
    grave Catalog.sarah = deed Catalog.ephron Catalog.abraham Catalog.heth ∧ land (town (facing (grave Catalog.sarah))) = Catalog.canaan := by
  rw [burial,terms,a,b,c]
  decide

/-! Gen.24.1 Gen.24.2 Gen.24.3 Gen.24.4 Gen.24.5 Gen.24.6 Gen.24.7 Gen.24.8 Gen.24.9 Gen.24.10 | abraham isaac mesopotamia canaan | What did the servant swear?
Abraham releases the servant if the woman refuses to travel. The warning against taking Isaac back there still holds. Compliance with one condition cannot authorize bringing him back. -/
theorem clearOfOath (willing bound : Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (forbids : Talmud.Person → Talmud.Person → Prop)
    (charge : forbids Catalog.abraham Catalog.isaac)
    (rule : forbids Catalog.abraham Catalog.isaac → ¬ returns Catalog.isaac Catalog.mesopotamia)
    (release : ¬ willing → ¬ bound)
    (choice : Talmud.Person → Catalog.Entry → Prop)
    (localRule : ¬ choice Catalog.isaac Catalog.canaan) :
    ¬ willing → ¬ bound ∧ ¬ returns Catalog.isaac Catalog.mesopotamia ∧ ¬ choice Catalog.isaac Catalog.canaan := by
  exact fun h => ⟨release h,rule charge,localRule⟩

/-! Gen.24.8 Gen.24.34 Gen.24.35 Gen.24.36 Gen.24.37 Gen.24.38 Gen.24.39 Gen.24.40 Gen.24.41 | abraham canaan sarah isaac | How does the servant tell his errand?
The servant describes Sara’s son and repeats Abraham’s restriction on the choice of a wife. The two accounts name different possible refusals. Either refusal suffices for release if the servant has come to the kindred. -/
theorem retold (charge report : Talmud.Person → Catalog.Entry)
    (first : charge Catalog.abraham = Catalog.canaan)
    (second : report Catalog.abraham = Catalog.canaan)
    (son : Talmud.Person → Talmud.Person)
    (line : son Catalog.sarah = Catalog.isaac)
    (woman family free : Prop)
    (a : ¬ woman → free)
    (b : ¬ family → free) :
    charge Catalog.abraham = report Catalog.abraham ∧ son Catalog.sarah = Catalog.isaac ∧ (¬ free → woman ∧ family) := by
  rw [first,second]
  exact ⟨rfl,line,fun h => ⟨Classical.byContradiction (fun w => h (a w)),Classical.byContradiction (fun f => h (b f))⟩⟩

/-! Gen.22.20 Gen.22.21 Gen.22.22 Gen.22.23 Gen.24.15 Gen.24.24 Gen.24.47 Gen.24.48 Gen.24.49 | rebekah bethuel nahor milcah abraham | Whose daughter is she?
The answer at the spring and the account in the house trace Rebecca through Bathuel to Nachor and Melcha. This is the same family about which Abraham had heard. -/
theorem rebekahLine (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (child : father Catalog.rebekah = Catalog.bethuel)
    (line : parents Catalog.bethuel = (Catalog.nahor,Catalog.milcah))
    (brother : Talmud.Person → Talmud.Person)
    (kin : brother Catalog.abraham = Catalog.nahor) :
    parents (father Catalog.rebekah) = (brother Catalog.abraham,Catalog.milcah) ∧ father Catalog.rebekah ≠ brother Catalog.abraham := by
  rw [child,line,kin]
  decide

/-! Gen.24.50 Gen.24.51 Gen.24.52 Gen.24.53 Gen.24.54 Gen.24.55 Gen.24.56 Gen.24.57 Gen.24.58 Gen.24.59 Gen.24.60 Gen.24.61 | laban bethuel rebekah abraham | Will she go?
Laban and Bathuel allow the marriage. Rebecca herself answers the question about going. A decision rule requiring the household’s leave and her assent still requires the latter after the two men have spoken. -/
theorem iWillGo (permit willing : Talmud.Person → Prop)
    (leavesForHouseOf : Talmud.Person → Talmud.Person → Prop)
    (one : permit Catalog.laban)
    (two : permit Catalog.bethuel)
    (rule : leavesForHouseOf Catalog.rebekah Catalog.abraham ↔ permit Catalog.laban ∧ permit Catalog.bethuel ∧ willing Catalog.rebekah)
    (answer : willing Catalog.rebekah) :
    (leavesForHouseOf Catalog.rebekah Catalog.abraham ↔ willing Catalog.rebekah) ∧ leavesForHouseOf Catalog.rebekah Catalog.abraham := by
  exact ⟨rule.trans ⟨fun h => h.2.2,fun h => ⟨one,two,h⟩⟩,rule.mpr ⟨one,two,answer⟩⟩

end Bible.GenesisPromise

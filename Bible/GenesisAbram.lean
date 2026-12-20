import Bible.Catalog

namespace Bible.GenesisAbram

-- Abraham's bargaining for Sodom: the numbers he names in turn.
def pleas : List Nat := [50, 45, 40, 30, 20, 10]

-- The ten nations promised in Genesis 15.
def tenNations : List String :=
  ["Cineans", "Cenezites", "Cedmonites", "Hethites", "Pherezites", "Raphaim", "Amorrhites", "Chanaanites",
   "Gergesites", "Jebusites"]

/-! Gen.11.26 Gen.11.32 Gen.12.1 Gen.12.2 Gen.12.3 Gen.12.4 Gen.12.5 Gen.12.6 Gen.12.7 Gen.12.8 Gen.12.9 | abraham sarah lot haran canaan shechem moreh bethel ai negeb | How old was Abram at the call?
The departure age is seventy-five. The itinerary names Sichem and the landmark Moreh, then the camp between Bethel and Hai. Counting Abram’s birth from Thare’s seventieth year would leave sixty years. Genesis 11 gives seventy for the opening of the list, so that calculation needs a premise. -/
theorem leftHaran (age : Talmud.Person → Nat)
    (birth : Nat)
    (party : Talmud.Person → List Talmud.Person)
    (way : Talmud.Person → List Catalog.Entry)
    (h : age Catalog.abraham = 75)
    (group : party Catalog.abraham = [Catalog.sarah,Catalog.lot])
    (route : way Catalog.abraham = [Catalog.haran,Catalog.canaan,Catalog.shechem,Catalog.moreh,Catalog.bethel,Catalog.ai,Catalog.negeb]) :
    Catalog.lot ∈ party Catalog.abraham ∧ (way Catalog.abraham).head? = some Catalog.haran ∧
    (way Catalog.abraham).getLast? = some Catalog.negeb ∧ (205 - (birth + age Catalog.abraham) = 60 ↔ birth = 70) := by
  rw [h,group,route]
  exact ⟨by decide,rfl,rfl,by omega⟩

/-! Gen.12.10 Gen.12.11 Gen.12.12 Gen.12.13 Gen.12.14 Gen.12.15 Gen.12.16 Gen.12.17 Gen.12.18 Gen.12.19 Gen.12.20 | egypt pharaoh-h6547g sarah abraham | Why did Abram call Sarai his sister?
Abram fears for his life in Egypt. Pharao takes Sarai, is struck with plagues and tells Abram to take her back. The order of dismissal undoes the separation, whatever the force of the word sister. -/
theorem restored (rules : Catalog.Entry → Talmud.Person)
    (took returned : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (king : rules Catalog.egypt = Catalog.«pharaoh-h6547g»)
    (act : took Catalog.«pharaoh-h6547g» Catalog.sarah Catalog.abraham)
    (order : returned (rules Catalog.egypt) Catalog.sarah Catalog.abraham) :
    ∃ p, p ≠ Catalog.abraham ∧ took p Catalog.sarah Catalog.abraham ∧ returned p Catalog.sarah Catalog.abraham := by
  rw [king] at order
  exact ⟨_,by decide,act,order⟩

/-! Gen.12.8 Gen.13.1 Gen.13.2 Gen.13.3 Gen.13.4 | abraham lot egypt negeb bethel ai | Where did Abram return?
On the way back from Egypt through the south with Lot, Abram reaches the same camp. Two independent bearings identify it and recover the earlier place of worship. -/
theorem samePlace (route : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (camp : Talmud.Person → Nat → Catalog.Entry × Catalog.Entry)
    (returning : route Catalog.abraham Catalog.lot = [Catalog.egypt,Catalog.negeb])
    (outward : camp Catalog.abraham 1 = (Catalog.bethel,Catalog.ai))
    (back : camp Catalog.abraham 2 = (Catalog.bethel,Catalog.ai)) :
    Catalog.egypt ∉ [Catalog.bethel,Catalog.ai] ∧ Catalog.negeb ∈ route Catalog.abraham Catalog.lot ∧ camp Catalog.abraham 1 = camp Catalog.abraham 2 := by
  rw [returning,outward,back]
  decide

/-! Gen.13.5 Gen.13.6 Gen.13.7 Gen.13.8 Gen.13.9 | canaan perizzites abraham lot | How was the strife ended?
Abram gives Lot the first choice amid a quarrel over space. The two herds take opposite directions even with the Chanaanite and Pherezite already in the country. -/
theorem leftOrRight (left : Talmud.Person → Bool)
    (residents : List Catalog.Entry)
    (here : residents = [Catalog.canaan,Catalog.perizzites])
    (offer : left Catalog.abraham = !left Catalog.lot) :
    residents.Nodup ∧ left Catalog.abraham ≠ left Catalog.lot := by
  rw [here,offer]
  cases left Catalog.lot <;> decide

/-! Gen.13.12 Gen.13.13 Gen.13.14 Gen.13.15 Gen.13.16 Gen.13.18 | lot sodom abraham mamre hebron | How large is the promise?
Lot has settled near Sodom and Abram pitches at Mambre in Hebron. The comparison with dust transfers a bound on counting in one direction. If the seed can be numbered only when dust can be numbered, uncountable dust rules out a count of the seed. -/
theorem asTheDust (camp : Talmud.Person → Catalog.Entry)
    (district : Catalog.Entry → Catalog.Entry)
    (east : camp Catalog.lot = Catalog.sodom)
    (west : camp Catalog.abraham = Catalog.mamre)
    (whereabouts : district Catalog.mamre = Catalog.hebron)
    (numbered : Talmud.Person → Nat → Prop)
    (dust : Nat → Prop)
    (limit : ∀ n, numbered Catalog.abraham n → ∃ m, dust m) :
    camp Catalog.abraham ≠ camp Catalog.lot ∧ district (camp Catalog.abraham) = Catalog.hebron ∧
    ((¬ ∃ m, dust m) → ¬ ∃ n, numbered Catalog.abraham n) := by
  rw [east,west]
  exact ⟨by decide,whereabouts,fun no ⟨n,h⟩ => no (limit n h)⟩

/-! Gen.14.1 Gen.14.2 Gen.14.8 Gen.14.9 | amraphel babylon arioch-h0746a ellasar chedorlaomer elam tidal goiim bera sodom birsha gomorrah shinab admah shemeber zeboiim zoar | How many kings fought?
The same four kings appear twice in different orders. The five local thrones include Bala or Segor, whose ruler goes unnamed. Counting only personal names would lose that throne. -/
theorem fourAgainstFive (east again : List (Talmud.Person × Catalog.Entry))
    (plain : List (Option Talmud.Person × Catalog.Entry))
    (a : east = [(Catalog.amraphel,Catalog.babylon),(Catalog.«arioch-h0746a»,Catalog.ellasar),(Catalog.chedorlaomer,Catalog.elam),(Catalog.tidal,Catalog.goiim)])
    (b : again = [(Catalog.chedorlaomer,Catalog.elam),(Catalog.tidal,Catalog.goiim),(Catalog.amraphel,Catalog.babylon),(Catalog.«arioch-h0746a»,Catalog.ellasar)])
    (c : plain = [(some Catalog.bera,Catalog.sodom),(some Catalog.birsha,Catalog.gomorrah),(some Catalog.shinab,Catalog.admah),(some Catalog.shemeber,Catalog.zeboiim),(none,Catalog.zoar)]) :
    again = east.drop 2 ++ east.take 2 ∧ (plain.map Prod.snd).Nodup ∧
    east.length + plain.length = 9 ∧ (plain.filterMap Prod.fst).length = east.length ∧ east.length < plain.length := by
  rw [a,b,c]
  decide

/-! Gen.14.4 Gen.14.5 Gen.14.6 | chedorlaomer rephaim ashteroth-karnaim zuzim ham-h1990 emim shaveh kiriathaim | When did the revolt and the war come?
Twelve years of service precede revolt in year thirteen and the expedition in year fourteen. The first three encounters pair peoples and places. Save is qualified by Cariathaim here. -/
theorem fourteenth (service campaign : Talmud.Person → Nat)
    (years : service Catalog.chedorlaomer = 12)
    (attack : campaign Catalog.chedorlaomer = service Catalog.chedorlaomer + 2)
    (encounters : Talmud.Person → List (Catalog.Entry × Catalog.Entry))
    (first : encounters Catalog.chedorlaomer = [(Catalog.rephaim,Catalog.«ashteroth-karnaim»),(Catalog.zuzim,Catalog.«ham-h1990»),(Catalog.emim,Catalog.shaveh)])
    (district : Catalog.Entry → Catalog.Entry)
    (third : district Catalog.shaveh = Catalog.kiriathaim) :
    campaign Catalog.chedorlaomer = 14 ∧ ∃ p ∈ encounters Catalog.chedorlaomer, p.1 = Catalog.emim ∧ district p.2 = Catalog.kiriathaim := by
  rw [attack,years,first]
  exact ⟨rfl,⟨(Catalog.emim,Catalog.shaveh),by decide,rfl,third⟩⟩

/-! Gen.14.3 Gen.14.8 Gen.14.9 Gen.14.10 Gen.14.11 Gen.14.12 Gen.14.13 | sodom gomorrah admah zeboiim zoar siddim-valley salt-sea lot | Did the larger side win?
Five local kings face four invaders at the valley of Siddim by the salt sea. The fall of Sodom and Gomorrha and the capture of Lot refute a rule guaranteeing the larger coalition the safety of its residents. -/
theorem fewerWon (localSide : List Catalog.Entry)
    (cities : localSide = [Catalog.sodom,Catalog.gomorrah,Catalog.admah,Catalog.zeboiim,Catalog.zoar])
    (valley : Catalog.Entry → Catalog.Entry)
    (sea : valley Catalog.«siddim-valley» = Catalog.«salt-sea»)
    (dwells : Talmud.Person → Catalog.Entry)
    (resident : dwells Catalog.lot = Catalog.sodom)
    (taken : Talmud.Person → Prop)
    (prisoner : taken Catalog.lot) :
    valley Catalog.«siddim-valley» = Catalog.«salt-sea» ∧ ¬ (4 < localSide.length → ∀ p, dwells p ∈ localSide → ¬ taken p) := by
  refine ⟨sea,fun safe => ?_⟩
  rw [cities] at safe
  exact safe (by decide) Catalog.lot (by rw [resident]; decide) prisoner

/-! Gen.14.14 Gen.14.15 Gen.14.16 | abraham dan hobah damascus lot | How many went with Abram?
Abram musters 318 men of his house. The pursuit goes to Dan and then to Hoba on the far side of Damascus. The rescued Lot is distinct from the leader of the pursuit. -/
theorem threeHundredEighteen (force : Talmud.Person → Nat)
    (count : force Catalog.abraham = 318)
    (pursuit : Talmud.Person → List Catalog.Entry)
    (march : pursuit Catalog.abraham = [Catalog.dan,Catalog.hobah])
    (beyond : Catalog.Entry → Catalog.Entry → Prop)
    (endPoint : beyond Catalog.hobah Catalog.damascus)
    (rescued : Talmud.Person → Talmud.Person → Prop)
    (kin : rescued Catalog.abraham Catalog.lot) :
    300 < force Catalog.abraham ∧ force Catalog.abraham < 320 ∧
    (∃ place ∈ pursuit Catalog.abraham, beyond place Catalog.damascus) ∧ (∃ p, p ≠ Catalog.abraham ∧ rescued Catalog.abraham p) := by
  rw [count,march]
  exact ⟨by decide,by decide,⟨_,by decide,endPoint⟩,⟨_,by decide,kin⟩⟩

/-! Gen.14.17 Gen.14.18 Gen.14.19 Gen.14.20 | melchizedek jerusalem abraham sodom | What did Abram give Melchisedech?
The king of Sodom comes to meet Abram. Melchisedech, king of Salem, blesses him. On the reading in which Abram gives him a tenth, count whole units and retain the remainder. -/
theorem tithe (king : Talmud.Person → Catalog.Entry)
    (office : king Catalog.melchizedek = Catalog.jerusalem)
    (amount : Nat)
    (gives : Talmud.Person → Talmud.Person → Nat)
    (gift : gives Catalog.abraham Catalog.melchizedek = amount / 10) :
    king Catalog.melchizedek ≠ Catalog.sodom ∧ 10 * gives Catalog.abraham Catalog.melchizedek ≤ amount ∧ amount < 10 * (gives Catalog.abraham Catalog.melchizedek + 1) := by
  rw [office,gift]
  exact ⟨by decide,by omega,by omega⟩

/-! Gen.14.13 Gen.14.21 Gen.14.22 Gen.14.23 Gen.14.24 | abraham aner eshcol mamre-h4471h sodom | What did Abram keep?
Abram refuses the king of Sodom’s goods. Food already consumed and the shares of the three allies must be removed before computing the return. The allies include Mambre the man. -/
theorem keptNothing (allies : Talmud.Person → List Talmud.Person)
    (pact : allies Catalog.abraham = [Catalog.aner,Catalog.eshcol,Catalog.«mamre-h4471h»])
    (spoil eaten shares : Nat)
    (limit : eaten + shares ≤ spoil)
    (returned : Talmud.Person → Catalog.Entry → Nat)
    (account : returned Catalog.abraham Catalog.sodom = spoil - (eaten + shares)) :
    Catalog.abraham ∉ allies Catalog.abraham ∧ (allies Catalog.abraham).Nodup ∧ returned Catalog.abraham Catalog.sodom + eaten + shares = spoil := by
  rw [pact,account]
  exact ⟨by decide,by decide,by omega⟩

/-! Gen.15.1 Gen.15.2 Gen.15.3 Gen.15.4 Gen.15.5 Gen.15.6 | eliezer-h0461g damascus abraham | Who will be the heir?
Abram names Eliezer of Damascus while discussing his lack of children. The answer excludes this candidate and requires a child of Abram. An heir satisfying that answer cannot also be the excluded Eliezer. -/
theorem notTheSteward (home : Talmud.Person → Catalog.Entry)
    (place : home Catalog.«eliezer-h0461g» = Catalog.damascus)
    (heir child : Talmud.Person → Talmud.Person → Prop)
    (excluded : ¬ heir Catalog.abraham Catalog.«eliezer-h0461g»)
    (answer : ∃ p, heir Catalog.abraham p ∧ child Catalog.abraham p) :
    ∃ p, child Catalog.abraham p ∧ ∃ q, home q = Catalog.damascus ∧ p ≠ q := by
  obtain ⟨p,h,c⟩ := answer
  exact ⟨p,c,_,place,fun eq => excluded (eq ▸ h)⟩

/-! Gen.15.7 Gen.15.8 Gen.15.9 Gen.15.10 Gen.15.11 | abraham ur chaldea | What did Abram divide?
After the reminder of the departure from Ur of the Chaldees, Abram divides the three larger offerings and leaves the two birds whole. Count each half once and each whole bird once. -/
theorem divided (origin : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (source : origin Catalog.abraham = Catalog.ur)
    (land : region Catalog.ur = Catalog.chaldea)
    (parts : Talmud.Person → List Nat)
    (arrangement : parts Catalog.abraham = [2,2,2,1,1]) :
    region (origin Catalog.abraham) = Catalog.chaldea ∧ (parts Catalog.abraham).length = 5 ∧ (parts Catalog.abraham).sum = 8 := by
  rw [source,arrangement]
  exact ⟨land,rfl,rfl⟩

/-! Gen.15.12 Gen.15.13 Gen.15.14 Gen.15.15 Gen.15.16 | abraham amorites | How long is the bondage?
The vision assigns four hundred years to the affliction and the return to a fourth generation. The delay is connected with the iniquities of the Amorrhites. An average of a hundred years follows only if both measures cover the same span in four equal parts. -/
theorem fourGenerations (delay : Talmud.Person → Catalog.Entry → Nat)
    (generation : Nat)
    (vision : delay Catalog.abraham Catalog.amorites = 4) :
    delay Catalog.abraham Catalog.amorites * generation = 400 ↔ generation = 100 := by
  rw [vision]
  omega

/-! Gen.15.17 Gen.15.18 Gen.15.19 Gen.15.20 Gen.15.21 | abraham egypt euphrates kenite kenizzites kadmonites heth perizzites rephaim amorites canaan girgashite jebusites | How many nations are given?
The grant to Abram runs from the river of Egypt to the Euphrates. Read the ten names in their three verse groups. The Hethites are indexed under their ancestor Heth. -/
theorem tenGiven (limits : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (boundary : limits Catalog.abraham = (Catalog.egypt,Catalog.euphrates)) :
    let nations : List (Sum Talmud.Person Catalog.Entry) := [.inr Catalog.kenite,.inr Catalog.kenizzites,.inr Catalog.kadmonites,.inl Catalog.heth,.inr Catalog.perizzites,.inr Catalog.rephaim,.inr Catalog.amorites,.inr Catalog.canaan,.inr Catalog.girgashite,.inr Catalog.jebusites]
    (limits Catalog.abraham).1 ≠ (limits Catalog.abraham).2 ∧ nations.length = tenNations.length ∧ nations.length = 10 ∧ nations.Nodup := by
  rw [boundary]
  decide

/-! Gen.12.4 Gen.16.1 Gen.16.2 Gen.16.3 Gen.16.4 Gen.16.5 Gen.16.6 Gen.16.8 | abraham canaan hagar egypt sarah | Why did Agar flee?
After ten years in Chanaan, Sarai gives her Egyptian maid Agar to Abram. When Sarai deals harshly with her, Agar flees. On a starting age of seventy-five, the ten years bring Abram to eighty-five. -/
theorem tenYears (stay : Talmud.Person → Catalog.Entry → Nat)
    (origin : Talmud.Person → Catalog.Entry)
    (flees : Talmud.Person → Talmud.Person → Prop)
    (years : stay Catalog.abraham Catalog.canaan = 10)
    (maid : origin Catalog.hagar = Catalog.egypt)
    (flight : flees Catalog.hagar Catalog.sarah) :
    75 + stay Catalog.abraham Catalog.canaan = 85 ∧ ∃ p, origin p ≠ Catalog.canaan ∧ flees p Catalog.sarah := by
  rw [years]
  exact ⟨rfl,⟨Catalog.hagar,by rw [maid]; decide,flight⟩⟩

/-! Gen.16.11 Gen.16.15 Gen.16.16 | hagar ishmael abraham | How old was Abram when Ismael was born?
Agar is told the name by the spring. Abram gives the child that name at the birth. The age of eighty-six is one more than the count after ten years in Chanaan. -/
theorem ishmaelBorn (announce name : Talmud.Person → Talmud.Person)
    (age : Talmud.Person → Talmud.Person → Nat)
    (word : announce Catalog.hagar = Catalog.ishmael)
    (act : name Catalog.abraham = Catalog.ishmael)
    (year : age Catalog.abraham Catalog.ishmael = 86) :
    announce Catalog.hagar = name Catalog.abraham ∧ age Catalog.abraham (name Catalog.abraham) - (75 + 10) = 1 := by
  rw [word,act,year]
  decide

/-! Gen.16.16 Gen.17.1 Gen.17.2 Gen.17.3 Gen.17.4 Gen.17.5 Gen.17.6 | abraham | Why is his name changed?
The covenant speech changes Abram’s name to Abraham at ninety-nine. The name changes while the person remains the same. Compare the age at Ismael’s birth with the age at this speech. -/
theorem thirteenYears (bearer : String → Talmud.Person)
    (age : Talmud.Person → Nat)
    (earlier : bearer "Abram" = Catalog.abraham)
    (later : bearer "Abraham" = Catalog.abraham)
    (now : age Catalog.abraham = 99) :
    bearer "Abram" = bearer "Abraham" ∧ age (bearer "Abraham") - 86 = 13 := by
  rw [earlier,later,now]
  decide

/-! Gen.17.8 Gen.17.9 Gen.17.11 Gen.17.12 Gen.17.13 | abraham canaan | When is the child circumcised?
The promise of Chanaan accompanies a rule for the household of Abraham. Birth counts as the first day, so the eighth day is seven days after it, even for a child born at the end of a week. -/
theorem eighthDay (grant : Talmud.Person → Catalog.Entry)
    (land : grant Catalog.abraham = Catalog.canaan)
    (born due : Nat)
    (rule : due = born + 7) :
    grant Catalog.abraham = Catalog.canaan ∧ due - born + 1 = 8 ∧ due % 7 = born % 7 := by
  exact ⟨land,by omega,by omega⟩

/-! Gen.17.15 Gen.17.16 Gen.17.17 Gen.17.18 Gen.17.19 Gen.17.20 Gen.17.21 | sarah isaac abraham ishmael | With whom is the covenant kept?
Sarai receives the name Sara and is promised Isaac within a year. Ismael also receives a blessing. The two blessings alone do not put Ismael in Isaac’s place in the promise to Sara. -/
theorem nextYear (child : Talmud.Person → Talmud.Person)
    (chosen : Talmud.Person → Talmud.Person)
    (blessed : Talmud.Person → Prop)
    (son : child Catalog.sarah = Catalog.isaac)
    (line : chosen Catalog.abraham = Catalog.isaac)
    (other : blessed Catalog.ishmael) :
    chosen Catalog.abraham = child Catalog.sarah ∧ (∃ p, blessed p ∧ p ≠ chosen Catalog.abraham) ∧ 99 + 1 = 100 := by
  rw [son,line]
  exact ⟨rfl,⟨_,other,by decide⟩,rfl⟩

/-! Gen.17.22 Gen.17.23 Gen.17.24 Gen.17.25 Gen.17.26 Gen.17.27 | abraham ishmael | How old were they at their circumcision?
Abraham and Ismael are circumcised on the same day, aged ninety-nine and thirteen. The eighty-six year difference agrees with the age at Ismael’s birth. -/
theorem sameDay (day age : Talmud.Person → Nat)
    (father : age Catalog.abraham = 99)
    (son : age Catalog.ishmael = 13)
    (common : day Catalog.abraham = day Catalog.ishmael) :
    ∃ p q, day p = day q ∧ p ≠ q ∧ age p - age q = 86 := by
  exact ⟨_,_,common,by decide,by rw [father,son]⟩

/-! Gen.18.1 Gen.18.2 Gen.18.6 Gen.18.7 Gen.18.8 | mamre abraham sarah | How much flour did Sara knead?
At Mambre Abraham orders Sara to use three measures for the visitors. If the three have equal shares, each share amounts to one measure. -/
theorem threeMeasures (host : Catalog.Entry → Talmud.Person)
    (asks : Talmud.Person → Talmud.Person → Nat)
    (tent : host Catalog.mamre = Catalog.abraham)
    (order : asks Catalog.abraham Catalog.sarah = 3)
    (share : Nat) :
    3 * share = asks (host Catalog.mamre) Catalog.sarah ↔ share = 1 := by
  rw [tent,order]
  omega

/-! Gen.17.17 Gen.18.9 Gen.18.10 Gen.18.11 Gen.18.12 Gen.18.13 Gen.18.14 Gen.18.15 | abraham sarah | Why did Sara laugh?
The laughter is set beside the promise of a child at the appointed time. Use the ages in Abraham’s question in chapter seventeen for that future birth. One year earlier the corresponding ages would be ninety-nine and eighty-nine. -/
theorem saraAge (thenAge nowAge : Talmud.Person → Nat)
    (father : thenAge Catalog.abraham = 100)
    (mother : thenAge Catalog.sarah = 90)
    (year : ∀ p, thenAge p = nowAge p + 1) :
    nowAge Catalog.abraham = 99 ∧ nowAge Catalog.sarah = 89 ∧ nowAge Catalog.abraham - nowAge Catalog.sarah = 10 := by
  have := year Catalog.abraham
  have := year Catalog.sarah
  omega

/-! Gen.18.16 Gen.18.17 Gen.18.18 Gen.18.19 Gen.18.20 Gen.18.21 Gen.18.22 Gen.18.23 Gen.18.24 Gen.18.25 Gen.18.26 | abraham sodom gomorrah | Will the just perish with the wicked?
The cry concerns both Sodom and Gomorrha. The first answer promises to spare Sodom if fifty just people are found there. Under that answer, failure to spare Sodom excludes a count of fifty or more there. -/
theorem spareForFifty (heard : Talmud.Person → List Catalog.Entry)
    (charge : heard Catalog.abraham = [Catalog.sodom,Catalog.gomorrah])
    (just : Catalog.Entry → Nat)
    (spared : Catalog.Entry → Prop)
    (pledge : 50 ≤ just Catalog.sodom → spared Catalog.sodom) :
    pleas.head? = some 50 ∧ Catalog.sodom ∈ heard Catalog.abraham ∧ (¬ spared Catalog.sodom → just Catalog.sodom < 50) := by
  rw [charge]
  exact ⟨rfl,by decide,fun no => Nat.lt_of_not_ge (fun h => no (pledge h))⟩

/-! Gen.18.24 Gen.18.26 Gen.18.27 Gen.18.28 Gen.18.29 Gen.18.30 Gen.18.31 Gen.18.32 Gen.18.33 | abraham sodom | How far did Abraham bargain?
The six requests fall from fifty to ten, twice by five and then by ten. Under the last concession a count meeting any earlier threshold also meets the last one. -/
theorem descending (requests : Talmud.Person → Catalog.Entry → List Nat)
    (appeal : requests Catalog.abraham Catalog.sodom = pleas)
    (count : Nat) :
    (requests Catalog.abraham Catalog.sodom).length = 6 ∧ (requests Catalog.abraham Catalog.sodom).getLast? = some 10 ∧
    ((∃ n ∈ requests Catalog.abraham Catalog.sodom, n ≤ count) ↔ 10 ≤ count) := by
  rw [appeal]
  refine ⟨rfl,rfl,?_⟩
  simp [pleas]
  omega

/-! Gen.19.1 Gen.19.2 Gen.19.3 Gen.19.4 Gen.19.5 Gen.19.6 Gen.19.7 Gen.19.8 Gen.19.9 Gen.19.10 Gen.19.11 | lot sodom | How many angels came to Sodom?
Two angels arrive in Sodom and Lot takes them into his house. The number alone permits the same entry twice. Distinctness is a separate condition. -/
theorem twoAngels (guests : Talmud.Person → List Nat)
    (gate : Talmud.Person → Catalog.Entry)
    (place : gate Catalog.lot = Catalog.sodom)
    (pair : (guests Catalog.lot).length = 2)
    (different : (guests Catalog.lot).Nodup) :
    gate Catalog.lot = Catalog.sodom ∧ ∃ a b, a ≠ b ∧ guests Catalog.lot = [a,b] := by
  refine ⟨place,?_⟩
  revert pair different
  generalize guests Catalog.lot = l
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => simp
  | [a,b] => simp

/-! Gen.19.12 Gen.19.13 Gen.19.14 Gen.19.15 Gen.19.16 Gen.19.17 Gen.19.18 Gen.19.19 | sodom lot a-wife-of-lot daughter1-of-lot daughter2-of-lot | How many were brought out?
The rescuers take Lot, his wife and his two daughters by the hands. The sons-in-law, who took the warning for a joke, do not increase the count of the group led out. -/
theorem fourOut (party : Catalog.Entry → List Talmud.Person)
    (led : party Catalog.sodom = [Catalog.lot,Catalog.«a-wife-of-lot»,Catalog.«daughter1-of-lot»,Catalog.«daughter2-of-lot»]) :
    (party Catalog.sodom).Nodup ∧ (party Catalog.sodom).length = 4 ∧ (party Catalog.sodom).tail.length = 3 := by
  rw [led]
  decide

/-! Gen.19.15 Gen.19.21 Gen.19.22 Gen.19.23 Gen.19.24 Gen.19.25 Gen.19.26 Gen.19.30 | lot zoar a-wife-of-lot daughter1-of-lot daughter2-of-lot sodom gomorrah | Who reached Segor?
Lot reaches Segor before the overthrow. His wife looks back and becomes a pillar of salt. Removing her from the company leaves the three who later live in the cave. -/
theorem threeRemained (refuge : Talmud.Person → Catalog.Entry)
    (arrival : refuge Catalog.lot = Catalog.zoar)
    (company : List Talmud.Person)
    (group : company = [Catalog.lot,Catalog.«a-wife-of-lot»,Catalog.«daughter1-of-lot»,Catalog.«daughter2-of-lot»]) :
    refuge Catalog.lot ∉ [Catalog.sodom,Catalog.gomorrah] ∧ company.erase Catalog.«a-wife-of-lot» = [Catalog.lot,Catalog.«daughter1-of-lot»,Catalog.«daughter2-of-lot»] ∧ (company.erase Catalog.«a-wife-of-lot»).length = 3 := by
  rw [arrival,group]
  decide

/-! Gen.19.27 Gen.19.28 Gen.19.29 | abraham sodom gomorrah lot | What did Abraham see?
Abraham sees the smoke over both cities. The explanation of Lot’s escape identifies Abraham as the one remembered and Lot as the one delivered. This gives an instance of distinct persons in the two roles. -/
theorem remembered (sees : Talmud.Person → List Catalog.Entry)
    (view : sees Catalog.abraham = [Catalog.sodom,Catalog.gomorrah])
    (remembered sentOut : Talmud.Person → Prop)
    (cause : remembered Catalog.abraham)
    (effect : sentOut Catalog.lot) :
    ∃ p q, remembered p ∧ sentOut q ∧ p ≠ q ∧ (sees p).length = 2 := by
  exact ⟨_,_,cause,effect,by decide,by rw [view]; rfl⟩

/-! Gen.19.30 Gen.19.31 Gen.19.32 Gen.19.34 Gen.19.35 Gen.19.36 Gen.19.37 Gen.19.38 | lot zoar daughter1-of-lot moab-h4124h daughter2-of-lot ben-ammi moab ammon | Which peoples came from Lot?
Lot leaves Segor for the mountain. Assign the two sons to the daughters in birth order, then distinguish each son from the people whose descent the narrative traces through him. -/
theorem twoPeoples (leaves : Talmud.Person → Catalog.Entry)
    (out : leaves Catalog.lot = Catalog.zoar)
    (son : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (elder : son Catalog.«daughter1-of-lot» = Catalog.«moab-h4124h»)
    (younger : son Catalog.«daughter2-of-lot» = Catalog.«ben-ammi»)
    (a : people Catalog.«moab-h4124h» = Catalog.moab)
    (b : people Catalog.«ben-ammi» = Catalog.ammon) :
    [ Catalog.«daughter1-of-lot»,Catalog.«daughter2-of-lot» ].map (people ∘ son) = [Catalog.moab,Catalog.ammon] ∧ leaves Catalog.lot ∉ [Catalog.moab,Catalog.ammon] ∧ son Catalog.«daughter1-of-lot» ≠ son Catalog.«daughter2-of-lot» := by
  simp only [List.map,Function.comp_apply,elder,younger,a,b,out]
  decide

end Bible.GenesisAbram

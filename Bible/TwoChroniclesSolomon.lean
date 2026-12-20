import Bible.Catalog

namespace Bible.TwoChroniclesSolomon

-- Solomon’s workforce from the proselytes (2:17–18).
def bearers : Nat := 70000
def hewers : Nat := 80000
def overseers : Nat := 3600

-- The petitions of the dedication prayer (6:22–39).
def petitions : List String := ["oath", "defeat", "drought", "famine", "stranger", "war", "captivity"]

/-! 2Ch.1.1 2Ch.1.2 2Ch.1.3 2Ch.1.4 2Ch.1.5 2Ch.1.6 | solomon israel gibeon moses david kiriath-jearim jerusalem bezalel uri hur | Where did Solomon go to sacrifice?
Solomon takes Israel to Gabaon, where the altar of Beseleel stands before the tabernacle of Moses. David had already moved the ark from Cariathiarim to Jerusalem. The altar and the ark are at distinct places. -/
theorem gabaon (leads : Talmud.Person → Talmud.Person → Catalog.Entry)
    (tent altar : Talmud.Person → Catalog.Entry)
    (moved : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (offered : Talmud.Person → Catalog.Entry → Nat)
    (a : leads Catalog.solomon Catalog.israel = Catalog.gibeon ∧ tent Catalog.moses = Catalog.gibeon)
    (b : moved Catalog.david Catalog.«kiriath-jearim» = Catalog.jerusalem)
    (c : altar Catalog.bezalel = Catalog.gibeon ∧ father Catalog.bezalel = Catalog.uri ∧ father Catalog.uri = Catalog.hur)
    (d : offered Catalog.solomon Catalog.gibeon = 1000) :
    let place := leads Catalog.solomon Catalog.israel
    place = tent Catalog.moses ∧ place = altar Catalog.bezalel ∧ place ≠ moved Catalog.david Catalog.«kiriath-jearim» ∧
    father (father Catalog.bezalel) = Catalog.hur ∧ offered Catalog.solomon place = 10*100 := by
  dsimp only
  rw [a.1,a.2,b,c.1,c.2.1,c.2.2,d]
  decide

/-! 2Ch.1.7 2Ch.1.8 2Ch.1.9 2Ch.1.10 2Ch.1.11 2Ch.1.12 2Ch.1.13 | israel david solomon gibeon jerusalem | What did Solomon ask?
Solomon succeeds David over Israel. His request at Gabaon concerns wisdom and knowledge. Both are granted, along with three further gifts. He returns to Jerusalem. -/
theorem wisdom (king : Talmud.Person → Talmud.Person → Talmud.Person)
    (asked granted : Talmud.Person → List String)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (a : king Catalog.israel Catalog.david = Catalog.solomon)
    (b : asked Catalog.solomon = ["wisdom","knowledge"])
    (c : granted Catalog.solomon = asked Catalog.solomon ++ ["riches","wealth","glory"])
    (d : route Catalog.solomon = (Catalog.gibeon,Catalog.jerusalem)) :
    let k := king Catalog.israel Catalog.david
    (granted k).take 2 = asked k ∧ (granted k).length = (asked k).length + 3 ∧
    "glory" ∈ granted k ∧ "glory" ∉ asked k ∧ (route k).1 ≠ (route k).2 := by
  dsimp only
  rw [a,c,b,d]
  decide

/-! 2Ch.1.14 2Ch.1.15 2Ch.1.16 2Ch.1.17 | solomon jerusalem shephelah egypt kue heth syria | How many chariots?
Egypt and Coa supply horses and the account also mentions trade with the Hethite and Syrian kings. The quoted chariot price equals four horse prices. The statement of 1,400 chariots and 12,000 horsemen does not say that all the horses were acquired at this price. -/
theorem chariots (forces : Talmud.Person → Nat × Nat)
    (station : Talmud.Person → Catalog.Entry)
    (plains : Catalog.Entry → Catalog.Entry)
    (sources : Talmud.Person → List Catalog.Entry)
    (traders : List (Sum Talmud.Person Catalog.Entry))
    (car horse : Nat)
    (a : forces Catalog.solomon = (1400,12000) ∧ station Catalog.solomon = Catalog.jerusalem)
    (b : plains Catalog.jerusalem = Catalog.shephelah ∧ sources Catalog.solomon = [Catalog.egypt,Catalog.kue])
    (c : traders = [.inl Catalog.heth,.inr Catalog.syria] ∧ car = 600 ∧ horse = 150) :
    traders.length = 2 ∧ car = 4 * horse ∧ (sources Catalog.solomon).length = 2 ∧
    plains (station Catalog.solomon) ∉ sources Catalog.solomon ∧ 4*(forces Catalog.solomon).1 < (forces Catalog.solomon).2 := by
  rw [a.1,a.2,b.1,b.2,c.1,c.2.1,c.2.2]
  decide

/-! 2Ch.2.1 2Ch.2.2 2Ch.2.3 2Ch.2.4 2Ch.2.5 2Ch.2.6 | tyre hiram david solomon israel sabbath | Who can build God a worthy house?
Solomon appeals to Hiram of Tyre by recalling the earlier gift of cedar to David. The request for a place for offerings in Israel, including on the sabbath, stands alongside the claim that even the heavens cannot contain God. -/
theorem worthy (king : Catalog.Entry → Talmud.Person)
    (sent asks : Talmud.Person → Talmud.Person → Prop)
    (offer : Talmud.Person → Catalog.Entry → Prop)
    (heavensContain houseContains : Prop)
    (a : king Catalog.tyre = Catalog.hiram ∧ sent Catalog.hiram Catalog.david ∧ asks Catalog.solomon Catalog.hiram)
    (b : offer Catalog.israel Catalog.sabbath)
    (c : ¬ heavensContain)
    (d : houseContains → heavensContain) :
    ∃ p, king Catalog.tyre = p ∧ sent p Catalog.david ∧ asks Catalog.solomon p ∧ offer Catalog.israel Catalog.sabbath ∧ ¬ houseContains := by
  exact ⟨_,a.1,a.2.1,a.2.2,b,fun h => c (d h)⟩

/-! 2Ch.2.7 2Ch.2.8 2Ch.2.9 2Ch.2.10 | david judah jerusalem lebanon | What did Solomon offer Hiram’s woodcutters?
David provided workers in Juda and Jerusalem. The cutters in Libanus are promised wheat and barley in cores and wine and oil in measures. Each pair totals forty thousand in its own unit. -/
theorem provisions (workers : Talmud.Person → Talmud.Person → Catalog.Entry)
    (grain liquids : Catalog.Entry → Nat × Nat)
    (a : workers Catalog.david Catalog.judah = Catalog.jerusalem)
    (b : grain Catalog.lebanon = (20000,20000) ∧ liquids Catalog.lebanon = (20000,20000)) :
    workers Catalog.david Catalog.judah ≠ Catalog.lebanon ∧ (grain Catalog.lebanon).1 + (grain Catalog.lebanon).2 = 40000 ∧
    (liquids Catalog.lebanon).1 + (liquids Catalog.lebanon).2 = 40000 := by
  rw [a,b.1,b.2]
  decide

/-! 2Ch.2.11 2Ch.2.12 2Ch.2.13 2Ch.2.14 2Ch.2.15 2Ch.2.16 | tyre hiram israel david solomon hiram-h2438h dan lebanon joppa jerusalem | Whom did Hiram send?
Hiram of Tyre sends the craftsman of the same name to David’s son. The artisan’s mother is of Dan and his father a Tyrian. The king promises floats from Libanus to Joppe. Solomon takes responsibility for the remaining journey to Jerusalem. -/
theorem skilled (king : Catalog.Entry → Talmud.Person)
    (heir : Talmud.Person → Talmud.Person → Talmud.Person)
    (sends : Talmud.Person → Talmud.Person → Talmud.Person)
    (maternal paternal : Talmud.Person → Catalog.Entry)
    (bySea onward : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (a : king Catalog.tyre = Catalog.hiram ∧ heir Catalog.israel Catalog.david = Catalog.solomon)
    (b : sends Catalog.hiram Catalog.solomon = Catalog.«hiram-h2438h»)
    (c : maternal Catalog.«hiram-h2438h» = Catalog.dan ∧ paternal Catalog.«hiram-h2438h» = Catalog.tyre)
    (d : bySea Catalog.hiram Catalog.lebanon = Catalog.joppa ∧ onward Catalog.solomon Catalog.joppa = Catalog.jerusalem) :
    let sender := king Catalog.tyre
    let receiver := heir Catalog.israel Catalog.david
    let craftsman := sends sender receiver
    sender ≠ craftsman ∧ maternal craftsman ≠ paternal craftsman ∧
    king (paternal craftsman) = sender ∧ onward receiver (bySea sender Catalog.lebanon) = Catalog.jerusalem := by
  dsimp only
  rw [a.1,a.2,b,c.1,c.2,a.1,d.1,d.2]
  decide

/-! 2Ch.2.2 2Ch.2.17 2Ch.2.18 | david solomon israel | How many proselytes were numbered?
Solomon’s count in Israel follows David’s. The 70,000 bearers and 80,000 hewers leave exactly 3,600 of the 153,600 for oversight. -/
theorem proselytes (after : Talmud.Person → Talmud.Person)
    (count : Talmud.Person → Talmud.Person → Nat)
    (a : after Catalog.david = Catalog.solomon)
    (b : count Catalog.solomon Catalog.israel = 153600) :
    count (after Catalog.david) Catalog.israel = bearers + hewers + overseers ∧
    ∀ n, bearers + hewers + n = count Catalog.solomon Catalog.israel → n = overseers := by
  rw [a,b]
  refine ⟨rfl,?_⟩
  unfold bearers hewers overseers
  intro n h
  omega

/-! 2Ch.3.1 2Ch.3.2 2Ch.3.3 2Ch.3.4 2Ch.3.5 2Ch.3.6 2Ch.3.7 | david ornan solomon jebusites moriah-mount jerusalem parvaim | Where was the house built?
The floor of Ornan the Jebusite is the site prepared by David on Moria in Jerusalem. The foundation is three times as long as it is broad. The Hebrew description adds the origin of the gold at Parvaim. -/
theorem moria (mount city people gold : Talmud.Person → Catalog.Entry)
    (prepared site : Talmud.Person → Talmud.Person)
    (dimensions : Talmud.Person → Nat × Nat)
    (a : prepared Catalog.david = Catalog.ornan ∧ site Catalog.solomon = Catalog.ornan)
    (b : people Catalog.ornan = Catalog.jebusites ∧ mount Catalog.ornan = Catalog.«moriah-mount» ∧ city Catalog.ornan = Catalog.jerusalem)
    (c : gold Catalog.solomon = Catalog.parvaim ∧ dimensions Catalog.solomon = (60,20)) :
    let p := site Catalog.solomon
    let size := dimensions Catalog.solomon
    p = prepared Catalog.david ∧ people p = Catalog.jebusites ∧ mount p = Catalog.«moriah-mount» ∧
    gold Catalog.solomon ≠ city p ∧ size.1 = 3*size.2 ∧ size.1*size.2 = 1200 := by
  dsimp only
  rw [a.1,a.2,b.1,b.2.1,b.2.2,c.1,c.2]
  decide

/-! 2Ch.3.8 2Ch.3.9 | most-holy-place | How much gold for the holy of holies?
The inner room is square, with area four hundred square cubits. The plating is estimated at six hundred talents. In Douay the fifty sicles are for each nail. The number of nails is left open. -/
theorem nails (size : Catalog.Entry → Nat × Nat)
    (approxTalents : Catalog.Entry → Nat)
    (nails nailWeight : Nat)
    (a : size Catalog.«most-holy-place» = (20,20))
    (b : approxTalents Catalog.«most-holy-place» = 600)
    (c : nailWeight = nails * 50) :
    (size Catalog.«most-holy-place»).1 * (size Catalog.«most-holy-place»).2 = 400 ∧
    approxTalents Catalog.«most-holy-place» = 6*100 ∧ (nailWeight = 0 ↔ nails = 0) := by
  rw [a,b]
  exact ⟨rfl,rfl,by omega⟩

/-! 2Ch.3.8 2Ch.3.10 2Ch.3.11 2Ch.3.12 2Ch.3.13 2Ch.3.14 | most-holy-place | How far did the wings reach?
From either wall two wings of five cubits reach the meeting point. The sum spans the twenty cubits of the inner room, placing the meeting point halfway across. -/
theorem wings (width : Catalog.Entry → Nat)
    (left right : Nat)
    (a : width Catalog.«most-holy-place» = 20)
    (b : left = 5+5 ∧ right = 5+5) :
    left + right = width Catalog.«most-holy-place» ∧ 2*left = width Catalog.«most-holy-place» ∧ left = right := by
  rw [a,b.1,b.2]
  decide

/-! 2Ch.3.15 2Ch.3.16 2Ch.3.17 | jachin-h3199h boaz-h1162h | How high were the pillars?
The right pillar is Jachin and the left Booz. The reported height is thirty-five cubits and the chapiters are five. Adding the two gives forty only on the reading that the second figure is additional. -/
theorem pillars (side : Bool → Catalog.Entry)
    (shaft cap combined : Nat)
    (a : side true = Catalog.«jachin-h3199h» ∧ side false = Catalog.«boaz-h1162h»)
    (b : shaft = 35 ∧ cap = 5) :
    side true ≠ side false ∧ shaft = 7 * cap ∧ (combined = shaft + cap ↔ combined = 40) := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,rfl,Iff.rfl⟩

/-! 2Ch.4.1 2Ch.4.2 2Ch.4.3 2Ch.4.4 2Ch.4.5 | molten-sea | How much did the sea hold?
Four groups of three oxen support the molten sea. The reported circumference is three times the diameter, the height half the diameter, and the capacity three thousand measures. These are ratios of the reported dimensions. -/
theorem sea (oxen : Catalog.Entry → List Nat)
    (diameter line height capacity : Catalog.Entry → Nat)
    (a : oxen Catalog.«molten-sea» = [3,3,3,3])
    (b : diameter Catalog.«molten-sea» = 10 ∧ line Catalog.«molten-sea» = 30 ∧ height Catalog.«molten-sea» = 5)
    (c : capacity Catalog.«molten-sea» = 3000) :
    (oxen Catalog.«molten-sea»).length = 4 ∧ (oxen Catalog.«molten-sea»).sum = 12 ∧
    line Catalog.«molten-sea» = 3*diameter Catalog.«molten-sea» ∧ diameter Catalog.«molten-sea» = 2*height Catalog.«molten-sea» ∧
    capacity Catalog.«molten-sea» = 3*1000 := by
  rw [a,b.1,b.2.1,b.2.2,c]
  decide

/-! 2Ch.4.6 2Ch.4.7 2Ch.4.8 2Ch.4.9 2Ch.4.10 | temple-lavers molten-sea | How many lavers, candlesticks and tables?
The ten lavers wash what is offered, while the priests wash in the sea. The lavers, candlesticks and tables each divide five and five. The hundred gold bowls are counted separately. -/
theorem tens (wash : Catalog.Entry → String)
    (perSide : List Nat)
    (bowls : Nat)
    (a : wash Catalog.«temple-lavers» = "offerings" ∧ wash Catalog.«molten-sea» = "priests")
    (b : perSide = [5,5,5] ∧ bowls = 100) :
    wash Catalog.«temple-lavers» ≠ wash Catalog.«molten-sea» ∧ perSide.map (2 * ·) = [10,10,10] ∧
    2*perSide.sum = 30 ∧ bowls > 2*perSide.sum := by
  rw [a.1,a.2,b.1,b.2]
  decide

/-! 2Ch.4.11 2Ch.4.12 2Ch.4.13 2Ch.4.14 2Ch.4.15 2Ch.4.16 2Ch.4.17 2Ch.4.18 | hiram-h2438h solomon molten-sea jordan succoth zarethan | Could the brass be weighed?
The casting took place near the Jordan between Sochot and Saredatha. The inventory gives one sea and twelve oxen, alongside four hundred pomegranates. Exact counts of these items coexist with an unknown weight of brass. -/
theorem innumerable (makes : Talmud.Person → Talmud.Person → Catalog.Entry → Nat × Nat)
    (between : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (pomegranates : Nat)
    (weight : Talmud.Person → Option Nat)
    (a : makes Catalog.«hiram-h2438h» Catalog.solomon Catalog.«molten-sea» = (1,12))
    (b : between Catalog.jordan = (Catalog.succoth,Catalog.zarethan))
    (c : pomegranates = 400 ∧ weight Catalog.solomon = none) :
    (makes Catalog.«hiram-h2438h» Catalog.solomon Catalog.«molten-sea»).2 = 12*(makes Catalog.«hiram-h2438h» Catalog.solomon Catalog.«molten-sea»).1 ∧
    (between Catalog.jordan).1 ≠ (between Catalog.jordan).2 ∧ pomegranates = 2*2*100 ∧
    ¬ ∃ w, weight Catalog.solomon = some w := by
  rw [a,b,c.1,c.2]
  exact ⟨rfl,by decide,rfl,by simp⟩

/-! 2Ch.4.19 2Ch.4.20 2Ch.4.21 2Ch.4.22 | solomon most-holy-place | Of what were the inner vessels?
Solomon completes the gold vessels. The doors into the holy of holies are distinguished from the outer doors, even as the gold descriptions cover many different objects. -/
theorem finestGold (made : Talmud.Person → List String)
    (doors : Catalog.Entry → String)
    (a : made Catalog.solomon = ["altar","tables","candlesticks","lamps","tongs","censers"])
    (b : doors Catalog.«most-holy-place» = "inner") :
    (made Catalog.solomon).Nodup ∧ "tongs" ∈ made Catalog.solomon ∧ "lamps" ∈ made Catalog.solomon ∧
    doors Catalog.«most-holy-place» ≠ "outer" := by
  rw [a,b]
  decide

/-! 2Ch.5.1 2Ch.5.2 2Ch.5.3 2Ch.5.4 2Ch.5.5 2Ch.5.6 | solomon israel jerusalem david sion levi | When was the ark brought up?
Solomon gathers Israel in Jerusalem to bring the ark from the city of David, called Sion. The Levites carry it in the seventh month. The gifts David had vowed go into the treasury. -/
theorem seventhMonth (gathers : Talmud.Person → Talmud.Person → Catalog.Entry)
    (called : Talmud.Person → Catalog.Entry)
    (carrier : Talmud.Person → Talmud.Person)
    (month : Talmud.Person → Nat)
    (stores : Talmud.Person → Talmud.Person → Prop)
    (a : gathers Catalog.solomon Catalog.israel = Catalog.jerusalem ∧ called Catalog.david = Catalog.sion)
    (b : carrier Catalog.israel = Catalog.levi ∧ month Catalog.levi = 7)
    (c : stores Catalog.solomon Catalog.david) :
    ∃ k p, gathers k Catalog.israel = Catalog.jerusalem ∧ called p = Catalog.sion ∧ stores k p ∧ month (carrier Catalog.israel) = 7 := by
  exact ⟨_,_,a.1,a.2,c,by rw [b.1,b.2]⟩

/-! 2Ch.5.7 2Ch.5.8 2Ch.5.9 2Ch.5.10 | israel egypt moses sinai most-holy-place | What was in the ark?
The two tables deposited by Moses at Horeb are the only contents reported here. The new position of the ark in the inner room and the departure of Israel from Egypt give distinct settings for the deposit and its later installation. -/
theorem twoTables (fromLand : Talmud.Person → Catalog.Entry)
    (deposit : Talmud.Person → Catalog.Entry)
    (resting : Catalog.Entry)
    (contents : Catalog.Entry → List String)
    (a : fromLand Catalog.israel = Catalog.egypt ∧ deposit Catalog.moses = Catalog.sinai)
    (b : resting = Catalog.«most-holy-place»)
    (c : contents resting = ["first table","second table"]) :
    [fromLand Catalog.israel,deposit Catalog.moses,resting].Nodup ∧ (contents Catalog.«most-holy-place»).length = 2 ∧
    ∀ item ∈ contents Catalog.«most-holy-place», item = "first table" ∨ item = "second table" := by
  rw [b] at c
  rw [a.1,a.2,b,c]
  refine ⟨by decide,rfl,?_⟩
  simp

/-! 2Ch.5.11 2Ch.5.12 2Ch.5.13 2Ch.5.14 | levi asaph heman jeduthun holy-place | When did the cloud fill the house?
Three Levitical houses sound together with 120 priests. The cloud fills the house during the praise. The priests who have come out of the sanctuary cannot stand to minister. -/
theorem asOne (houses : Talmud.Person → List Talmud.Person)
    (priests : Nat)
    (left : Catalog.Entry)
    (unison cloud minister : Prop)
    (a : houses Catalog.levi = [Catalog.asaph,Catalog.heman,Catalog.jeduthun])
    (b : priests = 120 ∧ left = Catalog.«holy-place»)
    (c : unison ∧ (unison → cloud) ∧ (cloud → ¬ minister)) :
    (houses Catalog.levi).Nodup ∧ priests = 40*(houses Catalog.levi).length ∧ left = Catalog.«holy-place» ∧
    cloud ∧ ¬ minister := by
  have filled := c.2.1 c.1
  rw [a,b.1]
  exact ⟨by decide,rfl,b.2,filled,c.2.2 filled⟩

/-! 2Ch.6.1 2Ch.6.2 2Ch.6.3 2Ch.6.4 2Ch.6.5 2Ch.6.6 2Ch.6.7 2Ch.6.8 2Ch.6.9 2Ch.6.10 2Ch.6.11 | israel egypt jerusalem david solomon | What had the Lord accomplished?
Solomon recalls the departure from Egypt and the choice of Jerusalem and David. The will to build belonged to David. The promise that his son would build is fulfilled by the successor on the throne. -/
theorem chose (outOf city : Talmud.Person → Catalog.Entry)
    (king successor : Talmud.Person → Talmud.Person)
    (intends builds : Talmud.Person → Prop)
    (a : outOf Catalog.israel = Catalog.egypt ∧ city Catalog.israel = Catalog.jerusalem)
    (b : king Catalog.israel = Catalog.david ∧ successor Catalog.david = Catalog.solomon)
    (c : intends Catalog.david ∧ ¬ builds Catalog.david ∧ builds Catalog.solomon) :
    let p := king Catalog.israel
    outOf Catalog.israel ≠ city Catalog.israel ∧ intends p ∧ ¬ builds p ∧ builds (successor p) ∧ successor p ≠ p := by
  dsimp only
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,c.1,c.2.1,c.2.2,by decide⟩

/-! 2Ch.6.12 2Ch.6.13 2Ch.6.14 2Ch.6.15 2Ch.6.16 2Ch.6.17 | solomon israel david | Where did Solomon kneel?
Solomon kneels before Israel on a square platform with area twenty-five square cubits. He recalls the promise to David. The stated succession depends on the conduct of the descendants. -/
theorem scaffold (kneels : Talmud.Person → Talmud.Person → Prop)
    (size : Talmud.Person → Nat × Nat × Nat)
    (keep continueLine : Talmud.Person → Prop)
    (a : kneels Catalog.solomon Catalog.israel ∧ size Catalog.solomon = (5,5,3))
    (b : keep Catalog.david → continueLine Catalog.david) :
    ∃ p, kneels p Catalog.israel ∧ (size p).1*(size p).2.1 = 25 ∧ (size p).2.2 < (size p).1 ∧
    (¬ continueLine Catalog.david → ¬ keep Catalog.david) := by
  refine ⟨_,a.1,?_⟩
  rw [a.2]
  exact ⟨rfl,by decide,mt b⟩

/-! 2Ch.6.18 2Ch.6.19 2Ch.6.20 2Ch.6.21 | israel | Can God dwell with men?
The argument proceeds from heaven to the house. If containment there would imply containment by heaven, the premise that heaven cannot contain God also excludes the house. Israel can still ask for a hearing. -/
theorem howMuchLess (heaven house : Prop)
    (prays : Talmud.Person → Prop)
    (a : house → heaven)
    (b : ¬ heaven)
    (c : prays Catalog.israel) :
    prays Catalog.israel ∧ ¬ house ∧ ¬ (prays Catalog.israel → house) := by
  have h := mt a b
  exact ⟨c,h,fun f => h (f c)⟩

/-! 2Ch.6.22 2Ch.6.23 2Ch.6.24 2Ch.6.25 2Ch.6.26 2Ch.6.27 2Ch.6.28 2Ch.6.29 2Ch.6.30 2Ch.6.31 | israel | What is asked for the oath, defeat, drought and famine?
The oath and defeat precede the two petitions about the land. In the drought case Israel asks for rain together with instruction and forgiveness. The famine case widens the stated afflictions. -/
theorem firstFour (asks : Talmud.Person → String → List String)
    (a : asks Catalog.israel "drought" = ["forgiveness","instruction","rain"]) :
    (petitions.take 4).drop 2 = ["drought","famine"] ∧
    ∃ caseName ∈ petitions.take 4, "rain" ∈ asks Catalog.israel caseName ∧ "instruction" ∈ asks Catalog.israel caseName := by
  refine ⟨rfl,"drought",by decide,?_⟩
  rw [a]
  decide

/-! 2Ch.6.32 2Ch.6.33 2Ch.6.34 2Ch.6.35 2Ch.6.36 2Ch.6.37 2Ch.6.38 2Ch.6.39 | israel | Is the stranger heard, and the captive?
The last three petitions concern the stranger, war and captivity. The request to hear the stranger supplies a case outside Israel. The last petition concerns Israel praying from another land. -/
theorem seven (people : Talmud.Person → Prop)
    (asksFor : Talmud.Person → Prop)
    (foreigner : Talmud.Person)
    (a : ¬ people foreigner ∧ people Catalog.israel)
    (b : asksFor foreigner ∧ asksFor Catalog.israel) :
    petitions.length = 7 ∧ petitions.drop 4 = ["stranger","war","captivity"] ∧
    ∃ x, x ≠ Catalog.israel ∧ asksFor x ∧ asksFor Catalog.israel := by
  exact ⟨rfl,rfl,foreigner,fun e => a.1 (e.symm ▸ a.2),b⟩

/-! 2Ch.6.40 2Ch.6.41 2Ch.6.42 | david | How does the prayer end?
After the requests for attention, rest and priestly salvation, the prayer closes with an appeal on behalf of the anointed and a remembrance of David. The last two requests can be distinguished by their position. -/
theorem resting (requests : List String)
    (mercies : Talmud.Person → String)
    (a : requests = ["attention","rest","salvation","anointed",mercies Catalog.david]) :
    (requests.drop 3) = ["anointed",mercies Catalog.david] ∧ requests.getLast? = some (mercies Catalog.david) := by
  rw [a]
  exact ⟨rfl,rfl⟩

/-! 2Ch.7.1 2Ch.7.2 2Ch.7.3 2Ch.7.4 2Ch.7.5 2Ch.7.6 2Ch.7.7 | solomon israel levi david | What answered the prayer?
The fire follows Solomon’s prayer and Israel sees it. The 22,000 oxen and 120,000 rams at the dedication total 142,000. The Levites use David’s instruments. The altar’s capacity is insufficient for the offerings. -/
theorem fire (prayer : Talmud.Person → Nat)
    (fireTime : Nat)
    (saw : Talmud.Person → Nat → Prop)
    (offered : Talmud.Person → Nat × Nat)
    (instruments : Talmud.Person → Talmud.Person)
    (capacity load : Nat)
    (a : prayer Catalog.solomon < fireTime ∧ saw Catalog.israel fireTime)
    (b : offered Catalog.solomon = (22000,120000) ∧ instruments Catalog.levi = Catalog.david)
    (c : capacity < load) :
    let pair := offered Catalog.solomon
    (∃ t, prayer Catalog.solomon < t ∧ saw Catalog.israel t) ∧ pair.1 + pair.2 = 142000 ∧
    instruments Catalog.levi = Catalog.david ∧ ¬ load ≤ capacity := by
  rw [b.1]
  exact ⟨⟨_,a⟩,rfl,b.2,Nat.not_le_of_lt c⟩

/-! 2Ch.7.8 2Ch.7.9 2Ch.7.10 2Ch.7.11 | israel hamath brook-of-egypt solomon david | When were the people sent home?
The assembly extends from the entrance of Emath to the torrent of Egypt. Two seven-day periods give fourteen. If the closing assembly immediately precedes the departure on day 23, the feast begins on day 15 and the earlier week on day 8. -/
theorem sentHome (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (dismisses : Talmud.Person → Talmud.Person → Nat)
    (joy : Talmud.Person → List Talmud.Person)
    (dedication feast assembly : Nat)
    (a : bounds Catalog.israel = (Catalog.hamath,Catalog.«brook-of-egypt»))
    (b : dismisses Catalog.solomon Catalog.israel = 23 ∧ joy Catalog.israel = [Catalog.david,Catalog.solomon,Catalog.israel])
    (c : dedication + 7 = feast ∧ feast + 7 = assembly ∧ assembly + 1 = dismisses Catalog.solomon Catalog.israel) :
    (bounds Catalog.israel).1 ≠ (bounds Catalog.israel).2 ∧ Catalog.david ∈ joy Catalog.israel ∧
    assembly = 22 ∧ feast = 15 ∧ dedication = 8 ∧ assembly - dedication = 14 := by
  rw [b.1] at c
  rw [a,b.2]
  exact ⟨by decide,by decide,by omega⟩

/-! 2Ch.7.12 2Ch.7.13 2Ch.7.14 2Ch.7.15 2Ch.7.16 | solomon | What heals the land?
In the answer to Solomon, supplication and a turning from wrongdoing accompany seeking. With the promised response in force, an unhealed land excludes the conjunction of those conditions. -/
theorem heal (answered : Talmud.Person → Prop)
    (turn pray seek repent hear forgive healed : Prop)
    (a : answered Catalog.solomon)
    (b : answered Catalog.solomon → turn ∧ pray ∧ seek ∧ repent → hear ∧ forgive ∧ healed) :
    ¬ healed → ¬ (turn ∧ pray ∧ seek ∧ repent) := by
  exact fun no h => no (b a h).2.2

/-! 2Ch.7.17 2Ch.7.18 2Ch.7.19 2Ch.7.20 2Ch.7.21 2Ch.7.22 | israel egypt david | What if they forsake?
The promise to David concerns Israel’s throne. The warning invokes the exodus from Egypt and links abandonment of the commandments and service to other gods with the loss of the land and the house becoming a byword. -/
theorem byword (delivered : Talmud.Person → Catalog.Entry)
    (promise : Talmud.Person → Talmud.Person → Prop)
    (forsake serve uprooted byword : Prop)
    (a : delivered Catalog.israel = Catalog.egypt ∧ promise Catalog.david Catalog.israel)
    (b : forsake → serve → uprooted ∧ byword) :
    promise Catalog.david Catalog.israel ∧ delivered Catalog.israel = Catalog.egypt ∧
    (¬ byword → forsake → ¬ serve) := by
  exact ⟨a.2,a.1,fun n f s => n (b f s).2⟩

/-! 2Ch.8.1 2Ch.8.2 2Ch.8.3 2Ch.8.4 2Ch.8.5 2Ch.8.6 | solomon hiram israel hamath zobah tadmor beth-horon-upper beth-horon-lower baalath jerusalem lebanon | What did Solomon build after twenty years?
The cities given by Hiram are settled by Israel. Emath Suba is a single compound here. The two Bethorons, upper and lower, are separately fortified. Palmira and Balaath complete the four individual building names in verses four through six. -/
theorem twentyYears (years : Talmud.Person → Nat)
    (settled : Talmud.Person → Talmud.Person → Talmud.Person)
    (taken : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (built regions : Talmud.Person → List Catalog.Entry)
    (a : years Catalog.solomon = 20 ∧ settled Catalog.hiram Catalog.solomon = Catalog.israel)
    (b : taken Catalog.solomon = (Catalog.hamath,Catalog.zobah))
    (c : built Catalog.solomon = [Catalog.tadmor,Catalog.«beth-horon-upper»,Catalog.«beth-horon-lower»,Catalog.baalath])
    (d : regions Catalog.solomon = [Catalog.jerusalem,Catalog.lebanon]) :
    years Catalog.solomon = 2*10 ∧ settled Catalog.hiram Catalog.solomon ≠ Catalog.hiram ∧
    (built Catalog.solomon).length = 4 ∧ (built Catalog.solomon).Nodup ∧
    (built Catalog.solomon).filter (· ∈ regions Catalog.solomon) = [] ∧ (taken Catalog.solomon).1 ≠ (taken Catalog.solomon).2 := by
  rw [a.1,a.2,b,c,d]
  decide

/-! 2Ch.8.7 2Ch.8.8 2Ch.8.9 2Ch.8.10 2Ch.8.11 | solomon heth amorites perizzites hivites jebusites daughter-of-pharaoh pharaoh-h6547k david israel | Why move Pharao’s daughter?
The tribute list gives five peoples and excludes Israel. The separate notice about Pharao’s daughter gives the sanctity of David’s house as the reason for her removal. -/
theorem sanctified (tributaries : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (wife daughter : Talmud.Person → Talmud.Person)
    (holy : Talmud.Person → Prop)
    (dwells : Talmud.Person → Talmud.Person → Prop)
    (a : tributaries Catalog.solomon = [.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.perizzites,.inr Catalog.hivites,
       .inr Catalog.jebusites])
    (b : wife Catalog.solomon = Catalog.«daughter-of-pharaoh» ∧ daughter Catalog.«pharaoh-h6547k» = Catalog.«daughter-of-pharaoh»)
    (c : holy Catalog.david)
    (d : holy Catalog.david → ¬ dwells (wife Catalog.solomon) Catalog.david) :
    (tributaries Catalog.solomon).length = 5 ∧ .inl Catalog.israel ∉ tributaries Catalog.solomon ∧
    wife Catalog.solomon = daughter Catalog.«pharaoh-h6547k» ∧ ¬ dwells (daughter Catalog.«pharaoh-h6547k») Catalog.david := by
  have h := d c
  rw [a,b.1,b.2]
  rw [b.1] at h
  exact ⟨rfl,by decide,rfl,h⟩

/-! 2Ch.8.12 2Ch.8.13 2Ch.8.14 2Ch.8.15 2Ch.8.16 | solomon moses levi david sabbath weeks | When were offerings made?
The daily order follows Moses and the assignments follow David. The sabbath and new moons are distinguished from three annual feasts. Weeks occupies the middle place among them. -/
theorem threeFeasts (order : Talmud.Person → Talmud.Person)
    (courses : Talmud.Person → Talmud.Person → Talmud.Person)
    (annual : List String)
    (label : Catalog.Entry → String)
    (a : order Catalog.solomon = Catalog.moses ∧ courses Catalog.solomon Catalog.levi = Catalog.david)
    (b : annual = ["unleavened bread","weeks","tabernacles"])
    (c : label Catalog.sabbath = "sabbath" ∧ label Catalog.weeks = "weeks") :
    order Catalog.solomon ≠ courses Catalog.solomon Catalog.levi ∧ annual.length = 3 ∧
    annual[1]? = some (label Catalog.weeks) ∧ label Catalog.sabbath ∉ annual := by
  rw [a.1,a.2,b,c.1,c.2]
  decide

/-! 2Ch.8.17 2Ch.8.18 | ezion-geber edom red-sea elath solomon hiram ophir | How much gold from Ophir?
The two coastal places are in Edom on the Red Sea. Hiram supplies the ships and mariners. His men sail with Solomon’s to Ophir and deliver 450 talents to Solomon. -/
theorem ophir (coast : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (ships : Talmud.Person → Talmud.Person)
    (crew : Catalog.Entry → List Talmud.Person)
    (gold : Catalog.Entry → Talmud.Person → Nat)
    (a : coast Catalog.«ezion-geber» = (Catalog.edom,Catalog.«red-sea») ∧ coast Catalog.elath = (Catalog.edom,Catalog.«red-sea»))
    (b : ships Catalog.solomon = Catalog.hiram ∧ crew Catalog.ophir = [Catalog.hiram,Catalog.solomon])
    (c : gold Catalog.ophir Catalog.solomon = 450) :
    coast Catalog.«ezion-geber» = coast Catalog.elath ∧ Catalog.«ezion-geber» ≠ Catalog.elath ∧
    ships Catalog.solomon ∈ crew Catalog.ophir ∧ Catalog.solomon ∈ crew Catalog.ophir ∧ (crew Catalog.ophir).Nodup ∧
    gold Catalog.ophir Catalog.solomon = 400+50 := by
  rw [a.1,a.2,b.1,b.2,c]
  decide

/-! 2Ch.9.1 2Ch.9.2 2Ch.9.3 2Ch.9.4 2Ch.9.5 2Ch.9.6 2Ch.9.7 2Ch.9.8 | sheba queen-of-sheba israel solomon jerusalem | How much was told the queen of Saba?
The queen of Saba tests Israel’s king at Jerusalem. In a numerical model of her comparison, if what she heard is positive and at most half of what she saw, the earlier report falls strictly short. -/
theorem half (ruler : Catalog.Entry → Talmud.Person)
    (king : Talmud.Person → Talmud.Person)
    (visits : Talmud.Person → Talmud.Person → Catalog.Entry)
    (told seen : Talmud.Person → Nat)
    (a : ruler Catalog.sheba = Catalog.«queen-of-sheba» ∧ king Catalog.israel = Catalog.solomon)
    (b : visits Catalog.«queen-of-sheba» Catalog.solomon = Catalog.jerusalem)
    (c : 0 < told Catalog.«queen-of-sheba» ∧ 2*told Catalog.«queen-of-sheba» ≤ seen Catalog.«queen-of-sheba») :
    let q := ruler Catalog.sheba
    visits q (king Catalog.israel) = Catalog.jerusalem ∧ told q < seen q ∧ told q ≤ seen q - told q := by
  dsimp only
  rw [a.1,a.2,b]
  exact ⟨rfl,by omega⟩

/-! 2Ch.9.9 2Ch.9.10 2Ch.9.11 2Ch.9.12 | sheba queen-of-sheba solomon ophir hiram judah | What did she give?
The queen brings 120 talents of gold. The notice of timber from Ophir names both crews and tells of its use for stairs and musical instruments in Juda. The same notice also mentions gold and precious stones. -/
theorem queenGift (ruler : Catalog.Entry → Talmud.Person)
    (gold : Talmud.Person → Talmud.Person → Nat)
    (crew : Catalog.Entry → List Talmud.Person)
    (cargo : Catalog.Entry → List String)
    (uses : Talmud.Person → String → List String)
    (a : ruler Catalog.sheba = Catalog.«queen-of-sheba» ∧ gold Catalog.«queen-of-sheba» Catalog.solomon = 120)
    (b : crew Catalog.ophir = [Catalog.hiram,Catalog.solomon] ∧ cargo Catalog.ophir = ["gold","timber","stones"])
    (c : uses Catalog.judah "timber" = ["stairs","harps","psalteries"]) :
    gold (ruler Catalog.sheba) Catalog.solomon = 12*10 ∧ ruler Catalog.sheba ∉ crew Catalog.ophir ∧
    Catalog.solomon ∈ crew Catalog.ophir ∧ ∃ item ∈ cargo Catalog.ophir, item ≠ "gold" ∧ "harps" ∈ uses Catalog.judah item := by
  rw [a.1,a.2,b.1,b.2]
  refine ⟨rfl,by decide,by decide,"timber",by decide,by decide,?_⟩
  rw [c]
  decide

/-! 2Ch.9.13 2Ch.9.14 2Ch.9.15 2Ch.9.16 2Ch.9.17 2Ch.9.18 2Ch.9.19 2Ch.9.20 2Ch.9.21 | solomon arabia house-of-the-forest hiram tarshish | How much gold came each year?
The 666 talents are an annual figure with further gifts mentioned separately. Three annual amounts give 1,998 talents. The three-year interval between voyages to Tharsis does not transfer that figure to the five kinds of cargo on a single ship. The twelve lions on six steps are in addition to two by the arms. -/
theorem gold (annual : Talmud.Person → Nat)
    (extra : Catalog.Entry → Talmud.Person → Prop)
    (gold : Catalog.Entry → Prop)
    (interval : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (cargo : Catalog.Entry → List String)
    (steps lions : Nat)
    (a : annual Catalog.solomon = 666 ∧ extra Catalog.arabia Catalog.solomon ∧ gold Catalog.«house-of-the-forest»)
    (b : interval Catalog.solomon Catalog.hiram Catalog.tarshish = 3)
    (c : cargo Catalog.tarshish = ["gold","silver","ivory","apes","peacocks"])
    (d : steps = 6 ∧ lions = 2+12) :
    extra Catalog.arabia Catalog.solomon ∧ gold Catalog.«house-of-the-forest» ∧
    interval Catalog.solomon Catalog.hiram Catalog.tarshish * annual Catalog.solomon = 1998 ∧
    (cargo Catalog.tarshish).length = 5 ∧ "silver" ∈ cargo Catalog.tarshish ∧ lions = 2*steps+2 := by
  rw [a.1,b,c,d.1,d.2]
  exact ⟨a.2.1,a.2.2,by decide⟩

/-! 1Ki.4.26 2Ch.9.22 2Ch.9.23 2Ch.9.24 2Ch.9.25 2Ch.9.26 2Ch.9.27 2Ch.9.28 | solomon euphrates philistia egypt jerusalem shephelah | What is counted in Solomon’s stables?
Douay, Latin and Italian give forty thousand horses in the stables. Hebrew and Russian count four thousand stalls. Kings gives forty thousand stalls. A matching numeral can accompany a different unit. The border notice runs from the Euphrates to the Philistines and Egypt. -/
theorem stalls (western eastern kings : Talmud.Person → Nat × String)
    (bounds : Talmud.Person → List Catalog.Entry)
    (court plains : Talmud.Person → Catalog.Entry)
    (a : western Catalog.solomon = (40000,"horses"))
    (b : eastern Catalog.solomon = (4000,"stalls"))
    (c : kings Catalog.solomon = (40000,"stalls"))
    (d : bounds Catalog.solomon = [Catalog.euphrates,Catalog.philistia,Catalog.egypt])
    (e : court Catalog.solomon = Catalog.jerusalem ∧ plains Catalog.solomon = Catalog.shephelah) :
    let w := western Catalog.solomon
    let e := eastern Catalog.solomon
    let k := kings Catalog.solomon
    w.1 = k.1 ∧ w.2 ≠ k.2 ∧ e.2 = k.2 ∧ 10*e.1 = k.1 ∧
    (bounds Catalog.solomon).length = 3 ∧ court Catalog.solomon ∉ bounds Catalog.solomon ∧ plains Catalog.solomon ≠ court Catalog.solomon := by
  rw [a,b,c,d,e.1,e.2]
  decide

/-! 2Ch.9.29 2Ch.9.30 2Ch.9.31 | solomon nathan ahijah iddo-h5714i shiloh jeroboam nebat israel jerusalem david rehoboam | Where are Solomon’s acts written?
Nathan, Ahias of Silo and Addo are the three authorities. The vision concerns Jeroboam son of Nabat. Solomon reigns forty years in Jerusalem, is buried in David’s city and is succeeded by Roboam. -/
theorem threeWriters (sources : Talmud.Person → List Talmud.Person)
    (fromCity : Talmud.Person → Catalog.Entry)
    (vision father successor : Talmud.Person → Talmud.Person)
    (reign : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (buried : Talmud.Person → Talmud.Person)
    (a : sources Catalog.solomon = [Catalog.nathan,Catalog.ahijah,Catalog.«iddo-h5714i»] ∧ fromCity Catalog.ahijah = Catalog.shiloh)
    (b : vision Catalog.«iddo-h5714i» = Catalog.jeroboam ∧ father Catalog.jeroboam = Catalog.nebat)
    (c : reign Catalog.solomon Catalog.israel Catalog.jerusalem = 40 ∧ buried Catalog.solomon = Catalog.david ∧ successor Catalog.solomon = Catalog.rehoboam) :
    (sources Catalog.solomon).length = 3 ∧ fromCity Catalog.ahijah ≠ Catalog.jerusalem ∧
    father (vision Catalog.«iddo-h5714i») = Catalog.nebat ∧ vision Catalog.«iddo-h5714i» ≠ successor Catalog.solomon ∧
    buried Catalog.solomon ≠ successor Catalog.solomon ∧ reign Catalog.solomon Catalog.israel Catalog.jerusalem = 4*10 := by
  rw [a.1,a.2,b.1,b.2,c.1,c.2.1,c.2.2]
  decide

end Bible.TwoChroniclesSolomon

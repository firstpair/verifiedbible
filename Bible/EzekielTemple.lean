import Bible.Catalog

namespace Bible.EzekielTemple

/-! Ezk.40.1 Ezk.40.2 Ezk.40.3 Ezk.40.4 | israel | What interval connects the two clocks in the temple vision?
The guide with line and reed instructs the prophet to tell Israel what he sees. The vision is dated to captivity year twenty-five and year fourteen after the destruction. Under equal annual units and the same dating convention, their origins differ by eleven, without deciding a calendar date for the destruction. -/
theorem date (exile fall : Nat)
    (report : Talmud.Person → Nat)
    (first : report Catalog.israel = exile + 25)
    (second : report Catalog.israel = fall + 14) :
    fall - exile = 11 ∧ exile < fall ∧ fall < report Catalog.israel := by
  omega

/-! Ezk.40.5 Ezk.40.6 Ezk.40.7 Ezk.40.8 Ezk.40.9 |  | Which measurements agree without a conversion of the guide’s reed into ordinary cubits?
The wall has breadth and height each one reed. The eastern threshold and sides of each small chamber are also a reed. The porch and its front are given in cubits. Equal reed measures give equal areas for the wall cross-section and a chamber floor, for any positive reed length. -/
theorem reed (reed : Nat)
    (present : 0 < reed) :
    let wall := (reed,reed)
  let chamber := (reed,reed)
  let porch := (8,2)
  wall.1 * wall.2 = chamber.1 * chamber.2 ∧ 0 < chamber.1 * chamber.2 ∧ porch.1 = 4 * porch.2 := by
  exact ⟨rfl,Nat.mul_pos present present,rfl⟩

/-! Ezk.40.7 Ezk.40.10 Ezk.40.11 Ezk.40.12 |  | How much length is accounted for by the three chambers and two intervening spaces on one side?
The gate has three little chambers on each side, with five cubits between neighbours. Using the six cubits of verse 12 along the row yields twenty-eight cubits per side. The two one-cubit borders and the threshold are listed independently. The thirteen-cubit gate length in verse 11 exceeds its ten-cubit threshold breadth by three. -/
theorem chambers :
    let chambers := [6,6,6]
  let gaps := List.replicate (chambers.length-1) 5
  chambers.length * 2 = 6 ∧ gaps.length = 2 ∧ chambers.sum + gaps.sum = 28 ∧ (13 : Nat) - 10 = 3 := by
  decide

/-! Ezk.40.13 Ezk.40.14 Ezk.40.15 Ezk.40.16 Ezk.40.20 Ezk.40.21 Ezk.40.22 |  | Which measurements establish the repeated two-to-one gate proportion?
The roof-to-roof measure is twenty-five cubits and the face-to-porch distance fifty. Opposing doors, fronts, windows and palms distinguish the measured features. The northern gate gives the same two numbers as length and breadth. The sixty-cubit fronts are a separate measurement. -/
theorem proportion (roof face northLength northBreadth : Nat)
    (east : roof = 25 ∧ face = 50)
    (north : northLength = 50 ∧ northBreadth = 25) :
    face = 2 * roof ∧ northLength = 2 * northBreadth ∧ face = northLength := by
  omega

/-! Ezk.40.10 Ezk.40.17 Ezk.40.18 Ezk.40.19 Ezk.40.20 Ezk.40.21 Ezk.40.22 Ezk.40.23 Ezk.40.24 Ezk.40.25 Ezk.40.26 Ezk.40.27 |  | Can the thirty chambers around the pavement be obtained by counting only gate chambers?
Thirty chambers surround the lower pavement. East and north and the matching south gate lead across hundred-cubit intervals. Even assigning six small chambers to each of three gates counts only eighteen. This is a comparison of counts and does not settle whether any of the rooms coincide. -/
theorem pavement (east north south : Nat)
    (distance : east = 100 ∧ north = east ∧ south = 100) :
    east + north + south = 300 ∧ 30 - 3 * (3 + 3) = (12 : Nat) := by
  omega

/-! Ezk.40.22 Ezk.40.23 Ezk.40.24 Ezk.40.25 Ezk.40.26 Ezk.40.27 Ezk.40.28 Ezk.40.29 Ezk.40.30 Ezk.40.31 Ezk.40.32 Ezk.40.33 Ezk.40.34 Ezk.40.35 Ezk.40.36 Ezk.40.37 |  | How do the outer and inner ascents compare on the north and south routes?
The outer north and south gates have seven steps. The inner south, east and north gates each have eight and keep the fifty-by-twenty-five measure, with their porches toward the outer court. On either route for which both stair counts are given, the total is fifteen. -/
theorem steps :
    let outer := [("north",7),("south",7)]
  let inner := [("south",8),("east",8),("north",8)]
  outer.map (fun p => p.2 + (inner.lookup p.1).getD 0) = [15,15] ∧ (inner.map Prod.snd).sum = 24 ∧ outer.lookup "east" = none := by
  decide

/-! Ezk.40.38 Ezk.40.39 Ezk.40.40 Ezk.40.41 |  | How do the two ways of counting slaughter tables agree at the washing place?
The washing of the offering precedes the list of tables. Counting two on each side inside the porch and two on each side outside gives the same eight as the summary of four on each side. These are two groupings of one count. -/
theorem tables (inside outside : Nat)
    (porch : inside = 2)
    (outer : outside = 2) : 2 * inside + 2 * outside = 8 ∧ 2 * (inside + outside) = 4 + 4 := by
  omega

/-! Ezk.40.41 Ezk.40.42 Ezk.40.43 |  | What total top area do the four square stone tables present?
Each top measures a cubit and a half on each side, with a height of one cubit. Four three-by-three squares in half-cubits give thirty-six quarter-cubit squares, or nine square cubits. This gross area precedes any deduction for borders and does not require adding four more tables to the earlier eight. -/
theorem stone :
    let halfCubits := 3
  let tops := 4 * halfCubits * halfCubits
  tops = 36 ∧ tops % 4 = 0 ∧ tops / 4 = 9 := by
  decide

/-! Ezk.40.44 Ezk.40.45 Ezk.40.46 | zadok levi | Does the description of the altar attendants make every Levite an altar attendant?
Two facing chambers have different wards. The one looking north is for the altar priests of the sons of Sadoc among the sons of Levi. Inclusion of these priests among Levites and the existence of a Levite outside the line of Sadoc suffice to rule out the converse. -/
theorem wards (descends : Nat → Talmud.Person → Prop)
    (attends : Nat → Prop)
    (ward : ∀ p, attends p → descends p Catalog.zadok)
    (lineage : ∀ p, descends p Catalog.zadok → descends p Catalog.levi)
    (other : ∃ p, descends p Catalog.levi ∧ ¬ descends p Catalog.zadok) :
    (∀ p, attends p → descends p Catalog.levi) ∧ ¬ ∀ p, descends p Catalog.levi → attends p := by
  grind

/-! Ezk.40.47 Ezk.40.48 Ezk.40.49 |  | What is the ratio of the square court’s area to that of the temple porch?
The square court measures one hundred by one hundred, with the altar before the temple. The porch measures twenty by eleven, with paired supports and eight steps. The rectangular areas are in the ratio five hundred to eleven. -/
theorem porch :
    let court := 100 * 100
  let porch := 20 * 11
  court = 10000 ∧ porch = 220 ∧ 11 * court = 500 * porch ∧ court % porch = 100 := by
  decide

/-! Ezk.41.1 Ezk.41.2 Ezk.41.3 Ezk.41.4 | most-holy-place | How does the area of the holy of holies compare with that of the preceding room?
The gate ten cubits wide with five on each side accounts for twenty cubits. After the inner gate, the holy of holies is twenty cubits square. The earlier forty-by-twenty room thus has twice its rectangular area. -/
theorem rooms (size : Catalog.Entry → Nat × Nat)
    (innerSize : size Catalog.«most-holy-place» = (20,20)) :
    let width := 5 + 10 + 5
  let innerRoom := size Catalog.«most-holy-place»
  innerRoom.2 = width ∧ 40 * width = 2 * (innerRoom.1 * innerRoom.2) := by
  rw [innerSize]
  decide

/-! Ezk.41.5 Ezk.41.6 Ezk.41.7 Ezk.41.8 |  | Do the number of side chambers and the winding route alone fix their distribution by level?
The English wording gives twice thirty-three rooms. The stairs run from lower to upper by the middle, beside a six-cubit foundation measure. Sixty-six would give twenty-two per level if shared equally. The same total admits another distribution. -/
theorem levels :
    let total := 2 * 33
  let equal := List.replicate 3 (total / 3)
  let other := [21,22,23]
  equal = [22,22,22] ∧ equal.sum = total ∧ other.sum = total ∧ other ≠ equal := by
  decide

/-! Ezk.41.5 Ezk.41.9 Ezk.41.10 Ezk.41.11 |  | Which widths must be distinguished when following the side chambers to their doors?
The house wall is six cubits, a side chamber four, the outer wall five. The space between chambers is given as twenty, and the place before the north and south doors as five. The repeated five does not make those two features interchangeable. -/
theorem bands :
    let widths := [("house wall",6),("chamber",4),("outer wall",5),("between",20),("prayer",5)]
  (widths.filter (fun item => item.2 == 5)).map Prod.fst = ["outer wall","prayer"] ∧ (widths.map Prod.fst).Nodup := by
  decide

/-! Ezk.41.12 Ezk.41.13 Ezk.41.14 Ezk.41.15 |  | Which reading of the separate seaward building matches the hundred-cubit length?
The separate building is seventy by ninety, with a five-cubit wall round about. Counting both end walls outside the ninety gives the stated hundred. Conversely, with a core of ninety and equal end walls, the total fixes each at five. The same allowance gives eighty across, without forcing that width on the whole eastern frontage. -/
theorem seaward (wall : Nat) : 90 + 2 * wall = 100 ↔ wall = 5 ∧ 70 + 2 * wall = 80 := by
  omega

/-! Ezk.41.16 Ezk.41.17 Ezk.41.18 Ezk.41.19 Ezk.41.20 Ezk.41.25 Ezk.41.26 |  | How many faces and palms appear in a straight alternating panel that begins and ends with a cherub?
Windows and galleries frame a pattern repeated on walls and doors. Each cherub has a human and a lion face turned to either side, with palms between successive cherubim. For a nonempty open run there is one fewer intervening palm than there are cherubim. No length for the entire frieze is assumed. -/
theorem panels (gaps figures : Nat)
    (pattern : figures = gaps + 1) :
    figures - 1 = gaps ∧ 2 * figures = 2 * gaps + 2 ∧ figures + gaps = 2 * figures - 1 := by
  omega

/-! Ezk.41.21 Ezk.41.22 Ezk.41.23 Ezk.41.24 | holy-place | How many small folding leaves belong to a pair of doors?
The sanctuary entrance is described by a square threshold and folding doors. A wooden altar, called the table, is three cubits high and two long. Two small doors in each of two larger ones yield four leaves per pair. The altar dimensions are independent of this count. -/
theorem wickets (doors : Catalog.Entry → Nat)
    (pair : doors Catalog.«holy-place» = 2) :
    let leaves := 2 * doors Catalog.«holy-place»
  let table := (3,2)
  leaves = 4 ∧ table.1 - table.2 = 1 := by
  rw [pair]
  decide

/-! Ezk.42.1 Ezk.42.2 Ezk.42.3 Ezk.42.4 Ezk.42.5 Ezk.42.6 |  | Why does the northern plan alone fail to determine the total usable area of three storeys?
The north frontage measures a hundred by fifty with a ten-cubit walk. Galleries affect the upper rooms and the upper space is reduced. If the first two levels have at most the ground rectangle and the third less, multiplying that rectangle by three strictly overstates the total. -/
theorem galleries (middle upper : Nat)
    (second : middle ≤ 100 * 50)
    (top : upper < 100 * 50) : 100 * 50 + middle + upper < 15000 := by
  omega

/-! Ezk.42.7 Ezk.42.8 Ezk.42.9 Ezk.42.10 Ezk.42.11 Ezk.42.12 |  | Which length is doubled and which stays unchanged across the parallel chamber groups?
The outer wall and chambers toward the outer court measure fifty, those before the temple a hundred. Access is from the east. The corresponding chambers repeat the northern dimensions and entrances. Matching another row to a given row preserves the two-to-one relation. -/
theorem rows (outerRow temple parallelOuter parallelTemple : Nat)
    (measures : outerRow = 50 ∧ temple = 100)
    (alike : parallelOuter = outerRow ∧ parallelTemple = temple) :
    parallelTemple = 2 * parallelOuter ∧ parallelTemple - outerRow = 50 := by
  omega

/-! Ezk.42.13 Ezk.42.14 | most-holy-place holy-place | Why does entry into a holy chamber not license going directly out in the same clothing?
The north and south chambers serve priests approaching the holy of holies. Food and offerings are placed there. Before going from the holy place to the people, the priests must leave their ministry clothing and put on other garments. A permitted exit in the original vestments would violate that sequence. -/
theorem vestments (serves departs : Catalog.Entry → Nat → Prop)
    (changed lawful : Nat → Prop)
    (rule : ∀ p, serves Catalog.«most-holy-place» p → departs Catalog.«holy-place» p → lawful p → changed p) :
    ¬ ∃ p, serves Catalog.«most-holy-place» p ∧ departs Catalog.«holy-place» p ∧ lawful p ∧ ¬ changed p := by
  grind

/-! Ezk.42.15 Ezk.42.16 Ezk.42.17 Ezk.42.18 Ezk.42.19 Ezk.42.20 Ezk.40.5 |  | Why are the four readings of five hundred insufficient to identify the length in the summary?
The east, north, south and west are each measured in reeds in verses 16–19. The closing separation wall is given in cubits in this edition. The perimeter readings amount to two thousand reeds. If a reed exceeds one cubit, the same numerical count in cubits measures a strictly shorter length. The proof leaves the textual difference visible. -/
theorem units (reed cubit : Nat)
    (longer : cubit < reed) :
    let sides := [500,500,500,500]
  sides.sum = 2000 ∧ 500 * cubit < 500 * reed ∧ 2000 * cubit < sides.sum * reed := by
  change 2000 = 2000 ∧ 500 * cubit < 500 * reed ∧ 2000 * cubit < 2000 * reed
  omega

/-! Ezk.43.1 Ezk.43.2 Ezk.43.3 Ezk.43.4 Ezk.43.5 Ezk.10.18 Ezk.10.19 Ezk.10.20 | israel chebar | What is reversed at the same gate in the vision of return?
The earlier vision moves from the threshold toward the east gate. The glory of the God of Israel now enters from the east, with a sound like many waters and an appearance recalling Chobar. The house is filled. Recording the endpoints suffices to see a reversal at the gate. -/
theorem east (route : Talmud.Person → Bool → List String)
    (recalls : Catalog.Entry → Prop)
    (outward : route Catalog.israel false = ["house","east gate"])
    (inward : route Catalog.israel true = ["east gate","house"])
    (river : recalls Catalog.chebar) :
    recalls Catalog.chebar ∧ (route Catalog.israel false).reverse = route Catalog.israel true ∧ route Catalog.israel false ≠ route Catalog.israel true := by
  rw [outward,inward]
  exact ⟨river,rfl,by decide⟩

/-! Ezk.43.6 Ezk.43.7 Ezk.43.8 Ezk.43.9 | israel | What does the promise of dwelling require Israel to put away?
The voice from the house contrasts the place of the throne with the former juxtaposition of thresholds and posts. Both infidelity and royal remains must be put away. Removing just one leaves the stated combined instruction incomplete. -/
theorem threshold (conduct bodies : Talmud.Person → Prop)
    (ready : Talmud.Person → Prop)
    (condition : ready Catalog.israel ↔ ¬ conduct Catalog.israel ∧ ¬ bodies Catalog.israel) :
    ¬ ready Catalog.israel ↔ conduct Catalog.israel ∨ bodies Catalog.israel := by
  grind

/-! Ezk.43.10 Ezk.43.11 Ezk.43.12 | israel | How far does the rule of holiness extend beyond the drawn building?
Israel is to see and measure the house, learn its entrances, exits and ordinances, and put them into practice. The law on the mount declares the entire border holy. A rule marking only the interior would miss any border point outside it. -/
theorem plan (shown : Talmud.Person → Prop)
    (inside border holy : Nat → Prop)
    (plan : shown Catalog.israel)
    (law : ∀ x, border x → holy x)
    (edge : ∃ x, border x ∧ ¬ inside x) : shown Catalog.israel ∧ ¬ ∀ x, holy x → inside x := by
  grind

/-! Ezk.43.13 Ezk.43.14 Ezk.43.15 Ezk.43.16 Ezk.43.17 | ariel-altar | What is the area between the square hearth and the outer edge of its brim?
Using the altar cubit specified here, the rises to the lower and greater brims are two and four cubits. Ariel is four high, twelve square, with four horns. A centred fourteen-cubit square around the twelve leaves one cubit per side and fifty-two square cubits of difference. -/
theorem ariel (side : Catalog.Entry → Nat)
    (hearth : side Catalog.«ariel-altar» = 12) :
    let innerSide := side Catalog.«ariel-altar»
  let outerSide := 14
  2 + 4 + 4 = 10 ∧ (outerSide - innerSide) / 2 = 1 ∧ outerSide ^ 2 - innerSide ^ 2 = 52 := by
  rw [hearth]
  decide

/-! Ezk.43.18 Ezk.43.19 Ezk.43.20 Ezk.43.21 | zadok levi | How many distinct corner and horn locations receive blood before the calf is taken away?
The priests of the line of Sadoc among the Levites receive the calf. Four horns and four corners of the brim are specified as well as the surrounding crown. Keeping the two kinds of sites distinct gives eight labelled points, without converting the continuous crown into another set of corners. -/
theorem horns (line : Talmud.Person → Talmud.Person → Prop)
    (priests : line Catalog.zadok Catalog.levi) :
    let points := ["horn","corner"].flatMap (fun k => (List.range 4).map (fun n => (k,n)))
  line Catalog.zadok Catalog.levi ∧ points.length = 8 ∧ points.Nodup := by
  refine ⟨priests,?_⟩
  decide

/-! Ezk.43.22 Ezk.43.23 Ezk.43.24 Ezk.43.25 Ezk.43.26 Ezk.43.27 |  | Does the eighth day belong to the seven days of cleansing?
A goat on the second day and the salted offerings accompany the directions for seven days of expiation. The ordinary burnt and peace offerings are appointed from day eight onward. Numbering days one through seven leaves day two within and day eight just outside the preparatory interval. -/
theorem eighth :
    let cleansing := (List.range 7).map (· + 1)
  2 ∈ cleansing ∧ 8 ∉ cleansing ∧ cleansing.getLast! + 1 = 8 ∧ cleansing.length = 7 := by
  decide

end Bible.EzekielTemple

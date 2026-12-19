import Bible.Catalog

namespace Bible.EzekielPortions

/-! Ezk.44.1 Ezk.44.2 Ezk.44.3 Ezk.44.4 Ezk.44.5 Ezk.46.1 Ezk.46.2 Ezk.46.3 | israel | How can the eastern gate be shut permanently and open on sabbaths?
The gate of the outward sanctuary through which the God of Israel entered remains shut to passage. The prince approaches by the porch and the prophet is taken by the north. The sabbath instruction names the inner court’s gate. Two distinct gates can satisfy both rules at once. -/
theorem twoGates (entered : Talmud.Person → Nat → Prop)
    (outerGate innerGate : Nat)
    (arrival : entered Catalog.israel outerGate)
    (distinctGates : outerGate ≠ innerGate) :
    ∃ shut : Nat → Bool → Prop, entered Catalog.israel outerGate ∧ (∀ day, shut outerGate day) ∧ shut innerGate false ∧ ¬ shut innerGate true := by
  refine ⟨fun g feast => g = outerGate ∨ feast = false,arrival,fun _ => .inl rfl,.inr rfl,?_⟩
  simp [Ne.symm distinctGates]

/-! Ezk.44.6 Ezk.44.7 Ezk.44.8 Ezk.44.9 | israel | Does the appointment of a keeper override the condition on entry?
The house of Israel is reproved for bringing strangers in and appointing keepers. The exclusion names uncircumcision of heart and flesh together. Anyone meeting both conditions remains within its scope even with an appointment. This does not decide the case in which only one condition is present. -/
theorem keepers (stranger : Talmud.Person → Nat → Prop)
    (heart flesh appointed enters : Nat → Prop)
    (rule : ∀ p, stranger Catalog.israel p → heart p → flesh p → ¬ enters p) :
    ¬ ∃ p, appointed p ∧ stranger Catalog.israel p ∧ heart p ∧ flesh p ∧ enters p := by
  grind

/-! Ezk.44.10 Ezk.44.11 Ezk.44.12 Ezk.44.13 Ezk.44.14 Ezk.44.15 Ezk.44.16 | levi israel most-holy-place zadok | Which duties distinguish the two groups of Levites?
Those who served idols when Israel strayed retain gatekeeping and service for the people but cannot approach the holy things by the holy of holies. The sons of Sadoc who kept the charge may approach the table. Opposite permissions prevent the same person from occupying both described roles at once. -/
theorem service (fromLine strayed : Talmud.Person → Nat → Prop)
    (guards faithful priest : Nat → Prop)
    (near : Catalog.Entry → Nat → Prop)
    (first : ∀ p, fromLine Catalog.levi p → strayed Catalog.israel p → guards p ∧ ¬ near Catalog.«most-holy-place» p ∧ ¬ priest p)
    (second : ∀ p, fromLine Catalog.zadok p → faithful p → priest p) :
    ∀ p, fromLine Catalog.levi p → strayed Catalog.israel p → guards p ∧ ¬ near Catalog.«most-holy-place» p ∧ ¬ (fromLine Catalog.zadok p ∧ faithful p) := by
  grind

/-! Ezk.44.17 Ezk.44.18 Ezk.44.19 Ezk.44.20 Ezk.44.21 |  | What distinguishes the priest’s appearance inside the court from the return to the people?
The inner service requires linen, excludes wool and sweat-producing garments, and requires putting the ministry clothing away before going out. Directions also concern trimmed hair and no wine on entry. Wearing the ministry garments inside and no longer wearing them outside forces two distinct observations. -/
theorem dress (wears drinks : Nat → Prop)
    (entry exit : Nat)
    (inside : wears entry ∧ ¬ drinks entry)
    (outside : ¬ wears exit) : entry ≠ exit ∧ ¬ drinks entry := by
  grind

/-! Ezk.44.22 | israel | Does the explicit widow exception permit every widow?
The rule names virgins of Israel and specifically permits the widow of a priest. With the eligible classes restricted to those two and virginity and widowhood disjoint, any eligible widow must fall within the priestly exception. -/
theorem widow (virgin : Talmud.Person → Nat → Prop)
    (widow priestWidow eligible : Nat → Prop)
    (classes : ∀ p, eligible p → virgin Catalog.israel p ∨ priestWidow p)
    (disjoint : ∀ p, widow p → ¬ virgin Catalog.israel p) :
    ∀ p, widow p → eligible p → priestWidow p := by
  grind

/-! Ezk.44.23 Ezk.44.24 |  | Does teaching one of the two distinctions necessarily teach the other?
Holy and profane, clean and unclean are two pairs in the teaching charge. Judgement in disputes and keeping the ordinances follow. A two-object example with equal ritual cleanliness but different consecration shows why one test alone cannot supply both classifications without a connecting rule. -/
theorem distinguish : ∃ clean holy : Bool → Prop, clean true ∧ clean false ∧ holy true ∧ ¬ holy false := by
  exact ⟨fun _ => True,fun b => b = true,trivial,trivial,rfl,by decide⟩

/-! Ezk.44.25 Ezk.44.26 Ezk.44.27 | holy-place | What starts the seven-day count after permitted contact with a dead relative?
The family exceptions permit contact, with a qualification concerning the sister. The seven days are counted after cleansing. A further offering attends entry into the sanctuary. If cleansing is later than contact, counting from contact would end too early. -/
theorem sevenDays (contact clean : Nat)
    (entry : Catalog.Entry → Nat)
    (later : contact < clean)
    (waited : clean + 7 ≤ entry Catalog.«holy-place») :
    contact + 7 < entry Catalog.«holy-place» ∧ 7 ≤ entry Catalog.«holy-place» - clean := by
  omega

/-! Ezk.44.28 Ezk.44.29 Ezk.44.30 Ezk.44.31 | israel | How can a priest without a landed inheritance have an assigned share of food?
No territorial possession is allotted in Israel, while offerings, vows and firstfruits provide food. The rule excludes animals dead of themselves or torn. A lawful allocation can therefore support a priest without a grant of land or unrestricted permission to eat. -/
theorem property (land portion : Talmud.Person → Nat → Prop)
    (eatsCarrion : Nat → Prop)
    (allocation : ∃ p, portion Catalog.israel p)
    (noEstate : ∀ p, portion Catalog.israel p → ¬ land Catalog.israel p)
    (limits : ∀ p, portion Catalog.israel p → ¬ eatsCarrion p) :
    ∃ p, portion Catalog.israel p ∧ ¬ land Catalog.israel p ∧ ¬ eatsCarrion p := by
  grind

/-! Ezk.45.1 Ezk.45.2 Ezk.45.3 Ezk.45.4 | holy-place most-holy-place | What space would surround the sanctuary if the fifty-cubit margin lies outside it?
The sacred portion of twenty-five thousand by ten thousand contains the holy place and the holy of holies. A square of five hundred with an extra fifty on each side needs six hundred across. Under common linear units this fits in the short side with 9,400 left. -/
theorem reserve (contains : Catalog.Entry → Prop)
    (sanctuary : contains Catalog.«holy-place» ∧ contains Catalog.«most-holy-place») :
    let width := 500 + 2 * 50
  contains Catalog.«most-holy-place» ∧ contains Catalog.«holy-place» ∧ width = 600 ∧ 10000 - width = 9400 ∧ width ^ 2 - 500 ^ 2 = 110000 := by
  exact ⟨sanctuary.2,sanctuary.1,by decide⟩

/-! Ezk.45.1 Ezk.45.3 Ezk.45.4 Ezk.45.5 Ezk.45.6 | levi israel | How do the three parallel allotments make a square?
The holy portion and the Levites’ district each measure ten thousand across. The city for all Israel has a width of five thousand. With their common length of twenty-five thousand and edges aligned, their combined width equals that length. The city has one fifth of the total area. -/
theorem district (width : Talmud.Person → Nat)
    (priest : Nat)
    (first : priest = 10000)
    (levites : width Catalog.levi = 10000)
    (city : width Catalog.israel = 5000) :
    let total := priest + width Catalog.levi + width Catalog.israel
  total = 25000 ∧ 5 * (25000 * width Catalog.israel) = 25000 * total := by
  omega

/-! Ezk.45.7 Ezk.45.8 Ezk.45.9 Ezk.45.10 | israel | What constraint does the prince’s allotment impose on dealings with the tribes?
Both flanks of the central reserve are assigned, toward the sea and eastward. The princes of Israel must cease dispossession and use just measures. If an acquisition from tribal land by force violates that rule, possession of either flank cannot authorize it. -/
theorem flanks (ownsWest ownsEast lawful seizes : Talmud.Person → Prop)
    (grant : ownsWest Catalog.israel ∧ ownsEast Catalog.israel)
    (justice : lawful Catalog.israel → ¬ seizes Catalog.israel) :
    ownsWest Catalog.israel ∧ ownsEast Catalog.israel ∧ (seizes Catalog.israel → ¬ lawful Catalog.israel) := by
  grind

/-! Ezk.45.10 Ezk.45.11 Ezk.45.12 |  | What conversion follows from the two tenth measures and the three groups of sicles?
Ten ephi and ten bate each measure a core, fixing their equality. Each sicle has twenty obols. The corrected reading of twenty, twenty-five and fifteen sicles gives a mna of sixty sicles, or 1,200 obols. Capacity and weight remain separate calculations. -/
theorem measures (ephi bate core : Nat)
    (grain : 10 * ephi = core)
    (liquid : 10 * bate = core) :
    let mna := 20 + 25 + 15
  ephi = bate ∧ mna = 60 ∧ 20 * mna = 1200 := by
  omega

/-! Ezk.45.11 Ezk.45.13 Ezk.45.14 Ezk.45.15 | israel | How much grain and oil correspond to six cores of each produce?
Each core of wheat or barley supplies one sixth of an ephi. Six cores of either give one ephi, a sixtieth of the stock. If a bate is taken per core of oil, the corresponding amount is six bate. The animal rate for Israel is a separate one in two hundred. -/
theorem firstfruits (ram : Talmud.Person → Nat)
    (flock : 200 * ram Catalog.israel = 600) :
    let grainSixths := 6
  let oilBate := 6
  grainSixths / 6 = 1 ∧ 6 * 10 = 60 * (grainSixths / 6) ∧ 10 * oilBate = 6 * 10 ∧ ram Catalog.israel = 3 := by
  omega

/-! Ezk.45.15 Ezk.45.16 Ezk.45.17 | israel | Who supplies the firstfruits and who supplies the public offerings?
The firstfruits bind the people of the land to the prince in Israel. The prince must provide offerings at the appointed times for the house of Israel. The people occur on different sides of these obligations, so an incoming payment and an outgoing provision can be recorded separately. -/
theorem parties (contributes : Talmud.Person → Nat → Prop)
    (provides : Nat → Talmud.Person → Nat → Prop)
    (prince : Nat)
    (tax : contributes Catalog.israel prince)
    (service : ∀ feast, provides prince Catalog.israel feast) :
    ∀ feast, ∃ p, contributes Catalog.israel p ∧ provides p Catalog.israel feast := by
  exact fun feast => ⟨prince,tax,service feast⟩

/-! Ezk.45.18 Ezk.45.19 Ezk.45.20 Ezk.45.21 |  | How far apart are the two expiations and the start of the paschal observance?
The first day brings the calf and the marking of posts and four corners. The action is repeated on the seventh for error or ignorance. The fourteenth begins the paschal observance. The elapsed intervals are six and seven days, even though the first date is called day one. -/
theorem dates :
    let days := [1,7,14]
  days[1]! - days[0]! = 6 ∧ days[2]! - days[1]! = 7 ∧ days[2]! - days[0]! = 13 := by
  decide

/-! Ezk.45.21 Ezk.45.22 Ezk.45.23 Ezk.45.24 Ezk.45.25 |  | How many animals and measures does the recurring seven-day schedule require?
Seven calves and seven rams a day for seven days yield forty-nine of each. A daily goat for sin adds seven. Each calf and ram receives one ephi and each ephi one hin. The opening sin calf is recorded separately. The seventh-month feast repeats the seven-day prescription. -/
theorem festival (days : Nat)
    (week : days = 7) :
    let calves := 7 * days
  let rams := 7 * days
  let goats := days
  let oil := calves + rams
  calves = 49 ∧ rams = 49 ∧ calves + rams + goats = 105 ∧ oil = 98 ∧ 2 * oil = 196 := by
  omega

/-! Ezk.46.1 Ezk.46.2 Ezk.46.3 Ezk.46.12 |  | Must the gate close as soon as the prince leaves on a sabbath?
On sabbaths and new moons the people worship at the gate and it stays open until evening. A separately described voluntary offering is followed by closing after departure. For a departure before evening these rules allow different closing times. -/
theorem closing (departure evening sabbath voluntary : Nat)
    (early : departure < evening)
    (regular : evening ≤ sabbath)
    (special : departure ≤ voluntary) :
    departure < sabbath ∧ (voluntary < evening → departure ≤ voluntary ∧ voluntary < sabbath) := by
  omega

/-! Ezk.46.4 Ezk.46.5 Ezk.46.6 Ezk.46.7 Ezk.46.11 |  | Can the six lambs alone determine the total grain and oil on a sabbath?
The ram receives an ephi, as does the calf when listed for the new moon. Six lambs appear in both descriptions, with a discretionary grain allowance and one hin of oil per ephi. Different permitted whole-ephi allowances for the lambs produce different totals even with the same six lambs. -/
theorem variableShare (a b : Nat)
    (different : a ≠ b) :
    let sabbath := fun extra : Nat => (6,1 + extra,1 + extra)
  (sabbath a).1 = (sabbath b).1 ∧ (sabbath a).2.1 = (sabbath a).2.2 ∧ (sabbath a).2.2 ≠ (sabbath b).2.2 := by
  simp [different]

/-! Ezk.46.8 Ezk.46.9 Ezk.46.10 |  | Does the festival exit rule agree with retracing the entrance route?
The prince’s porch instruction names the same way in and out. At the feast the people must cross between north and south and the prince shares their time of entry and departure. Encoding the two public gates by a Boolean, reversal has no fixed point, and applying it twice restores the original gate. -/
theorem procession :
    let exitGate := fun north : Bool => !north
  ∀ g, exitGate g ≠ g ∧ exitGate (exitGate g) = g := by
  decide

/-! Ezk.46.13 Ezk.46.14 Ezk.46.15 |  | How many mornings give one ephi of flour and two hin of oil?
Each morning requires a lamb, one sixth of an ephi and one third of a hin. Measuring in sixths and thirds before division makes six mornings the first positive number completing both units. It yields one ephi and two hin with six lambs. -/
theorem morning :
    let complete := fun n : Nat => n % 6 = 0 ∧ n % 3 = 0
  complete 6 ∧ 6 / 6 = 1 ∧ 6 / 3 = 2 ∧ ∀ n, 0 < n → complete n → 6 ≤ n := by
  refine ⟨by decide,rfl,rfl,?_⟩
  intro n hn h
  have := h.1
  omega

/-! Ezk.46.16 Ezk.46.17 Ezk.46.18 |  | Which gift returns at the year of release?
A son’s grant descends by inheritance. A servant’s grant is limited by the year of release, and neither rule licenses seizing the people’s possession. On a grant made before release, the two kinds of possession agree initially but differ exactly from release onward. -/
theorem release (given release : Nat)
    (before : given < release) :
    let family := fun t => given ≤ t
  let servant := fun t => given ≤ t ∧ t < release
  (family given ∧ servant given) ∧ ∀ t, (family t ∧ ¬ servant t) ↔ release ≤ t := by
  refine ⟨⟨Nat.le_refl _,Nat.le_refl _,before⟩,?_⟩
  intro t
  dsimp
  omega

/-! Ezk.46.19 Ezk.46.20 Ezk.46.21 Ezk.46.22 Ezk.46.23 Ezk.46.24 |  | How much area is specified for the four courts of the people’s kitchens?
A western place beside the priestly chambers keeps the sin and trespass offerings out of the outer court. The four corner courts there serve the people. At forty by thirty cubits apiece they cover 4,800 square cubits before wall deductions. The separate priestly place has no stated dimensions in this passage. -/
theorem kitchens (priestly : Nat) :
    let courts := List.replicate 4 (40 * 30)
  courts.sum = 4800 ∧ (courts.sum + priestly = 4800 ↔ priestly = 0) := by
  change 4800 = 4800 ∧ (4800 + priestly = 4800 ↔ priestly = 0)
  omega

end Bible.EzekielPortions

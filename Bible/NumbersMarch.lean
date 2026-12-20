import Bible.Catalog

namespace Bible.NumbersMarch

-- The steps at the end of a Nazarite’s days, in the order of Numbers 6:13–20.
def completion : List String :=
  ["door", "offerings", "shave", "hair on the fire", "shoulder in his hands", "elevation", "wine"]

/-! Num.6.1 Num.6.2 Num.6.3 Num.6.4 Num.6.5 Num.6.6 Num.6.7 Num.6.8 Num.6.9 Num.6.10 Num.6.11 Num.6.12 Num.6.13 Num.6.14 Num.6.15 Num.6.16 Num.6.17 Num.6.18 Num.6.19 Num.6.20 | moses israel nazirites | When may the Nazarite drink wine again?
Moses gives Israel the law for a Nazarite. In the completion rite drinking wine comes after shaving and the elevation. The ordering concerns the ordinary conclusion of a vow. -/
theorem wineLast (announce : Talmud.Person → Talmud.Person → Catalog.Entry → List String)
    (steps : announce Catalog.moses Catalog.israel Catalog.nazirites = completion) :
    let xs := announce Catalog.moses Catalog.israel Catalog.nazirites
    xs.getLast? = some "wine" ∧ xs.idxOf "shave" < xs.idxOf "elevation" ∧ xs.idxOf "elevation" < xs.idxOf "wine" := by
  rw [steps]
  decide

/-! Num.6.9 Num.6.10 Num.6.11 | moses | On which day does a defiled Nazarite bring his birds?
If someone dies suddenly beside him, he shaves on the seventh day. On the eighth he brings two turtles or two young pigeons, one for sin and one for a holocaust. The eighth day is the first after the seven days of uncleanness. The two birds have two uses, one each. -/
theorem eighthDay : 7 + 1 = 8 ∧ ["sin", "holocaust"].length = 2 := by decide

-- The three lines of the priestly blessing, word by word as Douay gives them.
def blessing : List (List String) :=
  [["The", "Lord", "bless", "thee,", "and", "keep", "thee."],
   ["The", "Lord", "shew", "his", "face", "to", "thee,", "and", "have", "mercy", "on", "thee."],
   ["The", "Lord", "turn", "his", "countenance", "to", "thee,", "and", "give", "thee", "peace."]]

/-! Num.6.22 Num.6.23 Num.6.24 Num.6.25 Num.6.26 Num.6.27 | moses aaron israel | How is the blessing built?
In the instructions Moses passes to Aaron, the three lines for blessing Israel have the same opening words. Count the words in this English wording. The final invocation in verse twenty-seven is outside the three lines. -/
theorem blessingLines (charge : Talmud.Person → Talmud.Person → Talmud.Person → List (List String))
    (form : charge Catalog.moses Catalog.aaron Catalog.israel = blessing) :
    let words := charge Catalog.moses Catalog.aaron Catalog.israel
    words.length = 3 ∧ words.all (·.take 2 == ["The","Lord"]) = true ∧ words.map List.length = [7,12,11] := by
  rw [form]
  decide

-- The ways the Lord speaks.
inductive Mode | vision | dream | mouthToMouth
  deriving DecidableEq

/-! Num.7.89 Num.12.1 Num.12.2 Num.12.3 Num.12.4 Num.12.5 Num.12.6 Num.12.7 Num.12.8 Num.12.9 | moses miriam cush aaron | Has the Lord spoken to Aaron and Mary as to Moses?
The complaint concerning the woman of Ethiopia is followed by the question raised by Mary and Aaron. If an ordinary prophetic mode is a dream or vision, it differs from the direct speech described for Moses. -/
theorem notAsMoses (mode : Talmud.Person → Mode)
    (mouth : mode Catalog.moses = .mouthToMouth)
    (voice : Talmud.Person → Catalog.Entry → Prop)
    (both : voice Catalog.miriam Catalog.cush ∧ voice Catalog.aaron Catalog.cush)
    (ordinary : ∀ x, voice x Catalog.cush → (mode x = .vision ∨ mode x = .dream)) :
    mode Catalog.miriam ≠ mode Catalog.moses ∧ mode Catalog.aaron ≠ mode Catalog.moses := by
  have a := ordinary _ both.1
  have b := ordinary _ both.2
  grind

/-! Num.12.1 Num.12.2 Num.12.10 Num.12.11 Num.12.12 Num.12.13 | miriam moses aaron | Does Moses pray for the one who spoke against him?
Aaron addresses Moses after Mary becomes ill. Moses’ prayer for the person who spoke against him disproves a universal rule against interceding for an opponent. -/
theorem praysForHer (speaks appeals prays : Talmud.Person → Talmud.Person → Prop)
    (complaint : speaks Catalog.miriam Catalog.moses)
    (plea : appeals Catalog.aaron Catalog.moses)
    (cry : prays Catalog.moses Catalog.miriam) :
    appeals Catalog.aaron Catalog.moses ∧ ¬ ∀ x, speaks x Catalog.moses → ¬ prays Catalog.moses x := by
  exact ⟨plea,fun h => h _ complaint cry⟩

/-! Num.8.1 Num.8.2 Num.8.3 Num.8.4 | moses aaron | Does the candlestick match its pattern?
Moses is shown the design of the lampstand. Under the stated correspondence, properties of that design apply to the work. Aaron’s arrangement is a further feature governed by the instruction. -/
theorem pattern (shown built lamps : Talmud.Person → Nat)
    (model : shown Catalog.moses = 7)
    (copy : built Catalog.moses = shown Catalog.moses)
    (place : lamps Catalog.aaron = built Catalog.moses) :
    lamps Catalog.aaron = 7 ∧ lamps Catalog.aaron = shown Catalog.moses := by
  omega

/-! Num.8.5 Num.8.6 Num.8.7 Num.8.8 Num.8.9 Num.8.10 Num.8.11 Num.8.12 Num.8.13 Num.8.14 Num.8.15 | moses israel levi aaron | In what order are the hands laid on?
Moses brings forward the Levites. Israel lays hands on them and they lay hands on the two animals. Aaron’s presentation of the Levites stands between the two acts. -/
theorem handsChain (hands : Talmud.Person → Talmud.Person → Nat)
    (present : Talmud.Person → Talmud.Person → Nat)
    (oxen : Talmud.Person → Nat)
    (assemble : Talmud.Person → Nat)
    (first : assemble Catalog.moses ≤ hands Catalog.israel Catalog.levi)
    (middle : hands Catalog.israel Catalog.levi < present Catalog.aaron Catalog.levi)
    (last : present Catalog.aaron Catalog.levi < oxen Catalog.levi) :
    hands Catalog.israel Catalog.levi ≠ oxen Catalog.levi ∧ assemble Catalog.moses + 2 ≤ oxen Catalog.levi := by
  omega

/-! Num.3.39 Num.3.43 Num.8.16 Num.8.17 Num.8.18 Num.8.19 Num.8.20 Num.8.21 Num.8.22 | israel egypt levi moses aaron | How many firstborn do the Levites replace?
The account recalls the firstborn in Egypt. Compare the number of Levites handed over for service to Aaron with the census of the firstborn of Israel. The firstborn exceed the Levite count by 273. -/
theorem replaceFirstborn (remembers : Talmud.Person → Catalog.Entry → Prop)
    (past : remembers Catalog.israel Catalog.egypt)
    (tally : Talmud.Person → Nat)
    (a : tally Catalog.levi = 22000)
    (b : tally Catalog.israel = 22273)
    (assign : Talmud.Person → Talmud.Person → Nat)
    (gift : assign Catalog.moses Catalog.aaron = tally Catalog.levi) :
    remembers Catalog.israel Catalog.egypt ∧ tally Catalog.israel - assign Catalog.moses Catalog.aaron = 273 ∧ assign Catalog.moses Catalog.aaron < tally Catalog.israel := by
  exact ⟨past,by omega,by omega⟩

/-! Num.4.3 Num.8.23 Num.8.24 Num.8.25 Num.8.26 | moses levi | How long do the Levites serve?
The instructions to Moses give a starting age of twenty-five, while the service count in chapter four starts at thirty. Taking fifty as the common upper bound, the second interval lies inside the first and is five years shorter. -/
theorem serviceYears (beginWork stop : Talmud.Person → Talmud.Person → Nat)
    (count : Talmud.Person → Nat)
    (first : beginWork Catalog.moses Catalog.levi = 25)
    (second : count Catalog.levi = 30)
    (last : stop Catalog.moses Catalog.levi = 50) :
    stop Catalog.moses Catalog.levi - beginWork Catalog.moses Catalog.levi = 25 ∧ stop Catalog.moses Catalog.levi - count Catalog.levi = 20 ∧
    ∀ age, count Catalog.levi ≤ age → age < stop Catalog.moses Catalog.levi → beginWork Catalog.moses Catalog.levi ≤ age := by
  refine ⟨by omega,by omega,?_⟩
  intro age h k
  omega

/-! Num.9.1 Num.9.2 Num.9.3 Num.9.4 Num.9.5 Num.9.6 Num.9.7 Num.9.8 Num.9.9 Num.9.10 Num.9.11 Num.9.12 Num.9.13 Num.9.14 | israel egypt sinai-wilderness moses aaron | When is the second phase kept?
In the wilderness of Sinai in the second year after leaving Egypt, the men ask Moses and Aaron about the offering. The later observance changes the month and preserves the fourteenth day. -/
theorem secondPhase (camp : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (route : camp Catalog.israel = (Catalog.egypt,Catalog.«sinai-wilderness»))
    (consult : Talmud.Person → Talmud.Person → Prop)
    (question : consult Catalog.moses Catalog.aaron)
    (first later : Talmud.Person → Nat × Nat)
    (a : first Catalog.israel = (1,14))
    (b : later Catalog.israel = (2,14)) :
    (camp Catalog.israel).1 ≠ (camp Catalog.israel).2 ∧ consult Catalog.moses Catalog.aaron ∧ (later Catalog.israel).1 = (first Catalog.israel).1 + 1 ∧ (later Catalog.israel).2 = (first Catalog.israel).2 := by
  rw [route,a,b]
  exact ⟨by decide,question,rfl,rfl⟩

/-! Num.9.15 Num.9.16 Num.9.17 Num.9.18 Num.9.19 Num.9.20 Num.9.21 Num.9.22 Num.9.23 | moses israel | Does the length of the cloud’s stay matter?
The cloud may remain overnight or for many days. Under the command transmitted by Moses, the same state of the cloud gives Israel the same decision on departure on two different days. -/
theorem cloudStays (abides : Nat → Prop)
    (depart : Talmud.Person → Talmud.Person → Nat → Prop)
    (rule : ∀ t, depart Catalog.moses Catalog.israel t ↔ ¬ abides t)
    (a b : Nat)
    (same : abides a ↔ abides b) :
    depart Catalog.moses Catalog.israel a ↔ depart Catalog.moses Catalog.israel b := by
  rw [rule,rule,same]

/-! Num.10.1 Num.10.2 Num.10.3 Num.10.4 Num.10.5 Num.10.6 Num.10.7 Num.10.8 Num.10.9 | moses aaron israel | Whom does the sounding gather?
Under the instructions to Moses, the sons of Aaron sound the trumpets. In the summons, one instrument calls the princes and both call the whole congregation. Distinguish the summons from the longer marching signals. -/
theorem trumpets (signal : Talmud.Person → Talmud.Person → Nat)
    (choice : signal Catalog.moses Catalog.aaron = 1 ∨ signal Catalog.moses Catalog.aaron = 2)
    (all : Talmud.Person → Prop)
    (pair : all Catalog.israel ↔ signal Catalog.moses Catalog.aaron = 2) :
    ¬ all Catalog.israel ↔ signal Catalog.moses Catalog.aaron = 1 := by
  rw [pair]
  omega

-- The order of the march from Sinai in Numbers 10:14–25.
def march : List String :=
  ["Juda", "Gerson and Merari with the tabernacle", "Ruben", "Caath with the sanctuary", "Ephraim", "Dan"]

/-! Num.10.6 Num.10.7 Num.10.8 Num.10.9 Num.10.10 Num.10.11 Num.10.12 Num.10.13 Num.10.14 Num.10.15 Num.10.16 Num.10.17 Num.10.18 Num.10.19 Num.10.20 Num.10.21 Num.10.22 Num.10.23 Num.10.24 Num.10.25 Num.10.26 Num.10.27 Num.10.28 | moses israel sinai-wilderness paran gershon kohath merari | Why does the tabernacle go before the sanctuary?
Israel leaves the wilderness of Sinai for Pharan. The sons of Gerson and Merari move before the sons of Caath. This order allows the tent to be set up before the sanctuary equipment arrives if the time available suffices. -/
theorem tabernacleFirst (route : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (way : route Catalog.moses Catalog.israel = (Catalog.«sinai-wilderness»,Catalog.paran))
    (arrives : Talmud.Person → Nat)
    (g : arrives Catalog.gershon < arrives Catalog.kohath)
    (m : arrives Catalog.merari < arrives Catalog.kohath)
    (setup : Nat) :
    (route Catalog.moses Catalog.israel).1 ≠ (route Catalog.moses Catalog.israel).2 ∧
    (max (arrives Catalog.gershon) (arrives Catalog.merari) + setup ≤ arrives Catalog.kohath ↔
    setup ≤ arrives Catalog.kohath - max (arrives Catalog.gershon) (arrives Catalog.merari)) := by
  rw [way]
  exact ⟨by decide,by omega⟩

/-! Num.10.29 Num.10.30 Num.10.31 Num.10.32 | hobab jethro midian israel moses | What is Hobab promised if he comes?
Moses asks Hobab of the family of Raguel in Madian to travel with Israel. On the promise of a share in the good received along the way, going with Israel and receiving none are incompatible. -/
theorem hobab (kin : Talmud.Person → Talmud.Person)
    (family : kin Catalog.hobab = Catalog.jethro)
    (home : Talmud.Person → Catalog.Entry)
    (land : home Catalog.jethro = Catalog.midian)
    (joins receives : Talmud.Person → Talmud.Person → Prop)
    (promise : joins Catalog.hobab Catalog.israel → receives Catalog.hobab Catalog.moses) :
    home (kin Catalog.hobab) = Catalog.midian ∧ ¬ (joins Catalog.hobab Catalog.israel ∧ ¬ receives Catalog.hobab Catalog.moses) := by
  exact ⟨by rw [family,land],fun h => h.2 (promise h.1)⟩

/-! Num.10.33 Num.10.34 |  | What goes before the camp for three days?
They march three days from the mount of the Lord. The ark goes before them for three days to find a place for the camp. The ark is first and the cloud is over them. -/
theorem arkLeads : ["ark", "camp"].head? = some "ark" ∧ 3 = 3 := by decide

/-! Num.11.1 Num.11.2 Num.11.3 | moses taberah | How was the fire at the Burning stopped?
At the place called the Burning, the people cry to Moses. If their cry brings his intercession and his prayer brings the end of the fire, the fire cannot still be burning after both steps. -/
theorem burning (cry pray : Talmud.Person → Prop)
    (quenched : Catalog.Entry → Prop)
    (appeal : cry Catalog.moses)
    (answer : cry Catalog.moses → pray Catalog.moses)
    (heard : pray Catalog.moses → quenched Catalog.taberah) :
    pray Catalog.moses ∧ quenched Catalog.taberah := by
  grind

/-! Num.11.4 Num.11.5 Num.11.6 Num.11.7 Num.11.8 Num.11.9 | israel egypt | When does the manna fall?
Israel recalls the food of Egypt. In the camp the manna descends with the dew. Two nights alike as to dew must therefore agree as to the manna under this reading. -/
theorem manna (remember : Talmud.Person → Catalog.Entry → Prop)
    (past : remember Catalog.israel Catalog.egypt)
    (dew food : Nat → Prop)
    (rule : ∀ n, food n ↔ dew n)
    (a b : Nat)
    (same : dew a ↔ dew b) :
    remember Catalog.israel Catalog.egypt ∧ (food a ↔ food b) := by
  exact ⟨past,(rule a).trans (same.trans (rule b).symm)⟩

/-! Num.11.11 Num.11.12 Num.11.13 Num.11.14 Num.11.15 Num.11.16 Num.11.17 | israel moses | Does sharing the burden with seventy make it bearable?
Assume the seventy elders of Israel and Moses have equal capacity and divide an integral load as evenly as possible. The largest share fits exactly when total capacity is sufficient, even when the division has a remainder. -/
theorem sharedBurden (elders : Talmud.Person → Nat)
    (group : elders Catalog.israel = 70)
    (capacity : Talmud.Person → Nat)
    (load : Nat) :
    (load + elders Catalog.israel) / (elders Catalog.israel + 1) ≤ capacity Catalog.moses ↔ load ≤ (elders Catalog.israel + 1) * capacity Catalog.moses := by
  rw [group]
  omega

/-! Num.11.18 Num.11.19 Num.11.20 | israel egypt | How long will the people eat flesh?
Israel contrasts the present with the food remembered in Egypt. The passage rejects periods up to twenty days and gives a month. Either a twenty-nine-day or a thirty-day reckoning exceeds every period rejected. -/
theorem monthOfDays (remembers : Talmud.Person → Catalog.Entry → Prop)
    (past : remembers Catalog.israel Catalog.egypt)
    (month : Nat)
    (length : month = 29 ∨ month = 30) :
    remembers Catalog.israel Catalog.egypt ∧ ∀ d ∈ [1,2,5,10,20], d < month := by
  refine ⟨past,?_⟩
  rcases length with h|h <;> rw [h] <;> decide

/-! Num.11.23 Num.11.24 Num.11.25 Num.11.26 Num.11.27 Num.11.28 Num.11.29 Num.11.30 | joshua nun moses eldad medad israel | Did the spirit rest on the two in the camp?
Josue son of Nun asks Moses to restrain the two men. Their case shows that enrollment among Israel’s elders and receiving the spirit did not require being physically present at the tent. -/
theorem eldadMedad (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.joshua = Catalog.nun)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (request : asks Catalog.joshua Catalog.moses)
    (enrolled : Talmud.Person → Talmud.Person → Prop)
    (spirit present : Talmud.Person → Prop)
    (two : ∀ x ∈ [Catalog.eldad,Catalog.medad], enrolled x Catalog.israel ∧ spirit x ∧ ¬ present x) :
    father Catalog.joshua = Catalog.nun ∧ asks Catalog.joshua Catalog.moses ∧ Catalog.eldad ≠ Catalog.medad ∧ ¬ (∀ x, enrolled x Catalog.israel → spirit x → present x) := by
  obtain ⟨a,b,c⟩ := two Catalog.eldad (by decide)
  exact ⟨line,request,by decide,fun h => c (h _ a b)⟩

/-! Num.11.31 Num.11.32 Num.11.33 Num.11.34 | kibroth-hattaavah hazeroth | How much quail was gathered at least?
The smallest collection at the Graves of Lust is ten cores. Summing this lower bound gives ten times the number of collectors. The next named camp is Haseroth. -/
theorem quails (load : Catalog.Entry → List Nat)
    (bound : ∀ g ∈ load Catalog.«kibroth-hattaavah», 10 ≤ g)
    (next : Catalog.Entry → Catalog.Entry)
    (stop : next Catalog.«kibroth-hattaavah» = Catalog.hazeroth) :
    10 * (load Catalog.«kibroth-hattaavah»).length ≤ (load Catalog.«kibroth-hattaavah»).sum ∧ next Catalog.«kibroth-hattaavah» ≠ Catalog.«kibroth-hattaavah» := by
  rw [stop]
  refine ⟨?_,by decide⟩
  generalize load Catalog.«kibroth-hattaavah» = xs at *
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp at bound
    have h := ih bound.2
    simp only [List.length_cons,List.sum_cons]
    omega

end Bible.NumbersMarch

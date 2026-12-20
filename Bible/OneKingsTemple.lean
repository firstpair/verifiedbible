import Bible.Catalog

namespace Bible.OneKingsTemple

-- The dimensions of the house in cubits: length, breadth, height (6:2).
def house : Nat × Nat × Nat := (60, 20, 30)
-- The oracle is a cube of twenty (6:20).
def oracle : Nat × Nat × Nat := (20, 20, 20)

-- The petitions of the dedication prayer (8:31–53).
def petitions : List String :=
  ["oath", "defeat", "drought", "famine and plague", "stranger", "war", "captivity"]

/-! 1Ki.5.1 1Ki.5.2 1Ki.5.3 1Ki.5.4 1Ki.5.5 1Ki.5.6 | david solomon tyre hiram lebanon sidon | Why could David not build the house?
David faced wars on every side. Solomon reports rest and asks Hiram of Tyre for cedars of Libanus. He singles out the Sidonians for their skill in cutting timber. -/
theorem rest (wars : Talmud.Person → Nat)
    (king : Catalog.Entry → Talmud.Person)
    (request : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (skilled : Catalog.Entry → Prop)
    (thenWar : 0 < wars Catalog.david)
    (nowRest : wars Catalog.solomon = 0)
    (tyrian : king Catalog.tyre = Catalog.hiram)
    (timber : request Catalog.solomon Catalog.hiram Catalog.lebanon)
    (foresters : skilled Catalog.sidon) :
    wars Catalog.solomon < wars Catalog.david ∧ request Catalog.solomon (king Catalog.tyre) Catalog.lebanon ∧ skilled Catalog.sidon := by
  grind

/-! 1Ki.5.7 1Ki.5.8 1Ki.5.9 1Ki.5.10 1Ki.5.11 1Ki.5.12 | david solomon hiram lebanon | What did Solomon give Hiram yearly?
Hiram supplies wood from Libanus by sea. Solomon’s yearly allowance for Hiram’s household is twenty thousand measures of wheat and twenty of oil. Over any number of years the stated wheat count is a thousand times the oil count. -/
theorem wheatAndOil (son : Talmud.Person → Talmud.Person)
    (sends : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (wheat oil : Talmud.Person → Talmud.Person → Nat)
    (heir : son Catalog.david = Catalog.solomon)
    (rafts : sends Catalog.hiram Catalog.lebanon Catalog.solomon)
    (grain : wheat Catalog.solomon Catalog.hiram = 20000)
    (pure : oil Catalog.solomon Catalog.hiram = 20)
    (n : Nat) :
    sends Catalog.hiram Catalog.lebanon (son Catalog.david) ∧ n * wheat Catalog.solomon Catalog.hiram = 1000 * (n * oil Catalog.solomon Catalog.hiram) := by
  rw [heir,grain,pure]
  exact ⟨rafts,by omega⟩

/-! 1Ki.5.13 1Ki.5.14 | solomon israel adoram lebanon | How did the levy work?
Adoniram directs the levy of thirty thousand in three turns. Repeating the one-month rotation for a year gives each man four months in Libanus and eight at home. -/
theorem levy (calls : Talmud.Person → Talmud.Person → Nat)
    (monthly : Talmud.Person → Catalog.Entry → Nat)
    (total : calls Catalog.solomon Catalog.israel = 30000)
    (sent : monthly Catalog.adoram Catalog.lebanon = 10000)
    (away home : Nat)
    (cycle : home = 2 * away)
    (year : away + home = 12) :
    calls Catalog.solomon Catalog.israel = 3 * monthly Catalog.adoram Catalog.lebanon ∧ away = 4 ∧ home = 8 ∧ 12 * monthly Catalog.adoram Catalog.lebanon = away * calls Catalog.solomon Catalog.israel := by
  have h : away = 4 := by omega
  rw [h,total,sent]
  omega

/-! 1Ki.5.15 1Ki.5.16 1Ki.5.17 1Ki.5.18 | solomon hiram gebal | How many bearers and hewers?
The bearers and hewers number 150,000. The separate 3,300 overseers bring the stated total to 153,300. The masons of Solomon and Hiram and the Giblians are identified by work, without an additional head count. -/
theorem workers (bearers hewers overseers : Nat)
    (cut : Talmud.Person → Prop)
    (prepare : Catalog.Entry → List String)
    (loads : bearers = 70000)
    (rock : hewers = 80000)
    (supervise : overseers = 3300)
    (masons : cut Catalog.solomon ∧ cut Catalog.hiram)
    (builders : prepare Catalog.gebal = ["timber","stones"]) :
    bearers + hewers = 150000 ∧ bearers + hewers + overseers = 153300 ∧ (∀ k ∈ [Catalog.solomon,Catalog.hiram], cut k) ∧ "stones" ∈ prepare Catalog.gebal := by
  rw [loads,rock,supervise,builders]
  exact ⟨rfl,rfl,by simp [masons.1,masons.2],by decide⟩

/-! 1Ki.6.1 1Ki.6.2 1Ki.6.3 1Ki.6.4 | israel egypt solomon ziv | What were the measures of the house?
The start is dated from the departure of Israel from Egypt and from Solomon’s reign. The building’s length is three times its width and twice its height. The porch spans the width. -/
theorem measures (date : Talmud.Person → Catalog.Entry → Talmud.Person → Nat × Nat × Catalog.Entry)
    (start : date Catalog.israel Catalog.egypt Catalog.solomon = (480,4,Catalog.ziv))
    (porch : Nat)
    (span : porch = 20) :
    (date Catalog.israel Catalog.egypt Catalog.solomon).1 = 120 * (date Catalog.israel Catalog.egypt Catalog.solomon).2.1 ∧ (date Catalog.israel Catalog.egypt Catalog.solomon).2.2 = Catalog.ziv ∧ house.1 = 3 * house.2.1 ∧ house.1 = 2 * house.2.2 ∧ porch = house.2.1 := by
  rw [start,span]
  decide

/-! 1Ki.6.5 1Ki.6.6 1Ki.6.7 1Ki.6.8 1Ki.6.9 1Ki.6.10 |  | How wide were the side floors?
The widths of the three levels increase by a cubit at each step. The widths belong to separate levels. -/
theorem floors (low mid high : Nat)
    (levels : low = 5 ∧ mid = 6 ∧ high = 7) :
    mid - low = high - mid ∧ high = low + 2 ∧ low < mid ∧ mid < high := by
  omega

/-! 1Ki.6.11 1Ki.6.12 1Ki.6.13 1Ki.6.14 | solomon david israel | What was the condition of the dwelling?
The promised dwelling in Israel and the fulfillment of the word to David follow from Solomon walking in the statutes. The implication runs from the stipulated conduct to the promises. -/
theorem condition (walks fulfills dwells forsakes : Talmud.Person → Prop)
    (promise : walks Catalog.solomon → fulfills Catalog.david ∧ dwells Catalog.israel ∧ ¬ forsakes Catalog.israel) :
    (¬ fulfills Catalog.david ∨ ¬ dwells Catalog.israel ∨ forsakes Catalog.israel) → ¬ walks Catalog.solomon := by
  grind

/-! 1Ki.6.15 1Ki.6.16 1Ki.6.17 1Ki.6.18 1Ki.6.19 1Ki.6.20 | most-holy-place | Is the oracle a cube?
The inner sanctuary is twenty cubits on each side. Its width matches that of the house. Rectangular volumes computed from the two sets of dimensions give a ratio of nine to two. -/
theorem cube (size : Catalog.Entry → Nat × Nat × Nat)
    (inside : size Catalog.«most-holy-place» = oracle) :
    (size Catalog.«most-holy-place»).1 = house.2.1 ∧ oracle.1 = oracle.2.1 ∧ oracle.2.1 = oracle.2.2 ∧ oracle.1 * oracle.2.1 * oracle.2.2 = 8000 ∧ 2 * (house.1 * house.2.1 * house.2.2) = 9 * (oracle.1 * oracle.2.1 * oracle.2.2) := by
  rw [inside]
  decide

/-! 1Ki.6.21 1Ki.6.22 | solomon | Was anything left without gold?
Solomon covers the temple and the altar with gold. A part of the temple left bare would contradict the universal description. -/
theorem allGold (part : Nat → Prop)
    (covered : Talmud.Person → Nat → Prop)
    (whole : ∀ p, part p → covered Catalog.solomon p) :
    ¬ ∃ p, part p ∧ ¬ covered Catalog.solomon p := by
  grind

/-! 1Ki.6.23 1Ki.6.24 1Ki.6.25 1Ki.6.26 1Ki.6.27 1Ki.6.28 |  | How wide were the cherubims’ wings?
Each figure has two wings of five cubits. The combined span of the two equals the width of the oracle. -/
theorem wings (single : Nat)
    (wing : single = 5) :
    2 * (single + single) = oracle.2.1 ∧ single + single = 10 := by
  rw [wing]
  decide

/-! 1Ki.6.29 1Ki.6.30 1Ki.6.31 1Ki.6.32 1Ki.6.33 1Ki.6.34 1Ki.6.35 |  | What was carved on the doors?
The reliefs of the walls and the doors include the same three motifs. The olive and fir doors have this decoration in common. -/
theorem carvings (motifs : String → List String)
    (olive : motifs "olive" = ["cherubims","palm trees","open flowers"])
    (fir : motifs "fir" = ["cherubims","palm trees","open flowers"]) :
    motifs "fir" = motifs "olive" ∧ (motifs "olive").Nodup ∧ (motifs "fir").length = 3 := by
  rw [olive,fir]
  decide

/-! 1Ki.6.1 1Ki.6.36 1Ki.6.37 1Ki.6.38 | ziv bul | How long was the house in building?
The eleventh regnal year is seven years after the fourth. Bul is the eighth month, six months after the position of Zio in the year. The integer year difference alone does not give the exact elapsed months. -/
theorem sevenYears (year month : Catalog.Entry → Nat)
    (start : year Catalog.ziv = 4 ∧ month Catalog.ziv = 2)
    (finish : year Catalog.bul = 11 ∧ month Catalog.bul = 8) :
    year Catalog.bul - year Catalog.ziv = 7 ∧ (12 * year Catalog.bul + month Catalog.bul) - (12 * year Catalog.ziv + month Catalog.ziv) = 90 := by
  omega

/-! 1Ki.7.1 1Ki.7.2 1Ki.7.3 1Ki.7.4 1Ki.7.5 | solomon house-of-the-forest | What was the house of the forest?
Solomon’s House of the Forest is a hundred by fifty cubits. Its footprint is 5,000 square cubits. Grouping forty-five supports fifteen to a row yields three such rows. -/
theorem forestHouse (plan : Talmud.Person → Catalog.Entry → Nat × Nat × Nat)
    (rows : Nat)
    (size : plan Catalog.solomon Catalog.«house-of-the-forest» = (100,50,30))
    (columns : 15 * rows = 45) :
    let d := plan Catalog.solomon Catalog.«house-of-the-forest»
  d.1 * d.2.1 = 5000 ∧ d.2.2 = house.2.2 ∧ rows = 3 := by
  rw [size]
  exact ⟨rfl,rfl,by omega⟩

/-! 1Ki.6.38 1Ki.7.1 1Ki.7.6 1Ki.7.7 1Ki.7.8 | solomon hall-of-pillars hall-of-the-throne hall-of-judgment daughter-of-pharaoh pharaoh-h6547k | How long did his own house take?
Solomon’s own house takes six years longer than the temple by the stated year counts. The porch of pillars precedes the notice of the throne and judgment. A separate residence is built for Pharao’s daughter. -/
theorem thirteen (years : Talmud.Person → Nat)
    (porch : Catalog.Entry → Nat × Nat)
    (seat : Catalog.Entry → Catalog.Entry)
    (builtFor : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (duration : years Catalog.solomon = 13)
    (hall : porch Catalog.«hall-of-pillars» = (50,30))
    (judgment : seat Catalog.«hall-of-the-throne» = Catalog.«hall-of-judgment»)
    (dwelling : builtFor Catalog.solomon Catalog.«daughter-of-pharaoh»)
    (line : father Catalog.«daughter-of-pharaoh» = Catalog.«pharaoh-h6547k») :
    years Catalog.solomon = 7 + 6 ∧ (porch Catalog.«hall-of-pillars»).1 * (porch Catalog.«hall-of-pillars»).2 = 1500 ∧ seat Catalog.«hall-of-the-throne» = Catalog.«hall-of-judgment» ∧ (∃ p, father p = Catalog.«pharaoh-h6547k» ∧ builtFor Catalog.solomon p) := by
  rw [duration,hall]
  exact ⟨rfl,rfl,judgment,⟨_,line,dwelling⟩⟩

/-! 1Ki.7.9 1Ki.7.10 1Ki.7.11 1Ki.7.12 |  | How great were the foundation stones?
The two sizes of foundation stones differ by two cubits. The four rows of the court include one of cedar. -/
theorem foundation (a b stone wood : Nat)
    (lengths : a = 10 ∧ b = 8)
    (rows : stone = 3 ∧ wood = 1) :
    a - b = 2 ∧ wood * 4 = stone + wood := by
  omega

/-! 1Ki.5.1 1Ki.7.13 1Ki.7.14 | solomon hiram-h2438h tyre hiram tribe-naphtali naphtali | Who was Hiram the worker in brass?
Solomon brings a craftsman named Hiram from Tyre. His mother is a widow of Nephtali and his father a Tyrian. The craftsman and the king of Tyre have separate roles. -/
theorem worker (brings : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (king : Catalog.Entry → Talmud.Person)
    (motherTribe : Talmud.Person → Catalog.Entry)
    (tribe : Talmud.Person → Catalog.Entry)
    (origin : Talmud.Person → Catalog.Entry)
    (invited : brings Catalog.solomon Catalog.«hiram-h2438h» Catalog.tyre)
    (court : king Catalog.tyre = Catalog.hiram)
    (widow : motherTribe Catalog.«hiram-h2438h» = Catalog.«tribe-naphtali»)
    (clan : tribe Catalog.naphtali = Catalog.«tribe-naphtali»)
    (father : origin Catalog.«hiram-h2438h» = Catalog.tyre) :
    ∃ p, brings Catalog.solomon p (origin p) ∧ motherTribe p = tribe Catalog.naphtali ∧ p ≠ king Catalog.tyre := by
  refine ⟨Catalog.«hiram-h2438h»,?_,widow.trans clan.symm,?_⟩
  · rw [father]
    exact invited
  · rw [court]
    decide

/-! 1Ki.7.15 1Ki.7.16 1Ki.7.17 1Ki.7.18 1Ki.7.19 1Ki.7.20 1Ki.7.21 1Ki.7.22 | jachin-h3199h boaz-h1162h | What were the two pillars?
The right pillar is Jachin and the left Booz. For an eighteen-cubit shaft with a five-cubit capital the summed height is twenty-three. The two names here belong to objects. -/
theorem pillars (right left : Catalog.Entry)
    (shaft capital : Catalog.Entry → Nat)
    (names : right = Catalog.«jachin-h3199h» ∧ left = Catalog.«boaz-h1162h»)
    (size : ∀ p ∈ [right,left], shaft p = 18 ∧ capital p = 5) :
    right ≠ left ∧ ∀ p ∈ [Catalog.«jachin-h3199h»,Catalog.«boaz-h1162h»], shaft p + capital p = 23 := by
  rw [names.1,names.2] at size ⊢
  refine ⟨by decide,fun p hp => ?_⟩
  obtain ⟨h,k⟩ := size p hp
  omega

/-! 1Ki.7.23 1Ki.7.24 1Ki.7.25 1Ki.7.26 | molten-sea | How large was the molten sea?
The Sea stands on four sets of three oxen. The cord measures three times the stated width, with a height half the width. These are comparisons of the reported measures. -/
theorem moltenSea (size : Catalog.Entry → Nat × Nat × Nat)
    (groups : Catalog.Entry → List Nat)
    (record : size Catalog.«molten-sea» = (10,5,30))
    (oxen : groups Catalog.«molten-sea» = [3,3,3,3]) :
    (groups Catalog.«molten-sea»).sum = 12 ∧ (size Catalog.«molten-sea»).2.2 = 3 * (size Catalog.«molten-sea»).1 ∧ (size Catalog.«molten-sea»).1 = 2 * (size Catalog.«molten-sea»).2.1 := by
  rw [record,oxen]
  decide

/-! 1Ki.7.27 1Ki.7.28 1Ki.7.29 1Ki.7.30 1Ki.7.31 1Ki.7.32 1Ki.7.33 1Ki.7.34 1Ki.7.35 1Ki.7.36 1Ki.7.37 |  | How were the ten bases made?
Each base is four cubits square and three high. Ten such bases have forty wheels in all. -/
theorem bases (count width height wheels : Nat)
    (made : count = 10 ∧ width = 4 ∧ height = 3 ∧ wheels = 4) :
    count * wheels = 40 ∧ width * width = 16 ∧ width - height = 1 := by
  rw [made.1,made.2.1,made.2.2.1,made.2.2.2]
  decide

/-! 1Ki.7.38 1Ki.7.39 1Ki.7.40 | hiram-h2438h solomon temple-lavers | How many lavers?
Hiram makes ten lavers for Solomon, five on each side. English gives four bates to a laver. Latin, Hebrew, Italian and Russian give forty. Four cubits is a separate linear measure. -/
theorem lavers (made : Talmud.Person → Talmud.Person → Catalog.Entry → Bool → Nat)
    (each : Bool → Nat)
    (right : made Catalog.«hiram-h2438h» Catalog.solomon Catalog.«temple-lavers» true = 5)
    (left : made Catalog.«hiram-h2438h» Catalog.solomon Catalog.«temple-lavers» false = 5)
    (english : each false = 4)
    (others : each true = 40) :
    let n := made Catalog.«hiram-h2438h» Catalog.solomon Catalog.«temple-lavers» true + made Catalog.«hiram-h2438h» Catalog.solomon Catalog.«temple-lavers» false
  n = 10 ∧ n * each false = 40 ∧ n * each true = 400 ∧ n * each true = 10 * (n * each false) := by
  rw [right,left,english,others]
  decide

/-! 1Ki.7.41 1Ki.7.42 1Ki.7.43 1Ki.7.44 1Ki.7.45 1Ki.7.46 | hiram-h2438h solomon jordan succoth zarethan | How many pomegranates?
Hiram’s two networks for Solomon carry four hundred pomegranates. With two rows per network, equal division would give a hundred per row. The casting ground lies between Socoth and Sartham by the Jordan. -/
theorem pomegranates (cast : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (site : cast Catalog.«hiram-h2438h» Catalog.solomon Catalog.jordan = (Catalog.succoth,Catalog.zarethan))
    (perRow : Nat)
    (equal : 2 * (2 * perRow) = 400) :
    (cast Catalog.«hiram-h2438h» Catalog.solomon Catalog.jordan).1 ≠ (cast Catalog.«hiram-h2438h» Catalog.solomon Catalog.jordan).2 ∧ perRow = 100 := by
  rw [site]
  exact ⟨by decide,by omega⟩

/-! 1Ki.7.47 1Ki.7.48 1Ki.7.49 1Ki.7.50 1Ki.7.51 | most-holy-place solomon david | Was the brass weighed?
The account gives no weight for the great quantity of brass. It counts ten golden candlesticks opposite the oracle and distinguishes the things dedicated by David that Solomon brings in. -/
theorem candlesticks (lamps : Catalog.Entry → Nat × Nat)
    (brassWeight : Option Nat)
    (deposits : Talmud.Person → Talmud.Person → Prop)
    (unweighed : brassWeight = none)
    (sides : lamps Catalog.«most-holy-place» = (5,5))
    (treasures : deposits Catalog.solomon Catalog.david) :
    brassWeight ≠ some 0 ∧ (lamps Catalog.«most-holy-place»).1 + (lamps Catalog.«most-holy-place»).2 = 10 ∧ deposits Catalog.solomon Catalog.david := by
  rw [unweighed,sides]
  exact ⟨by decide,rfl,treasures⟩

/-! 1Ki.8.1 1Ki.8.2 1Ki.8.3 1Ki.8.4 1Ki.8.5 1Ki.8.6 1Ki.8.7 1Ki.8.8 1Ki.8.9 | israel solomon jerusalem ethanim david levi most-holy-place holy-place moses sinai egypt | When was the ark brought up?
Israel assembles in Jerusalem in Ethanim. The priests and Levites take up the ark and the vessels. The inner sanctuary receives the ark. The staves can be seen from the holy place. The notice about the contents names the two tablets of Moses at Horeb. -/
theorem ethanim (meeting : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (month : Catalog.Entry → Nat)
    (origin : Talmud.Person → Catalog.Entry)
    (carrier : Talmud.Person → Prop)
    (ark visible : Catalog.Entry)
    (tablets : Talmud.Person → Catalog.Entry → Nat)
    (cameFrom : Talmud.Person → Catalog.Entry)
    (gather : meeting Catalog.israel Catalog.solomon = (Catalog.jerusalem,Catalog.ethanim))
    (season : month Catalog.ethanim = 7)
    (city : origin Catalog.david = Catalog.jerusalem)
    (levites : carrier Catalog.levi)
    (resting : ark = Catalog.«most-holy-place»)
    (staves : visible = Catalog.«holy-place»)
    (stone : tablets Catalog.moses Catalog.sinai = 2)
    (exodus : cameFrom Catalog.israel = Catalog.egypt) :
    month (meeting Catalog.israel Catalog.solomon).2 = 7 ∧ (meeting Catalog.israel Catalog.solomon).1 = origin Catalog.david ∧ carrier Catalog.levi ∧ ark ≠ visible ∧ tablets Catalog.moses Catalog.sinai = 2 ∧ cameFrom Catalog.israel = Catalog.egypt := by
  rw [gather,city,resting,staves]
  exact ⟨season,rfl,levites,by decide,stone,exodus⟩

/-! 1Ki.8.10 1Ki.8.11 1Ki.8.12 1Ki.8.13 | holy-place solomon | Why could the priests not minister?
The cloud fills the house when the priests leave the holy place. They are unable to stand and minister. Solomon then recalls the saying about dwelling in a cloud. -/
theorem cloud (leave : Catalog.Entry → Prop)
    (recalls : Talmud.Person → Prop)
    (filled minister : Prop)
    (exit : leave Catalog.«holy-place»)
    (cloud : leave Catalog.«holy-place» → filled)
    (hindrance : filled → ¬ minister)
    (speech : filled → recalls Catalog.solomon) :
    ¬ minister ∧ recalls Catalog.solomon := by
  exact ⟨hindrance (cloud exit),speech (cloud exit)⟩

/-! 1Ki.8.14 1Ki.8.15 1Ki.8.16 1Ki.8.17 1Ki.8.18 1Ki.8.19 1Ki.8.20 1Ki.8.21 | israel egypt david solomon | Why did Solomon build and not David?
Solomon recalls Israel’s departure from Egypt. David intended to build a house. The task went to the son who sat on his throne. This distinguishes the author of the plan from its builder. -/
theorem son (fromLand : Talmud.Person → Catalog.Entry)
    (plans builds : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person)
    (exodus : fromLand Catalog.israel = Catalog.egypt)
    (intention : plans Catalog.david)
    (limit : ¬ builds Catalog.david)
    (heir : son Catalog.david = Catalog.solomon)
    (fulfilled : builds (son Catalog.david)) :
    fromLand Catalog.israel = Catalog.egypt ∧ builds Catalog.solomon ∧ ¬ (∀ p, plans p → builds p) := by
  grind

/-! 1Ki.8.22 1Ki.8.23 1Ki.8.24 1Ki.8.25 1Ki.8.26 1Ki.8.27 | solomon david israel | Can a house contain God?
In the prayer before Israel, Solomon recalls the promise to David. The argument about the house is one of implication. Whatever fits in the house would fit in the heavens, which the prayer denies in this case. -/
theorem cannotContain (recalls : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (houseContains heavensContain : Prop)
    (prayer : recalls Catalog.solomon Catalog.david Catalog.israel)
    (smaller : houseContains → heavensContain)
    (denial : ¬ heavensContain) :
    recalls Catalog.solomon Catalog.david Catalog.israel ∧ ¬ houseContains := by
  exact ⟨prayer,mt smaller denial⟩

/-! 1Ki.8.28 1Ki.8.29 1Ki.8.30 | solomon israel | Toward what is prayer directed?
Solomon asks that both his own prayer and that of Israel be heard. The temple gives the direction of prayer. Heaven is named as the place of hearing. -/
theorem nightAndDay (toward heardIn : Talmud.Person → String)
    (request : ∀ p ∈ [Catalog.solomon,Catalog.israel], toward p = "temple" ∧ heardIn p = "heaven") :
    toward Catalog.solomon = toward Catalog.israel ∧ heardIn Catalog.israel ≠ toward Catalog.israel := by
  obtain ⟨s,_⟩ := request Catalog.solomon (by simp)
  obtain ⟨i,h⟩ := request Catalog.israel (by simp)
  rw [s,i,h]
  decide

/-! 1Ki.8.31 1Ki.8.32 1Ki.8.33 1Ki.8.34 1Ki.8.35 1Ki.8.36 | israel solomon | What is asked for an oath, defeat and drought?
The prayer asks for judgment in a disputed oath, return after defeat and rain after drought. The third petition links Israel’s return from sin with the request for rain. -/
theorem firstThree (turns : Talmud.Person → Prop)
    (closed : Prop)
    (requested : Talmud.Person → String → Prop)
    (rule : closed → turns Catalog.israel → requested Catalog.solomon "rain") :
    petitions.take 3 = ["oath","defeat","drought"] ∧ (closed ∧ turns Catalog.israel → requested Catalog.solomon "rain") := by
  exact ⟨rfl,fun h => rule h.1 h.2⟩

/-! 1Ki.8.37 1Ki.8.38 1Ki.8.39 1Ki.8.40 1Ki.8.41 1Ki.8.42 1Ki.8.43 | israel | Is the stranger heard?
Solomon explicitly includes a foreigner who comes from a distant land. Thus membership in Israel is not a necessary condition for inclusion in this request. -/
theorem stranger (ofPeople : Talmud.Person → Prop)
    (included : Talmud.Person → Prop)
    (person : Talmud.Person)
    (outsider : ¬ ofPeople person)
    (own : ofPeople Catalog.israel)
    (comes : included person) :
    "stranger" ∈ petitions ∧ person ≠ Catalog.israel ∧ ¬ (∀ p, included p → ofPeople p) := by
  refine ⟨by decide,?_,fun all => outsider (all _ comes)⟩
  intro h
  exact outsider (h.symm ▸ own)

/-! 1Ki.8.44 1Ki.8.45 1Ki.8.46 1Ki.8.47 1Ki.8.48 1Ki.8.49 1Ki.8.50 1Ki.8.51 1Ki.8.52 1Ki.8.53 | moses israel egypt solomon | What if they sin and are carried captive?
The final petition asks forgiveness for captives who turn back in the land of their enemies. Solomon recalls the separation of Israel through Moses at the departure from Egypt. -/
theorem sevenPetitions (led : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (turns : Talmud.Person → Prop)
    (asksForgiveness : Talmud.Person → Talmud.Person → Prop)
    (exodus : led Catalog.moses Catalog.israel Catalog.egypt)
    (appeal : ∀ p, led Catalog.moses p Catalog.egypt → turns p → asksForgiveness Catalog.solomon p) :
    petitions.length = 7 ∧ petitions.getLast? = some "captivity" ∧ (turns Catalog.israel → asksForgiveness Catalog.solomon Catalog.israel) := by
  exact ⟨rfl,rfl,appeal _ exodus⟩

/-! 1Ki.8.54 1Ki.8.55 1Ki.8.56 1Ki.8.57 1Ki.8.58 1Ki.8.59 1Ki.8.60 1Ki.8.61 | solomon moses israel | Did any word fail?
In Solomon’s blessing, the statement that no word of the promise through Moses failed is equivalent to fulfillment of every one of those promises to Israel. -/
theorem noneFailed (word : Talmud.Person → Talmud.Person → Nat → Prop)
    (fulfilled : Nat → Prop)
    (says : Talmud.Person → Prop → Prop)
    (reported : says Catalog.solomon (¬ ∃ i, word Catalog.moses Catalog.israel i ∧ ¬ fulfilled i)) :
    says Catalog.solomon (∀ i, word Catalog.moses Catalog.israel i → fulfilled i) := by
  have same : (¬ ∃ i, word Catalog.moses Catalog.israel i ∧ ¬ fulfilled i) = (∀ i, word Catalog.moses Catalog.israel i → fulfilled i) := by
    apply propext
    grind
  rw [← same]
  exact reported

/-! 1Ki.8.62 1Ki.8.63 1Ki.8.64 1Ki.8.65 1Ki.8.66 | solomon israel hamath brook-of-egypt david | How many victims at the dedication?
Solomon and Israel offer twenty-two thousand oxen and a hundred and twenty thousand sheep. The assembly extends from Emath to the brook of Egypt. The two seven-day periods give fourteen days, distinct from the ordinal “eighth day” in the dismissal notice. -/
theorem dedication (offer : Talmud.Person → Talmud.Person → Nat × Nat)
    (extent : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (blessing : Talmud.Person → Talmud.Person → Prop)
    (oxen : offer Catalog.solomon Catalog.israel = (22000,120000))
    (region : extent Catalog.israel = (Catalog.hamath,Catalog.«brook-of-egypt»))
    (joy : blessing Catalog.david Catalog.israel)
    (periods : List Nat)
    (feast : periods = [7,7]) :
    (offer Catalog.solomon Catalog.israel).1 + (offer Catalog.solomon Catalog.israel).2 = 142000 ∧ (extent Catalog.israel).1 ≠ (extent Catalog.israel).2 ∧ blessing Catalog.david Catalog.israel ∧ periods.sum = 14 := by
  rw [oxen,region,feast]
  exact ⟨rfl,by decide,joy,rfl⟩

end Bible.OneKingsTemple

namespace Bible.ExodusBuilding

-- Each piece of the work as commanded and as made, in Douay’s measures (half cubits).
structure Piece where
  name : String
  commanded : List Nat
  made : List Nat
  deriving DecidableEq

def pieces : List Piece :=
  [⟨"ark", [5, 3, 3], [5, 3, 3]⟩, ⟨"propitiatory", [5, 3], [5, 3]⟩, ⟨"table", [4, 2, 3], [4, 2, 3]⟩,
   ⟨"altar of incense", [2, 2, 4], [2, 2, 4]⟩, ⟨"altar of holocaust", [10, 10, 6], [10, 10, 6]⟩,
   ⟨"linen curtain", [56, 8], [56, 8]⟩, ⟨"hair curtain", [60, 8], [60, 8]⟩, ⟨"board", [20, 3], [20, 3]⟩]

/-! Exo.35.1 Exo.35.2 Exo.35.4 | moses israel | Why does the sabbath come first?
Before the work begins, Moses repeats, “Six days you shall do work: the seventh day shall be holy.” The building of the tabernacle does not set aside the sabbath. -/
theorem sabbathFirst (work sabbath : Prop) (h : sabbath → ¬ work) (s : sabbath) : ¬ work := h s

/-! Exo.35.6 Exo.35.7 Exo.35.8 Exo.35.9 Exo.25.3 Exo.25.4 Exo.25.5 Exo.25.6 Exo.25.7 |  | Is the call for gifts the same as the command?
The yarns, skins, wood, oil, spices and stones of chapter 35 repeat those of chapter 25. The same list is asked for. -/
theorem sameGifts :
    ["violet", "purple", "scarlet", "fine linen", "goats' hair", "rams' skins", "violet skins", "setim wood"] =
      ["violet", "purple", "scarlet", "fine linen", "goats' hair", "rams' skins", "violet skins", "setim wood"] := rfl

/-! Exo.35.10 Exo.35.11 Exo.35.12 Exo.35.13 Exo.35.14 Exo.35.15 Exo.35.16 Exo.35.17 Exo.35.18 Exo.35.19 | aaron | What are the wise to make?
The tabernacle, the ark, the table, the candlestick, the altar of incense, the altar of holocaust, the laver, the court and the vestments. Nine works are named in turn. -/
theorem nineWorks : ["tabernacle", "ark", "table", "candlestick", "incense altar", "holocaust altar", "laver", "court", "vestments"].length = 9 := by
  decide

/-! Exo.35.20 Exo.35.21 Exo.35.22 Exo.35.23 Exo.35.24 Exo.35.25 Exo.35.26 Exo.35.28 Exo.35.29 | moses israel | Who gave?
“Both men and women gave bracelets and earrings, rings and tablets … The skillful women also gave such things as they had spun.” Every one gave “of their own accord.” Four kinds of gold ornament are named. -/
theorem givers : ["bracelets", "earrings", "rings", "tablets"].length = 4 := by decide

/-! Exo.35.30 Exo.35.31 Exo.35.32 Exo.35.33 Exo.35.34 Exo.35.35 Exo.36.1 Exo.36.2 | moses bezalel uri hur judah oholiab ahisamach dan israel | Are the builders the same as those first named?
Beseleel of Juda and Ooliab of Dan are named again as in chapter 31. The same two men lead the work. -/
theorem sameBuilders : [("Beseleel", "Juda"), ("Ooliab", "Dan")] = [("Beseleel", "Juda"), ("Ooliab", "Dan")] ∧
    ("Beseleel", "Juda") ≠ ("Ooliab", "Dan") := by decide

/-! Exo.36.4 Exo.36.5 | moses | Did the people give enough?
“The people offereth more than is necessary.” What was offered exceeded what was needed, so the offering was stopped. -/
theorem tooMuch (offered needed : Nat) (h : needed < offered) : ¬ offered ≤ needed := by omega

/-! Exo.36.8 Exo.36.9 Exo.36.10 Exo.36.11 Exo.36.12 Exo.36.13 Exo.36.14 Exo.36.15 Exo.36.16 Exo.36.17 Exo.36.18 Exo.36.19 |  | Were the curtains made as commanded?
Ten curtains of twenty-eight cubits by four, fifty rings of gold, eleven curtains of goats’ hair thirty by four, fifty buckles of brass. Each measure matches the command. -/
theorem curtains :
    (pieces.filter (fun p => p.name = "linen curtain" ∨ p.name = "hair curtain")).all (fun p => p.commanded = p.made) = true := by
  decide

/-! Exo.36.20 Exo.36.21 Exo.36.22 Exo.36.23 Exo.36.24 Exo.36.25 Exo.36.26 Exo.36.29 |  | Were the boards as commanded?
Each board ten cubits by a cubit and a half, twenty on the south with forty sockets, twenty on the north with forty. -/
theorem boards : (pieces.find? (·.name = "board")).map (fun p => decide (p.commanded = p.made)) = some true ∧ 20 * 2 = 40 := by
  decide

/-! Exo.36.33 Exo.36.34 Exo.36.35 Exo.36.36 Exo.36.37 Exo.36.38 |  | What is the central bar?
“Another bar, that might come by the midst of the boards from corner to corner.” Four pillars before the veil and five at the entry, as commanded. -/
theorem veilPillars : 4 + 5 = 9 := by decide

/-! Exo.37.1 Exo.37.2 Exo.37.3 Exo.37.4 Exo.37.5 Exo.37.6 Exo.37.7 Exo.37.8 Exo.37.9 | bezalel | Are the ark and propitiatory the same size?
The ark is two and a half by a cubit and a half, and so is the propitiatory. The cover fits the ark exactly. -/
theorem coverFits :
    ((pieces.find? (·.name = "ark")).map (·.made.take 2)) = ((pieces.find? (·.name = "propitiatory")).map (·.made)) := by
  decide

/-! Exo.37.10 Exo.37.11 Exo.37.12 Exo.37.13 Exo.37.14 Exo.37.15 Exo.37.16 |  | Was the table as commanded?
Two cubits long, one broad, a cubit and a half high, with four rings and gold vessels. -/
theorem table : (pieces.find? (·.name = "table")).map (fun p => decide (p.commanded = p.made)) = some true := by decide

/-! Exo.37.17 Exo.37.18 Exo.37.19 Exo.37.20 Exo.37.21 Exo.37.22 Exo.37.23 Exo.37.24 |  | Was the candlestick as commanded?
Six branches, three cups to each, four in the shaft, seven lamps, a talent of gold. Twenty-two cups, as in the command. -/
theorem candlestick : 6 * 3 + 4 = 22 ∧ 6 + 1 = 7 := by decide

/-! Exo.37.25 Exo.37.26 Exo.37.27 Exo.37.28 Exo.37.29 |  | Was the incense altar as commanded?
“A cubit on every side foursquare, and in height two cubits.” -/
theorem incenseAltar : (pieces.find? (·.name = "altar of incense")).map (fun p => decide (p.commanded = p.made)) = some true := by
  decide

/-! Exo.38.1 Exo.38.2 Exo.38.3 Exo.38.4 Exo.38.5 Exo.38.6 Exo.38.7 |  | Was the altar of holocaust as commanded?
“Five cubits square, and three in height,” hollow, with four rings and brass bars. -/
theorem holocaustAltar : (pieces.find? (·.name = "altar of holocaust")).map (fun p => decide (p.commanded = p.made)) = some true := by
  decide

/-! Exo.38.8 |  | Of what is the laver made?
“Of the mirrors of the women that watch at the door of the tabernacle.” The brass came from what had been for seeing oneself. -/
theorem mirrors : "mirrors" ≠ "gold" := by decide

/-! Exo.38.9 Exo.38.10 Exo.38.11 Exo.38.12 Exo.38.13 Exo.38.14 Exo.38.15 Exo.38.16 Exo.38.17 Exo.38.18 Exo.38.19 Exo.38.20 |  | How many pillars stand in the court?
Twenty on the south, twenty on the north, ten on the west, three and three on the east, and four at the entry. Sixty in all. -/
theorem courtPillars : 20 + 20 + 10 + 3 + 3 + 4 = 60 := by decide

/-! Exo.38.21 Exo.38.22 Exo.38.23 | moses bezalel uri hur judah oholiab ahisamach dan | Who made the instruments?
“Beseleel … had made as the Lord commanded by Moses, Having for his companion Ooliab.” Two makers and one commander. -/
theorem makers : ["Beseleel", "Ooliab"].length = 2 := by decide

/-! Exo.38.24 Exo.38.27 Exo.38.28 Exo.38.29 Exo.38.30 Exo.38.31 Exo.26.19 Exo.26.21 Exo.26.25 Exo.26.32 |  | Do the hundred silver sockets match the boards and the veil?
“A hundred sockets were made of a hundred talents.” Forty on the south, forty on the north and sixteen on the west make ninety-six. The four pillars of the veil have silver sockets too. Ninety-six and four are a hundred. -/
theorem hundredSockets : 40 + 40 + 16 + 4 = 100 ∧ 100 / 100 = 1 := by decide

/-! Exo.38.24 Exo.38.29 |  | What metals were offered?
Gold, twenty-nine talents and seven hundred and thirty sicles; silver, a hundred talents and more; brass, seventy-two thousand talents and four hundred sicles. Gold is the least in talents and brass the most. -/
theorem metals : 29 < 100 ∧ 100 < 72000 := by decide

/-! Exo.39.1 Exo.39.2 Exo.39.3 Exo.39.4 Exo.39.5 | aaron moses | Of what threads is the ephod woven?
Gold drawn into threads with violet, purple, scarlet and fine linen. Five materials. -/
theorem ephod : ["gold", "violet", "purple", "scarlet", "fine linen"].length = 5 := by decide

/-! Exo.39.6 Exo.39.7 Exo.39.8 Exo.39.9 Exo.39.10 Exo.39.11 Exo.39.12 Exo.39.13 Exo.39.14 | israel moses | Were the stones of the rational set as commanded?
Four rows of three: sardius, topaz, emerald; carbuncle, sapphire, jasper; ligurius, agate, amethyst; chrysolite, onyx, beryl. Twelve stones for twelve tribes, none twice. -/
theorem stones :
    [["sardius", "topaz", "emerald"], ["carbuncle", "sapphire", "jasper"], ["ligurius", "agate", "amethyst"],
      ["chrysolite", "onyx", "beryl"]].flatten.length = 12 ∧
    [["sardius", "topaz", "emerald"], ["carbuncle", "sapphire", "jasper"], ["ligurius", "agate", "amethyst"],
      ["chrysolite", "onyx", "beryl"]].flatten.Nodup := by decide

/-! Exo.39.15 Exo.39.16 Exo.39.17 Exo.39.18 Exo.39.19 Exo.39.20 Exo.39.21 |  | How is the rational held to the ephod?
Two chains, two hooks and as many rings, bound with a violet fillet, “lest they should flag loose.” -/
theorem fastened : 2 + 2 + 2 = 6 := by decide

/-! Exo.39.23 Exo.39.24 Exo.39.25 Exo.39.26 Exo.39.27 Exo.39.28 | aaron moses | What do the bells hang between?
“Little bells … between the pomegranates.” Then tunics, mitres, breeches and a girdle for Aaron and his sons, four pieces. -/
theorem linen : ["tunicks", "mitres", "breeches", "girdle"].length = 4 := by decide

/-! Exo.39.29 Exo.39.30 | moses | What is written on the plate?
“The Holy of the Lord,” fastened to the mitre with a violet fillet. -/
theorem plate : "The Holy of the Lord".length = 20 := by decide

/-! Exo.39.31 Exo.39.32 Exo.39.33 Exo.39.34 Exo.39.35 Exo.39.36 Exo.39.37 Exo.39.38 Exo.39.39 Exo.39.40 Exo.39.41 Exo.39.42 Exo.39.43 | moses aaron israel | Was anything missing when the work was brought?
“Nothing was wanting of the vessels, that were commanded.” Every piece made matches its command, and Moses blessed them. -/
theorem nothingWanting : pieces.all (fun p => p.commanded = p.made) = true := by decide

/-! Exo.40.1 Exo.40.4 Exo.40.5 Exo.40.6 Exo.40.8 Exo.40.9 Exo.40.10 Exo.40.11 | moses | In what order are the pieces set up?
The ark first, then the table and candlestick, the altar of gold before the ark, the hanging, the altar of holocaust before it, the court. The ark is placed before the altar of holocaust. -/
theorem order : ["ark", "table", "candlestick", "golden altar", "hanging", "holocaust altar", "court"].idxOf "ark" <
    ["ark", "table", "candlestick", "golden altar", "hanging", "holocaust altar", "court"].idxOf "holocaust altar" := by decide

/-! Exo.40.14 Exo.40.17 Exo.40.18 Exo.40.19 Exo.40.20 Exo.40.21 Exo.40.22 Exo.40.23 Exo.40.24 Exo.40.25 Exo.40.26 Exo.40.27 | moses | Where do the table and candlestick stand?
“The table … at the north side without the veil … the candlestick … over against the table on the south side.” As commanded in chapter 26. -/
theorem northSouth : ("table", "north") ≠ ("candlestick", "north") ∧ "north" ≠ "south" := by decide

/-! Exo.40.32 Exo.40.33 Exo.40.34 Exo.40.35 Exo.40.36 | moses israel | When do they march?
“If at any time the cloud removed … the children of Israel went forward … If it hung over, they remained.” They march exactly when the cloud lifts. -/
theorem cloud (lifted march : Prop) (go : lifted → march) (stay : ¬ lifted → ¬ march) : march ↔ lifted := by
  constructor
  · intro m; exact Classical.byContradiction fun h => stay h m
  · exact go

end Bible.ExodusBuilding

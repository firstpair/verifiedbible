namespace Bible.ExodusTabernacle

-- The offerings asked for in Exodus 25:3–7, grouped as the verses group them.
def metals : List String := ["gold", "silver", "brass"]
def threads : List String := ["violet", "purple", "scarlet", "fine linen", "goats' hair"]
def skinsAndWood : List String := ["rams' skins", "violet skins", "setim wood"]

/-! Exo.25.1 Exo.25.3 Exo.25.4 Exo.25.5 Exo.25.6 Exo.25.7 Exo.25.8 | moses | How many kinds of material are asked for?
“Gold, and silver, and brass, Violet and purple, and scarlet … fine linen, and goats’ hair, And rams’ skins … violet skins, and setim wood.” That is three metals, five yarns and three skins and wood. Then come oil, spices and stones. The first three verses name eleven materials, none twice. -/
theorem materials :
    (metals ++ threads ++ skinsAndWood).length = 11 ∧ (metals ++ threads ++ skinsAndWood).Nodup := by decide

/-! Exo.25.11 Exo.25.12 Exo.25.13 Exo.25.14 Exo.25.16 |  | How are the ark’s rings set?
“Four golden rings … two rings be on the one side, and two on the other.” The bars pass through the rings so it may be carried. -/
theorem arkRings : 2 + 2 = 4 := by decide

/-! Exo.25.18 Exo.25.19 Exo.25.21 Exo.25.22 | moses | Where is the voice heard?
“From the midst of the two cherubims, which shall be upon the ark.” With one cherub on each side, the midst is between them. -/
theorem between (left right voice : Nat) (h1 : left < voice) (h2 : voice < right) : left < right := by omega

/-! Exo.25.23 Exo.25.24 Exo.25.25 Exo.25.26 Exo.25.27 Exo.25.28 |  | Is the table larger than the ark?
The table is two cubits long, a cubit broad and a cubit and a half high. The ark is two and a half, one and a half, one and a half. In half cubits the table is 4 × 2 × 3 and the ark 5 × 3 × 3, so the ark is larger. -/
theorem tableAndArk : 4 * 2 * 3 = 24 ∧ 5 * 3 * 3 = 45 ∧ 24 < 45 := by decide

/-! Exo.25.29 Exo.25.30 |  | What vessels go with the table?
“Dishes, and bowls, censers, and cups … And thou shalt set upon the table loaves of proposition.” Four kinds of vessel are named. -/
theorem vessels : ["dishes", "bowls", "censers", "cups"].length = 4 := by decide

/-! Exo.25.31 Exo.25.32 Exo.25.33 Exo.25.34 Exo.25.35 Exo.25.36 |  | How many cups are on the candlestick?
“Three cups as it were nuts to every branch” on six branches, “And in the candlestick itself shall be four cups.” That is twenty-two cups. -/
theorem cups : 6 * 3 + 4 = 22 ∧ 3 + 3 = 6 := by decide

/-! Exo.25.37 Exo.25.38 Exo.25.39 Exo.25.40 |  | How many lamps, and how heavy is it?
“Seven lamps” on the candlestick: one on the shaft and six on the branches. Its whole weight is “a talent of the purest gold.” -/
theorem lamps : 1 + 6 = 7 := by decide

/-! Exo.26.2 Exo.26.3 Exo.26.4 Exo.26.5 Exo.26.6 |  | How large are the ten linen curtains joined?
Each curtain is twenty-eight cubits by four. Five and five are joined into two sets, coupled by fifty rings. Ten curtains four cubits broad make forty cubits. -/
theorem linen : 5 + 5 = 10 ∧ 10 * 4 = 40 ∧ 28 * 4 = 112 := by decide

/-! Exo.26.7 Exo.26.8 Exo.26.9 Exo.26.10 Exo.26.11 Exo.26.12 Exo.26.13 |  | How much longer is the goats’ hair cover?
Eleven curtains of thirty cubits by four, against ten of twenty-eight by four. The hair cover is two cubits longer, one cubit hanging down on each side, and one curtain more. -/
theorem hair : 30 - 28 = 2 ∧ 2 = 1 + 1 ∧ 11 - 10 = 1 ∧ 11 * 4 = 44 := by decide

/-! Exo.26.14 |  | How many covers lie over the tabernacle?
The linen, the goats’ hair, then rams’ skins dyed red, “and over that again another cover of violet coloured skins.” Four layers. -/
theorem covers : ["linen", "goats' hair", "rams' skins", "violet skins"].length = 4 := by decide

/-! Exo.26.15 Exo.26.16 Exo.26.17 Exo.26.18 Exo.26.19 Exo.26.20 Exo.26.21 Exo.26.22 Exo.26.23 Exo.26.25 |  | How many boards and sockets?
Twenty boards on the south and twenty on the north, each with two sockets, forty sockets a side. On the west six boards and two corner boards, “in all eight boards, and their silver sockets sixteen.” Forty-eight boards stand on ninety-six sockets. -/
theorem boards : 20 + 20 + 8 = 48 ∧ 2 * 20 = 40 ∧ 2 * 8 = 16 ∧ 40 + 40 + 16 = 96 := by decide

/-! Exo.26.16 Exo.26.18 Exo.26.22 Exo.26.23 |  | How long are the sides?
Each board is a cubit and a half broad. Twenty boards make thirty cubits on each long side. -/
theorem sides : 20 * 3 / 2 = 30 := by decide

/-! Exo.26.26 Exo.26.27 Exo.26.28 Exo.26.29 Exo.26.30 |  | How many bars hold the boards?
Five bars on one side, five on the other, and as many on the west. -/
theorem bars : 5 + 5 + 5 = 15 := by decide

/-! Exo.26.32 Exo.26.33 Exo.26.34 Exo.26.35 |  | Where do the table and candlestick stand?
The ark is within the veil. Outside it, the table stands on the north side and the candlestick on the south, facing each other. -/
theorem placement : ("table", "north") ≠ ("candlestick", "north") := by decide

/-! Exo.26.36 Exo.26.37 |  | How do the veil’s pillars differ from the entrance’s?
Four pillars with sockets of silver stand before the veil. Five pillars with sockets of brass stand at the entrance. The entrance has one more. -/
theorem pillars : 5 = 4 + 1 ∧ "silver" ≠ "brass" := by decide

/-! Exo.27.1 Exo.27.2 Exo.27.3 Exo.27.4 Exo.27.5 Exo.27.6 Exo.27.8 |  | How large is the altar of holocausts?
“Five cubits long and as many broad, that is, foursquare, and three cubits high.” It covers twenty-five square cubits and holds seventy-five cubic cubits, but is made hollow. -/
theorem altar : 5 * 5 = 25 ∧ 5 * 5 * 3 = 75 := by decide

/-! Exo.27.9 Exo.27.10 Exo.27.11 Exo.27.12 Exo.27.13 Exo.27.14 Exo.27.15 |  | How many pillars surround the court?
Twenty pillars on the south, twenty on the north, ten on the west, and three and three on the east, sixty in all. -/
theorem courtPillars : 20 + 20 + 10 + 3 + 3 = 56 ∧ 56 + 4 = 60 := by decide

/-! Exo.27.13 Exo.27.14 Exo.27.15 Exo.27.16 |  | How is the east side divided?
Fifteen cubits of hangings on each side and a hanging of twenty cubits at the entrance make the fifty cubits of the east. -/
theorem eastSide : 15 + 15 + 20 = 50 := by decide

/-! Exo.27.17 Exo.27.19 Exo.27.20 Exo.27.21 | aaron israel | How long does the lamp burn?
“That a lamp may burn always … Aaron and his sons shall order it … until the morning.” The pins and vessels are of brass. -/
theorem lamp (burning : Nat → Prop) (always : ∀ t, burning t) (morning : Nat) : burning morning := always morning

/-! Exo.28.1 Exo.28.2 Exo.28.3 Exo.28.4 Exo.28.5 | aaron nadab abihu eleazar ithamar israel | How many vestments, and for how many priests?
“A rational and an ephod, a tunick and a strait linen garment, a mitre and a girdle.” Six vestments. Aaron and his four sons are taken to minister. -/
theorem vestments : ["rational", "ephod", "tunick", "linen garment", "mitre", "girdle"].length = 6 ∧
    ["Aaron", "Nadab", "Abiu", "Eleazar", "Ithamar"].length = 5 := by decide

/-! Exo.28.6 Exo.28.7 Exo.28.8 Exo.28.9 Exo.28.10 Exo.28.11 Exo.28.12 | aaron israel | How are the names divided on the onyx stones?
“Six names on one stone, and the other six on the other, according to the order of their birth.” Twelve names in two equal sets. -/
theorem onyx : 6 + 6 = 12 ∧ 12 / 2 = 6 := by decide

/-! Exo.28.13 Exo.28.14 Exo.28.15 Exo.28.16 Exo.28.17 Exo.28.18 Exo.28.19 Exo.28.21 | israel | How many stones are in the rational?
Four rows of three stones, “each stone with the name of one according to the twelve tribes.” The rational is a span square. -/
theorem rational : 4 * 3 = 12 := by decide

/-! Exo.28.22 Exo.28.23 Exo.28.24 Exo.28.25 Exo.28.26 Exo.28.27 Exo.28.28 |  | How many rings fasten the rational?
Two rings at the top of the rational, two in its borders, and two on the ephod beneath. Six rings in all. -/
theorem rings : 2 + 2 + 2 = 6 := by decide

/-! Exo.28.29 Exo.28.30 | aaron israel | Where does Aaron bear the names?
On his shoulders on the onyx stones, and on his breast in the rational. Each name is borne twice. -/
theorem twice : 12 * 2 = 24 := by decide

/-! Exo.28.32 Exo.28.33 Exo.28.34 Exo.28.35 | aaron | How do the bells and pomegranates alternate?
“A golden bell and a pomegranate, and again another golden bell and a pomegranate.” They alternate, so in any even run there are as many bells as pomegranates. -/
theorem bells (n : Nat) : ((List.replicate n ["bell", "pomegranate"]).flatten.filter (· == "bell")).length = n := by
  induction n with
  | zero => rfl
  | succ n _ => simp [List.replicate_succ]

/-! Exo.28.37 Exo.28.39 Exo.28.40 Exo.28.41 | aaron | What do the sons of Aaron wear?
Linen tunics, girdles and mitres, three pieces. Aaron wears six. -/
theorem sons : ["tunick", "girdle", "mitre"].length = 3 ∧ 3 < 6 := by decide

end Bible.ExodusTabernacle

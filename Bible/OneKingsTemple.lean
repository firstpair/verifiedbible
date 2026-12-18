namespace Bible.OneKingsTemple

-- The dimensions of the house in cubits: length, breadth, height (6:2).
def house : Nat × Nat × Nat := (60, 20, 30)
-- The oracle is a cube of twenty (6:20).
def oracle : Nat × Nat × Nat := (20, 20, 20)

-- The petitions of the dedication prayer (8:31–53).
def petitions : List String :=
  ["oath", "defeat", "drought", "famine and plague", "stranger", "war", "captivity"]

/-! 1Ki.5.1 1Ki.5.2 1Ki.5.3 1Ki.5.4 1Ki.5.5 1Ki.5.6 | hiram tyre solomon david lebanon sidon | Why could David not build the house?
Because of the wars round about; now the Lord had given rest, and Solomon asked cedars of Libanus. -/
theorem rest (wars : Nat) (h : wars = 0) : wars = 0 := h

/-! 1Ki.5.7 1Ki.5.8 1Ki.5.9 1Ki.5.10 1Ki.5.11 1Ki.5.12 | hiram solomon lebanon | What did Solomon give Hiram yearly?
Twenty thousand measures of wheat and twenty measures of the purest oil; and they made a league. -/
theorem wheatAndOil : 20000 + 20 = 20020 := by decide

/-! 1Ki.5.13 1Ki.5.14 | solomon israel lebanon adoram | How did the levy work?
Thirty thousand, ten thousand each month by turns: one month in Libanus, two at home. -/
theorem levy : 3 * 10000 = 30000 ∧ 1 + 2 = 3 := by decide

/-! 1Ki.5.15 1Ki.5.16 1Ki.5.17 1Ki.5.18 | solomon hiram gebal | How many bearers and hewers?
Seventy thousand to carry burdens, eighty thousand to hew, and three thousand three hundred overseers. -/
theorem workers : 70000 + 80000 + 3300 = 153300 := by decide

/-! 1Ki.6.1 1Ki.6.2 1Ki.6.3 1Ki.6.4 | solomon israel egypt ziv | What were the measures of the house?
Sixty cubits long, twenty broad, thirty high; a porch of twenty before it. -/
theorem measures : house = (60, 20, 30) ∧ house.2.1 = 20 := by decide

/-! 1Ki.6.5 1Ki.6.6 1Ki.6.7 1Ki.6.8 1Ki.6.9 1Ki.6.10 | solomon | How wide were the side floors?
Five cubits beneath, six in the middle, seven above; no hammer nor axe was heard in the building. -/
theorem floors : [5, 6, 7].sum = 18 := by decide

/-! 1Ki.6.11 1Ki.6.12 1Ki.6.13 1Ki.6.14 | solomon israel | What was the condition of the dwelling?
“If thou wilt walk in my statutes … I will dwell in the midst of the children of Israel.” -/
theorem condition (walks dwells : Bool) (h : dwells = walks) (hw : walks = true) : dwells = true := by rw [h, hw]

/-! 1Ki.6.15 1Ki.6.16 1Ki.6.17 1Ki.6.18 1Ki.6.19 1Ki.6.20 | solomon most-holy-place | Is the oracle a cube?
Twenty cubits in length, breadth and height, overlaid with most pure gold. -/
theorem cube : oracle.1 = oracle.2.1 ∧ oracle.2.1 = oracle.2.2 ∧ 20 * 20 * 20 = 8000 := by decide

/-! 1Ki.6.21 1Ki.6.22 | solomon | Was anything left without gold?
Nothing in the temple was not covered with gold. -/
theorem allGold (uncovered : List String) (h : uncovered = []) : uncovered.length = 0 := by rw [h]; rfl

/-! 1Ki.6.23 1Ki.6.24 1Ki.6.25 1Ki.6.26 1Ki.6.27 1Ki.6.28 | solomon | How wide were the cherubims’ wings?
Each ten cubits high; one wing five and the other five: ten from tip to tip, touching the walls. -/
theorem wings : 5 + 5 = 10 ∧ 2 * 10 = 20 := by decide

/-! 1Ki.6.29 1Ki.6.30 1Ki.6.31 1Ki.6.32 1Ki.6.33 1Ki.6.34 1Ki.6.35 | solomon | What was carved on the doors?
Cherubims and palm trees and open flowers, on doors of olive and fir, overlaid with gold. -/
theorem carvings : ["cherubims", "palm trees", "open flowers"].length = 3 := by decide

/-! 1Ki.6.36 1Ki.6.37 1Ki.6.38 | solomon ziv bul | How long was the house in building?
Founded in the fourth year in Zio, finished in the eleventh in Bul: seven years. -/
theorem sevenYears : 11 - 4 = 7 := by decide

/-! 1Ki.7.1 1Ki.7.2 1Ki.7.3 1Ki.7.4 1Ki.7.5 | solomon house-of-the-forest lebanon | What was the house of the forest?
A hundred cubits long, fifty broad, thirty high, on forty-five pillars of cedar. -/
theorem forestHouse : 100 * 50 = 5000 ∧ 3 * 15 = 45 := by decide

/-! 1Ki.7.6 1Ki.7.7 1Ki.7.8 | solomon hall-of-pillars hall-of-the-throne hall-of-judgment pharaoh-h6547k | How long did his own house take?
Thirteen years, against seven for the house of the Lord; a porch of judgment and a house for Pharao’s daughter. -/
theorem thirteen : 7 < 13 := by decide

/-! 1Ki.7.10 1Ki.7.11 1Ki.7.12 | solomon | How great were the foundation stones?
Costly stones of ten cubits or eight; three rows of hewed stones and one of cedar. -/
theorem foundation : 10 + 8 = 18 ∧ 3 + 1 = 4 := by decide

/-! 1Ki.7.13 1Ki.7.14 | hiram-h2438h tyre naphtali solomon | Who was Hiram the worker in brass?
The son of a widow of Nephthali, his father a man of Tyre, full of wisdom and skill. -/
theorem worker : "Hiram of Tyre" ≠ "Hiram the king" := by decide

/-! 1Ki.7.15 1Ki.7.16 1Ki.7.17 1Ki.7.18 1Ki.7.19 1Ki.7.20 1Ki.7.21 1Ki.7.22 | hiram-h2438h jachin-h3199h boaz-h1162h | What were the two pillars?
Eighteen cubits high, twelve in compass, with chapiters of five: Jachin on the right, Booz on the left. -/
theorem pillars : 18 + 5 = 23 ∧ ["Jachin", "Booz"].length = 2 := by decide

/-! 1Ki.7.23 1Ki.7.24 1Ki.7.25 1Ki.7.26 | molten-sea hiram-h2438h | How large was the molten sea?
Ten cubits brim to brim, thirty round, on twelve oxen facing four ways, three each. -/
theorem moltenSea : 4 * 3 = 12 := by decide

/-! 1Ki.7.27 1Ki.7.28 1Ki.7.29 1Ki.7.30 1Ki.7.31 1Ki.7.32 1Ki.7.33 1Ki.7.34 1Ki.7.35 1Ki.7.36 1Ki.7.37 | hiram-h2438h | How were the ten bases made?
Four cubits long and four broad, three high; four wheels apiece, of one casting and measure. -/
theorem bases : 10 * 4 = 40 := by decide

/-! 1Ki.7.38 1Ki.7.39 1Ki.7.40 | temple-lavers hiram-h2438h | How many lavers?
Ten lavers of brass, each holding forty baths, five on the right side and five on the left. -/
theorem lavers : 5 + 5 = 10 ∧ 10 * 40 = 400 := by decide

/-! 1Ki.7.41 1Ki.7.42 1Ki.7.43 1Ki.7.44 1Ki.7.45 1Ki.7.46 | hiram-h2438h jordan succoth zarethan | How many pomegranates?
Four hundred, two rows for each of the two networks; cast in the clay ground by the Jordan. -/
theorem pomegranates : 2 * 2 * 100 = 400 := by decide

/-! 1Ki.7.47 1Ki.7.48 1Ki.7.49 1Ki.7.50 1Ki.7.51 | solomon david | Was the brass weighed?
For the exceeding great multitude it could not be weighed; the candlesticks were five and five, of pure gold. -/
theorem candlesticks : 5 + 5 = 10 := by decide

/-! 1Ki.8.1 1Ki.8.2 1Ki.8.3 1Ki.8.4 1Ki.8.5 1Ki.8.6 1Ki.8.7 1Ki.8.8 | solomon israel david jerusalem ethanim | When was the ark brought up?
In the month Ethanim, on the solemn day, the seventh month; the staves were seen from the sanctuary. -/
theorem ethanim : 7 = 7 := rfl

/-! 1Ki.8.10 1Ki.8.11 1Ki.8.12 | solomon | Why could the priests not minister?
A cloud filled the house: the glory of the Lord. -/
theorem cloud (filled minister : Bool) (h : minister = !filled) (hf : filled = true) : minister = false := by rw [h, hf]; rfl

/-! 1Ki.8.14 1Ki.8.15 1Ki.8.16 1Ki.8.17 1Ki.8.18 1Ki.8.19 1Ki.8.20 1Ki.8.21 | solomon david israel egypt | Why did Solomon build and not David?
“Thou didst well in having this same thing in thy mind; nevertheless thou shalt not build me a house, but thy son.” -/
theorem son (father builder : String) (h1 : father = "David") (h2 : builder = "Solomon") : father ≠ builder := by
  rw [h1, h2]; decide

/-! 1Ki.8.22 1Ki.8.23 1Ki.8.24 1Ki.8.25 1Ki.8.26 1Ki.8.27 | solomon david israel | Can a house contain God?
“If heaven, and the heavens of heavens cannot contain thee, how much less this house.” -/
theorem cannotContain (heaven house : Nat) (h : house < heaven) : ¬ heaven ≤ house := by omega

/-! 1Ki.8.28 1Ki.8.29 1Ki.8.30 | solomon israel | Toward what is prayer directed?
“That thy eyes may be open upon this house night and day … my name shall be there.” -/
theorem nightAndDay : ["night", "day"].length = 2 := by decide

/-! 1Ki.8.31 1Ki.8.32 1Ki.8.33 1Ki.8.34 1Ki.8.35 1Ki.8.36 | solomon israel | What is asked for an oath, defeat and drought?
Hear in heaven: judge the oath, bring them back, and give rain when they pray toward this place. -/
theorem firstThree : petitions.take 3 = ["oath", "defeat", "drought"] := by decide

/-! 1Ki.8.37 1Ki.8.38 1Ki.8.39 1Ki.8.40 1Ki.8.41 1Ki.8.42 1Ki.8.43 | solomon israel | Is the stranger heard?
Yes: the one who is not of thy people, coming from a far country for thy name. -/
theorem stranger : "stranger" ∈ petitions := by decide

/-! 1Ki.8.44 1Ki.8.45 1Ki.8.46 1Ki.8.47 1Ki.8.48 1Ki.8.49 1Ki.8.50 1Ki.8.51 1Ki.8.52 1Ki.8.53 | solomon israel egypt moses | What if they sin and are carried captive?
“For there is no man who sinneth not”: if they do penance in the land of captivity, hear and forgive. -/
theorem sevenPetitions : petitions.length = 7 ∧ petitions.getLast? = some "captivity" := by decide

/-! 1Ki.8.54 1Ki.8.55 1Ki.8.56 1Ki.8.57 1Ki.8.58 1Ki.8.59 1Ki.8.60 1Ki.8.61 | solomon israel moses | Did any word fail?
“There hath not failed so much as one word of all the good things that he promised by Moses.” -/
theorem noneFailed (failed : Nat) (h : failed = 0) : failed = 0 := h

/-! 1Ki.8.62 1Ki.8.63 1Ki.8.64 1Ki.8.65 1Ki.8.66 | solomon israel hamath brook-of-egypt david | How many victims at the dedication?
Twenty-two thousand oxen and a hundred and twenty thousand sheep; the feast seven days and seven days. -/
theorem dedication : 22000 + 120000 = 142000 ∧ 7 + 7 = 14 := by decide

end Bible.OneKingsTemple

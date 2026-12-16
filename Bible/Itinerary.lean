namespace Bible.Itinerary

def route : List (String × Nat) := [
  ("rameses", 3),
  ("succoth-h5523h", 5),
  ("etham", 6),
  ("pi-hahiroth", 7),
  ("marah", 8),
  ("elim", 9),
  ("red-sea", 10),
  ("sin", 11),
  ("dophkah", 12),
  ("alush", 13),
  ("rephidim", 14),
  ("sinai-wilderness", 15),
  ("kibroth-hattaavah", 16),
  ("hazeroth", 17),
  ("rithmah", 18),
  ("rimmon-perez", 19),
  ("libnah-h3841g", 20),
  ("rissah", 21),
  ("kehelathah", 22),
  ("shepher-mount", 23),
  ("haradah", 24),
  ("makheloth", 25),
  ("tahath-h8480g", 26),
  ("terah-h8646h", 27),
  ("mithkah", 28),
  ("hashmonah", 29),
  ("moseroth", 30),
  ("bene-jaakan", 31),
  ("hor-haggidgad", 32),
  ("jotbathah", 33),
  ("abronah", 34),
  ("ezion-geber", 35),
  ("kadesh", 36),
  ("hor-mount", 37),
  ("zalmonah", 41),
  ("punon", 42),
  ("oboth", 43),
  ("iye-abarim", 44),
  ("dibon", 45),
  ("diblathaim", 46),
  ("abarim-mountains", 47),
  ("moab-plains", 48)]

def places := route.map Prod.fst
def legs := places.zip places.tail

/-! Num.33.1 Num.33.2 Num.33.3 Num.33.4 Num.33.5 | moses aaron rameses succoth-h5523h | Why does the count of journeys differ from the count of places?
Moses records the point of departure before the first camp. Pairing each position with its successor leaves the last position without an outgoing journey. -/
theorem journeys : places.length = 42 ∧ legs.length = 41 ∧
    legs.head? = some ("rameses", "succoth-h5523h") ∧
    legs.getLast? = some ("abarim-mountains", "moab-plains") := by decide

/-! Num.33.5 Num.33.6 Num.33.7 Num.33.8 Num.33.9 Num.33.10 Num.33.11 | etham pi-hahiroth marah elim red-sea sin | Where does the return to the sea fall relative to the crossing?
The sea crossing occurs on the way to Mara. Elim with its springs follows Mara. Only then is the shore listed as a camp in its own right. -/
theorem shore : (places.drop 2).take 6 =
    ["etham","pi-hahiroth","marah","elim","red-sea","sin"] ∧
    ("pi-hahiroth","red-sea") ∉ legs := by decide

/-! Num.33.9 Num.33.10 Num.33.11 Num.33.12 Num.33.13 Num.33.14 Num.33.15 | elim rephidim sinai-wilderness | How far apart are the springs and the camp without drinking water?
Count the intervening camps after Elim and before Raphidim. The four names measure the sequence of stops. The passage gives no duration for these legs. -/
theorem springs : (places.drop 5).take 7 =
    ["elim","red-sea","sin","dophkah","alush","rephidim","sinai-wilderness"] ∧
    ((places.drop 6).takeWhile (· != "rephidim")).length = 4 := by decide

/-! Num.33.11 Num.33.15 Num.33.16 Num.33.17 Num.33.18 Num.33.19 Num.33.20 Num.33.21 Num.33.22 Num.33.23 Num.33.24 Num.33.25 Num.33.26 Num.33.27 Num.33.28 Num.33.29 Num.33.30 Num.33.31 Num.33.32 Num.33.33 Num.33.34 Num.33.35 Num.33.36 | sin sinai-wilderness zin kadesh ezion-geber | Can the two deserts printed as Sin be collapsed into one stage?
The Hebrew forms are סין and צן. With the camp at Cades as the second endpoint, twenty stops intervene between Sinai and Cades. The itinerary preserves a distinct directory key at every position. -/
theorem deserts : places[7]? = some "sin" ∧ places[11]? = some "sinai-wilderness" ∧
    places[32]? = some "kadesh" ∧ ((places.drop 12).takeWhile (· != "kadesh")).length = 20 ∧
    places.Nodup := by decide

/-! Num.33.36 Num.33.37 Num.33.38 Num.33.39 Num.33.40 Num.33.41 | kadesh hor-mount aaron zalmonah | Does the report about Aaron interrupt the sequence of camps?
The narrative dates Aaron’s death, gives his age and reports news reaching Arad. The next departure is still from Hor. The two adjacent journeys therefore meet there across a gap of three verses. -/
theorem pause : (route.drop 32).take 3 = [("kadesh",36),("hor-mount",37),("zalmonah",41)] ∧
    legs[33]? = some ("hor-mount","zalmonah") := by decide

/-! Num.33.41 Num.33.42 Num.33.43 Num.33.44 Num.33.45 Num.33.46 Num.33.47 Num.33.48 Num.33.49 | hor-mount oboth iye-abarim abarim-mountains nebo-mount moab-plains beth-jeshimoth shittim jordan | Do the boundaries of the camp add two more stops?
Eight journeys remain after Hor. The mountains face Nabo. The last encampment extends between Bethsimoth and Ablesatim along the Jordan. All three landmarks are outside the list of destinations. -/
theorem extent : (legs.drop 33).length = 8 ∧ places.getLast? = some "moab-plains" ∧
    "nebo-mount" ∉ places ∧ "beth-jeshimoth" ∉ places ∧ "shittim" ∉ places := by decide

end Bible.Itinerary

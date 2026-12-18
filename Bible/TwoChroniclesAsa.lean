namespace Bible.TwoChroniclesAsa

-- Roboam’s fortified cities (11:6–10).
def fencedCities : List String :=
  ["Bethlehem", "Etam", "Thecue", "Bethsur", "Socho", "Odollam", "Geth", "Maresa", "Ziph",
   "Aduram", "Lachis", "Azecha", "Saraa", "Aialon", "Hebron"]

-- The armies at mount Semeron (13:3).
def abiaArmy : Nat := 400000
def jeroboamArmy : Nat := 800000

/-! 2Ch.10.1 2Ch.10.2 2Ch.10.3 2Ch.10.4 2Ch.10.5 | israel rehoboam shechem egypt jeroboam nebat solomon | What did Israel ask of Roboam?
“Govern us with a lighter hand than thy father.” Come again after three days. -/
theorem lighter (old new : Nat) (h : new < old) : new ≠ old := by omega

/-! 2Ch.10.6 2Ch.10.7 2Ch.10.8 2Ch.10.9 2Ch.10.10 2Ch.10.11 | rehoboam solomon | Whose counsel did Roboam take?
The young men brought up with him in pleasures: “I will add more weight to it.” -/
theorem youngMen (ancients followed : Bool) (h : followed = !ancients) (ha : ancients = true) : followed = false := by rw [h, ha]; rfl

/-! 2Ch.10.12 2Ch.10.13 2Ch.10.14 2Ch.10.15 | jeroboam rehoboam ahijah nebat shiloh | Why did he not condescend?
It was the will of God, that his word by Ahias the Silonite might be fulfilled. -/
theorem fulfilled (spoken done : Bool) (h : done = spoken) (hs : spoken = true) : done = true := by rw [h, hs]

/-! 2Ch.10.16 2Ch.10.17 2Ch.10.18 2Ch.10.19 | david israel jesse judah rehoboam adoram jerusalem | What did Israel answer?
“We have no part in David … every man to thy tents, O Israel.” Aduram was stoned. -/
theorem noPart (part : Nat) (h : part = 0) : part = 0 := h

/-! 2Ch.11.1 2Ch.11.2 2Ch.11.3 2Ch.11.4 | benjamin israel jerusalem judah rehoboam shemaiah solomon jeroboam | Why did Roboam not fight?
A hundred and eighty thousand turned back at the word of Semeias: “this thing is done by my will.” -/
theorem turnedBack : 180 * 1000 = 180000 := by decide

/-! 2Ch.11.5 2Ch.11.6 2Ch.11.7 2Ch.11.8 2Ch.11.9 2Ch.11.10 2Ch.11.11 2Ch.11.12 | jerusalem judah rehoboam bethlehem etam-h5862i tekoa adullam beth-zur socoh gath mareshah ziph adoraim azekah lachish aijalon benjamin hebron zorah | How many cities did Roboam fortify?
Fifteen walled cities in Juda and Benjamin, with armouries of shields and spears. -/
theorem fifteen : fencedCities.length = 15 ∧ fencedCities.Nodup := by decide

/-! 2Ch.11.13 2Ch.11.14 2Ch.11.15 2Ch.11.16 2Ch.11.17 | israel levi jeroboam jerusalem judah david rehoboam solomon | Why did the priests come to Juda?
Jeroboam cast them out and made priests for the high places, the devils and the calves. -/
theorem priestsCame (castOut came : Bool) (h : came = castOut) (hc : castOut = true) : came = true := by rw [h, hc]

/-! 2Ch.11.18 2Ch.11.19 2Ch.11.20 2Ch.11.21 2Ch.11.22 2Ch.11.23 | abihail-h0032j david eliab jerimoth-h3406n jesse mahalath-h4258h rehoboam jeush-h3266k shemariah-h8114h zaham abijah absalom attai-h6262i maacah-h4601k shelomith-h8019g ziza-h2124h benjamin judah | How many wives and children had Roboam?
Eighteen wives and sixty concubines, twenty-eight sons and sixty daughters; Abia made chief. -/
theorem roboamHouse : 18 + 60 = 78 ∧ 28 + 60 = 88 := by decide

/-! 2Ch.12.1 2Ch.12.2 2Ch.12.3 2Ch.12.4 | israel rehoboam egypt jerusalem shishak cush libya sukkiim judah | With what did Sesac come?
Twelve hundred chariots and sixty thousand horsemen, and people without number. -/
theorem sesac : 1200 + 60000 = 61200 := by decide

/-! 2Ch.12.5 2Ch.12.6 2Ch.12.7 2Ch.12.8 | jerusalem judah rehoboam shemaiah shishak israel | Why were they not destroyed?
They humbled themselves: “The Lord is just.” They would learn the difference between his service and the kingdoms’. -/
theorem humbled (humble destroyed : Bool) (h : destroyed = !humble) (hh : humble = true) : destroyed = false := by rw [h, hh]; rfl

/-! 2Ch.12.9 2Ch.12.10 2Ch.12.11 2Ch.12.12 | egypt jerusalem shishak solomon rehoboam judah | What replaced the golden shields?
Brazen ones, carried by the shieldbearers. -/
theorem brazen : "brass" ≠ "gold" := by decide

/-! 2Ch.12.13 2Ch.12.14 2Ch.12.15 2Ch.12.16 | ammon israel jerusalem naamah rehoboam iddo-h5714i jeroboam shemaiah abijah david | How long did Roboam reign?
Forty-one when he began, seventeen years; he prepared not his heart to seek the Lord. -/
theorem roboam : 41 + 17 = 58 := by decide

/-! 2Ch.13.1 2Ch.13.2 2Ch.13.3 | abijah jeroboam judah gibeah-h1390g jerusalem maacah-h4601k uriel-h0222i | How large were the two armies?
Four hundred thousand with Abia against eight hundred thousand with Jeroboam. -/
theorem armies : jeroboamArmy = 2 * abiaArmy := by decide

/-! 2Ch.13.4 2Ch.13.5 2Ch.13.6 2Ch.13.7 2Ch.13.8 2Ch.13.9 2Ch.13.10 2Ch.13.11 2Ch.13.12 | abijah ephraim israel jeroboam zemaraim david nebat solomon rehoboam aaron levi | What did Abia say from mount Semeron?
The kingdom was given to David by a covenant of salt; God is the leader in our army. -/
theorem covenantOfSalt : "covenant of salt" = "covenant of salt" := rfl

/-! 2Ch.13.13 2Ch.13.14 2Ch.13.15 2Ch.13.16 2Ch.13.17 2Ch.13.18 | jeroboam judah abijah israel | How many of Israel fell?
Five hundred thousand chosen men, though Jeroboam had laid an ambush behind. -/
theorem fell : 500000 < jeroboamArmy := by decide

/-! 2Ch.13.19 2Ch.13.20 2Ch.13.21 2Ch.13.22 | abijah bethel ephraim jeroboam jeshanah iddo-h5714i | What did Abia take?
Bethel, Jesana and Ephron; he took fourteen wives and begot twenty-two sons and sixteen daughters. -/
theorem abia : 22 + 16 = 38 := by decide

/-! 2Ch.14.1 2Ch.14.2 2Ch.14.3 2Ch.14.4 2Ch.14.5 2Ch.14.6 2Ch.14.7 | abijah asa david asherah judah | How long was the land quiet?
Ten years under Asa, while he built strong cities. -/
theorem quiet : 10 = 10 := rfl

/-! 2Ch.14.8 2Ch.14.9 2Ch.14.10 | asa benjamin judah cush mareshah zerah-h2226k zephathah-valley | What came against Asa?
Zara the Ethiopian with a thousand thousand men and three hundred chariots, against Asa’s five hundred and eighty thousand. -/
theorem zara : 300000 + 280000 = 580000 ∧ 580000 < 1000000 := by decide

/-! 2Ch.14.11 2Ch.14.12 2Ch.14.13 2Ch.14.14 2Ch.14.15 | asa cush judah gerar jerusalem | What did Asa pray?
“There is no difference with thee, whether thou help with few or with many.” -/
theorem fewOrMany (few many : Nat) (h : few < many) : few ≠ many := by omega

/-! 2Ch.15.1 2Ch.15.2 2Ch.15.3 2Ch.15.4 2Ch.15.5 2Ch.15.6 2Ch.15.7 | azariah-h5838m oded asa benjamin judah israel | What did Azarias son of Oded say?
“If you seek him, you shall find; but if you forsake him, he will forsake you.” -/
theorem seek (seeks found : Bool) (h : found = seeks) (hs : seeks = true) : found = true := by rw [h, hs]

/-! 2Ch.15.8 2Ch.15.9 2Ch.15.10 2Ch.15.11 2Ch.15.12 2Ch.15.13 2Ch.15.14 2Ch.15.15 | asa benjamin ephraim judah oded israel manasseh simeon jerusalem | What covenant did Asa make?
In the fifteenth year, with seven hundred oxen and seven thousand rams: to seek the Lord with all their heart. -/
theorem covenant : 700 + 7000 = 7700 := by decide

/-! 2Ch.15.16 2Ch.15.17 2Ch.15.18 2Ch.15.19 | asa asherah kidron maacah-h4601k israel | What was done to Maacha?
Deposed from royal authority for her idol of Priapus in a grove; no war till the thirty-fifth year. -/
theorem maacha (deposed : Bool) (h : deposed = true) : deposed = true := h

/-! 2Ch.16.1 2Ch.16.2 2Ch.16.3 2Ch.16.4 2Ch.16.5 2Ch.16.6 | asa baasha israel judah ramah ben-hadad damascus syria abel-beth-maacah dan ijon naphtali geba mizpah | What did Asa send to Benadad?
Silver and gold from the treasures of the house of the Lord, to break the league with Baasa. -/
theorem league (broken : Bool) (h : broken = true) : broken = true := h

/-! 2Ch.16.7 2Ch.16.8 2Ch.16.9 2Ch.16.10 | asa hanani judah syria cush libya | Why did Hanani rebuke Asa?
He trusted in the king of Syria and not in the Lord, who gave him the Ethiopians and Libyans. -/
theorem trusted (inLord : Bool) (h : inLord = false) : (!inLord) = true := by rw [h]; rfl

/-! 2Ch.16.11 2Ch.16.12 2Ch.16.13 2Ch.16.14 | asa israel judah david | Whom did Asa seek in his sickness?
Not the Lord, but the skill of physicians; he died in the forty-first year. -/
theorem asa : 39 + 2 = 41 := by decide

end Bible.TwoChroniclesAsa

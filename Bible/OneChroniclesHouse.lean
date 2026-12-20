import Bible.Catalog

namespace Bible.OneChroniclesHouse

-- The census returned by Joab (21:5), Levi and Benjamin not numbered (21:6).
def israelCount : Nat := 1100000
def judaCount : Nat := 470000

-- The three choices offered by Gad (21:12).
def choices : List (String × Nat) := [("years of famine", 3), ("months of flight", 3), ("days of the sword of the Lord", 3)]

/-! 1Ch.17.1 1Ch.17.2 1Ch.17.3 1Ch.17.4 1Ch.17.5 1Ch.17.6 | david nathan israel | Did the Lord ask for a house of cedar?
“I have not remained in a house … but have been always changing places in a tabernacle.” -/
theorem tabernacle (askedForCedar : Bool) (h : askedForCedar = false) : (!askedForCedar) = true := by rw [h]; rfl

/-! 1Ch.17.7 1Ch.17.8 1Ch.17.9 1Ch.17.10 | david israel | What had the Lord done for David?
Took him from the pastures, following the sheep, to be ruler of Israel; and will build him a house. -/
theorem fromPastures : ["pastures", "ruler"].length = 2 := by decide

/-! 1Ch.17.11 1Ch.17.12 1Ch.17.13 1Ch.17.14 1Ch.17.15 | david nathan | What was promised to David’s seed?
He shall build me a house; I will be to him a father and he a son; his throne for ever. -/
theorem fatherAndSon (father son : String) (h1 : father = "the Lord") (h2 : son = "David’s seed") : father ≠ son := by
  rw [h1, h2]; decide

/-! 1Ch.17.16 1Ch.17.17 1Ch.17.18 1Ch.17.19 | david | What did David answer?
“Who am I, O Lord God, and what is my house, that thou shouldst give me such things?” -/
theorem whoAmI (deserved given : Nat) (h : deserved < given) : deserved ≠ given := by omega

/-! 1Ch.17.20 1Ch.17.21 1Ch.17.22 1Ch.17.23 1Ch.17.24 1Ch.17.25 1Ch.17.26 1Ch.17.27 | egypt israel david | Is there any like the Lord?
None like thee, and no other God beside thee; no nation like thy people Israel. -/
theorem noneLike (others : Nat) (h : others = 0) : others = 0 := h

/-! 1Ch.18.1 1Ch.18.2 1Ch.18.3 1Ch.18.4 1Ch.18.5 1Ch.18.6 | david gath philistia moab euphrates hadadezer zobah damascus syria | What did David take from Adarezer?
A thousand chariots, seven thousand horsemen and twenty thousand footmen; twenty-two thousand Syrians fell. -/
theorem adarezer : 1000 + 7000 + 20000 = 28000 ∧ 22 * 1000 = 22000 := by decide

/-! 1Ch.18.7 1Ch.18.8 1Ch.18.9 1Ch.18.10 1Ch.18.11 | david hadadezer jerusalem berothah solomon tibhath hamath toi zobah joram-h3141g amalek ammon edom moab philistia | What became of the spoils?
Golden quivers and much brass, of which Solomon made the brazen sea; all consecrated to the Lord. -/
theorem consecrated : ["gold", "silver", "brass"].length = 3 := by decide

/-! 1Ch.18.12 1Ch.18.13 | abishai edom salt-valley zeruiah david | How many Edomites did Abisai slay?
Eighteen thousand in the vale of the saltpits. -/
theorem edomites : 18 * 1000 = 18000 := by decide

/-! 1Ch.18.14 1Ch.18.15 1Ch.18.16 1Ch.18.17 | david israel ahilud jehoshaphat-h3092g joab zeruiah abiathar ahimelech-h0288i ahitub-h0285h seraiah-h8304g zadok benaiah cherethite jehoiada-h3077g pelethites | Who served David’s government?
Joab over the army, Josaphat recorder, Sadoc and Achimelech priests, Susa scribe, Banaias over the Cerethi. -/
theorem officers : ["Joab", "Josaphat", "Sadoc", "Achimelech", "Susa", "Banaias"].length = 6 := by decide

/-! 1Ch.19.1 1Ch.19.2 1Ch.19.3 1Ch.19.4 1Ch.19.5 | ammon nahash-h5176h david hanun jericho | How did Hanon treat David’s servants?
He shaved their heads and beards and cut their garments; “Stay in Jericho till your beard grow.” -/
theorem beards (grown : Bool) (h : grown = false) : (!grown) = true := by rw [h]; rfl

/-! 1Ch.19.6 1Ch.19.7 1Ch.19.8 1Ch.19.9 | ammon aram-maacah david hanun mesopotamia zobah maacah medeba joab | What did Ammon hire?
Thirty-two thousand chariots and the king of Maacha, for a thousand talents of silver. -/
theorem hired : 32 * 1000 = 32000 := by decide

/-! 1Ch.19.10 1Ch.19.11 1Ch.19.12 1Ch.19.13 1Ch.19.14 1Ch.19.15 | israel joab syria abishai ammon jerusalem | How did Joab divide the battle?
He against the Syrians, Abisai against Ammon, each to help the other if pressed. -/
theorem help (strong helps : Bool) (h : helps = strong) (hs : strong = true) : helps = true := by rw [h, hs]

/-! 1Ch.19.16 1Ch.19.17 1Ch.19.18 1Ch.19.19 | euphrates hadadezer israel shobach syria david jordan ammon | How many Syrians fell?
Seven thousand chariots and forty thousand footmen, with Sophach their general. -/
theorem syrians : 7000 + 40000 = 47000 := by decide

/-! 1Ch.20.1 1Ch.20.2 1Ch.20.3 | ammon rabbah joab david jerusalem | Does the gold weight give the weight of the entire crown?
Joab attacks Rabba of Ammon while David remains in Jerusalem. The crown is reported with a talent of gold and precious stones. Counting the gold alone gives a strict lower bound if the stones have positive weight in the same units. -/
theorem crown (attacks stays : Talmud.Person → Catalog.Entry → Prop)
    (capital : Catalog.Entry → Catalog.Entry)
    (city : capital Catalog.ammon = Catalog.rabbah)
    (expedition : attacks Catalog.joab Catalog.rabbah)
    (home : stays Catalog.david Catalog.jerusalem)
    (talent gold stones total : Nat)
    (report : gold = talent)
    (gems : 0 < stones)
    (parts : gold + stones ≤ total) :
    ∃ commander king, attacks commander (capital Catalog.ammon) ∧ stays king Catalog.jerusalem ∧ commander ≠ king ∧ talent < total := by
  rw [city]
  exact ⟨_,_,expedition,home,by decide,by omega⟩

/-! 1Ch.20.4 1Ch.20.5 1Ch.20.6 1Ch.20.7 | sibbecai saph elhanan lahmi jonathan-shimeah huge-man shimeah gezer hushathites philistia rapha gath goliath jaare-oregim david israel | Which of the three encounters gives the count of fingers and toes?
The first victory is at Gazer and the second concerns Goliath’s brother, indexed as Lahmi. In Geth the tall man insults Israel and Jonathan son of Samaa kills him. Six digits on each of four limbs give twenty-four on that man alone. -/
theorem sixFingers (killed : Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (digits : Talmud.Person → Nat)
    (first : killed Catalog.sibbecai Catalog.saph)
    (second : killed Catalog.elhanan Catalog.lahmi)
    (third : killed Catalog.«jonathan-shimeah» Catalog.«huge-man»)
    (kin : son Catalog.«jonathan-shimeah» Catalog.shimeah)
    (count : digits Catalog.«huge-man» = 2 * 6 + 2 * 6) :
    ∃ victor foe, killed victor foe ∧ son victor Catalog.shimeah ∧ digits foe = 24 ∧
    ∀ p ∈ [(Catalog.sibbecai,Catalog.saph),(Catalog.elhanan,Catalog.lahmi),(victor,foe)], killed p.1 p.2 := by
  refine ⟨_,_,third,kin,count,?_⟩
  simp [first,second,third]

/-! 1Ch.21.1 1Ch.21.2 1Ch.21.3 1Ch.21.4 | david israel satan beersheba dan joab jerusalem | Who moved David to number Israel?
Satan rose up; Joab answered: “Why doth my lord seek this thing, which may be imputed as a sin to Israel?” -/
theorem objected (objected counted : Bool) (h1 : objected = true) (h2 : counted = true) : (objected && counted) = true := by
  rw [h1, h2]; rfl

/-! 1Ch.21.5 1Ch.21.6 1Ch.21.7 1Ch.21.8 | david israel joab judah benjamin levi | What was the number?
Eleven hundred thousand of Israel and four hundred and seventy thousand of Juda; Levi and Benjamin not numbered. -/
theorem census : israelCount + judaCount = 1570000 := by decide

/-! 1Ch.21.9 1Ch.21.10 1Ch.21.11 1Ch.21.12 1Ch.21.13 | david gad-h1410h israel | What were the three choices?
Three years’ famine, three months’ flight, or three days of the sword of the Lord. -/
theorem threeThrees : choices.length = 3 ∧ choices.all (·.2 = 3) = true := by decide

/-! 1Ch.21.14 1Ch.21.15 1Ch.21.16 1Ch.21.17 | israel jebusites jerusalem ornan david | Where stood the angel?
Between heaven and earth, a drawn sword over Jerusalem, at the thrashingfloor of Ornan; seventy thousand fell. -/
theorem seventyThousand : 70 * 1000 = 70000 := by decide

/-! 1Ch.21.18 1Ch.21.19 1Ch.21.20 1Ch.21.21 1Ch.21.22 1Ch.21.23 1Ch.21.24 | david gad-h1410h jebusites ornan | Why would David not take the floor freely?
“I will not take it from thee, and so offer to the Lord holocausts free cost.” -/
theorem notFree (price : Nat) (h : 0 < price) : price ≠ 0 := by omega

/-! 1Ch.21.25 1Ch.21.26 1Ch.21.27 1Ch.21.28 1Ch.21.29 1Ch.21.30 | david ornan jebusites gibeon moses | What did David give Ornan?
Six hundred sicles of gold of just weight; fire from heaven answered on the altar. -/
theorem sixHundred : 6 * 100 = 600 := by decide

/-! 1Ch.22.1 1Ch.22.2 1Ch.22.3 1Ch.22.4 1Ch.22.5 | david israel sidon tyre solomon | Why did David prepare in abundance?
“Solomon my son is very young and tender, and the house … must be such as to be renowned in all countries.” -/
theorem prepared (young : Bool) (h : young = true) : young = true := h

/-! 1Ch.22.6 1Ch.22.7 1Ch.22.8 1Ch.22.9 1Ch.22.10 | israel solomon david | Why was David not to build?
“Thou hast shed much blood”; the son, a man of rest, Solomon, shall build. -/
theorem manOfRest (blood builds : Bool) (h : builds = !blood) (hb : blood = true) : builds = false := by rw [h, hb]; rfl

/-! 1Ch.22.11 1Ch.22.12 1Ch.22.13 1Ch.22.14 1Ch.22.15 1Ch.22.16 | israel moses | What had David prepared?
A hundred thousand talents of gold and a thousand thousand talents of silver; brass and iron without number. -/
theorem treasure : 100000 + 1000000 = 1100000 := by decide

/-! 1Ch.22.17 1Ch.22.18 1Ch.22.19 | david israel solomon | What did David charge the princes?
“Give your hearts and your souls to seek the Lord: and arise, and build.” -/
theorem arise : ["hearts", "souls"].length = 2 := by decide

end Bible.OneChroniclesHouse

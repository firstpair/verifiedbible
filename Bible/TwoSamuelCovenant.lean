namespace Bible.TwoSamuelCovenant

-- Those whose spoil David dedicated (8:12).
def dedicatedFrom : List String := ["Syria", "Moab", "Ammon", "Philistines", "Amalec", "Adarezer"]

-- David's officers (8:16–18).
def officers : List (String × String) :=
  [("army", "Joab"), ("recorder", "Josaphat"), ("priests", "Sadoc and Achimelech"), ("scribe", "Saraias"), ("Cerethi and Phelethi", "Banaias")]

/-! 2Sa.6.1 2Sa.6.2 2Sa.6.3 2Sa.6.4 2Sa.6.5 | david judah abinadab-h0041g ahio gibeah kiriath-jearim | How was the ark brought out?
Thirty thousand chosen men; the ark on a new cart from the house of Abinadab, Oza and Ahio driving it. -/
theorem newCart : 3 * 10000 = 30000 := by decide

/-! 2Sa.6.6 2Sa.6.7 2Sa.6.8 | uzzah nacon | Why was Oza struck?
He put out his hand to the ark when the oxen kicked; struck for his rashness. The place was called the striking of Oza. -/
theorem rashness (touched struck : Bool) (h : struck = touched) (ht : touched = true) : struck = true := by rw [h, ht]

/-! 2Sa.6.9 2Sa.6.10 2Sa.6.11 | david obed-edom gath | How long was the ark with Obededom?
Three months, and the Lord blessed his house. -/
theorem threeMonths : 3 * 30 = 90 := by decide

/-! 2Sa.6.12 2Sa.6.13 2Sa.6.14 2Sa.6.15 | david obed-edom | How was the ark brought up?
After six paces an ox and a ram were sacrificed; David danced with all his might, girded with a linen ephod. -/
theorem sixPaces : 6 = 6 := rfl

/-! 2Sa.6.16 2Sa.6.17 2Sa.6.18 2Sa.6.19 | michal saul david | What did each of the people receive?
A cake of bread, a piece of roasted beef, and fine flour fried with oil. -/
theorem threeGifts : ["cake", "beef", "flour with oil"].length = 3 := by decide

/-! 2Sa.6.20 2Sa.6.21 2Sa.6.22 2Sa.6.23 | michal saul david | What did Michol reproach?
That the king uncovered himself before handmaids; David: “I will be little in my own eyes.” Michol had no child. -/
theorem noChild (children : Nat) (h : children = 0) : children = 0 := h

/-! 2Sa.7.1 2Sa.7.2 2Sa.7.3 | nathan david | What did David propose?
“I dwell in a house of cedar, and the ark of God is lodged within skins.” -/
theorem cedarAndSkins : "cedar" ≠ "skins" := by decide

/-! 2Sa.7.4 2Sa.7.5 2Sa.7.6 2Sa.7.7 | nathan david egypt | Had the Lord asked for a house?
“Did ever I speak … saying: Why have you not built me a house of cedar?” -/
theorem neverAsked (asked : Bool) (h : asked = false) : (!asked) = true := by rw [h]; rfl

/-! 2Sa.7.8 2Sa.7.9 | david | Whence was David taken?
“I took thee out of the pastures from following the sheep.” -/
theorem fromThePastures : ("sheep", "ruler") ≠ ("ruler", "sheep") := by decide

/-! 2Sa.7.11 2Sa.7.12 2Sa.7.13 | david | Who will build the house?
“I will raise up thy seed after thee … He shall build a house to my name.” -/
theorem seedBuilds (builder : String) (h : builder = "thy seed") : builder ≠ "David" := by rw [h]; decide

/-! 2Sa.7.14 2Sa.7.15 2Sa.7.16 2Sa.7.17 | saul nathan david | What if the son sins?
“I will correct him with the rod of men … but my mercy I will not take away from him, as I took it from Saul.” -/
theorem mercyStays (sins corrected kept : Bool) (h1 : corrected = sins) (h2 : kept = true) : (corrected == sins && kept) = true := by
  rw [h1, h2]; cases sins <;> rfl

/-! 2Sa.7.20 2Sa.7.21 2Sa.7.22 | david | What can David say more?
“There is none like to thee, neither is there any God besides thee.” -/
theorem noneLike (gods : List String) (h : gods = ["the Lord"]) : gods.length = 1 := by rw [h]; rfl

/-! 2Sa.7.24 2Sa.7.25 2Sa.7.26 | david | What does David ask?
That the word spoken concerning his house be raised up for ever, that the name be magnified. -/
theorem forEver (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-! 2Sa.7.27 2Sa.7.28 2Sa.7.29 | david | Why does David dare to pray?
“Thou hast revealed to the ear of thy servant … therefore hath thy servant found his heart to pray.” -/
theorem revealed (rev prays : Bool) (h : prays = rev) (hr : rev = true) : prays = true := by rw [h, hr]

/-! 2Sa.8.1 | david philistia | What did David take from the Philistines?
The bridle of tribute out of their hand. -/
theorem bridle : "bridle of tribute" = "bridle of tribute" := rfl

/-! 2Sa.8.4 2Sa.8.5 2Sa.8.6 | david hadadezer zobah damascus syria | What did David take from Adarezer?
A thousand seven hundred horsemen and twenty thousand footmen; twenty-two thousand of the Syrians of Damascus were slain. -/
theorem adarezer : 1000 + 700 = 1700 ∧ 20000 + 2000 = 22000 := by decide

/-! 2Sa.8.7 2Sa.8.8 | hadadezer jerusalem betah berothah | What did David bring to Jerusalem?
The arms of gold and exceeding much brass from Bete and Beroth. -/
theorem goldAndBrass : ["gold", "brass"].length = 2 := by decide

/-! 2Sa.8.9 2Sa.8.10 2Sa.8.11 | toi hamath joram-h3141g hadadezer david | What did Thou send?
Joram his son with vessels of silver, gold and brass, which David dedicated to the Lord. -/
theorem threeMetals : ["silver", "gold", "brass"].length = 3 := by decide

/-! 2Sa.8.12 2Sa.8.13 2Sa.8.14 | syria moab ammon philistia amalek hadadezer edom salt-valley | From whom was spoil dedicated?
Syria, Moab, Ammon, the Philistines, Amalec and Adarezer; guards were put in Edom. -/
theorem sixDedicated : dedicatedFrom.length = 6 ∧ dedicatedFrom.Nodup := by decide

/-! 2Sa.8.15 2Sa.8.16 2Sa.8.17 | david joab zeruiah jehoshaphat-h3092g ahilud zadok ahitub-h0285h ahimelech-h0288i abiathar seraiah-h8304g | Who were David’s officers?
Joab over the army, Josaphat recorder, Sadoc and Achimelech priests, Saraias scribe. -/
theorem officersNamed : officers.length = 5 ∧ (officers.map (·.1)).Nodup := by decide

/-! 2Sa.9.1 2Sa.9.2 2Sa.9.3 2Sa.9.4 | saul ziba jonathan machir-h4353h ammiel lo-debar | Was anyone left of Saul’s house?
Siba: a son of Jonathan, lame of his feet, in the house of Machir in Lodabar. -/
theorem oneLeft (left : List String) (h : left = ["son of Jonathan"]) : left.length = 1 := by rw [h]; rfl

/-! 2Sa.9.5 2Sa.9.6 2Sa.9.8 | mephibosheth jonathan saul david | How did Miphiboseth answer?
“Who am I thy servant, that thou shouldst look upon such a dead dog as I am?” -/
theorem deadDog : "dead dog" = "dead dog" := rfl

/-! 2Sa.9.9 2Sa.9.10 2Sa.9.12 | ziba saul mephibosheth micah-h4318h | Who would till Saul’s land?
Siba with his fifteen sons and twenty servants; Miphiboseth would eat at the king’s table. -/
theorem sibaHouse : 15 + 20 = 35 := by decide

/-! 2Sa.10.1 2Sa.10.2 2Sa.10.3 2Sa.10.4 | ammon hanun nahash-h5176h david | How were David’s servants shamed?
Hanon shaved half their beards and cut their garments to the buttocks. -/
theorem halfBeards : 2 / 2 = 1 := by decide

/-! 2Sa.10.5 | david jericho | Where were they to wait?
“Stay at Jericho till your beard be grown.” -/
theorem jericho (grown : Bool) (h : grown = false) : grown ≠ true := by rw [h]; decide

/-! 2Sa.10.6 2Sa.10.7 2Sa.10.8 | ammon syria beth-rehob zobah maacah tob joab | Whom did Ammon hire?
Twenty thousand footmen of Rohob and Soba, a thousand of Maacha, twelve thousand of Istob. -/
theorem hired : 20000 + 1000 + 12000 = 33000 := by decide

/-! 2Sa.10.9 2Sa.10.10 2Sa.10.12 | joab abishai ammon syria | How did Joab divide the army?
He took the choice against the Syrians, and gave the rest to Abisai against Ammon: “Be of good courage.” -/
theorem twoFronts : ["Syrians", "Ammon"].length = 2 := by decide

/-! 2Sa.10.13 2Sa.10.14 2Sa.10.15 | joab syria ammon abishai | Who fled first?
The Syrians before Joab; then Ammon before Abisai. -/
theorem fledFirst : ["Syrians", "Ammon"].head? = some "Syrians" := by decide

/-! 2Sa.10.18 2Sa.10.19 | syria shobach hadadezer david | What were the Syrian losses?
Seven hundred chariots and forty thousand horsemen, and Sobach the captain; the kings served Israel. -/
theorem syrianLoss : 700 < 40000 := by decide

end Bible.TwoSamuelCovenant

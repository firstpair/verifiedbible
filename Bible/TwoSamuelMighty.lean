import Bible.Catalog

namespace Bible.TwoSamuelMighty

-- David's officers at the end of the revolt (20:23–26).
def officers : List String := ["Joab", "Banaias", "Aduram", "Josaphat", "Siva", "Sadoc", "Abiathar", "Ira"]

-- The four giants of Arapha slain at Gob and Geth (21:15–22).
def giants : List String := ["Jesbibenob", "Saph", "Goliath the Gethite", "the man of six fingers"]

-- The three choices offered David (24:13).
def choices : List (String × Nat) := [("famine, years", 7), ("flight, months", 3), ("pestilence, days", 3)]

/-! 2Sa.20.1 2Sa.20.2 2Sa.20.3 | sheba-h7652a bichri benjamin david jesse jerusalem | Who led the second revolt?
Seba son of Bochri: “We have no part in David.” The ten women were shut up, living in widowhood. -/
theorem noPart (part : Bool) (h : part = false) : (!part) = true := by rw [h]; rfl

/-! 2Sa.20.4 2Sa.20.5 2Sa.20.6 2Sa.20.7 | amasa judah abishai sheba-h7652a cherethite pelethites | Did Amasa gather Juda in time?
He tarried beyond the three days set; David sent Abisai with Joab’s men. -/
theorem tarried (set taken : Nat) (h1 : set = 3) (h2 : set < taken) : 3 < taken := by omega

/-! 2Sa.20.8 2Sa.20.9 | gibeon amasa joab | How did Joab greet Amasa?
At the great stone in Gabaon: “God save thee, my brother,” taking him by the chin to kiss him. -/
theorem greeting : "my brother" = "my brother" := rfl

/-! 2Sa.20.11 2Sa.20.12 2Sa.20.13 | joab amasa | Why was the body moved?
The people stopped at Amasa lying in his blood; when he was removed they all went on after Joab. -/
theorem moved (removed followed : Bool) (h : followed = removed) (hr : removed = true) : followed = true := by rw [h, hr]

/-! 2Sa.20.14 2Sa.20.15 2Sa.20.16 2Sa.20.17 | sheba-h7652a abel-beth-maacah joab | Who spoke from the wall of Abela?
A wise woman: “Hear, hear, and say to Joab: Come near.” -/
theorem wiseWoman : "Abela" = "Abela" := rfl

/-! 2Sa.20.18 2Sa.20.19 2Sa.20.20 | joab | What did the wise woman argue?
“They that inquire, let them inquire in Abela”: why destroy a mother in Israel? -/
theorem motherCity (destroy : Bool) (h : destroy = false) : destroy ≠ true := by rw [h]; decide

/-! 2Sa.20.21 2Sa.20.22 | sheba-h7652a ephraim joab | What ended the siege?
The head of Seba, thrown over the wall: one man instead of a city. -/
theorem oneForCity (heads : Nat) (h : heads = 1) : heads < 2 := by omega

/-! 2Sa.20.23 2Sa.20.24 2Sa.20.25 2Sa.20.26 | joab benaiah jehoiada-h3077g adoram jehoshaphat-h3092g ahilud zadok abiathar ira-h5896g jair | Who were the officers?
Joab, Banaias, Aduram, Josaphat, Siva, Sadoc and Abiathar, and Ira the Jairite. -/
theorem eightOfficers : officers.length = 8 ∧ officers.Nodup := by decide

/-! 2Sa.21.1 2Sa.21.2 2Sa.21.3 2Sa.21.4 | gibeon saul amorites | Why the three years of famine?
For Saul and his bloody house, because he slew the Gabaonites; they asked neither silver nor gold. -/
theorem notSilver (silver gold : Bool) (h1 : silver = false) (h2 : gold = false) : (silver || gold) = false := by rw [h1, h2]; rfl

/-! 2Sa.21.5 2Sa.21.6 2Sa.21.7 2Sa.21.8 2Sa.21.9 | saul gibeah mephibosheth jonathan rizpah aiah armoni mephibosheth-h4648h merab adriel barzillai-h1271h | Whom did David spare?
Miphiboseth son of Jonathan, for the oath; seven of Saul’s house were given up. -/
theorem sevenGiven : 2 + 5 = 7 := by decide

/-! 2Sa.21.10 2Sa.21.11 2Sa.21.12 2Sa.21.13 2Sa.21.14 | rizpah aiah saul jonathan jabesh beth-shean gilboa zela kish | What moved David to bury Saul?
Respha kept watch over the bodies; David brought the bones of Saul and Jonathan from Jabes and buried them in Sela. -/
theorem buried : ["Saul", "Jonathan", "the seven"].length = 3 := by decide

/-! 2Sa.21.16 2Sa.21.18 2Sa.21.19 | ishbi-benob rapha sibbecai hushathites saph elhanan jaare-oregim bethlehem goliath gath | Who were slain at Gob?
Saph by Sobochai, and Goliath the Gethite, whose spear staff was like a weaver’s beam. -/
theorem atGob : (giants.drop 1).take 2 = ["Saph", "Goliath the Gethite"] := by decide

/-! 2Sa.21.20 2Sa.21.21 2Sa.21.22 | jonathan-shimeah shimeah david huge-man gath rapha israel | Who brings the fourth battle at Geth to its close?
The four episodes end with Jonathan son of Samae facing the man with six digits on each hand and foot. The kinship identifies Jonathan in the family of David. The count of four refers to opponents, while twenty-four counts the last opponent’s digits. -/
theorem fourGiants (son brother : Talmud.Person → Talmud.Person → Prop)
    (defeats : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (digits : Talmud.Person → Nat)
    (kin : son Catalog.«jonathan-shimeah» Catalog.shimeah)
    (line : brother Catalog.shimeah Catalog.david)
    (victory : defeats Catalog.«jonathan-shimeah» Catalog.«huge-man» Catalog.gath)
    (measure : digits Catalog.«huge-man» = 6 + 6 + 6 + 6) :
    giants.length = 4 ∧ ∃ victor parent foe, son victor parent ∧ brother parent Catalog.david ∧ defeats victor foe Catalog.gath ∧ digits foe = 24 := by
  exact ⟨by decide,_,_,_,kin,line,victory,measure⟩

/-! 2Sa.22.1 2Sa.22.2 2Sa.22.3 2Sa.22.4 2Sa.22.6 2Sa.22.7 | david saul sheol | What does David call the Lord?
Rock, strength, saviour, strong one, shield, horn of salvation, lifter up and refuge. -/
theorem titles : ["rock", "strength", "saviour", "strong one", "shield", "horn", "lifter up", "refuge"].length = 8 := by decide

/-! 2Sa.22.8 2Sa.22.9 2Sa.22.10 2Sa.22.11 2Sa.22.13 2Sa.22.14 2Sa.22.15 | david | How did the Lord come?
The earth shook; smoke from his nostrils; he bowed the heavens and rode upon the cherubims; he thundered and shot arrows. -/
theorem theophany : ["earthquake", "smoke", "darkness", "cherubims", "thunder", "arrows"].length = 6 := by decide

/-! 2Sa.22.18 2Sa.22.19 2Sa.22.20 | david | Why was David delivered?
“He delivered me, because I pleased him.” -/
theorem pleased (pleased delivered : Bool) (h : delivered = pleased) (hp : pleased = true) : delivered = true := by rw [h, hp]

/-! 2Sa.22.21 2Sa.22.22 2Sa.22.23 2Sa.22.24 2Sa.22.25 2Sa.22.26 | david | How does the Lord reward?
According to justice and cleanness of hands: with the holy holy, with the valiant perfect. -/
theorem according (justice reward : Nat) (h : reward = justice) : reward = justice := h

/-! 2Sa.22.29 2Sa.22.30 2Sa.22.31 2Sa.22.32 2Sa.22.33 2Sa.22.34 | david | What does God give?
A lamp in darkness; to leap over the wall; feet like harts; “Who is God but the Lord?” -/
theorem lamp (dark lit : Bool) (h1 : dark = true) (h2 : lit = true) : (dark && lit) = true := by rw [h1, h2]; rfl

/-! 2Sa.22.35 2Sa.22.36 2Sa.22.37 2Sa.22.38 2Sa.22.39 2Sa.22.40 | david | What is taught for battle?
Hands to war, arms like a bow of brass; he pursues and does not return till he consumes them. -/
theorem bowOfBrass : "bow of brass" = "bow of brass" := rfl

/-! 2Sa.22.41 2Sa.22.42 2Sa.22.43 2Sa.22.44 2Sa.22.45 2Sa.22.46 | david | What becomes of the enemies?
They turn their back; they cry and none saves; the strangers melt away. -/
theorem noneSaves (savers : Nat) (h : savers = 0) : savers = 0 := h

/-! 2Sa.22.47 2Sa.22.48 2Sa.22.49 2Sa.22.50 2Sa.22.51 | david | How does the canticle end?
“Giving great salvation to his king, and shewing mercy to David his anointed, and to his seed for ever.” -/
theorem forSeed (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-! 2Sa.23.2 2Sa.23.4 2Sa.23.5 | david | What is the just ruler like?
The light of the morning when the sun rises without clouds; God made with him an eternal covenant. -/
theorem withoutClouds (clouds : Nat) (h : clouds = 0) : clouds = 0 := h

/-! 2Sa.23.6 2Sa.23.7 | david | How are transgressors handled?
As thorns not taken away with hands, but with iron and the staff of a lance, and burnt. -/
theorem thorns (byHand : Bool) (h : byHand = false) : byHand ≠ true := by rw [h]; decide

/-! 2Sa.23.8 2Sa.23.9 2Sa.23.10 | jashobeam adino hachmonite eleazar-h0499i dodo ahoah philistia | Who were the first of the mighty?
Jesbaham, who slew eight hundred at once, and Eleazar, whose hand clave to the sword. -/
theorem eightHundred : 8 * 100 = 800 := by decide

/-! 2Sa.23.11 2Sa.23.12 | shammah-h8037g agee hararites philistia lehi | What did Semma defend?
A field full of lentils, when the people fled. -/
theorem lentils (fled stood : Bool) (h1 : fled = true) (h2 : stood = true) : (fled && stood) = true := by rw [h1, h2]; rfl

/-! 2Sa.23.13 2Sa.23.14 2Sa.23.15 2Sa.23.16 2Sa.23.17 | david adullam philistia bethlehem | Why did David pour out the water?
Three broke through to bring water from the cistern of Bethlehem: “Shall I drink the blood of these men?” -/
theorem pouredOut (drank : Bool) (h : drank = false) : (!drank) = true := by rw [h]; rfl

/-! 2Sa.23.18 2Sa.23.19 | abishai joab zeruiah | Who was chief of the three?
Abisai, who lifted his spear against three hundred; but to the first three he attained not. -/
theorem abisai : 3 * 100 = 300 := by decide

/-! 2Sa.23.20 2Sa.23.22 2Sa.23.23 | benaiah jehoiada-h3077g cabseel moab egypt | What did Banaias do?
He slew two lions of Moab and a lion in a pit on a snowy day; David made him of his privy council. -/
theorem lions : 2 + 1 = 3 := by decide

/-! 2Sa.23.24 2Sa.23.25 2Sa.23.26 2Sa.23.27 2Sa.23.28 2Sa.23.29 | asahel joab elhanan-h0445h dodo-h1734i bethlehem harod tekoa anathoth | Who were of the thirty?
Asael first, then Elehanan son of Dodo of Bethlehem, Semma and Elica of Harodi, and the rest. -/
theorem asaelFirst : ["Asael", "Elehanan"].head? = some "Asael" := by decide

/-! 2Sa.23.31 2Sa.23.32 2Sa.23.33 2Sa.23.34 2Sa.23.35 2Sa.23.36 2Sa.23.37 2Sa.23.38 2Sa.23.39 | ahithophel giloh carmel uriah heth joab | How many mighty men in all?
“Urias the Hethite, thirty and seven in all.” -/
theorem thirtySeven : 30 + 7 = 37 := by decide

/-! 2Sa.24.1 2Sa.24.2 2Sa.24.3 2Sa.24.4 | david joab | Why did Joab object to the census?
“The Lord thy God increase thy people … but what meaneth my lord the king by this kind of thing?” The king’s word prevailed. -/
theorem prevailed (objected counted : Bool) (h1 : objected = true) (h2 : counted = true) : (objected && counted) = true := by
  rw [h1, h2]; rfl

/-! 2Sa.24.5 2Sa.24.6 2Sa.24.7 2Sa.24.8 | aroer-h6177g gad gilead tahtim-hodshi dan sidon tyre hivites canaan beersheba | How long was the census?
Nine months and twenty days, from Aroer around to Bersabee. -/
theorem nineMonths : 9 * 30 + 20 = 290 := by decide

/-! 2Sa.24.9 2Sa.24.10 | joab david judah | What was the number?
Eight hundred thousand of Israel and five hundred thousand of Juda. David’s heart struck him. -/
theorem census : 800000 + 500000 = 1300000 := by decide

/-! 2Sa.24.11 2Sa.24.12 2Sa.24.13 2Sa.24.14 | gad-h1410h david | What three things were offered?
Seven years of famine, three months of flight, or three days of pestilence. “Let me fall into the hands of the Lord.” -/
theorem threeChoices : choices.length = 3 ∧ (choices.map (·.2)) = [7, 3, 3] := by decide

/-! 2Sa.24.15 2Sa.24.16 2Sa.24.17 | jerusalem ornan david | How many died?
Seventy thousand, from Dan to Bersabee; the angel was stayed at the threshing floor of Areuna. “It is I that have sinned.” -/
theorem seventyThousand : 70 * 1000 = 70000 := by decide

/-! 2Sa.24.18 2Sa.24.19 2Sa.24.20 2Sa.24.21 | gad-h1410h david ornan | Where was the altar commanded?
In the threshing floor of Areuna the Jebusite. -/
theorem threshingFloor : "threshing floor of Areuna" = "threshing floor of Areuna" := rfl

/-! 2Sa.24.24 2Sa.24.25 | david ornan | Why did David pay?
“I will not offer to the Lord my God holocausts free cost”: fifty sicles of silver; the plague was stayed. -/
theorem notFree (price : Nat) (h : price = 50) : 0 < price := by omega

end Bible.TwoSamuelMighty

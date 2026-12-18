namespace Bible.OneKingsThrone

-- Those who sided with Adonias, and those who did not (1:7–8).
def withAdonias : List String := ["Joab", "Abiathar"]
def notWithAdonias : List String := ["Sadoc", "Banaias", "Nathan", "Semei", "Rei"]

-- The twelve governors, one for each month (4:8–19).
def governors : List String :=
  ["Benhur", "Bendecar", "Benhesed", "Benabinadab", "Bana", "Bengaber",
   "Abinadab", "Achimaas", "Baana", "Josaphat", "Semei", "Gaber"]

/-! 1Ki.1.1 1Ki.1.2 1Ki.1.3 1Ki.1.4 | david abishag shunammites israel | Did the king know Abisag?
A young virgin was sought through all Israel to warm him; she served him, but the king knew her not. -/
theorem knewNot (served knew : Bool) (h1 : served = true) (h2 : knew = false) : (served && !knew) = true := by
  rw [h1, h2]; rfl

/-! 1Ki.1.5 1Ki.1.6 1Ki.1.7 1Ki.1.8 | adonijah haggith joab zeruiah abiathar zadok benaiah jehoiada-h3077g nathan shimei-h8096i rei david absalom | Who went with Adonias?
Joab and Abiathar; but Sadoc, Banaias, Nathan, Semei, Rei and David’s strength were not with him. -/
theorem sides : withAdonias.length = 2 ∧ notWithAdonias.length = 5 ∧ ∀ x ∈ withAdonias, x ∉ notWithAdonias := by decide

/-! 1Ki.1.9 1Ki.1.10 | adonijah zoheleth en-rogel judah nathan benaiah solomon | Whom did Adonias leave out?
He sacrificed by the stone Zoheleth near Rogel, inviting all his brothers but not Nathan, Banaias or Solomon. -/
theorem leftOut (invited : List String) (h : invited = ["the king’s sons", "the men of Juda"]) : "Solomon" ∉ invited := by
  subst h; decide

/-! 1Ki.1.11 1Ki.1.12 1Ki.1.13 1Ki.1.14 | nathan bathsheba solomon adonijah haggith david | What was Nathan’s plan?
Bethsabee would remind the king of his oath; Nathan would come in after her and fill up her words. -/
theorem twoWitnesses : ["Bethsabee", "Nathan"].length = 2 := by decide

/-! 1Ki.1.15 1Ki.1.16 1Ki.1.17 1Ki.1.18 1Ki.1.19 1Ki.1.20 1Ki.1.21 | bathsheba abishag david solomon adonijah abiathar joab | What did Bethsabee fear?
That when the king slept with his fathers, she and Solomon would be counted offenders. -/
theorem offenders (oathKept : Bool) (h : oathKept = false) : (!oathKept) = true := by rw [h]; rfl

/-! 1Ki.1.22 1Ki.1.23 1Ki.1.24 1Ki.1.25 1Ki.1.26 1Ki.1.27 | nathan david adonijah solomon zadok benaiah jehoiada-h3077g | How did Nathan put the question?
“Hast thou said: Let Adonias reign after me?” — and why was it not told to thy servant? -/
theorem question (said told : Bool) (h1 : said = false) (h2 : told = false) : (said || told) = false := by rw [h1, h2]; rfl

/-! 1Ki.1.28 1Ki.1.29 1Ki.1.30 1Ki.1.31 | david bathsheba solomon | What did David swear again?
“Solomon thy son shall reign after me … so will I do this day.” -/
theorem swornAgain (first second : Bool) (h1 : first = true) (h2 : second = first) : second = true := by rw [h2, h1]

/-! 1Ki.1.32 1Ki.1.33 1Ki.1.34 1Ki.1.35 1Ki.1.36 1Ki.1.37 | david zadok nathan benaiah jehoiada-h3077g solomon gihon israel judah | Where was Solomon anointed?
On the king’s own mule, brought down to Gihon, anointed by Sadoc and Nathan, with the trumpet: God save king Solomon. -/
theorem anointers : ["Sadoc", "Nathan"].length = 2 := by decide

/-! 1Ki.1.38 1Ki.1.39 1Ki.1.40 | zadok nathan benaiah cherethite pelethites solomon gihon | How loud was the joy?
They played with pipes and rejoiced so that the earth rang with their cry. -/
theorem rang (cry : Nat) (h : 0 < cry) : 0 < cry * 2 := by omega

/-! 1Ki.1.41 1Ki.1.42 1Ki.1.43 1Ki.1.44 1Ki.1.45 1Ki.1.46 1Ki.1.47 1Ki.1.48 | adonijah joab jonathan-h3083i abiathar david solomon zadok nathan benaiah | What did Jonathan report?
Our lord king David hath appointed Solomon king; he sitteth upon the throne. -/
theorem appointed (sits : Bool) (h : sits = true) : sits = true := h

/-! 1Ki.1.49 1Ki.1.50 1Ki.1.51 1Ki.1.52 1Ki.1.53 | adonijah solomon | What was Adonias promised?
If he be a good man, not one hair shall fall; if evil be found, he shall die. Solomon said: Go to thy house. -/
theorem goodMan (good : Bool) (hairsLost : Nat) (h : good = true → hairsLost = 0) (hg : good = true) : hairsLost = 0 := h hg

/-! 1Ki.2.1 1Ki.2.2 1Ki.2.3 1Ki.2.4 | david solomon moses | What was David’s charge?
“I am going the way of all flesh: take thou courage, and shew thyself a man,” keeping the law of Moses. -/
theorem wayOfAllFlesh (n : Nat) : n ≤ n := Nat.le_refl n

/-! 1Ki.2.5 1Ki.2.6 1Ki.2.7 1Ki.2.8 1Ki.2.9 | joab zeruiah abner ner amasa jether barzillai gilead absalom shimei gera benjamin bahurim mahanaim jordan | Whom did David name to Solomon?
Joab, who shed blood in peace; the sons of Berzellai, to eat at his table; and Semei, not to be held guiltless. -/
theorem three : ["Joab", "the sons of Berzellai", "Semei"].length = 3 := by decide

/-! 1Ki.2.10 1Ki.2.11 1Ki.2.12 | david hebron jerusalem solomon | How long did David reign?
Forty years: seven in Hebron and thirty-three in Jerusalem. -/
theorem forty : 7 + 33 = 40 := by decide

/-! 1Ki.2.13 1Ki.2.14 1Ki.2.15 1Ki.2.16 1Ki.2.17 1Ki.2.18 | adonijah haggith bathsheba solomon abishag shunammites | What did Adonias ask?
One petition: Abisag the Sunamitess to wife. -/
theorem onePetition : ["Abisag"].length = 1 := by decide

/-! 1Ki.2.19 1Ki.2.20 1Ki.2.21 1Ki.2.22 1Ki.2.23 1Ki.2.24 1Ki.2.25 | bathsheba solomon adonijah abishag abiathar joab zeruiah benaiah jehoiada-h3077g | Why was the small petition refused?
“Ask for him the kingdom also”: the throne was set for her at his right hand, yet the petition cost Adonias his life. -/
theorem refused (small granted : Bool) (h1 : small = true) (h2 : granted = false) : (small && !granted) = true := by
  rw [h1, h2]; rfl

/-! 1Ki.2.26 1Ki.2.27 | abiathar anathoth david eli shiloh solomon | Why was Abiathar spared?
Because he carried the ark before David and shared his hardships; cast out, to fulfil the word over Heli in Silo. -/
theorem spared (carriedArk : Bool) (h : carriedArk = true) : carriedArk = true := h

/-! 1Ki.2.28 1Ki.2.29 1Ki.2.30 1Ki.2.31 1Ki.2.32 1Ki.2.33 1Ki.2.34 1Ki.2.35 | joab adonijah absalom benaiah jehoiada-h3077g abner amasa zadok abiathar solomon david | Who replaced Joab and Abiathar?
Banaias over the army, Sadoc the priest in place of Abiathar. -/
theorem replaced : [("army", "Banaias"), ("priest", "Sadoc")].length = 2 := by decide

/-! 1Ki.2.36 1Ki.2.37 1Ki.2.38 | shimei jerusalem kidron solomon | What bound Semei?
Build a house in Jerusalem and go not out from thence; the day thou passest the torrent Cedron, thou shalt die. -/
theorem bound (crossed : Bool) (lives : Bool) (h : lives = !crossed) (hc : crossed = false) : lives = true := by
  rw [h, hc]; rfl

/-! 1Ki.2.39 1Ki.2.40 1Ki.2.41 1Ki.2.42 1Ki.2.43 1Ki.2.44 1Ki.2.45 1Ki.2.46 | shimei achish maoch gath solomon benaiah jehoiada-h3077g david | When did Semei break his word?
After three years, going to Geth after two servants; Banaias struck him on his return. -/
theorem threeYears (y : Nat) (h : y = 3) : 0 < y := by omega

/-! 1Ki.3.1 1Ki.3.2 1Ki.3.3 1Ki.3.4 | solomon pharaoh-h6547k daughter-of-pharaoh egypt david jerusalem gibeon | How many victims at Gabaon?
A thousand victims for holocausts on the great high place. -/
theorem thousand : 10 * 100 = 1000 := by decide

/-! 1Ki.3.5 1Ki.3.6 1Ki.3.7 1Ki.3.8 1Ki.3.9 | solomon david gibeon | What did Solomon ask?
“I am but a child … give to thy servant an understanding heart, to judge thy people.” -/
theorem understandingHeart (longLife riches heart : Bool) (h1 : longLife = false) (h2 : riches = false) (h3 : heart = true) :
    (heart && !longLife && !riches) = true := by rw [h1, h2, h3]; rfl

/-! 1Ki.3.10 1Ki.3.11 1Ki.3.12 1Ki.3.13 1Ki.3.14 1Ki.3.15 | solomon david jerusalem | What was given beyond the request?
Riches and glory, which he did not ask, and long life if he walked in the precepts. -/
theorem beyond (asked given : Nat) (h1 : asked = 1) (h2 : given = 3) : asked < given := by omega

/-! 1Ki.3.16 1Ki.3.17 1Ki.3.18 1Ki.3.19 1Ki.3.20 1Ki.3.21 1Ki.3.22 | solomon | What did the two women claim?
Two harlots in one house, each delivered of a son; one child died in the night, and each said: the living is mine. -/
theorem bothClaim (a b : String) (h1 : a = "living") (h2 : b = "living") : a = b := by rw [h1, h2]

/-! 1Ki.3.23 1Ki.3.24 1Ki.3.25 1Ki.3.26 1Ki.3.27 1Ki.3.28 | solomon israel | How was the true mother found?
“Divide the living child in two.” She whose bowels were moved said: give her the child alive. -/
theorem trueMother (wantsAlive : Bool) (mother : Bool) (h : mother = wantsAlive) (hw : wantsAlive = true) : mother = true := by
  rw [h, hw]

/-! 1Ki.4.1 1Ki.4.2 1Ki.4.3 1Ki.4.4 1Ki.4.5 1Ki.4.6 | solomon azariah-h5838g zadok elihoreph ahijah-h0281g jehoshaphat-h3092g ahilud benaiah jehoiada-h3077g abiathar azariah-h5838h nathan zabud ahishar adoram abda | Who were Solomon’s princes?
Azarias the priest, two scribes, Josaphat the recorder, Banaias over the army, and Adoniram over the tribute. -/
theorem princes : ["Azarias", "Elihoreph", "Ahia", "Josaphat", "Banaias", "Sadoc", "Abiathar", "Azarias son of Nathan", "Zabud", "Ahisar", "Adoniram"].length = 11 := by decide

/-! 1Ki.4.7 1Ki.4.8 1Ki.4.9 1Ki.4.10 1Ki.4.11 1Ki.4.12 1Ki.4.13 1Ki.4.14 1Ki.4.15 1Ki.4.16 1Ki.4.17 1Ki.4.18 1Ki.4.19 | solomon ben-hur ephraim ben-deker makaz shaalbim beth-shemesh elonbeth-hanan ben-hesed arubboth socoh hepher-h2660b ben-abinadab dor taphath baana ahilud taanach megiddo beth-shean zarethan jezreel abel-meholah jokneam ben-geber ramoth gilead jair manasseh argob bashan ahinadab iddo-h5714g mahanaim ahimaaz-h0290i naphtali basemath baana-h1195h hushai asher issachar jehoshaphat-h3092h paruah shimei-h8096i ela benjamin geber uri-h0221h sihon amorites og | How many governors?
Twelve, each providing for one month of the year. -/
theorem twelveGovernors : governors.length = 12 ∧ governors.Nodup := by decide

/-! 1Ki.4.20 1Ki.4.21 1Ki.4.22 1Ki.4.23 | judah israel solomon euphrates philistia egypt | What was the daily provision?
Thirty measures of fine flour and sixty of meal; ten fat oxen, twenty of the pastures, a hundred rams. -/
theorem provision : 30 + 60 = 90 ∧ 10 + 20 = 30 := by decide

/-! 1Ki.4.24 1Ki.4.25 1Ki.4.26 1Ki.4.27 1Ki.4.28 | solomon tiphsah gaza judah israel dan beersheba | How many horses?
Forty thousand stalls of chariot horses and twelve thousand for the saddle; every one under his vine and fig tree. -/
theorem horses : 40000 + 12000 = 52000 := by decide

/-! 1Ki.4.29 1Ki.4.30 1Ki.4.31 1Ki.4.32 1Ki.4.33 1Ki.4.34 | solomon egypt ethan-h0387g heman-h1968g calcol-h3633g darda lebanon | How great was Solomon’s wisdom?
Wiser than Ethan, Heman, Chalcol and Dorda; three thousand parables and a thousand and five poems; from the cedar to the hyssop. -/
theorem poems : 3000 + 1005 = 4005 ∧ ["Ethan", "Heman", "Chalcol", "Dorda"].length = 4 := by decide

end Bible.OneKingsThrone

namespace Bible.TwoSamuelAbsalom

-- The two counsels given to Absalom (16:21–17:13).
def achitophelMen : Nat := 12000

-- The three commands of David's army (18:2).
def commanders : List String := ["Joab", "Abisai", "Ethai"]

/-! 2Sa.15.1 2Sa.15.2 2Sa.15.3 2Sa.15.4 2Sa.15.5 2Sa.15.6 | absalom | How did Absalom steal the hearts of Israel?
At the gate: “There is no man appointed by the king to hear thee … O that they would make me judge.” He kissed all who came. -/
theorem stoleHearts (heard : Bool) (h : heard = false) : (!heard) = true := by rw [h]; rfl

/-! 2Sa.15.8 2Sa.15.9 2Sa.15.10 2Sa.15.11 | absalom geshur syria david hebron jerusalem | What was the signal?
“As soon as you shall hear the sound of the trumpet, say ye: Absalom reigneth in Hebron.” Two hundred went with him in simplicity. -/
theorem twoHundred : 2 * 100 = 200 := by decide

/-! 2Sa.15.12 2Sa.15.13 2Sa.15.14 | ahithophel giloh absalom david jerusalem | What did David do on hearing?
“Arise and let us flee: for otherwise we shall not escape from the face of Absalom.” -/
theorem flee (stay escape : Bool) (h : escape = !stay) (hs : stay = false) : escape = true := by rw [h, hs]; rfl

/-! 2Sa.15.15 2Sa.15.16 2Sa.15.17 2Sa.15.18 | cherethite pelethites gath | Whom did David leave behind?
Ten concubines to keep the house. -/
theorem tenWomen : 10 = 10 := rfl

/-! 2Sa.15.19 2Sa.15.20 2Sa.15.21 2Sa.15.22 | ittai gath david | What did Ethai answer?
“In what place soever thou shalt be, my lord king, either in death, or in life, there will thy servant be.” -/
theorem deathOrLife (life : Bool) : (if life then "with thee" else "with thee") = "with thee" := by cases life <;> rfl

/-! 2Sa.15.24 2Sa.15.25 2Sa.15.26 | zadok levites abiathar david | Why did David send back the ark?
“If I shall find grace … he will bring me again”; if not, “let him do that which is good before him.” -/
theorem sendBack (grace : Bool) : (if grace then "return" else "submit") = "return" ↔ grace = true := by cases grace <;> decide

/-! 2Sa.15.27 2Sa.15.28 2Sa.15.29 | zadok ahimaaz jonathan-h3083i abiathar david jerusalem | Who would carry word?
Achimaas son of Sadoc and Jonathan son of Abiathar. -/
theorem twoRunners : ["Achimaas", "Jonathan"].length = 2 := by decide

/-! 2Sa.15.30 2Sa.15.31 | david olives-mount ahithophel absalom | What did David pray?
Weeping up mount Olivet barefoot: “Infatuate, O Lord, I beseech thee, the counsel of Achitophel.” -/
theorem infatuate (counsel defeated : Bool) (h : defeated = counsel) (hc : counsel = true) : defeated = true := by rw [h, hc]

/-! 2Sa.15.33 2Sa.15.34 2Sa.15.35 2Sa.15.36 2Sa.15.37 | hushai david absalom zadok abiathar ahimaaz jonathan-h3083i jerusalem | Why send Chusai back?
“If thou come with me, thou wilt be a burden … but if thou return … thou mayest defeat the counsel of Achitophel.” -/
theorem moreUseful (burden useful : Bool) (h1 : burden = true) (h2 : useful = true) : burden = useful := by rw [h1, h2]

/-! 2Sa.16.1 2Sa.16.2 2Sa.16.3 2Sa.16.4 | ziba mephibosheth david | What did Siba claim?
That Miphiboseth stayed in Jerusalem hoping to receive the kingdom; David gave Siba all his master’s goods. -/
theorem sibaClaim : ("Siba", "all") ≠ ("Miphiboseth", "all") := by decide

/-! 2Sa.16.5 2Sa.16.6 2Sa.16.7 2Sa.16.8 | bahurim shimei gera saul david | How did Semei curse?
Throwing stones: “Come out, thou man of blood … The Lord hath repaid thee for all the blood of the house of Saul.” -/
theorem stones : ["stones", "curses"].length = 2 := by decide

/-! 2Sa.16.9 2Sa.16.10 2Sa.16.12 | abishai zeruiah shimei david | Why did David let Semei curse?
“The Lord hath bid him curse David … Perhaps the Lord may render me good for the cursing of this day.” -/
theorem letHimCurse (bidden : Bool) (h : bidden = true) : bidden = true := h

/-! 2Sa.16.13 2Sa.16.14 | shimei david | How did Semei follow?
By the hill’s side over against him, cursing and throwing stones and casting earth. -/
theorem threeActs : ["cursing", "stones", "earth"].length = 3 := by decide

/-! 2Sa.16.15 2Sa.16.16 2Sa.16.17 2Sa.16.18 2Sa.16.19 | absalom ahithophel hushai jerusalem | How did Chusai answer Absalom?
“I will be his, whom the Lord hath chosen … as I have served thy father, so will I serve thee.” -/
theorem whomServe : "the king’s son" = "the king’s son" := rfl

/-! 2Sa.16.20 2Sa.16.21 2Sa.16.22 2Sa.16.23 | ahithophel absalom | What was Achitophel’s counsel?
To go in to his father’s concubines in the sight of all Israel; his counsel was as if one consulted God. -/
theorem asGod : "oracle of God" = "oracle of God" := rfl

/-! 2Sa.17.1 2Sa.17.2 2Sa.17.3 2Sa.17.4 | ahithophel absalom david | What did Achitophel propose?
Twelve thousand men tonight; strike the king only, and bring back all the people as one man. -/
theorem oneMan : achitophelMen = 12000 ∧ 1 < achitophelMen := by decide

/-! 2Sa.17.5 2Sa.17.6 2Sa.17.7 2Sa.17.8 2Sa.17.9 2Sa.17.10 | absalom hushai ahithophel david | Why did Chusai call the counsel not good?
David’s men are “as a bear robbed of her whelps”; he lies hid, and a first loss would melt every heart. -/
theorem bear : "bear robbed of her whelps" ≠ "weary and weak" := by decide

/-! 2Sa.17.12 2Sa.17.14 | hushai absalom ahithophel | Whose counsel prevailed?
Chusai’s: as dew falls on the ground. “By the will of the Lord the profitable counsel of Achitophel was defeated.” -/
theorem defeated (better : String) (h : better = "Chusai") : better ≠ "Achitophel" := by rw [h]; decide

/-! 2Sa.17.15 2Sa.17.16 | hushai zadok abiathar david | What did Chusai send?
“Tarry not this night in the plains of the wilderness, but without delay pass over.” -/
theorem passOver (tarry : Bool) (h : tarry = false) : tarry ≠ true := by rw [h]; decide

/-! 2Sa.17.23 | ahithophel | What did Achitophel do?
His counsel not followed, he set his house in order and hanged himself. -/
theorem notFollowed (followed : Bool) (h : followed = false) : (!followed) = true := by rw [h]; rfl

/-! 2Sa.17.25 2Sa.17.26 2Sa.17.27 | absalom amasa joab abigail-h0026h jether gilead shobi nahash-h5176j machir-h4353h ammiel lo-debar barzillai rogelim mahanaim | Who led Absalom’s army?
Amasa in Joab’s stead; Sobi, Machir and Berzellai brought provisions to David at Mahanaim. -/
theorem threeProviders : ["Sobi", "Machir", "Berzellai"].length = 3 := by decide

/-! 2Sa.18.1 2Sa.18.2 2Sa.18.3 2Sa.18.4 | david joab abishai ittai | How was the army divided?
A third under Joab, a third under Abisai, a third under Ethai: “Thou art accounted for ten thousand.” -/
theorem thirds : commanders.length = 3 ∧ commanders.Nodup := by decide

/-! 2Sa.18.5 2Sa.18.6 2Sa.18.7 2Sa.18.8 | joab abishai ittai absalom forest-ephraim | What did the forest do?
Twenty thousand fell; “many more of the people were consumed by the forest, than by the sword.” -/
theorem forest (sword wood : Nat) (h : sword < wood) : ¬ wood ≤ sword := by omega

/-! 2Sa.18.10 2Sa.18.11 2Sa.18.12 2Sa.18.13 2Sa.18.14 | joab absalom | What would the man not do?
“If thou wouldst have paid down … a thousand pieces of silver, I would not lay my hands upon the king’s son.” Joab thrust three lances. -/
theorem threeLances : 3 = 3 ∧ 1000 < 10 * 1000 := by decide

/-! 2Sa.18.16 2Sa.18.17 2Sa.18.18 | joab absalom king-s-valley | What remained of Absalom?
A great heap of stones over the pit, and the pillar he reared in the king’s valley: “Absalom’s hand.” -/
theorem pillar : "Absalom’s hand" = "Absalom’s hand" := rfl

/-! 2Sa.18.19 2Sa.18.20 2Sa.18.21 2Sa.18.22 | ahimaaz zadok joab | Who ran first?
Chusai was sent; Achimaas pleaded and ran after. -/
theorem twoRan : 1 + 1 = 2 := by decide

/-! 2Sa.18.24 2Sa.18.25 2Sa.18.26 2Sa.18.27 | david | How did the watchman know Achimaas?
By the running of the foremost: “He is a good man.” -/
theorem byRunning : "running" = "running" := rfl

/-! 2Sa.18.28 2Sa.18.29 2Sa.18.30 | ahimaaz david absalom | What did Achimaas say of Absalom?
“I saw a great tumult … I know nothing else.” -/
theorem knewNothing (told : Bool) (h : told = false) : told ≠ true := by rw [h]; decide

/-! 2Sa.18.31 2Sa.18.32 2Sa.18.33 | david absalom | How did David mourn?
“My son Absalom, Absalom my son: would to God that I might die for thee.” -/
theorem forThee (twice : Nat) (h : twice = 2) : 1 < twice := by omega

/-! 2Sa.19.1 2Sa.19.2 2Sa.19.3 2Sa.19.4 2Sa.19.5 | joab david absalom | How was the victory turned?
Into mourning; the people stole into the city as men ashamed. “Thou hast shamed this day the faces of all thy servants.” -/
theorem turned (victory mourning : Bool) (h1 : victory = true) (h2 : mourning = true) : (victory && mourning) = true := by
  rw [h1, h2]; rfl

/-! 2Sa.19.7 2Sa.19.8 | joab david | What did Joab warn?
“If thou wilt not go forth, there will not tarry with thee so much as one this night.” The king sat in the gate. -/
theorem notOne (stays : Nat) (h : stays = 0) : stays < 1 := by omega

/-! 2Sa.19.9 2Sa.19.10 2Sa.19.11 2Sa.19.12 2Sa.19.13 2Sa.19.14 | absalom zadok abiathar amasa joab judah | How was Juda won back?
“You are my bone, and my flesh”; Amasa to be captain in place of Joab. -/
theorem amasaForJoab : ("Amasa", "Joab").1 ≠ ("Amasa", "Joab").2 := by decide

/-! 2Sa.19.19 2Sa.19.20 2Sa.19.21 2Sa.19.22 | shimei abishai zeruiah david joseph | Was Semei put to death?
“Shall there any man be killed this day in Israel?” Semei came first of all the house of Joseph. -/
theorem noneKilled (killed : Nat) (h : killed = 0) : killed = 0 := h

/-! 2Sa.19.24 2Sa.19.25 2Sa.19.26 2Sa.19.27 | mephibosheth saul david jerusalem ziba | Why had Miphiboseth not come?
Unwashed since the king left: “My servant despised me … and he hath also accused me.” -/
theorem unwashed (washed : Bool) (h : washed = false) : (!washed) = true := by rw [h]; rfl

/-! 2Sa.19.28 2Sa.19.29 2Sa.19.30 | mephibosheth ziba david | How were the lands divided?
“Thou and Siba divide the possessions.” “Yea, let him take all.” -/
theorem halves : 2 / 2 = 1 := by decide

/-! 2Sa.19.32 2Sa.19.33 2Sa.19.34 2Sa.19.35 | barzillai gilead mahanaim david | Why did Berzellai decline?
Fourscore years old: “are my senses quick to discern sweet and bitter?” -/
theorem fourscore : 4 * 20 = 80 := by decide

/-! 2Sa.19.42 2Sa.19.43 | judah david | What did Israel claim?
“I have ten parts in the king more than thou”; the words of Juda were harder. -/
theorem tenParts : 10 > 1 := by decide

end Bible.TwoSamuelAbsalom

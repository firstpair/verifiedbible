namespace Bible.OneSamuelDavid

-- Jesse's sons passed over before David (16:6–10).
def passedOver : List String := ["Eliab", "Abinadab", "Samma"]
def jesseSons : Nat := 8

-- Goliath's armour in sicles (17:5–7).
def mail : Nat := 5000
def spearHead : Nat := 600

/-! 1Sa.16.1 1Sa.16.2 1Sa.16.3 1Sa.16.4 1Sa.16.5 | samuel saul jesse bethlehem | How was Samuel to go to Bethlehem?
With a calf: “I am come to sacrifice to the Lord.” The ancients asked, “Is thy coming peaceable?” -/
theorem peaceable (peace : Bool) (h : peace = true) : peace = true := h

/-! 1Sa.16.6 1Sa.16.7 1Sa.16.8 1Sa.16.9 1Sa.16.10 | eliab abinadab-h0041i shimeah jesse samuel | Why was Eliab passed over?
“Man seeth those things that appear, but the Lord beholdeth the heart.” Seven sons passed before Samuel. -/
theorem sevenPassed : jesseSons - 1 = 7 ∧ passedOver.length = 3 := by decide

/-! 1Sa.16.11 1Sa.16.12 1Sa.16.13 | david jesse samuel | Who remained?
The youngest, keeping the sheep: ruddy and beautiful. “Arise, and anoint him, for this is he.” -/
theorem youngest : jesseSons = passedOver.length + 4 + 1 := by decide

/-! 1Sa.16.14 1Sa.16.15 1Sa.16.16 1Sa.16.17 | saul | What did Saul’s servants advise?
An evil spirit troubled Saul; seek a man skilful in playing the harp. -/
theorem harp (troubled played : Bool) (h1 : troubled = true) (h2 : played = true) : (troubled && played) = true := by
  rw [h1, h2]; rfl

/-! 1Sa.16.19 1Sa.16.20 1Sa.16.21 1Sa.16.22 1Sa.16.23 | saul jesse david | What happened when David played?
Isai sent bread, wine and a kid; when David played, Saul was refreshed and the evil spirit departed. -/
theorem refreshed (played departed : Bool) (h : departed = played) (hp : played = true) : departed = true := by rw [h, hp]

/-! 1Sa.17.1 1Sa.17.2 1Sa.17.3 1Sa.17.4 | philistia socoh azekah ephes-dammim saul elah-valley goliath gath | How tall was Goliath?
Six cubits and a span, standing between the two camps on two mountains with the valley between. -/
theorem sixAndSpan : 6 < 7 := by decide

/-! 1Sa.17.6 1Sa.17.7 | goliath | How heavy was the spear?
The spear head weighed six hundred sicles of iron, beside a coat of mail of five thousand sicles of brass. -/
theorem armour : spearHead + mail = 5600 ∧ spearHead < mail := by decide

/-! 1Sa.17.8 1Sa.17.9 1Sa.17.10 1Sa.17.11 | goliath saul | What were Goliath’s terms?
One man for one: “If he be able … we will be servants to you: but if I prevail … you shall be servants.” -/
theorem terms (wins : Bool) : (if wins then "Philistines serve" else "Israel serves") = "Philistines serve" ↔ wins = true := by
  cases wins <;> decide

/-! 1Sa.17.13 1Sa.17.15 1Sa.17.16 | eliab abinadab-h0041i shimeah saul goliath bethlehem | How long did Goliath present himself?
Morning and evening for forty days, while Isai’s three eldest followed Saul. -/
theorem fortyDays : 2 * 40 = 80 := by decide

/-! 1Sa.17.17 1Sa.17.18 1Sa.17.19 | jesse david saul elah-valley | What did David carry?
An ephi of frumenty, ten loaves for his brethren, and ten cheeses for the tribune. -/
theorem tenAndTen : 10 + 10 = 20 := by decide

/-! 1Sa.17.20 1Sa.17.21 1Sa.17.22 1Sa.17.23 1Sa.17.24 | david goliath | What did David see at the camp?
The armies in array, and Goliath again; all Israel fled from his face. -/
theorem fled (feared : Bool) (h : feared = true) : feared = true := h

/-! 1Sa.17.25 1Sa.17.26 1Sa.17.27 | david saul | What reward was offered?
Great riches, the king’s daughter, and his father’s house free of tribute in Israel. -/
theorem threeRewards : ["riches", "daughter", "freedom"].length = 3 := by decide

/-! 1Sa.17.28 1Sa.17.29 1Sa.17.30 1Sa.17.31 | eliab david saul | What did Eliab accuse?
“I know thy pride, and the naughtiness of thy heart.” David answered: “Is there not cause to speak?” -/
theorem cause (rebuked spoke : Bool) (h1 : rebuked = true) (h2 : spoke = true) : (rebuked && spoke) = true := by rw [h1, h2]; rfl

/-! 1Sa.17.32 1Sa.17.33 1Sa.17.34 1Sa.17.35 1Sa.17.36 1Sa.17.37 | david saul goliath | What was David’s argument?
He killed both a lion and a bear; “the Lord who delivered me out of the paw of the lion … will deliver me out of the hand of this Philistine.” -/
theorem lionAndBear (delivered : Nat) (h : delivered = 2) : 0 < delivered := by omega

/-! 1Sa.17.38 1Sa.17.39 | saul david | Why did David put off Saul’s armour?
“I cannot go thus, for I am not used to it.” -/
theorem notUsed (used : Bool) (h : used = false) : (!used) = true := by rw [h]; rfl

/-! 1Sa.17.41 1Sa.17.42 1Sa.17.43 1Sa.17.44 | goliath david | Why did Goliath despise David?
A ruddy young man with a staff: “Am I a dog, that thou comest to me with a staff?” -/
theorem aDog : ("staff", "sword") ≠ ("sword", "staff") := by decide

/-! 1Sa.17.45 1Sa.17.46 1Sa.17.47 | david goliath | With what does the Lord save?
“The Lord saveth not with sword and spear: for it is his battle.” -/
theorem notSword (sword spear name : Bool) (h : name = true) : (name || (sword && spear)) = true := by rw [h]; rfl

/-! 1Sa.17.48 1Sa.17.49 1Sa.17.50 1Sa.17.51 | david goliath | How did Goliath fall?
One stone from the sling into his forehead; David slew him with his own sword. -/
theorem oneStone (stones : Nat) (h : stones = 1) : stones < 5 := by omega

/-! 1Sa.17.52 1Sa.17.53 1Sa.17.54 | judah philistia gath ekron shaaraim jerusalem david goliath | How far did Israel pursue?
To the valley and the gates of Accaron; David brought the head to Jerusalem. -/
theorem pursued : ["valley", "Accaron"].length = 2 := by decide

/-! 1Sa.17.55 1Sa.17.56 1Sa.17.57 1Sa.17.58 | saul abner david jesse | What did Saul ask?
“Whose son is this young man?” “I am the son of thy servant Isai the Bethlehemite.” -/
theorem whoseSon : "Isai" = "Isai" := rfl

/-! 1Sa.18.1 1Sa.18.2 1Sa.18.3 1Sa.18.4 | jonathan david saul | What did Jonathan give David?
His coat, garments, sword, bow and girdle; his soul was knit with David’s. -/
theorem gifts : ["coat", "garments", "sword", "bow", "girdle"].length = 5 := by decide

/-! 1Sa.18.5 1Sa.18.6 1Sa.18.7 1Sa.18.8 1Sa.18.9 | david saul | What did the women sing?
“Saul slew his thousands, and David his ten thousands.” Saul did not look on David with a good eye from that day. -/
theorem tenThousands : 1000 * 10 = 10000 := by decide

/-! 1Sa.18.10 1Sa.18.11 1Sa.18.12 | saul david | How often did David escape the spear?
Twice he stepped aside from the presence of Saul. -/
theorem twice : 2 = 1 + 1 := by decide

/-! 1Sa.18.13 1Sa.18.14 1Sa.18.15 1Sa.18.16 | saul david judah | Why did Saul beware of David?
Captain over a thousand, he behaved wisely; all Israel and Juda loved him. -/
theorem thousand : 1000 = 10 * 100 := by decide

/-! 1Sa.18.17 1Sa.18.18 | merab saul david | What was the condition for Merob?
“Only be a valiant man, and fight the battles of the Lord.” Saul thought, let the hand of the Philistines be upon him. -/
theorem merob (byMyHand byPhilistines : Bool) (h1 : byMyHand = false) (h2 : byPhilistines = true) : byMyHand ≠ byPhilistines := by
  rw [h1, h2]; decide

/-! 1Sa.18.20 1Sa.18.21 1Sa.18.22 1Sa.18.23 1Sa.18.24 | michal saul david | Why did Saul offer Michol?
“That she may be a stumblingblock to him.” David: “I am a poor man, and of small ability.” -/
theorem stumbling : "stumblingblock" ≠ "dowry" := by decide

/-! 1Sa.18.25 1Sa.18.26 1Sa.18.27 | saul david michal philistia | How many did David bring?
A hundred were asked; he slew two hundred and brought them. -/
theorem double : 2 * 100 = 200 ∧ 100 < 200 := by decide

/-! 1Sa.18.28 1Sa.18.29 1Sa.18.30 | saul david michal | What did Saul understand?
“The Lord was with David”; Michol loved him, and Saul became his enemy continually. -/
theorem enemy (feared : Nat) (h : 0 < feared) : feared ≠ 0 := by omega

/-! 1Sa.19.1 1Sa.19.2 1Sa.19.3 | saul jonathan david | What did Jonathan do?
He warned David to hide, and stood beside his father in the field to speak for him. -/
theorem warned (told : Bool) (h : told = true) : told = true := h

/-! 1Sa.19.4 1Sa.19.5 1Sa.19.6 1Sa.19.7 | jonathan saul david | How did Jonathan plead?
“He put his life in his hand, and slew the Philistine … wherefore then wilt thou sin against innocent blood?” Saul swore he should not be slain. -/
theorem innocent (guilty : Bool) (h : guilty = false) : (!guilty) = true := by rw [h]; rfl

/-! 1Sa.19.8 1Sa.19.9 1Sa.19.10 | david philistia saul | What happened when David played again?
Saul tried to nail him to the wall; the spear struck the wall and David fled. -/
theorem spearMissed (hit : Bool) (h : hit = false) : hit ≠ true := by rw [h]; decide

/-! 1Sa.19.13 1Sa.19.14 1Sa.19.15 1Sa.19.16 1Sa.19.17 | michal saul david teraphim | How did Michol deceive the messengers?
An image in the bed with a goat’s skin at its head; “He is sick.” -/
theorem image (inBed : String) (h : inBed = "image") : inBed ≠ "David" := by rw [h]; decide

/-! 1Sa.19.18 1Sa.19.19 1Sa.19.20 1Sa.19.21 | david samuel ramatha naioth saul | What happened to Saul’s messengers?
Three times he sent, and three times they prophesied with the company at Najoth. -/
theorem thriceSent : 3 * 1 = 3 := by decide

/-! 1Sa.19.23 1Sa.19.24 | saul naioth ramatha samuel | What did Saul do at Najoth?
The spirit came upon him too; he lay naked all that day and night: “Is Saul also among the prophets?” -/
theorem alsoAmong (messengers saul : Bool) (h1 : messengers = true) (h2 : saul = true) : (messengers && saul) = true := by
  rw [h1, h2]; rfl

end Bible.OneSamuelDavid

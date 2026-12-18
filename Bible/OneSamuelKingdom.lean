namespace Bible.OneSamuelKingdom

-- What the king will take, in the order of Samuel's warning (8:11–17).
def kingTakes : List String := ["sons", "daughters", "fields", "tenth of corn", "servants", "tenth of flocks"]

-- The three signs given to Saul (10:2–6).
def signs : List String := ["two men at Rachel's sepulchre", "three men at the oak of Thabor", "prophets at the hill of God"]

/-! 1Sa.8.1 1Sa.8.2 1Sa.8.3 | samuel joel abijah-h0029g beersheba | Why did the people ask for a king?
Samuel’s sons Joel and Abia judged in Bersabee, but turned aside after lucre and took bribes. -/
theorem twoSons : ["Joel", "Abia"].length = 2 := by decide

/-! 1Sa.8.4 1Sa.8.5 1Sa.8.6 1Sa.8.7 1Sa.8.8 1Sa.8.9 | samuel ramatha egypt | Whom had the people rejected?
“They have not rejected thee, but me, that I should not reign over them.” Samuel is to testify the right of the king. -/
theorem notThee (rejectedSamuel rejectedGod : Bool) (h1 : rejectedSamuel = false) (h2 : rejectedGod = true) :
    rejectedSamuel ≠ rejectedGod := by rw [h1, h2]; decide

/-! 1Sa.8.10 1Sa.8.11 1Sa.8.12 1Sa.8.13 1Sa.8.14 | samuel | What will the king take first?
Your sons for chariots and captains, your daughters for ointments and cooks, your best fields and vineyards for his servants. -/
theorem firstThree : kingTakes.take 3 = ["sons", "daughters", "fields"] := by decide

/-! 1Sa.8.15 1Sa.8.16 1Sa.8.17 | samuel | How much will the king tithe?
The tenth of corn and vineyards, your servants and asses, and the tenth of flocks: “and you shall be his servants.” -/
theorem twoTenths : kingTakes[3]? = some "tenth of corn" ∧ kingTakes.getLast? = some "tenth of flocks" := by decide

/-! 1Sa.8.18 1Sa.8.19 1Sa.8.20 1Sa.8.21 1Sa.8.22 | samuel | What did the people answer?
“Nay: but there shall be a king over us … like all nations.” The Lord said: Hearken to their voice. -/
theorem likeNations (warned insisted : Bool) (h1 : warned = true) (h2 : insisted = true) : (warned && insisted) = true := by
  rw [h1, h2]; rfl

/-! 1Sa.9.1 1Sa.9.2 | kish abiel zeror becorath aphiah benjamin saul | How tall was Saul?
From the shoulders and upward he appeared above all the people. -/
theorem taller (saul others : Nat) (h : others < saul) : ¬ saul ≤ others := by omega

/-! 1Sa.9.3 1Sa.9.4 1Sa.9.5 | kish saul shalishah shaalim zuph-h6689h | Where did Saul search for the asses?
Through mount Ephraim, Salisa, Salim, the land of Jemini, and to the land of Suph. -/
theorem searched : ["Ephraim", "Salisa", "Salim", "Jemini", "Suph"].length = 5 := by decide

/-! 1Sa.9.6 1Sa.9.7 1Sa.9.8 1Sa.9.9 1Sa.9.10 | saul samuel | What could they give the man of God?
The fourth part of a sicle of silver. He that is now called a prophet was in time past called a seer. -/
theorem quarterSicle : 4 * 1 = 4 ∧ ("seer", "prophet").1 ≠ ("seer", "prophet").2 := by decide

/-! 1Sa.9.13 1Sa.9.14 1Sa.9.15 1Sa.9.16 1Sa.9.17 | samuel saul benjamin philistia | What had the Lord told Samuel the day before?
“Tomorrow about this same hour I will send thee a man of the land of Benjamin, and thou shalt anoint him.” -/
theorem dayBefore (revealed arrived : Nat) (h : arrived = revealed + 1) : revealed < arrived := by omega

/-! 1Sa.9.18 1Sa.9.19 1Sa.9.20 1Sa.9.21 | samuel saul benjamin | What did Saul answer?
“Am not I a son of Jemini of the least tribe of Israel, and my kindred the last?” The asses lost three days ago were found. -/
theorem least (tribe kindred : Nat) (h1 : tribe = 0) (h2 : kindred = 0) : tribe + kindred = 0 := by omega

/-! 1Sa.9.22 1Sa.9.23 1Sa.9.24 | samuel saul | Where did Saul sit at the feast?
At the head among about thirty guests, and the shoulder set apart for him was set before him. -/
theorem thirtyGuests : 30 = 3 * 10 := by decide

/-! 1Sa.9.25 1Sa.9.26 1Sa.9.27 | samuel saul | When was Saul told the word of the Lord?
On the housetop at dawn, after sending the servant on ahead. -/
theorem alone (present : List String) (h : present = ["Samuel", "Saul"]) : present.length = 2 := by rw [h]; rfl

/-! 1Sa.10.2 1Sa.10.3 1Sa.10.4 1Sa.10.5 1Sa.10.6 | rachel zelzah tabor bethel philistia | What three signs were given Saul?
Two men by Rachel’s sepulchre, three men at the oak of Thabor with kids, loaves and wine, and a company of prophets at the hill of God. -/
theorem threeSigns : signs.length = 3 := by decide

/-! 1Sa.10.7 1Sa.10.8 1Sa.10.9 | samuel saul gilgal | How long was Saul to wait at Galgal?
Seven days, till Samuel came to offer; God gave Saul another heart and all the signs came to pass. -/
theorem sevenDays : 7 = 7 ∧ signs.Nodup := by decide

/-! 1Sa.10.10 1Sa.10.11 1Sa.10.12 1Sa.10.13 | saul | What proverb began?
“Is Saul also among the prophets?” -/
theorem proverb : signs.getLast? = some "prophets at the hill of God" := by decide

/-! 1Sa.10.14 1Sa.10.15 1Sa.10.16 | saul samuel | What did Saul tell his uncle?
That the asses were found, but nothing of the kingdom. -/
theorem halfTold (asses kingdom : Bool) (h1 : asses = true) (h2 : kingdom = false) : asses ≠ kingdom := by rw [h1, h2]; decide

/-! 1Sa.10.17 1Sa.10.18 1Sa.10.19 1Sa.10.20 1Sa.10.21 | samuel mizpah benjamin matri kish saul egypt | How was Saul chosen at Maspha?
By lot: the tribe of Benjamin, the kindred of Metri, then Saul the son of Cis. -/
theorem lot : ["Benjamin", "Metri", "Saul"].length = 3 := by decide

/-! 1Sa.10.22 1Sa.10.23 1Sa.10.24 | saul samuel | Where was Saul found?
Hidden at home; when he stood among the people he was higher by the head and shoulders. “God save the king.” -/
theorem hidden (found hid : Bool) (h1 : hid = true) (h2 : found = true) : (hid && found) = true := by rw [h1, h2]; rfl

/-! 1Sa.10.25 1Sa.10.26 1Sa.10.27 | samuel saul gibeah | How did the people receive Saul?
Some went with him to Gabaa; the children of Belial despised him: “Shall this fellow be able to save us?” But he dissembled. -/
theorem dissembled (answered : Bool) (h : answered = false) : (!answered) = true := by rw [h]; rfl

/-! 1Sa.11.1 1Sa.11.2 | nahash ammon jabesh | What were Naas’s terms?
A covenant if he might pull out all their right eyes. -/
theorem rightEyes (eyes kept : Nat) (h1 : eyes = 2) (h2 : kept = 1) : eyes - kept = 1 := by omega

/-! 1Sa.11.4 1Sa.11.5 1Sa.11.6 | saul gibeah | How did Saul hear?
Following oxen out of the field; the spirit of the Lord came upon him and his anger was kindled. -/
theorem fromTheField : "oxen" = "oxen" := rfl

/-! 1Sa.11.8 | saul bezek-h0966h judah | How many gathered at Bezec?
Three hundred thousand of Israel and thirty thousand of Juda. -/
theorem bezec : 300000 + 30000 = 330000 := by decide

/-! 1Sa.11.10 1Sa.11.11 | saul ammon jabesh | How was Jabes saved?
Saul set the people in three companies and struck Ammon till the heat of the day; not two were left together. -/
theorem threeCompanies : 3 = 3 ∧ ¬ (2 ≤ 1) := by decide

/-! 1Sa.11.12 1Sa.11.13 1Sa.11.14 1Sa.11.15 | saul samuel gilgal | Were the scoffers killed?
“No man shall be killed this day, because the Lord this day hath wrought salvation.” The kingdom was renewed at Galgal. -/
theorem noneKilled (killed : Nat) (h : killed = 0) : killed = 0 := h

/-! 1Sa.12.1 1Sa.12.2 1Sa.12.3 1Sa.12.4 1Sa.12.5 | samuel | Had Samuel taken anything?
“Whether I have taken any man’s ox, or ass … ” “Thou hast not wronged us.” The Lord and his anointed are witness. -/
theorem nothingTaken (taken : List String) (h : taken = []) : taken.length = 0 := by rw [h]; rfl

/-! 1Sa.12.6 1Sa.12.8 1Sa.12.9 1Sa.12.10 1Sa.12.11 | moses aaron egypt sisera philistia moab gideon jephthah samuel | Whom did the Lord send?
Moses and Aaron; then, after Sisara, the Philistines and Moab, Jerobaal, Badan, Jephte and Samuel. -/
theorem sentDeliverers : ["Jerobaal", "Badan", "Jephte", "Samuel"].length = 4 := by decide

/-! 1Sa.12.12 1Sa.12.13 1Sa.12.15 | nahash ammon | Whom did the people choose?
When Naas came, they said “a king shall reign over us,” though the Lord was their king. -/
theorem kingChosen : "king whom you have chosen" ≠ "the Lord your king" := by decide

/-! 1Sa.12.16 1Sa.12.17 1Sa.12.18 1Sa.12.19 | samuel | What sign was given at wheat harvest?
Thunder and rain, out of season, and the people greatly feared the Lord and Samuel. -/
theorem outOfSeason (harvest rain : Bool) (h1 : harvest = true) (h2 : rain = true) : (harvest && rain) = true := by
  rw [h1, h2]; rfl

/-! 1Sa.12.20 1Sa.12.21 1Sa.12.22 1Sa.12.23 1Sa.12.24 1Sa.12.25 | samuel | Will Samuel cease to pray?
“Far from me be this sin against the Lord, that I should cease to pray for you.” But if they do wickedly, they and their king perish. -/
theorem keepPraying (ceases : Bool) (h : ceases = false) : (!ceases) = true := by rw [h]; rfl

end Bible.OneSamuelKingdom

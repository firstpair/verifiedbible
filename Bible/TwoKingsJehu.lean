namespace Bible.TwoKingsJehu

-- The prices Eliseus foretold for the morrow at the gate of Samaria (7:1, 7:16).
def flourForSicle : Nat := 1
def barleyForSicle : Nat := 2

-- Jehu’s messengers: sent and returned (9:17–20).
def riders : List (Nat × Bool) := [(1, false), (2, false)]

/-! 2Ki.7.1 2Ki.7.2 | elisha samaria | What did Eliseus foretell?
A measure of flour for a sicle and two of barley; the lord who doubted would see it and not eat. -/
theorem prices : barleyForSicle = 2 * flourForSicle := by decide

/-! 2Ki.7.3 2Ki.7.4 2Ki.7.5 2Ki.7.6 2Ki.7.7 2Ki.7.8 | samaria syria heth egypt | Why did the Syrians flee?
The Lord made them hear chariots and horses; they left their tents and ran for their lives. -/
theorem fled (heard fled : Bool) (h : fled = heard) (hh : heard = true) : fled = true := by rw [h, hh]

/-! 2Ki.7.9 2Ki.7.10 2Ki.7.11 | samaria | Why did the lepers tell?
“We do not well: this is a day of good tidings. If we hold our peace … we shall be charged with a crime.” -/
theorem goodTidings (silent : Bool) (h : silent = false) : (!silent) = true := by rw [h]; rfl

/-! 2Ki.7.12 2Ki.7.13 2Ki.7.14 2Ki.7.15 2Ki.7.16 | syria samaria jordan | Was the camp a stratagem?
Two chariot horsemen sent as far as the Jordan found the way full of garments the Syrians had cast away. -/
theorem noStratagem (ambush : Bool) (h : ambush = false) : ambush ≠ true := by rw [h]; decide

/-! 2Ki.7.17 2Ki.7.18 2Ki.7.19 2Ki.7.20 | elisha samaria | What became of the lord who doubted?
Trodden down in the gate: he saw the plenty with his eyes and did not eat of it. -/
theorem sawNotAte (saw ate : Bool) (h1 : saw = true) (h2 : ate = false) : (saw && !ate) = true := by rw [h1, h2]; rfl

/-! 2Ki.8.1 2Ki.8.2 2Ki.8.3 2Ki.8.4 2Ki.8.5 2Ki.8.6 | elisha shunammites philistia gehazi | Was the Sunamitess’ land restored?
After seven years among the Philistines, as Giezi was telling of the raised child, she came: all was restored. -/
theorem restored : 7 * 1 = 7 := by decide

/-! 2Ki.8.7 2Ki.8.8 2Ki.8.9 2Ki.8.10 | elisha damascus ben-hadad-h1130h syria hazael | What did Hazael bring?
Forty camels laden with the good things of Damascus. -/
theorem fortyCamels : 4 * 10 = 40 := by decide

/-! 2Ki.8.11 2Ki.8.12 2Ki.8.13 2Ki.8.14 2Ki.8.15 | elisha hazael israel ben-hadad-h1130h syria | Why did Eliseus weep?
For the evil Hazael would do to Israel; the next day Hazael spread the wet cloth on his master’s face. -/
theorem wept (foreseen : Bool) (h : foreseen = true) : foreseen = true := h

/-! 2Ki.8.16 2Ki.8.17 2Ki.8.18 2Ki.8.19 | joram ahab israel jehoshaphat judah jehoram jerusalem david | Why was Juda not destroyed?
For David’s sake, to give him a lamp and his children always; Joram reigned eight years. -/
theorem lamp : 32 + 8 = 40 := by decide

/-! 2Ki.8.20 2Ki.8.21 2Ki.8.22 2Ki.8.23 2Ki.8.24 | edom judah jehoram libnah david chronicles ahaziah | Who revolted under Joram?
Edom made itself a king, and Lobna revolted at the same time. -/
theorem revolted : ["Edom", "Lobna"].length = 2 := by decide

/-! 2Ki.8.25 2Ki.8.26 2Ki.8.27 2Ki.8.28 2Ki.8.29 | joram ahab ahaziah jehoram judah athaliah omri hazael syria ramoth gilead jezreel | How long did Ochozias reign?
Twenty-two years old, one year in Jerusalem; his mother Athalia daughter of Amri. -/
theorem oneYear : 22 + 1 = 23 := by decide

/-! 2Ki.9.1 2Ki.9.2 2Ki.9.3 2Ki.9.4 2Ki.9.5 2Ki.9.6 | elisha ramoth gilead jehu jehoshaphat-h3092j nimshi israel | How was Jehu anointed?
A son of the prophets poured the little bottle of oil on his head in an inner chamber, and fled. -/
theorem anointed (oil : Nat) (h : oil = 1) : 0 < oil := by omega

/-! 2Ki.9.7 2Ki.9.8 2Ki.9.9 2Ki.9.10 | ahab jezebel jeroboam nebat baasha ahijah-h0281i jezreel | What was Jehu to do?
Cut off the house of Achab like the house of Jeroboam and of Baasa; the dogs would eat Jezabel. -/
theorem likeHouses : ["Jeroboam", "Baasa", "Achab"].length = 3 := by decide

/-! 2Ki.9.11 2Ki.9.12 2Ki.9.13 | jehu israel | What did the captains do?
Every man laid his garment under him and sounded the trumpet: Jehu is king. -/
theorem garments (laid : Bool) (h : laid = true) : laid = true := h

/-! 2Ki.9.14 2Ki.9.15 2Ki.9.16 2Ki.9.17 2Ki.9.18 2Ki.9.19 2Ki.9.20 | jehu jehoshaphat-h3092j nimshi joram ramoth gilead hazael syria jezreel ahaziah judah | How did the watchman know Jehu?
Neither rider returned, and the driving was like the driving of Jehu, for he drove furiously. -/
theorem furiously : riders.all (fun r => !r.2) = true ∧ riders.length = 2 := by decide

/-! 2Ki.9.21 2Ki.9.22 2Ki.9.23 2Ki.9.24 2Ki.9.25 2Ki.9.26 | joram jehu ahaziah judah jezreel naboth jezebel bidkar ahab | What peace could there be?
“What peace? so long as the fornications of Jezabel thy mother are in their vigour.” Joram was cast in Naboth’s field. -/
theorem noPeace (vigour : Bool) (peace : Bool) (h : peace = !vigour) (hv : vigour = true) : peace = false := by rw [h, hv]; rfl

/-! 2Ki.9.27 2Ki.9.28 2Ki.9.29 | ahaziah judah beth-haggan gur ibleam megiddo jerusalem david joram ahab | Where did Ochozias die?
Wounded at the going up to Gaver by Jeblaam, he fled to Mageddo and died there. -/
theorem mageddo : "Mageddo" = "Mageddo" := rfl

/-! 2Ki.9.30 2Ki.9.31 2Ki.9.32 2Ki.9.33 | jehu jezreel jezebel zimri | How did Jezabel meet Jehu?
She painted her face and looked out of the window: “Can there be peace for Zambri?” She was thrown down. -/
theorem thrown (eunuchs : Nat) (h : eunuchs = 2 ∨ eunuchs = 3) : 1 < eunuchs := by omega

/-! 2Ki.9.34 2Ki.9.35 2Ki.9.36 2Ki.9.37 | jezebel elijah tishbe jezreel | What was left of Jezabel?
Nothing but the skull, the feet and the extremities of the hands. -/
theorem remains : ["skull", "feet", "hands"].length = 3 := by decide

/-! 2Ki.10.1 2Ki.10.2 2Ki.10.3 2Ki.10.4 2Ki.10.5 2Ki.10.6 2Ki.10.7 | ahab samaria jehu jezreel | How many sons of Achab?
Seventy, whose heads were sent to Jezrahel in baskets. -/
theorem seventy : 7 * 10 = 70 := by decide

/-! 2Ki.10.8 2Ki.10.9 2Ki.10.10 2Ki.10.11 | jehu ahab elijah jezreel | Did any word fall?
None of the words of the Lord concerning the house of Achab fell to the ground. -/
theorem noneFell (fallen : Nat) (h : fallen = 0) : fallen = 0 := h

/-! 2Ki.10.12 2Ki.10.13 2Ki.10.14 | samaria beth-eked ahaziah judah jehu | How many of Ochozias’ brethren?
Forty-two, slain at the pit by the shepherds’ hut; not one left. -/
theorem fortyTwo : 42 = 6 * 7 := by decide

/-! 2Ki.10.15 2Ki.10.16 2Ki.10.17 | jonadab rechab jehu samaria ahab | What did Jehu ask Jonadab?
“Is thy heart right, as my heart is with thy heart?” “It is.” “If it be, give me thy hand.” -/
theorem rightHeart (a b : Bool) (h : a = b) (ha : a = true) : b = true := by rw [← h, ha]

/-! 2Ki.10.18 2Ki.10.19 2Ki.10.20 2Ki.10.21 2Ki.10.22 2Ki.10.23 2Ki.10.24 | jehu ahab baal israel jonadab rechab | What was Jehu’s device?
“Achab worshipped Baal a little, but I will worship him more”: every servant of Baal in vestments, none of the Lord’s. -/
theorem device (servantsOfLord : Nat) (h : servantsOfLord = 0) : servantsOfLord = 0 := h

/-! 2Ki.10.25 2Ki.10.26 2Ki.10.27 2Ki.10.28 | jehu baal israel | What became of Baal’s temple?
The statue burnt and broken, the temple made a jakes unto this day. -/
theorem destroyed (standing : Bool) (h : standing = false) : (!standing) = true := by rw [h]; rfl

/-! 2Ki.10.29 2Ki.10.30 2Ki.10.31 | jehu jeroboam nebat bethel dan israel | How far did Jehu’s zeal go?
He destroyed Baal, but departed not from the golden calves; his sons to the fourth generation would sit on the throne. -/
theorem fourthGeneration : [1, 2, 3, 4].length = 4 := by decide

/-! 2Ki.10.32 2Ki.10.33 2Ki.10.34 2Ki.10.35 2Ki.10.36 | hazael israel jordan gilead manasseh reuben aroer arnon bashan jehu samaria jehoahaz chronicles | How long did Jehu reign?
Twenty-eight years over Israel in Samaria; Hazael began to cut off the borders. -/
theorem jehu : 20 + 8 = 28 := by decide

/-! 2Ki.11.1 2Ki.11.2 2Ki.11.3 | athaliah ahaziah jehosheba jehoram joash | How was Joas saved?
Josaba hid him from Athalia six years in the house of the Lord. -/
theorem hidden : 6 + 1 = 7 := by decide

/-! 2Ki.11.4 2Ki.11.5 2Ki.11.6 2Ki.11.7 2Ki.11.8 2Ki.11.9 2Ki.11.10 2Ki.11.11 2Ki.11.12 | jehoiada joash sabbath sur david cherethite | How was the guard divided?
A third at the king’s house, a third at the gate Sur, a third behind the shield bearers; two parts keeping the house. -/
theorem thirds : 3 * 1 = 3 ∧ 1 + 2 = 3 := by decide

/-! 2Ki.11.13 2Ki.11.14 2Ki.11.15 2Ki.11.16 | athaliah jehoiada | What did Athalia cry?
“A conspiracy, a conspiracy!” She was led out by the horses’ entry and slain. -/
theorem conspiracy : ["a conspiracy", "a conspiracy"].length = 2 := by decide

/-! 2Ki.11.17 2Ki.11.18 2Ki.11.19 2Ki.11.20 2Ki.11.21 | jehoiada joash baal mattan cherethite david | What covenant did Joiada make?
Between the Lord, the king and the people, and between the king and the people; Mathan slain before the altar of Baal. -/
theorem covenant : ["the Lord", "the king", "the people"].length = 3 := by decide

end Bible.TwoKingsJehu

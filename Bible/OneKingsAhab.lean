namespace Bible.OneKingsAhab

-- The battles with Benadad (chapter 20): (place, Syrians slain).
def aphek : Nat := 100000
def wallFell : Nat := 27000

/-! 1Ki.20.1 1Ki.20.2 1Ki.20.3 1Ki.20.4 1Ki.20.5 1Ki.20.6 | ben-hadad syria samaria ahab israel | What did Benadad demand?
Silver, gold, wives and children; then whatever pleased his servants in Achab’s house. -/
theorem demands : ["silver", "gold", "wives", "children"].length = 4 := by decide

/-! 1Ki.20.7 1Ki.20.8 1Ki.20.9 1Ki.20.10 1Ki.20.11 1Ki.20.12 | ahab ben-hadad samaria israel | What did Achab answer the boast?
“Let not the girded boast himself as the ungirded.” -/
theorem girded (girded ungirded : Bool) (h1 : girded = true) (h2 : ungirded = false) : girded ≠ ungirded := by rw [h1, h2]; decide

/-! 1Ki.20.13 1Ki.20.14 1Ki.20.15 1Ki.20.16 1Ki.20.17 1Ki.20.18 1Ki.20.19 1Ki.20.20 1Ki.20.21 | ahab ben-hadad syria israel | How few went out first?
Two hundred and thirty-two servants of the princes, and seven thousand after them, against thirty-two kings. -/
theorem few : 232 + 7000 = 7232 := by decide

/-! 1Ki.20.22 1Ki.20.23 1Ki.20.24 1Ki.20.25 | ben-hadad syria israel | What did the Syrians say of Israel’s gods?
“Their gods are gods of the hills”: fight them in the plains. -/
theorem hills (inHills : Bool) (h : inHills = false) : (!inHills) = true := by rw [h]; rfl

/-! 1Ki.20.26 1Ki.20.27 1Ki.20.28 1Ki.20.29 1Ki.20.30 | ben-hadad syria aphek-h0663i israel | How many Syrians fell at Aphec?
A hundred thousand footmen in one day, and the wall fell upon twenty-seven thousand. -/
theorem fell : aphek + wallFell = 127000 := by decide

/-! 1Ki.20.31 1Ki.20.32 1Ki.20.33 1Ki.20.34 | ben-hadad ahab samaria damascus | What did Achab do with Benadad?
“Is he yet alive? he is my brother”: he made a covenant and let him go. -/
theorem brother (alive : Bool) (h : alive = true) : alive = true := h

/-! 1Ki.20.35 1Ki.20.36 1Ki.20.37 1Ki.20.38 | ahab | Why did the lion kill the man?
He would not strike the prophet at the word of the Lord; another struck and wounded him. -/
theorem refused (struck : Bool) (h : struck = false) : (!struck) = true := by rw [h]; rfl

/-! 1Ki.20.39 1Ki.20.40 1Ki.20.41 1Ki.20.42 1Ki.20.43 | ahab samaria israel | What was the prophet’s parable?
A captive was lost while I turned this way and that: “Thy life shall be for his life.” -/
theorem lifeForLife (a b : Nat) (h : a = b) : b = a := h.symm

/-! 1Ki.21.1 1Ki.21.2 1Ki.21.3 1Ki.21.4 | naboth jezreel ahab samaria | Why would Naboth not sell?
“The Lord be merciful to me, and not let me give thee the inheritance of my fathers.” -/
theorem inheritance (sold : Bool) (h : sold = false) : sold ≠ true := by rw [h]; decide

/-! 1Ki.21.5 1Ki.21.6 1Ki.21.7 1Ki.21.8 1Ki.21.9 1Ki.21.10 | jezebel ahab naboth jezreel | What did Jezabel write?
Proclaim a fast; two sons of Belial to bear false witness that Naboth blasphemed God and the king. -/
theorem twoWitnesses : 1 + 1 = 2 := by decide

/-! 1Ki.21.11 1Ki.21.12 1Ki.21.13 1Ki.21.14 1Ki.21.15 1Ki.21.16 | naboth jezebel ahab jezreel | Who stoned Naboth?
The ancients and nobles of his city, as Jezabel commanded; then Achab went down to possess the vineyard. -/
theorem stoned (commanded done : Bool) (h : done = commanded) (hc : commanded = true) : done = true := by rw [h, hc]

/-! 1Ki.21.17 1Ki.21.18 1Ki.21.19 1Ki.21.20 | elijah tishbe ahab samaria naboth | Where would the dogs lick Achab’s blood?
“In the place wherein the dogs have licked the blood of Naboth.” -/
theorem samePlace (p q : String) (h : p = q) : q = p := h.symm

/-! 1Ki.21.22 1Ki.21.23 1Ki.21.24 1Ki.21.25 1Ki.21.26 | jeroboam nebat baasha ahijah-h0281i jezebel jezreel ahab amorites | Was there another like Achab?
None so sold to do evil, whom Jezabel his wife set on. -/
theorem noneLike (others : Nat) (h : others = 0) : others = 0 := h

/-! 1Ki.21.27 1Ki.21.28 1Ki.21.29 | ahab elijah tishbe | Why was the evil deferred?
Achab humbled himself: not in his days, but in his son’s. -/
theorem deferred (humbled inHisDays : Bool) (h : inHisDays = !humbled) (hh : humbled = true) : inHisDays = false := by
  rw [h, hh]; rfl

/-! 1Ki.22.1 1Ki.22.2 1Ki.22.3 1Ki.22.4 1Ki.22.5 1Ki.22.6 1Ki.22.7 1Ki.22.8 1Ki.22.9 | syria israel jehoshaphat judah ramoth gilead micaiah imlah | Was there another prophet?
Four hundred said go up; one man left, Micheas son of Jemla, whom the king hated. -/
theorem oneLeft : 400 + 1 = 401 := by decide

/-! 1Ki.22.10 1Ki.22.11 1Ki.22.12 1Ki.22.13 1Ki.22.14 | jehoshaphat samaria zedekiah-h6667g chenaanah ramoth gilead syria micaiah | What did Sedecias make?
Horns of iron: “With these shalt thou push Syria.” Micheas would speak only what the Lord said. -/
theorem horns : ["horns of iron"].length = 1 := by decide

/-! 1Ki.22.15 1Ki.22.16 1Ki.22.17 1Ki.22.18 | micaiah israel jehoshaphat | What did Micheas see?
All Israel scattered on the hills like sheep that have no shepherd. -/
theorem noShepherd (shepherds : Nat) (h : shepherds = 0) : shepherds = 0 := h

/-! 1Ki.22.19 1Ki.22.20 1Ki.22.21 1Ki.22.22 1Ki.22.23 | micaiah ahab ramoth gilead | Who would deceive Achab?
A lying spirit in the mouth of all his prophets. -/
theorem lyingSpirit (prophets lying : Nat) (h : lying = prophets) : lying = prophets := h

/-! 1Ki.22.24 1Ki.22.25 1Ki.22.26 1Ki.22.27 1Ki.22.28 | zedekiah-h6667g chenaanah micaiah amon-h0526g joash-h3101h samaria | What was Micheas’ test?
“If thou return in peace, the Lord hath not spoken by me.” Bread of affliction till then. -/
theorem test (returns spoken : Bool) (h : spoken = !returns) (hr : returns = false) : spoken = true := by rw [h, hr]; rfl

/-! 1Ki.22.29 1Ki.22.30 1Ki.22.31 1Ki.22.32 1Ki.22.33 | jehoshaphat judah ramoth gilead syria | Whom were the captains to fight?
Neither small nor great, but the king of Israel only; Josaphat cried out and they turned. -/
theorem kingOnly : ["the king of Israel"].length = 1 := by decide

/-! 1Ki.22.34 1Ki.22.35 1Ki.22.36 1Ki.22.37 1Ki.22.38 | ahab samaria israel | Who struck the king?
A man shooting at a venture, between the lungs and the stomach; the dogs licked his blood in Samaria. -/
theorem venture (aimed : Bool) (h : aimed = false) : (!aimed) = true := by rw [h]; rfl

/-! 1Ki.22.39 1Ki.22.40 | ahab ahaziah-h0274g chronicles | What did Achab build?
The house of ivory and all the cities; Ochozias reigned in his stead. -/
theorem ivory : "house of ivory" = "house of ivory" := rfl

/-! 1Ki.22.41 1Ki.22.42 1Ki.22.43 1Ki.22.44 1Ki.22.45 1Ki.22.46 | jehoshaphat asa judah ahab israel azubah-h5806g shilhi jerusalem chronicles | How long did Josaphat reign?
Thirty-five when he began, twenty-five years in Jerusalem; at peace with the king of Israel. -/
theorem josaphat : 35 + 25 = 60 := by decide

/-! 1Ki.22.47 1Ki.22.48 1Ki.22.49 1Ki.22.50 1Ki.22.51 | asa edom jehoshaphat tarshish ophir ezion-geber ahaziah-h0274g david jehoram | Did the ships reach Ophir?
They were broken in Asiongaber; Josaphat would not let Ochozias’ servants go with his. -/
theorem broken (sailed : Bool) (h : sailed = false) : sailed ≠ true := by rw [h]; decide

/-! 1Ki.22.52 1Ki.22.53 1Ki.22.54 | ahaziah-h0274g ahab samaria jehoshaphat judah jeroboam nebat israel baal | How did Ochozias reign?
Two years in Samaria, in the way of his father, his mother and Jeroboam, serving Baal. -/
theorem ochozias : 2 = 2 := rfl

end Bible.OneKingsAhab

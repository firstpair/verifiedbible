namespace Bible.OneKingsElijah

-- What passed before Elias on Horeb, and where the Lord was (19:11–12).
def passing : List (String × Bool) :=
  [("a great and strong wind", false), ("an earthquake", false), ("a fire", false), ("the whistling of a gentle air", true)]

/-! 1Ki.17.1 1Ki.17.2 1Ki.17.3 1Ki.17.4 1Ki.17.5 1Ki.17.6 1Ki.17.7 | elijah tishbe gilead ahab israel cherith jordan | Who fed Elias at the torrent?
Ravens brought bread and flesh morning and evening, and he drank of the torrent until it dried up. -/
theorem ravens : ["morning", "evening"].length = 2 := by decide

/-! 1Ki.17.8 1Ki.17.9 1Ki.17.10 1Ki.17.11 1Ki.17.12 | elijah zarephath sidon | What had the widow left?
A handful of meal in a pot and a little oil in a cruse, gathering two sticks to dress it and die. -/
theorem handful : ["a handful of meal", "a little oil", "two sticks"].length = 3 := by decide

/-! 1Ki.17.13 1Ki.17.14 1Ki.17.15 1Ki.17.16 | elijah israel | Did the meal waste?
The pot of meal wasted not and the cruse of oil was not diminished, until the day of rain. -/
theorem wasted (before after : Nat) (h : after = before) : after = before := h

/-! 1Ki.17.17 1Ki.17.18 1Ki.17.19 1Ki.17.20 1Ki.17.21 | elijah zarephath | How did Elias pray over the child?
He stretched and measured himself upon the child three times and cried to the Lord. -/
theorem threeTimes : 1 + 1 + 1 = 3 := by decide

/-! 1Ki.17.22 1Ki.17.23 1Ki.17.24 | elijah | What did the widow then know?
“By this I know that thou art a man of God, and the word of the Lord in thy mouth is true.” -/
theorem knew (revived knows : Bool) (h : knows = revived) (hr : revived = true) : knows = true := by rw [h, hr]

/-! 1Ki.18.1 1Ki.18.2 1Ki.18.3 1Ki.18.4 1Ki.18.5 1Ki.18.6 | elijah ahab samaria obadiah jezebel | Whom did Abdias hide?
A hundred prophets, fifty and fifty in caves, fed with bread and water. -/
theorem hundred : 50 + 50 = 100 := by decide

/-! 1Ki.18.7 1Ki.18.8 1Ki.18.9 1Ki.18.10 1Ki.18.11 1Ki.18.12 1Ki.18.13 1Ki.18.14 1Ki.18.15 1Ki.18.16 | obadiah elijah ahab | Why did Abdias fear to say “Elias is here”?
The spirit of the Lord might carry him away, and Achab, not finding him, would kill the messenger. -/
theorem fear (carried found : Bool) (h : found = !carried) (hc : carried = true) : found = false := by rw [h, hc]; rfl

/-! 1Ki.18.17 1Ki.18.18 1Ki.18.19 1Ki.18.20 | ahab elijah israel baal carmel-mount jezebel asherah | Who troubled Israel?
“Not I, but thou and thy father’s house”; four hundred and fifty prophets of Baal and four hundred of the groves. -/
theorem prophets : 450 + 400 = 850 := by decide

/-! 1Ki.18.21 1Ki.18.22 1Ki.18.23 1Ki.18.24 | elijah baal israel | How long would Israel halt?
“How long do you halt between two sides?” One prophet of the Lord against four hundred and fifty. -/
theorem twoSides (n : Nat) (h : n = 2) : 1 < n := by omega

/-! 1Ki.18.25 1Ki.18.26 1Ki.18.27 1Ki.18.28 1Ki.18.29 | elijah baal | Did Baal answer?
From morning till noon and past midday: there was no voice, nor answer, nor any that regarded. -/
theorem noVoice (answers : Nat) (h : answers = 0) : answers = 0 := h

/-! 1Ki.18.30 1Ki.18.31 1Ki.18.32 1Ki.18.33 1Ki.18.34 1Ki.18.35 | elijah israel | How many stones and how much water?
Twelve stones for the tribes; four buckets poured three times: the trench filled. -/
theorem water : 4 * 3 = 12 := by decide

/-! 1Ki.18.36 1Ki.18.37 1Ki.18.38 1Ki.18.39 1Ki.18.40 | elijah abraham isaac israel baal kishon | What did the fire consume?
The holocaust, the wood, the stones and the dust, and licked up the water in the trench. -/
theorem consumed : ["holocaust", "wood", "stones", "dust", "water"].length = 5 := by decide

/-! 1Ki.18.41 1Ki.18.42 1Ki.18.43 1Ki.18.44 1Ki.18.45 1Ki.18.46 | elijah ahab carmel-mount jezreel | How large was the cloud?
A little cloud like a man’s foot, seen the seventh time; then great rain, and Elias ran before Achab. -/
theorem seventh : 6 + 1 = 7 := by decide

/-! 1Ki.19.1 1Ki.19.2 1Ki.19.3 1Ki.19.4 | ahab jezebel elijah beersheba judah | What did Elias ask under the juniper?
“It is enough for me, Lord, take away my soul: for I am no better than my fathers.” -/
theorem enough (better : Bool) (h : better = false) : (!better) = true := by rw [h]; rfl

/-! 1Ki.19.5 1Ki.19.6 1Ki.19.7 1Ki.19.8 | elijah sinai | How far did that food carry him?
Forty days and forty nights, unto the mount of God, Horeb. -/
theorem fortyDays : 40 + 40 = 80 := by decide

/-! 1Ki.19.9 1Ki.19.10 1Ki.19.11 1Ki.19.12 | elijah sinai israel | In which was the Lord?
Not in the wind, the earthquake or the fire, but in the whistling of a gentle air. -/
theorem gentleAir : (passing.filter (·.2)).map (·.1) = ["the whistling of a gentle air"] := by decide

/-! 1Ki.19.13 1Ki.19.14 | elijah israel | What did Elias answer twice?
“With zeal have I been zealous … I alone am left, and they seek my life.” -/
theorem twice (first second : String) (h : second = first) : second = first := h

/-! 1Ki.19.15 1Ki.19.16 1Ki.19.17 1Ki.19.18 | damascus hazael syria jehu nimshi israel elisha shaphat abel-meholah baal | Whom was Elias to anoint?
Hazael over Syria, Jehu over Israel, and Eliseus in his own place; and seven thousand were kept. -/
theorem anoint : ["Hazael", "Jehu", "Eliseus"].length = 3 := by decide

/-! 1Ki.19.19 1Ki.19.20 1Ki.19.21 | elijah elisha shaphat | What did Eliseus do with his oxen?
Ploughing with twelve yoke, he killed a yoke, boiled the flesh with the plough, and gave it to the people. -/
theorem yoke : 12 - 1 = 11 := by decide

end Bible.OneKingsElijah

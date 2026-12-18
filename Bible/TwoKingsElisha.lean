namespace Bible.TwoKingsElisha

-- The three captains of fifty sent to Elias, and whether fire fell on them (1:9–14).
def captains : List (Nat × Bool) := [(1, true), (2, true), (3, false)]

-- The stations of Elias’ last journey (2:1–6).
def stations : List String := ["Galgal", "Bethel", "Jericho", "the Jordan"]

/-! 1Ki.22.53 2Ki.1.1 2Ki.1.2 2Ki.1.3 2Ki.1.4 | moab israel ahab ahaziah-h0274g samaria baal-zebub ekron elijah tishbe | Why must Ochozias die?
He sent to consult Beelzebub of Accaron, as though there were no God in Israel. -/
theorem noGodInIsrael (consulted : Bool) (h : consulted = true) : consulted = true := h

/-! 2Ki.1.5 2Ki.1.6 2Ki.1.7 2Ki.1.8 | elijah tishbe ahaziah-h0274g | How was Elias known?
A hairy man with a girdle of leather about his loins. -/
theorem hairy : ["hairy", "girdle of leather"].length = 2 := by decide

/-! 2Ki.1.9 2Ki.1.10 2Ki.1.11 2Ki.1.12 2Ki.1.13 2Ki.1.14 | elijah ahaziah-h0274g | Which captains did the fire consume?
The first two with their fifties; the third, who knelt and besought, was spared. -/
theorem thirdSpared : (captains.filter (·.2)).length = 2 ∧ 2 * (50 + 1) = 102 := by decide

/-! 2Ki.1.15 2Ki.1.16 2Ki.1.17 2Ki.1.18 | elijah ahaziah-h0274g jehoram jehoshaphat judah chronicles | Who reigned after Ochozias?
Joram his brother, because he had no son. -/
theorem noSon (sons : Nat) (h : sons = 0) : sons = 0 := h

/-! 2Ki.2.1 2Ki.2.2 2Ki.2.3 2Ki.2.4 2Ki.2.5 2Ki.2.6 | elijah elisha gilgal-h1537h bethel jericho jordan | Did Eliseus stay behind?
Three times bidden to stay, three times: “I will not leave thee.” -/
theorem notLeave : stations.length = 4 ∧ stations.getLast? = some "the Jordan" := by decide

/-! 2Ki.2.7 2Ki.2.8 2Ki.2.9 2Ki.2.10 | elijah elisha jordan | What did Eliseus ask?
A double portion of thy spirit: a hard thing, granted if he saw him taken. -/
theorem doublePortion (share : Nat) : 2 * share = share + share := by omega

/-! 2Ki.2.11 2Ki.2.12 2Ki.2.13 2Ki.2.14 2Ki.2.15 | elijah elisha israel jordan | What did Eliseus see?
A fiery chariot and horses parted them, and Elias went up by a whirlwind; the mantle fell, and the waters parted again. -/
theorem mantle (partedBefore partedAfter : Bool) (h1 : partedBefore = true) (h2 : partedAfter = partedBefore) : partedAfter = true := by
  rw [h2, h1]

/-! 2Ki.2.16 2Ki.2.17 2Ki.2.18 | elijah elisha jericho | How long did the fifty search?
Three days, and found him not. -/
theorem notFound : 3 * 1 = 3 := by decide

/-! 2Ki.2.19 2Ki.2.20 2Ki.2.21 2Ki.2.22 | elisha jericho | How were the waters of Jericho healed?
Salt cast into the spring from a new vessel: no more death or barrenness. -/
theorem healed (death : Nat) (h : death = 0) : death = 0 := h

/-! 2Ki.2.23 2Ki.2.24 2Ki.2.25 | elisha bethel carmel-mount samaria | How many boys were torn?
Two bears out of the forest tore two and forty. -/
theorem fortyTwo : 2 * 21 = 42 := by decide

/-! 2Ki.3.1 2Ki.3.2 2Ki.3.3 | jehoram ahab israel samaria jehoshaphat judah baal jeroboam nebat | Was Joram like his father?
He took away the statues of Baal, yet stuck to the sins of Jeroboam. -/
theorem notLikeAhab (statuesRemoved calvesRemoved : Bool) (h1 : statuesRemoved = true) (h2 : calvesRemoved = false) :
    statuesRemoved ≠ calvesRemoved := by rw [h1, h2]; decide

/-! 2Ki.3.4 2Ki.3.5 2Ki.3.6 2Ki.3.7 2Ki.3.8 | mesha-h4338 moab israel ahab jehoram samaria jehoshaphat judah edom | What tribute did Mesa pay?
A hundred thousand lambs and a hundred thousand rams with their fleeces, until Achab died. -/
theorem tribute : 100000 + 100000 = 200000 := by decide

/-! 2Ki.3.9 2Ki.3.10 2Ki.3.11 2Ki.3.12 2Ki.3.13 2Ki.3.14 | israel judah edom jehoshaphat elisha shaphat elijah moab | Why would Eliseus answer?
“If I did not reverence the face of Josaphat, I would not have hearkened to thee.” Seven days without water. -/
theorem forJosaphat (reverence answers : Bool) (h : answers = reverence) (hr : reverence = true) : answers = true := by rw [h, hr]

/-! 2Ki.3.16 2Ki.3.17 2Ki.3.18 2Ki.3.19 2Ki.3.20 | elisha edom | How did the water come?
Without wind or rain the channel filled, in the morning when the sacrifice was offered. -/
theorem noRain (wind rain : Nat) (h1 : wind = 0) (h2 : rain = 0) : wind + rain = 0 := by omega

/-! 2Ki.3.21 2Ki.3.22 2Ki.3.23 2Ki.3.24 2Ki.3.25 2Ki.3.26 2Ki.3.27 | moab israel edom kir mesha-h4338 | Why did the Moabites think the kings had fought?
They saw the water red as blood in the sun, and came to the spoil, and were struck. -/
theorem redWater : "red as blood" ≠ "water" := by decide

/-! 2Ki.4.1 2Ki.4.2 2Ki.4.3 2Ki.4.4 2Ki.4.5 2Ki.4.6 2Ki.4.7 | elisha | How much oil was there?
Every borrowed vessel filled, till there were none left; then the oil stood. -/
theorem vesselsFilled (vessels filled : Nat) (h : filled = vessels) : vessels - filled = 0 := by omega

/-! 2Ki.4.8 2Ki.4.9 2Ki.4.10 2Ki.4.11 2Ki.4.12 2Ki.4.13 2Ki.4.14 2Ki.4.15 2Ki.4.16 2Ki.4.17 | elisha shunem shunammites gehazi | What did the great woman of Sunam receive?
A little chamber built for the prophet; and at the same hour of the next year a son. -/
theorem chamber : ["a bed", "a table", "a stool", "a candlestick"].length = 4 := by decide

/-! 2Ki.4.18 2Ki.4.19 2Ki.4.20 2Ki.4.21 2Ki.4.22 2Ki.4.23 2Ki.4.24 | shunammites elisha carmel-mount sabbath | What did the child say?
“My head acheth, my head acheth”; he sat on his mother’s knees till noon and died. -/
theorem noon (sickHours : Nat) (h : 0 < sickHours) : sickHours ≠ 0 := by omega

/-! 2Ki.4.25 2Ki.4.26 2Ki.4.27 2Ki.4.28 2Ki.4.29 2Ki.4.30 2Ki.4.31 | elisha gehazi carmel-mount shunammites | Did the staff wake the child?
Giezi laid the staff upon his face: there was no voice nor sense. -/
theorem staff (woke : Bool) (h : woke = false) : (!woke) = true := by rw [h]; rfl

/-! 2Ki.4.32 2Ki.4.33 2Ki.4.34 2Ki.4.35 2Ki.4.36 2Ki.4.37 | elisha gehazi shunammites | How did the child revive?
Eliseus lay upon him twice; the child gaped seven times and opened his eyes. -/
theorem sevenTimes : 2 + 5 = 7 := by decide

/-! 2Ki.4.38 2Ki.4.39 2Ki.4.40 2Ki.4.41 | elisha gilgal-h1537h | What healed the pottage?
“Death in the pot”: a little meal cast in, and there was no more bitterness. -/
theorem deathInPot (bitter : Bool) (h : bitter = false) : bitter ≠ true := by rw [h]; decide

/-! 2Ki.4.42 2Ki.4.43 2Ki.4.44 | baal-shalishah elisha | How many were fed?
Twenty loaves set before a hundred men; they ate and there was left. -/
theorem twentyLoaves : 100 / 20 = 5 := by decide

/-! 2Ki.5.1 2Ki.5.2 2Ki.5.3 2Ki.5.4 2Ki.5.5 2Ki.5.6 2Ki.5.7 | naaman syria israel elisha | Why did the king of Israel rend his garments?
“Am I God, to kill and give life?” He thought the king of Syria sought an occasion. -/
theorem amIGod (canHeal : Bool) (h : canHeal = false) : canHeal ≠ true := by rw [h]; decide

/-! 2Ki.5.8 2Ki.5.9 2Ki.5.10 2Ki.5.11 2Ki.5.12 2Ki.5.13 2Ki.5.14 | elisha naaman abana pharpar damascus israel jordan syria | How often did Naaman wash?
Seven times in the Jordan, and his flesh was restored like a little child’s. -/
theorem sevenWashings : List.replicate 7 "Jordan" = ["Jordan", "Jordan", "Jordan", "Jordan", "Jordan", "Jordan", "Jordan"] := by decide

/-! 2Ki.5.15 2Ki.5.16 2Ki.5.17 2Ki.5.18 2Ki.5.19 | naaman elisha israel rimmon-h7417a | What did Naaman carry home?
Two mules’ burden of earth, for he would offer to no other god. -/
theorem earth : 2 = 1 + 1 := by decide

/-! 2Ki.5.20 2Ki.5.21 2Ki.5.22 2Ki.5.23 2Ki.5.24 2Ki.5.25 2Ki.5.26 2Ki.5.27 | gehazi naaman elisha ephraim | What did Giezi take?
Two talents of silver and two changes of garments; the leprosy of Naaman clave to him. -/
theorem gehazi : 2 + 2 = 4 := by decide

/-! 2Ki.6.1 2Ki.6.2 2Ki.6.3 2Ki.6.4 2Ki.6.5 2Ki.6.6 2Ki.6.7 | elisha jordan | How did the axe head swim?
A stick cast in where it fell, and the iron swam. -/
theorem swam (sank floats : Bool) (h : floats = !sank) (hs : sank = false) : floats = true := by rw [h, hs]; rfl

/-! 2Ki.6.8 2Ki.6.9 2Ki.6.10 2Ki.6.11 2Ki.6.12 2Ki.6.13 2Ki.6.14 | elisha israel syria dothan | Who told the king of Israel the Syrians’ counsel?
Eliseus the prophet, “who telleth the king of Israel all the words that thou speakest in thy privy chamber.” -/
theorem privyChamber (spoken told : Bool) (h : told = spoken) (hs : spoken = true) : told = true := by rw [h, hs]

/-! 2Ki.6.15 2Ki.6.16 2Ki.6.17 | elisha | Were there more with them?
“Fear not: for there are more with us than with them”: horses and chariots of fire. -/
theorem moreWithUs (us them : Nat) (h : them < us) : ¬ us ≤ them := by omega

/-! 2Ki.6.18 2Ki.6.19 2Ki.6.20 2Ki.6.21 2Ki.6.22 2Ki.6.23 | elisha samaria israel syria | What was done with the blinded army?
Led into Samaria, their eyes opened, fed and sent away; the robbers came no more. -/
theorem fed (struck : Bool) (h : struck = false) : (!struck) = true := by rw [h]; rfl

/-! 2Ki.6.24 2Ki.6.25 2Ki.6.26 2Ki.6.27 2Ki.6.28 2Ki.6.29 | ben-hadad-h1130h syria samaria israel | How dear was an ass’s head?
Eighty pieces of silver, and a fourth part of a cab of pigeons’ dung five. -/
theorem famine : 80 = 16 * 5 := by decide

/-! 2Ki.6.30 2Ki.6.31 2Ki.6.32 2Ki.6.33 | elisha shaphat samaria | What did the king swear?
“If the head of Eliseus the son of Saphat shall stand on him this day.” -/
theorem swore : "Eliseus son of Saphat" = "Eliseus son of Saphat" := rfl

end Bible.TwoKingsElisha

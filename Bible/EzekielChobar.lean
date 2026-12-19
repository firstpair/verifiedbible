import Bible.Catalog

namespace Bible.EzekielChobar

/-! Ezk.1.1 Ezk.1.2 Ezk.1.3 | ezekiel buzi chebar chaldea jehoiachin | How does the opening date relate the river scene to Joachin’s captivity?
The fifth day of the fourth month is numbered by a thirtieth year and the fifth year of the captivity. The next sentence identifies Ezechiel son of Buzi beside Chobar in Chaldea. If both counts advance in equal years to the same point, their origins differ by twenty-five without identifying the first era. -/
theorem twoClocks (start : Nat)
    (exile : Talmud.Person → Nat)
    (priest : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (scene : priest Catalog.ezekiel Catalog.buzi Catalog.chebar Catalog.chaldea)
    (date : start + 30 = exile Catalog.jehoiachin + 5) :
    priest Catalog.ezekiel Catalog.buzi Catalog.chebar Catalog.chaldea ∧ exile Catalog.jehoiachin = start + 25 := by
  grind

/-! Ezk.1.4 Ezk.1.5 Ezk.1.6 Ezk.1.7 Ezk.1.8 Ezk.1.9 Ezk.1.10 Ezk.1.11 |  | How many wings are assigned to each use in the vision from the north?
Four creatures appear with four faces and wings apiece, straight feet and hands under the wings. Two wings per creature join and two cover. Counting wings by function gives eight of each. Counting their pairwise joins as well would count the same wings again. -/
theorem wings :
    let faces := ["man","lion","ox","eagle"]
  let uses := [2,2]
  4 * faces.length = 16 ∧ 4 * uses.sum = 16 ∧ uses.map (fun n => 4*n) = [8,8] := by
  decide

/-! Ezk.1.9 Ezk.1.10 Ezk.1.11 Ezk.1.12 Ezk.1.13 Ezk.1.14 |  | Does returning like lightning require the creature to have turned around?
The movement follows the spirit and is described both as straight without turning and as running and returning. A position can reverse its direction of change while the orientation recorded at each point stays fixed. -/
theorem straight :
    ∃ position facing : Nat → Nat, position 0 < position 1 ∧ position 2 = position 0 ∧ (∀ i, facing i = facing 0) := by
  exact ⟨fun i => i % 2,fun _ => 0,by decide,rfl,fun _ => rfl⟩

/-! Ezk.1.15 Ezk.1.16 Ezk.1.17 Ezk.1.18 Ezk.1.24 |  | What distinguishes the comparison to the sea from the comparison to many waters?
The sea supplies a visual likeness for the four wheels, while many waters describes the noise of wings. A single water heading can cover both without identifying the organs observed or the sense in which the comparison holds. -/
theorem twoSenses :
    let wheels := ("wheels","sight","water")
  let wings := ("wings","hearing","water")
  wheels.2.2 = wings.2.2 ∧ wheels.2.1 ≠ wings.2.1 ∧ wheels.1 ≠ wings.1 := by
  decide

/-! Ezk.1.19 Ezk.1.20 Ezk.1.21 |  | Under what assumption do the two descriptions of stopping and going establish synchrony?
The wheels go when the creatures go and stop when they stop. Treating standing as the complement of moving, those two implications give agreement at every instant. Rising together supplies a further relation even when motion is classified separately. -/
theorem motion (go roll rise lift : Nat → Prop)
    (travel : ∀ t, go t → roll t)
    (stand : ∀ t, ¬ go t → ¬ roll t)
    (up : ∀ t, rise t → lift t) : ∀ t, (go t ↔ roll t) ∧ (rise t → lift t) := by
  grind

/-! Ezk.1.22 Ezk.1.23 Ezk.1.24 Ezk.1.25 |  | Why can hearing a voice from above be distinguished from the noise made in motion?
Under the crystal-like firmament the wings are extended. They are lowered when the creatures stand, and the voice from above prompts standing. At any instant of that voice both effects follow even if the sound of motion has stopped. -/
theorem lowered (voice stand lowered : Nat → Prop)
    (stop : ∀ t, voice t → stand t)
    (fold : ∀ t, stand t → lowered t) : ∀ t, voice t → stand t ∧ lowered t := by
  grind

/-! Ezk.1.22 Ezk.1.26 Ezk.1.27 Ezk.1.28 |  | What relative height does the throne have in the account ending with the rainbow?
The firmament is above the creatures’ heads, the throne above the firmament, and the human likeness upon the throne is surrounded by brightness compared with a rainbow on a rainy day. These vertical comparisons give order without specifying a distance in cubits. -/
theorem rainbow (heads sky throne figure : Nat)
    (above : heads < sky ∧ sky < throne ∧ throne ≤ figure) :
    heads + 2 ≤ figure ∧ sky < figure := by
  omega

/-! Ezk.2.1 Ezk.2.2 Ezk.2.3 Ezk.2.4 Ezk.2.5 | israel | Can a resistant audience prevent the announcement that a prophet was present?
The speaker falls, is set on his feet and sent to the children of Israel. Hearing and refraining are both contemplated. If either response leaves recognition of a prophet, no advance knowledge of the response is needed. -/
theorem commission (hears knows : Talmud.Person → Prop)
    (accept : hears Catalog.israel → knows Catalog.israel)
    (refuse : ¬ hears Catalog.israel → knows Catalog.israel) : knows Catalog.israel := by
  grind

/-! Ezk.2.6 Ezk.2.7 Ezk.2.8 Ezk.2.9 Ezk.3.1 Ezk.3.2 Ezk.3.3 | israel | What does eating the whole roll require beyond taking its outward face?
The warning against rebellion becomes an order to eat the book before speech to Israel. Lamentation and woe are among its contents and its taste is sweet. Since both sides are written, the entire contents cannot equal the writing on the outside alone when there is text inside. -/
theorem twoSides (inside outside : List String)
    (sent : Talmud.Person → Prop)
    (journey : sent Catalog.israel)
    (writing : 0 < inside.length) :
    sent Catalog.israel ∧ (inside ++ outside).length > outside.length := by
  refine ⟨journey,?_⟩
  rw [List.length_append]
  omega

/-! Ezk.3.4 Ezk.3.5 Ezk.3.6 Ezk.3.7 Ezk.3.8 Ezk.3.9 | israel | Is intelligibility sufficient for a hearing?
The prophet goes to the house of Israel with familiar speech. The anticipated refusal is attributed to a hard heart, and the answer strengthens the prophet’s face. The familiar-language case itself refutes a universal inference to acceptance. -/
theorem language (understands accepts : Talmud.Person → Prop)
    (speech : understands Catalog.israel)
    (refusal : ¬ accepts Catalog.israel) : ¬ ∀ p, understands p → accepts p := by
  grind

/-! Ezk.3.10 Ezk.3.11 Ezk.3.12 Ezk.3.13 Ezk.3.14 Ezk.3.15 Ezk.3.16 | tel-abib chebar | Which seven days intervene before the next word at Chobar?
The prophet must hear and carry all the words to the captives. After the noise of wings and wheels he sits among them by Chobar at the place indexed as Tel Abib. Counting from arrival to the next word leaves exactly seven days in the interval. -/
theorem sevenDays (arrival : Catalog.Entry → Catalog.Entry → Nat)
    (word : Nat)
    (waited : word = arrival Catalog.«tel-abib» Catalog.chebar + 7) :
    word - arrival Catalog.«tel-abib» Catalog.chebar = 7 ∧ ∀ n, n < 7 → arrival Catalog.«tel-abib» Catalog.chebar + n < word := by
  constructor
  · omega
  · intro n h
    omega

/-! Ezk.3.17 Ezk.3.18 Ezk.3.19 | israel | Can the outcome for an unrepentant hearer decide whether the watchman did his duty?
The watchman for Israel hears a word and owes a warning. With the wicked person’s persistence fixed, both silence and warning lead to that person’s death. They have opposite consequences for the watchman. Here liability means being charged with that blood. -/
theorem watchman (warned charged : Talmud.Person → Prop)
    (dies : Prop)
    (silent : ¬ warned Catalog.israel → dies ∧ charged Catalog.israel)
    (spoken : warned Catalog.israel → dies ∧ ¬ charged Catalog.israel) :
    dies ∧ (charged Catalog.israel ↔ ¬ warned Catalog.israel) := by
  grind

/-! Ezk.3.20 Ezk.3.21 |  | Do the two cases of the formerly just man decide a warning followed by disobedience?
The examples pair failure to warn with a turn to sin and effective warning with abstention. These two implications alone leave open what happens to the warned person who sins. A model of each outcome for that additional case demonstrates the limit. -/
theorem twoCases :
    ∀ life : Prop, ∃ warn sin : Prop, (¬ warn ∧ sin → ¬ life) ∧ (warn ∧ ¬ sin → life) ∧ warn ∧ sin := by
  intro life
  exact ⟨True,True,by simp⟩

/-! Ezk.3.22 Ezk.3.23 Ezk.3.24 Ezk.3.25 Ezk.3.26 Ezk.3.27 | chebar | Does the confinement after the vision in the plain entail permanent silence?
The glory in the plain recalls Chobar. The spirit sets the prophet upright and directs him into the house, where bands and a mute tongue are described. A later divine word opens his mouth. If that occasion comes, permanent inability to speak is excluded even inside the house. -/
theorem bound (appearance : Catalog.Entry → String)
    (plain : String)
    (vision : plain = appearance Catalog.chebar)
    (word speaks : Nat → Prop)
    (command : ∀ t, word t → speaks t)
    (occasion : ∃ t, word t) : appearance Catalog.chebar = plain ∧ ¬ ∀ t, ¬ speaks t := by
  grind

/-! Ezk.4.1 Ezk.4.2 Ezk.4.3 Ezk.4.7 Ezk.4.8 | israel jerusalem | Which relations in the sign are preserved if the tile is turned?
A drawn Jerusalem is besieged with camp and rams. The iron pan separates the prophet facing it from the city, as a sign to Israel. Reversing the order of observation preserves betweenness. The bands still forbid a change of side before the appointed days. -/
theorem tile (city : Catalog.Entry → Nat)
    (observer pan : Nat)
    (sign : Talmud.Person → Prop)
    (given : sign Catalog.israel)
    (between : observer < pan ∧ pan < city Catalog.jerusalem) :
    sign Catalog.israel ∧ city Catalog.jerusalem > pan ∧ pan > observer ∧ city Catalog.jerusalem ≠ observer := by
  grind

/-! Ezk.4.4 Ezk.4.5 Ezk.4.6 Ezk.4.7 Ezk.4.8 | israel judah jerusalem | When is the right side complete if it follows all the days on the left?
The left side bears Israel’s years at a day apiece. Juda follows for forty days. Starting the second interval at the completion of the first gives 430 days facing Jerusalem, with no overlap at the change of side. -/
theorem sideDays (days : Talmud.Person → Nat)
    (finish : Catalog.Entry → Nat)
    (left : days Catalog.israel = 390)
    (right : days Catalog.judah = 40)
    (sequenceDays : finish Catalog.jerusalem = days Catalog.israel + days Catalog.judah) :
    finish Catalog.jerusalem = 430 ∧ finish Catalog.jerusalem - days Catalog.israel = 40 := by
  grind

/-! Ezk.4.9 Ezk.4.10 Ezk.4.11 |  | How much food and water does the specified bread period require?
Six ingredients share one vessel for 390 days. Twenty staters and one sixth of a hin per day give a total of 7,800 staters and 65 hin. The additional forty days on the other side are outside this explicit ration interval. -/
theorem ration (days : Nat)
    (bread : days = 390) : days * 20 = 7800 ∧ days / 6 = 65 ∧ days % 6 = 0 := by
  omega

/-! Ezk.4.12 Ezk.4.13 Ezk.4.14 Ezk.4.15 | israel gentile | Which part of the sign changes after the prophet’s objection about defilement?
The reading associates the bread with Israel’s eating among the Gentiles. Permission to use cattle dung substitutes a fuel for human dung. Retaining the audience and location of the sign while changing this field gives a different instruction with the same referent. -/
theorem fuel :
    let first := ((Catalog.israel,Catalog.gentile),"human")
  let second := ((Catalog.israel,Catalog.gentile),"cattle")
  first.1 = second.1 ∧ first ≠ second := by
  simp

/-! Ezk.4.16 Ezk.4.17 | jerusalem | What distinguishes eating and drinking by measure from exhaustion of both supplies?
In Jerusalem weighed bread and measured water are consumed in distress. When supply relative to daily use differs, the first day without sufficient food need not be the first day without water. Loss of both is sufficient for the final combined scarcity. -/
theorem shortage (bread water : Catalog.Entry → Nat → Nat)
    (dry hungry : Nat)
    (noBread : ∀ d, hungry ≤ d → bread Catalog.jerusalem d = 0)
    (noWater : ∀ d, dry ≤ d → water Catalog.jerusalem d = 0) :
    ∀ d, max hungry dry ≤ d → bread Catalog.jerusalem d + water Catalog.jerusalem d = 0 := by
  intro d h
  rw [noBread d (by omega),noWater d (by omega)]

/-! Ezk.5.1 Ezk.5.2 Ezk.5.3 Ezk.5.4 | israel | Does putting hair in the cloak guarantee that all of it escapes the fire?
After the weighing and division, a small number is bound in the skirt. Some of these too go into the fire, which spreads to the house of Israel. A nonempty second removal strictly reduces the number remaining in the garment. -/
theorem cloak (kept removed : Nat)
    (fire : Talmud.Person → Prop)
    (spread : fire Catalog.israel)
    (second : 0 < removed ∧ removed ≤ kept) : fire Catalog.israel ∧ kept - removed < kept := by
  grind

/-! Ezk.5.5 Ezk.5.6 Ezk.5.7 Ezk.5.8 Ezk.5.9 | jerusalem gentile | How does the city’s position return in the sentence against it?
Jerusalem is placed among the nations, surpasses its neighbours in disobedience, and is judged in their sight. Taking the Gentiles collectively as a neighbouring group, the claim that the city fares no worse than any neighbour cannot hold. -/
theorem among (neighbour : Catalog.Entry → Catalog.Entry → Prop)
    (wrong : Catalog.Entry → Nat)
    (near : neighbour Catalog.jerusalem Catalog.gentile)
    (excess : ∀ x, neighbour Catalog.jerusalem x → wrong x < wrong Catalog.jerusalem) :
    ¬ ∀ x, neighbour Catalog.jerusalem x → wrong Catalog.jerusalem ≤ wrong x := by
  grind

/-! Ezk.5.1 Ezk.5.2 Ezk.5.10 Ezk.5.11 Ezk.5.12 Ezk.5.13 |  | Why does the pursuing sword introduce no fourth share of the population?
At the crisis of the siege the three lots of hair are interpreted as death within the city, death by the sword around it, and scattering. A sword also follows the scattered. Adding those pursued as a fresh share would count them twice. -/
theorem thirds (within around scattered followed : Nat)
    (thirds : within = around ∧ around = scattered)
    (pursuit : followed = scattered)
    (remnant : 0 < scattered) :
    within + around + scattered = 3 * scattered ∧ within + around + scattered + followed > 3 * scattered := by
  omega

/-! Ezk.5.14 Ezk.5.15 Ezk.5.16 Ezk.5.17 |  | Does calling famine an arrow make all the listed calamities distinct additional events?
Famine is first pictured as grievous arrows breaking the staff of bread. It is then named alongside beasts, pestilence, blood and sword. Treating the image as another mention of famine leaves five named kinds even as the city becomes a spectacle. -/
theorem arrows :
    let losses := ["famine","beasts","pestilence","blood","sword"]
  ("famine" :: losses).length = 6 ∧ ("famine" :: losses).eraseDups = losses ∧ losses.length = 5 := by
  decide

/-! Ezk.6.1 Ezk.6.2 Ezk.6.3 Ezk.6.4 Ezk.6.5 Ezk.6.6 Ezk.6.7 | israel | What follows for an altar located in a dwelling place covered by the oracle?
The word to Israel’s mountains, hills, rocks and valleys places the slain before idols and bones around altars. The subsequent judgement extends to the high places throughout the settlements. Any altar in one of those places therefore lacks an exemption merely by being within a town. -/
theorem altars (settlement altar broken : Talmud.Person → Nat → Prop)
    (towns : ∀ p, settlement Catalog.israel p → altar Catalog.israel p → broken Catalog.israel p) :
    ¬ ∃ p, settlement Catalog.israel p ∧ altar Catalog.israel p ∧ ¬ broken Catalog.israel p := by
  grind

/-! Ezk.6.8 Ezk.6.9 Ezk.6.10 |  | Who can remember the warning after dispersal?
Some escape the sword in the countries of exile. The promise that the survivors remember and recognize the fulfilment has a nonempty subject. The conclusion needs both the existence of survivors and the description of their response. -/
theorem remember (survives remembers knows : Nat → Prop)
    (remnant : ∃ p, survives p)
    (exile : ∀ p, survives p → remembers p ∧ knows p) :
    ∃ p, survives p ∧ remembers p ∧ knows p := by
  grind

/-! Ezk.6.11 Ezk.6.12 Ezk.6.13 Ezk.6.14 | israel riblah | Can greater distance by itself remove the named dangers?
The gestures of lament over Israel introduce three cases. Distance is paired with pestilence, nearness with the sword, and siege with famine. The desolation extends from Deblatha. Covering the three cases suffices to exclude safety without assuming their locations are mutually exclusive. -/
theorem distance (far near besieged plague sword famine : Prop)
    (land : Talmud.Person → Catalog.Entry → Prop)
    (extent : land Catalog.israel Catalog.riblah)
    (casesOfPlace : far ∨ near ∨ besieged)
    (a : far → plague)
    (b : near → sword)
    (c : besieged → famine) :
    land Catalog.israel Catalog.riblah ∧ ¬ (¬ plague ∧ ¬ sword ∧ ¬ famine) := by
  grind

/-! Ezk.7.1 Ezk.7.2 Ezk.7.3 Ezk.7.4 Ezk.7.5 Ezk.7.6 | israel | How many of the land’s four quarters remain outside the announced end?
The word to Israel extends to four quarters, announces judgement according to ways, and repeats that the end has come. Giving each quarter a distinct index ensures the conclusion ranges over every one, even though the warning itself is repeated. -/
theorem fourCorners (reached : Talmud.Person → Fin 4 → Prop)
    (quarters : reached Catalog.israel 0 ∧ reached Catalog.israel 1 ∧ reached Catalog.israel 2 ∧ reached Catalog.israel 3) :
    ∀ i, reached Catalog.israel i := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  grind

/-! Ezk.7.3 Ezk.7.4 Ezk.7.7 Ezk.7.8 Ezk.7.9 Ezk.7.10 Ezk.7.11 |  | Does the renewed language of judgement require a second day of judgement?
Threat and lack of pity recur as destruction draws near. The rod blossoms and pride buds. Both declarations can point to one day shortly after the two announcements. The order of the announcements does not force different days for their fulfilment. -/
theorem day :
    ∃ first second day₁ day₂ : Nat, first < second ∧ second < day₂ ∧ first < day₁ ∧ day₁ = day₂ := by
  exact ⟨0,1,2,2,by decide⟩

/-! Ezk.7.12 Ezk.7.13 Ezk.7.14 |  | Which two ordinary expectations fail on the day of wrath?
Buyer and seller lose their usual grounds for joy or grief. Even survival does not recover a sale. The trumpet is blown and preparations made without anyone going out. These are counterexamples to both survival implying recovery and readiness implying action. -/
theorem ready (alive recovery ready battle : Prop)
    (sale : alive ∧ ¬ recovery)
    (trumpet : ready ∧ ¬ battle) : ¬ (alive → recovery) ∧ ¬ (ready → battle) := by
  grind

/-! Ezk.7.15 Ezk.7.16 Ezk.7.17 Ezk.7.18 |  | What does escape leave unresolved for fugitives in the mountains?
Sword outside and famine and pestilence inside frame the escape into the mountains. Mourning like doves, feeble hands, knees running with water, haircloth and shame remain in the account. A fugitive who survives and mourns defeats any inference from survival to freedom from grief. -/
theorem flight (fled lives mourns : Nat → Prop)
    (escape : ∃ p, fled p)
    (hills : ∀ p, fled p → lives p ∧ mourns p) : ¬ ∀ p, lives p → ¬ mourns p := by
  grind

/-! Ezk.7.19 Ezk.7.20 Ezk.7.21 Ezk.7.22 |  | Can metal that becomes spoil still have failed to feed or deliver its owners?
Silver and gold are discarded as useless for deliverance or satiety. Ornaments turned to idolatry pass into other hands, and the secret place is profaned. An item can be valued as spoil without either of the two benefits to its former owners. -/
theorem silver (spoil feeds rescues : Nat → Prop)
    (taken : ∃ x, spoil x ∧ ¬ feeds x ∧ ¬ rescues x) : ¬ ∀ x, spoil x → feeds x ∨ rescues x := by
  grind

/-! Ezk.7.23 Ezk.7.24 Ezk.7.25 Ezk.7.26 Ezk.7.27 |  | Which two sources of direction fail outright as trouble follows trouble?
After bloodshed, dispossession and the failed search for peace, a prophetic vision is sought, law perishes from the priest and counsel from elders. The king and prince mourn. The fact of seeking vision by itself supplies no positive answer. Losing law and counsel rules out receiving all three. -/
theorem counsel (vision law counsel : Prop)
    (priest : ¬ law)
    (elders : ¬ counsel) : ¬ (vision ∧ law ∧ counsel) ∧ ((vision ∨ law ∨ counsel) ↔ vision) := by
  grind

end Bible.EzekielChobar

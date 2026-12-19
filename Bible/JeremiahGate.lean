import Bible.Catalog

namespace Bible.JeremiahGate

/-! Jer.6.1 Jer.6.2 Jer.6.3 | benjamin jerusalem tekoa beth-haccherem | Can one recover the duties of the sons of Benjamin from a list of three places alone?
The people are addressed in Jerusalem. The trumpet belongs in Thecua and the standard over Bethacarem as the camps close around Sion. Swapping those two orders would keep the actors and the city while changing the dispatch. -/
theorem signals :
    let dispatch := fun horn flag : Catalog.Entry => (Catalog.benjamin, Catalog.jerusalem, horn, flag)
  dispatch Catalog.tekoa Catalog.«beth-haccherem» ≠ dispatch Catalog.«beth-haccherem» Catalog.tekoa := by
  decide

/-! Jer.6.4 Jer.6.5 Jer.6.6 Jer.6.7 Jer.6.8 | jerusalem | Why does a delayed assault give the city no guarantee of quiet?
The attackers miss midday but propose the night. As cold water is kept in a cistern so violence persists in Jerusalem. An interval beginning in daylight and lasting through nightfall contains both proposed times. -/
theorem coldWater (noon night : Nat)
    (order : noon < night)
    (violence : Catalog.Entry → Nat → Prop)
    (continual : ∀ n, noon ≤ n → n ≤ night → violence Catalog.jerusalem n) :
    violence Catalog.jerusalem noon ∧ violence Catalog.jerusalem night := by
  exact ⟨continual noon (Nat.le_refl _) (Nat.le_of_lt order),continual night (Nat.le_of_lt order) (Nat.le_refl _)⟩

/-! Jer.6.9 Jer.6.10 Jer.6.11 Jer.6.12 | israel | What is implied by reaching again into the vine for the remnant of Israel?
A second pass like a gatherer’s takes what the earlier pass left. As the warning goes unreceived, dispossession reaches houses and fields. Counting removals from the remainder prevents counting any part twice. -/
theorem glean (stock : Talmud.Person → Nat)
    (first next rest : Nat)
    (vintage : first + rest = stock Catalog.israel)
    (gleaning : next ≤ rest) :
    first + next ≤ stock Catalog.israel ∧ stock Catalog.israel - first - next = rest - next := by
  omega

/-! Jer.6.13 Jer.6.14 Jer.6.15 |  | Can repetition of the word peace certify a cure?
Deceit is charged across ranks. The superficial treatment leaves a breach while the word is spoken twice. The failed pair also disproves a rule accepting any positive count of such declarations. -/
theorem breach (sayings : Nat)
    (peace : Prop)
    (twice : sayings = 2)
    (breach : ¬ peace) : ¬ (0 < sayings → peace) ∧ ¬ (sayings ≥ 2 → peace) := by
  grind

/-! Jer.6.16 Jer.6.17 Jer.6.18 Jer.6.19 |  | Which two refusals precede the appeal for witnesses?
The offered path to rest requires walking. The watchmen’s trumpet requires listening. Neither offer alone licenses the inference that those who refused could have neither benefit by any means. -/
theorem paths :
    ∃ walk listen rest warned : Prop, (walk → rest) ∧ (listen → warned) ∧ ¬ walk ∧ ¬ listen ∧ rest ∧ warned := by
  exact ⟨False,False,True,True,False.elim,False.elim,id,id,trivial,trivial⟩

/-! Jer.6.20 Jer.6.21 | sheba | Does the distance a gift travelled count toward acceptance?
Incense from Saba and costly cane are presented, yet the sacrifices give no pleasure and stumbling awaits whole households. A rejected imported gift is a counterexample even if the rule is restricted to gifts actually presented. -/
theorem incense (brought accepted : Catalog.Entry → Prop)
    (offered : brought Catalog.sheba)
    (refused : ¬ accepted Catalog.sheba) : ¬ ∀ source, brought source → accepted source := by
  grind

/-! Jer.6.22 Jer.6.23 Jer.6.24 Jer.6.25 Jer.6.26 | jerusalem | What is maritime about the warning to Sion?
The comparison to the sea attaches to the sound of a mounted force. Fields and highways are the danger zones. A sea-like roar and a land approach admit a reading in which no vessel participates. -/
theorem roar (approach : Catalog.Entry → Prop)
    (mounted roar ships : Prop)
    (shock : approach Catalog.jerusalem ∧ mounted ∧ roar) :
    ¬ ships → ¬ (∀ c, approach c ∧ roar → ships) ∧ mounted := by
  grind

/-! Jer.6.27 Jer.6.28 Jer.6.29 Jer.6.30 |  | Why can complete consumption of the lead still count as failed refining?
The assayer tests conduct. The bellows fail and lead is exhausted, but the wicked remain. With successful separation defined to require removal of the latter, zero lead cannot certify a pass. -/
theorem refiner (lead impurity : Nat)
    (passes : Prop)
    (spent : lead = 0)
    (left : 0 < impurity)
    (test : passes → impurity = 0) : lead = 0 ∧ ¬ passes := by
  grind

/-! Jer.7.1 Jer.7.2 Jer.7.3 Jer.7.4 Jer.7.5 Jer.7.6 Jer.7.7 | jeremiah judah israel | What would be enough to satisfy the conditional promise spoken at the gate?
Jeremias addresses the worshippers of Juda in the name of the God of Israel. The required conduct includes judgment between neighbours, protection of the vulnerable and abstaining from bloodshed and other gods. A repeated temple title supplies none of these premises. -/
theorem entry (addresses : Talmud.Person → Talmud.Person → Prop)
    (dwells : Talmud.Person → Prop)
    (justice shelter clean loyal : Prop)
    (gate : addresses Catalog.jeremiah Catalog.judah)
    (terms : justice ∧ shelter ∧ clean ∧ loyal → dwells Catalog.israel) :
    addresses Catalog.jeremiah Catalog.judah ∧ (¬ dwells Catalog.israel → ¬ justice ∨ ¬ shelter ∨ ¬ clean ∨ ¬ loyal) := by
  grind

/-! Jer.7.8 Jer.7.9 Jer.7.10 Jer.7.11 |  | How could a refuge become a den of robbers?
Standing in the house follows the offences and is claimed as permission to go on. A visit between two offences refutes a claim that every visit permanently ends the practice. -/
theorem den (before visit later : Nat)
    (offence : Nat → Prop)
    (order : before < visit ∧ visit < later)
    (acts : offence before ∧ offence later) :
    offence before ∧ ¬ (∀ n, visit < n → ¬ offence n) := by
  grind

/-! Jer.7.12 Jer.7.13 Jer.7.14 Jer.7.15 Jer.7.16 | shiloh ephraim israel | What inference about the house fails at Silo?
The earlier place bore the name and suffered judgment for Israel’s conduct. The preacher pairs this with the expulsion of Ephraim. The two precedents concern place and people respectively. -/
theorem precedent (bore spared : Catalog.Entry → Prop)
    (cast : Talmud.Person → Prop)
    (house : bore Catalog.shiloh ∧ ¬ spared Catalog.shiloh)
    (people : cast Catalog.ephraim)
    (lineage : Talmud.Person → Talmud.Person → Prop)
    (seed : lineage Catalog.israel Catalog.ephraim) :
    (∃ p, lineage Catalog.israel p ∧ cast p) ∧ ¬ (∀ s, bore s → spared s) := by
  grind

/-! Jer.7.17 Jer.7.18 Jer.7.19 Jer.7.20 | judah jerusalem | Where does the sequence of household tasks break if the children stop gathering wood?
In the towns of Juda and streets of Jerusalem children gather, fathers kindle and women knead. For the described offering, taking away the fuel gathering blocks the fire and hence the finished cake, even if dough is ready. -/
theorem household (scene : Talmud.Person → Catalog.Entry → Prop)
    (wood fire dough cake : Prop)
    (street : scene Catalog.judah Catalog.jerusalem)
    (fuel : fire → wood)
    (baking : cake → dough ∧ fire) :
    scene Catalog.judah Catalog.jerusalem ∧ (dough ∧ ¬ wood → ¬ cake) := by
  grind

/-! Jer.7.21 Jer.7.22 Jer.7.23 Jer.7.24 Jer.7.25 Jer.7.26 | egypt israel | Why does multiplying offerings leave the failure of the exodus generation uncorrected?
The address to Israel contrasts sacrifice with hearing the voice on coming out of Egypt. Continued sending of prophets and continued refusal distinguish the availability of instruction from compliance. -/
theorem voice (sentSince : Catalog.Entry → Nat → Prop)
    (heeds : Talmud.Person → Nat → Prop)
    (day : Nat)
    (message : sentSince Catalog.egypt day)
    (refusal : ¬ heeds Catalog.israel day) :
    ¬ ∀ n, sentSince Catalog.egypt n → heeds Catalog.israel n := by
  grind

/-! Jer.7.27 Jer.7.28 Jer.7.29 Jer.7.30 Jer.7.31 | judah topheth | Can the absence of an answer cancel the instruction to speak?
The prophet is commissioned despite foreknowledge of silence. In the same charge the acts of Juda at Topeth are explicitly disclaimed as commands. Speech ordered but unanswered and an uncommanded act can coexist. -/
theorem commission (command speak reply : Prop)
    (done ordered : Talmud.Person → Catalog.Entry → Prop)
    (charge : command ∧ ¬ reply)
    (faithful : command → speak)
    (wrong : done Catalog.judah Catalog.topheth ∧ ¬ ordered Catalog.judah Catalog.topheth) :
    speak ∧ ¬ reply ∧ ¬ (∀ x y, done x y → ordered x y) := by
  grind

/-! Jer.7.32 Jer.7.33 Jer.7.34 | topheth judah jerusalem | Which limit explains the change of name of the valley?
Burial proceeds at Topeth until no place is left. The exposed dead and silence of wedding voices in Juda and Jerusalem complete the picture. Demand greater than the number of plots forces a positive remainder. -/
theorem burial (plots : Catalog.Entry → Nat)
    (dead buried : Nat)
    (silent : String → Prop)
    (limit : buried ≤ plots Catalog.topheth)
    (crowd : plots Catalog.topheth < dead)
    (grief : silent Catalog.judah.slug ∧ silent Catalog.jerusalem.slug) :
    0 < dead - buried ∧ silent Catalog.judah.slug ∧ silent Catalog.jerusalem.slug := by
  grind

/-! Jer.8.1 Jer.8.2 Jer.8.3 | judah jerusalem | Whose bones does the sentence put between priests and inhabitants?
The graves of Juda’s kings and of four more groups are opened, the bones exposed to the hosts they served. Restoring the prophets to the list makes five classes. Its ordering can be checked without identifying every member of one class with an inhabitant of Jerusalem. -/
theorem bones :
    let groups := ["kings of " ++ Catalog.judah.slug,"princes","priests","prophets","inhabitants of " ++ Catalog.jerusalem.slug]
  groups.length = 5 ∧ groups[3]? = some "prophets" ∧ groups[4]? = some ("inhabitants of " ++ Catalog.jerusalem.slug) := by
  exact ⟨rfl,rfl,rfl⟩

/-! Jer.8.4 Jer.8.5 Jer.8.6 Jer.8.7 | jerusalem | What exception to the usual expectation of turning back is heard in Jerusalem?
The observer listens for repentance and hears no one ask what he has done. Birds keep their appointed times. A single continuing deviation in the city defeats an absolute reading of the opening questions about getting up and turning. -/
theorem turning (strays returns : Catalog.Entry → Prop)
    (refusal : strays Catalog.jerusalem ∧ ¬ returns Catalog.jerusalem) :
    ¬ (∀ c, strays c → returns c) := by
  grind

/-! Jer.8.8 Jer.8.9 Jer.8.10 Jer.8.11 Jer.8.12 Jer.6.13 Jer.6.14 Jer.6.15 |  | Do the two reports of peace supply independent evidence of a cure?
Both accounts move from gain and deceit to a light treatment of the wound. They repeat the finding that peace is absent. Repeating a proposition in the evidence cannot strengthen it into a different claim. -/
theorem twice (report peace : Prop) : ((report ∧ ¬ peace) ∧ (report ∧ ¬ peace)) ↔ report ∧ ¬ peace := by
  grind

/-! Jer.8.13 Jer.8.14 Jer.8.15 Jer.8.16 Jer.8.17 | dan | What does entering the fortified city fail to provide?
The vintage has failed, the defenders drink bitter water and look for healing, and the horse is heard from Dan. Even this response to the alarm leaves fear in place. It defeats the proposed guarantee of security by assembly. -/
theorem bitter (noise : Catalog.Entry → Prop)
    (inside gall afraid : Prop)
    (sign : noise Catalog.dan)
    (condition : inside ∧ gall ∧ afraid) : gall ∧ ¬ (noise Catalog.dan ∧ inside → ¬ afraid) := by
  grind

/-! Jer.8.18 Jer.8.19 Jer.8.20 Jer.8.21 Jer.8.22 | gilead jerusalem | Does the open wound settle whether there is balm or a physician in Galaad?
A cry from afar questions the condition of Sion. Summer ends without rescue. If recovery requires both remedies and their effective use, failure to recover in Jerusalem by itself need not exclude either resource in Galaad. -/
theorem balm :
    ∃ balm healer cured : Catalog.Entry → Prop, balm Catalog.gilead ∧ healer Catalog.gilead ∧ ¬ cured Catalog.jerusalem ∧ (cured Catalog.jerusalem → balm Catalog.gilead ∧ healer Catalog.gilead) := by
  exact ⟨fun _ => True,fun _ => True,fun _ => False,trivial,trivial,id,False.elim⟩

/-! Jer.9.1 Jer.9.2 Jer.9.3 |  | Are the two wishes for a fountain of tears and a lodging in the desert incompatible?
The speaker would weep for the slain day and night and withdraw from companions given to deceit. Distance from their company need not limit the hours of lament. -/
theorem tears :
    ∃ mourns : Nat → Prop, ∃ present : Nat → Prop, (∀ t, mourns t) ∧ (∃ t, ¬ present t) ∧ mourns 0 ∧ mourns 1 := by
  exact ⟨fun _ => True,fun _ => False,fun _ => trivial,⟨0,id⟩,trivial,trivial⟩

/-! Jer.9.4 Jer.9.5 Jer.9.6 Jer.9.7 Jer.9.8 Jer.9.9 |  | How does the tongue compared to an arrow defeat a test for trust?
Brother deceives brother. A greeting of peace and a concealed ambush may have the same source and target. Recording the direction of both actions makes the failure of the test explicit. -/
theorem arrow (greets ambush : Nat → Nat → Prop)
    (a b : Nat)
    (mouth : greets a b)
    (heart : ambush a b) : ¬ (∀ x y, greets x y → ¬ ambush x y) := by
  grind

/-! Jer.9.10 Jer.9.11 Jer.9.12 Jer.9.13 Jer.9.14 | judah jerusalem | How far does the question about the deserted land reach?
Loss of pasture and birds leads to the heaps of Jerusalem and empty cities of Juda. If the wise man’s question includes every such city, an answer about one heap alone cannot exhaust the scope when a second town exists. -/
theorem waste (city : Talmud.Person → Catalog.Entry → Prop)
    (empty : Catalog.Entry → Prop)
    (ruin : ∀ x, city Catalog.judah x → empty x) :
     (∃ x, city Catalog.judah x ∧ x ≠ Catalog.jerusalem) → ∃ x, empty x ∧ x ≠ Catalog.jerusalem := by
  grind

/-! Jer.9.13 Jer.9.14 Jer.9.15 Jer.9.16 | israel | Whose teaching explains the bitter drink?
The answer contrasts forsaking the law with following what the fathers taught. In the stated judgment bitter food and water precede dispersion. If the latter occurs, the loss of the common dwelling can be dated after the drink without dating the initial disobedience exactly. -/
theorem teachers (left drink exile : Talmud.Person → Nat)
    (reason : left Catalog.israel < drink Catalog.israel)
    (thenExile : drink Catalog.israel < exile Catalog.israel) :
    left Catalog.israel + 2 ≤ exile Catalog.israel := by
  omega

/-! Jer.9.17 Jer.9.18 Jer.9.19 Jer.9.20 | israel jerusalem | Why must a register of mourning include both pupils and neighbours?
Skilled women are summoned at the word of the God of Israel. The lament heard in Sion is to be taught both to daughters and from woman to neighbour. If any teacher can pass on the lesson, two successive transmissions suffice for the second recipient. -/
theorem lament (teaches : Nat → Nat → Prop)
    (knows : Talmud.Person → Catalog.Entry → Nat → Prop)
    (a b c : Nat)
    (passes : ∀ i j, knows Catalog.israel Catalog.jerusalem i → teaches i j → knows Catalog.israel Catalog.jerusalem j) :
    knows Catalog.israel Catalog.jerusalem a ∧ teaches a b ∧ teaches b c → knows Catalog.israel Catalog.jerusalem c := by
  grind

/-! Jer.9.21 Jer.9.22 |  | Which stage of harvest is missing from the simile of the fallen?
Death reaches inside the houses and into public places. Those fallen are like sheaves behind the reaper with nobody to gather them. A complete cutting followed by zero collection leaves the entire cut quantity in place. -/
theorem sheaves (cut gathered : Nat)
    (noneLeftToGather : gathered = 0) : cut - gathered = cut := by
  omega

/-! Jer.9.23 Jer.9.24 |  | What is excluded when the grounds of boasting are restricted?
Wisdom, might and wealth are set aside as grounds in themselves. The admissible claim concerns understanding and knowing the one who works mercy, judgment and justice. Lacking either part defeats an appeal based on the three possessions. -/
theorem grounds (wise mighty rich understands knows mayBoast : Prop)
    (rule : mayBoast → understands ∧ knows) :
    wise ∧ mighty ∧ rich ∧ (¬ understands ∨ ¬ knows) → ¬ mayBoast := by
  grind

/-! Jer.9.25 Jer.9.26 | israel judah egypt edom ammon moab | Does the list of those visited exclude Juda because of a bodily mark?
Egypt, Juda, Edom, Ammon and Moab are all named before the distinction between flesh and heart is applied to Israel. Membership of Juda in that list is independent of any claim concerning the mark on the heart. -/
theorem heart (heart : Talmud.Person → Prop)
    (rebuke : ¬ heart Catalog.israel) :
    Catalog.judah.slug ∈ [Catalog.egypt.slug,Catalog.judah.slug,Catalog.edom.slug,Catalog.ammon.slug,Catalog.moab.slug] ∧ ¬ heart Catalog.israel := by
  exact ⟨.tail _ (.head _),rebuke⟩

/-! Jer.10.1 Jer.10.2 Jer.10.3 Jer.10.4 Jer.10.5 | gentile israel | Which distinction about motion underlies the warning to Israel about the nations?
The carved object is fastened and must be carried. It can change place without taking a step. Such movement supplies no warrant for the fear the house of Israel is warned against imitating. -/
theorem carried (fears : Catalog.Entry → Prop)
    (imitates : Talmud.Person → Prop)
    (moved walks : Prop)
    (nations : fears Catalog.gentile)
    (idol : moved ∧ ¬ walks) :
    ¬ imitates Catalog.israel → fears Catalog.gentile ∧ ¬ imitates Catalog.israel ∧ ¬ (moved → walks) := by
  grind

/-! Jer.10.6 Jer.10.7 Jer.10.8 Jer.10.9 Jer.10.10 | tarshish uphaz | Can origin of materials identify the maker of the finished image?
The question about fear of the king of nations leads to a contrast between a living God and the work of artisans. Silver from Tharsis and gold from Ophaz are compatible with more than one choice of craftsman. -/
theorem metals :
    ∃ a b : Catalog.Entry × Catalog.Entry × Nat, a.1 = Catalog.tarshish ∧ b.1 = Catalog.tarshish ∧ a.2.1 = Catalog.uphaz ∧ b.2.1 = Catalog.uphaz ∧ a.2.2 ≠ b.2.2 := by
  exact ⟨(Catalog.tarshish,Catalog.uphaz,0),(Catalog.tarshish,Catalog.uphaz,1),rfl,rfl,rfl,rfl,by decide⟩

/-! Jer.10.11 Jer.10.12 Jer.10.13 Jer.10.14 Jer.10.15 Jer.10.16 | israel | Which premise separates the rain giver from the works due to perish?
Earth, clouds, lightning, rain and wind belong to the account of the maker of all. The warning singles out gods that did not make heaven and earth. Calling Jacob’s portion maker excludes that reason for perishing without reversing the warning. -/
theorem clouds (makes perishes : Nat → Prop)
    (portion : Talmud.Person → Nat)
    (warning : ∀ x, ¬ makes x → perishes x)
    (creator : makes (portion Catalog.israel)) :
    ¬ (¬ makes (portion Catalog.israel)) ∧ ∀ x, ¬ perishes x → makes x := by
  grind

/-! Jer.10.17 Jer.10.18 Jer.10.19 Jer.10.20 Jer.10.21 Jer.10.22 | judah | Why does repairing the cords alone leave the speaker without a raised tent?
The siege, removal and wound lead to the image of broken cords and absent children. Foolish shepherds lose their flock as alarm reaches Juda. Even restored cords cannot set up the curtains where nobody is left to raise them. -/
theorem tent (alarm : Talmud.Person → Prop)
    (cords hands standing : Prop)
    (need : standing → cords ∧ hands)
    (loss : alarm Catalog.judah ∧ ¬ hands) : alarm Catalog.judah ∧ (cords → ¬ standing) := by
  grind

/-! Jer.10.23 Jer.10.24 Jer.10.25 | israel | What upper limit is implied by asking for measured correction?
A person cannot direct every step. The speaker asks to be corrected without being reduced to nothing and turns to the nations devouring Jacob. In a finite-loss model this asks that the loss stay strictly below what remains before correction. -/
theorem measure (before lost : Talmud.Person → Nat) :
    0 < before Catalog.israel - lost Catalog.israel ↔ lost Catalog.israel < before Catalog.israel := by
  omega

end Bible.JeremiahGate

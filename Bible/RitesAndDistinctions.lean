namespace Bible.RitesAndDistinctions

/-! Lev.1.1 Lev.1.6 Lev.1.8 Lev.1.12 | moses | Can the parts be laid on the wood before the victim is cut?
The Lord calls Moses from the tabernacle and gives the holocaust in steps. The victim is flayed and cut into joints, then the parts are laid in order on the wood. Under these premises, laying the parts follows only from the earlier steps. -/
theorem order (flayed cut laid : Prop) (skin : flayed) (joints : flayed → cut) (arrange : cut → laid) : laid :=
  arrange (joints skin)

/-! Lev.1.11 | aaron | Where is the flock’s holocaust slain?
The victim is immolated “at the side of the altar that looketh to the north,” and the sons of Aaron pour the blood round about. If the rule admits exactly the north side, the north side is admitted and no other. -/
theorem north {Side : Type} (permitted : Side → Prop) (northSide : Side)
    (rule : ∀ s, permitted s ↔ s = northSide) : permitted northSide ∧ ∀ s, permitted s → s = northSide :=
  ⟨(rule northSide).2 rfl, fun s h => (rule s).1 h⟩

/-! Lev.1.6 Lev.1.15 Lev.1.16 Lev.1.17 |  | Is every holocaust divided with a knife?
The beast is cut into joints. The bird is broken at the pinions, “and shall not cut, nor divide it with a knife,” yet it is still a holocaust. One such bird refutes a rule that every holocaust is cut. -/
theorem bird {Victim : Type} (holocaust cut : Victim → Prop) (dove : Victim)
    (offered : holocaust dove) (whole : ¬ cut dove) : ¬ ∀ v, holocaust v → cut v :=
  fun all => whole (all dove offered)

/-! Lev.2.4 Lev.2.6 Lev.2.8 Lev.2.9 Lev.2.10 Lev.2.16 | aaron | How is the meal offering divided?
The priest burns a memorial and “whatsoever is left, shall be Aaron’s, and his sons’.” If the remainder is what is left after the memorial, the memorial and the priests’ share together make up the whole. -/
theorem memorial (whole burnt rest : Nat) (left : rest = whole - burnt) (part : burnt ≤ whole) :
    burnt + rest = whole := by omega

/-! Lev.3.3 Lev.3.4 Lev.3.5 Lev.3.8 Lev.3.9 Lev.3.10 Lev.3.11 Lev.3.13 Lev.3.14 Lev.3.15 |  | Where do the lists for the sheep and the goat differ?
The peace offering from the flock follows the same rite for a sheep and a goat: hand on the head, slaughter at the entry, blood round about. The parts burnt differ. Only the sheep’s list adds “the whole rump.” -/
theorem rump :
    "rump" ∈ ["fat", "rump", "kidneys", "caul"] ∧ "rump" ∉ ["fat", "kidneys", "caul"] := by decide

/-! Lev.3.16 Lev.3.17 |  | Does the rule against eating fat depend on the place?
“All the fat shall be the Lord’s,” and the law holds “in all your habitations: neither blood nor fat shall you eat.” Under that rule no dwelling makes the fat permitted. -/
theorem fat {Place : Type} (eatFat : Place → Prop) (perpetual : ∀ p, ¬ eatFat p) (home : Place) :
    ¬ eatFat home :=
  perpetual home

/-! Lev.5.11 Lev.5.12 Lev.2.1 |  | Is the poor man’s sin offering a meal offering with oil?
The meal offering has oil and frankincense. The poor man’s flour for sin has neither, “because it is for sin,” and the priest burns a handful as its memorial. The two offerings therefore differ. -/
theorem withoutOil {Offering : Type} (oiled : Offering → Prop) (sinFlour gift : Offering)
    (forSin : ¬ oiled sinFlour) (meal : oiled gift) : sinFlour ≠ gift :=
  fun same => forSin (same ▸ meal)

/-! Lev.5.14 Lev.5.15 Lev.5.16 | moses | Does repaying the damage settle the trespass?
The trespasser makes good the damage, adds the fifth, and the priest offers the ram for him. With the repayment and the fifth made, forgiveness still turns on the ram. -/
theorem trespass (restored fifth ram forgiven : Prop) (rule : forgiven ↔ restored ∧ fifth ∧ ram)
    (repaid : restored) (added : fifth) : forgiven ↔ ram :=
  ⟨fun f => ((rule.1 f).2).2, fun r => rule.2 ⟨repaid, added, r⟩⟩

/-! Lev.8.1 Lev.8.2 Lev.8.3 Lev.8.4 Lev.8.36 | moses aaron | Who carries out the consecration?
The Lord commands Moses. Moses does as commanded and assembles the congregation, and Aaron and his sons do all that the Lord spoke through Moses. The command reaches the priests through Moses. -/
theorem obeyed (command mosesDid aaronDid : Prop)
    (moses : command → mosesDid) (aaron : mosesDid → aaronDid) (given : command) : mosesDid ∧ aaronDid :=
  ⟨moses given, aaron (moses given)⟩

/-! Lev.8.7 Lev.8.8 Lev.8.9 Lev.8.13 | aaron | How many garments does Moses put on Aaron and on his sons?
Aaron receives the linen garment, girdle, violet tunic, ephod, rational, mitre and golden plate. His sons receive linen tunics, girdles and mitres. Counting each kind once, Aaron receives seven and his sons three. -/
theorem vestments :
    ["linen garment", "girdle", "violet tunick", "ephod", "rational", "mitre", "plate"].length = 7 ∧
      ["linen tunick", "girdle", "mitre"].length = 3 := ⟨rfl, rfl⟩

/-! Lev.8.11 Lev.8.12 Lev.8.30 | aaron | What completes the sprinkling of the priests?
The altar is sprinkled seven times and anointed. Then Moses sprinkles Aaron, his sons and their vestments with ointment and with the blood from the altar. With the ointment taken, the sprinkling depends on the blood. -/
theorem sprinkling (ointment blood sprinkled : Prop) (both : sprinkled ↔ ointment ∧ blood) (oil : ointment) :
    sprinkled ↔ blood :=
  ⟨fun s => (both.1 s).2, fun b => both.2 ⟨oil, b⟩⟩

/-! Lev.8.14 Lev.8.15 Lev.8.16 Lev.8.17 Lev.9.8 Lev.9.9 Lev.9.10 Lev.9.11 | aaron moses | Is any of the sin offering burnt on the altar?
At the consecration and again on the eighth day, the fat and kidneys of the calf for sin burn on the altar. The flesh and skin burn without the camp. If no part goes to both places, the flesh is not burnt on the altar and the fat and flesh are separate parts. -/
theorem twoFires {Part : Type} (onAltar outside : Part → Prop) (fat flesh : Part)
    (altarFat : onAltar fat) (camp : outside flesh) (exclusive : ∀ p, ¬ (onAltar p ∧ outside p)) :
    ¬ onAltar flesh ∧ fat ≠ flesh :=
  ⟨fun a => exclusive flesh ⟨a, camp⟩, fun same => exclusive flesh ⟨same ▸ altarFat, camp⟩⟩

/-! Lev.8.18 Lev.8.19 Lev.8.20 Lev.8.21 Lev.9.12 Lev.9.13 Lev.9.16 | aaron | What happens to the head of the holocaust ram?
The ram of the holocaust is cut into pieces and the head, the joints and the fat all burn. If every part of the ram burns on the altar, the head does. -/
theorem holocaust {Part : Type} (ofRam onAltar : Part → Prop) (whole : ∀ p, ofRam p → onAltar p)
    (head : Part) (h : ofRam head) : onAltar head :=
  whole head h

/-! Lev.8.22 Lev.8.23 Lev.8.24 | aaron moses | How many touches of blood does the ram of consecration require?
Moses touches the right ear, the right thumb and the right great toe of Aaron, and then the same three points on each son. For any number of sons, the count is three for each person. -/
theorem threePoints (sons : Nat) : 3 * (1 + sons) = 3 + 3 * sons := by omega

/-! Lev.9.2 Lev.9.7 Lev.9.15 Lev.9.18 Lev.9.19 Lev.9.21 | aaron moses | Why does Aaron offer for himself before the people?
Aaron is told to take a calf for sin and a ram for himself. Moses tells him to pray “for thyself and for the people.” The offering for the people comes after Aaron’s own. If the people’s offering presupposes his own, it follows his own. -/
theorem first (own people : Prop) (presupposes : people → own) (offered : people) : own ∧ people :=
  ⟨presupposes offered, offered⟩

/-! Lev.10.1 Lev.10.4 Lev.10.5 | moses misael elisaphan oziel nadab abiu | Why do cousins carry Nadab and Abiu out?
Moses calls Misael and Elisaphan, sons of Oziel, to carry their brethren without the camp. Aaron and his remaining sons stay at their service. If those on duty may not become unclean by the dead, the carrying falls to others. -/
theorem cousins {Person : Type} (onDuty carries : Person → Prop) (rule : ∀ p, onDuty p → ¬ carries p)
    (carrier : Person) (does : carries carrier) : ¬ onDuty carrier :=
  fun duty => rule carrier duty does

/-! Lev.10.8 Lev.10.9 Lev.10.10 Lev.10.11 | aaron moses | Why is wine forbidden before entering the tabernacle?
The priests must distinguish holy from profane and teach the people. If teaching requires discernment and wine takes it away, the priest who has drunk cannot teach. -/
theorem sober (drunk discern teach : Prop) (needs : teach → discern) (wine : drunk → ¬ discern) :
    drunk → ¬ teach :=
  fun d t => wine d (needs t)

/-! Lev.10.16 Lev.10.17 Lev.10.18 Lev.10.19 Lev.10.20 | aaron moses | Why does Moses accept Aaron’s answer?
Aaron asks how he could eat or please the Lord “having a sorrowful heart.” If eating in sorrow would not please the Lord, and the aim is to please him, then in his grief Aaron does not eat. -/
theorem sorrow (eat grief pleases : Prop) (displeasing : eat ∧ grief → ¬ pleases) (aim : pleases)
    (mourning : grief) : ¬ eat :=
  fun e => displeasing ⟨e, mourning⟩ aim

/-! Lev.11.1 Lev.11.2 Lev.11.3 Lev.11.5 Lev.11.6 | moses aaron | Is chewing the cud enough?
A clean beast both divides the hoof and chews the cud. The cherogrillus and the hare chew the cud but do not divide the hoof. They have one sign without the other, and remain unclean. -/
theorem cud (clean chews divides : Prop) (signs : clean ↔ chews ∧ divides) (ruminant : chews) (hoof : ¬ divides) :
    chews ∧ ¬ clean :=
  ⟨ruminant, fun c => hoof (signs.1 c).2⟩

/-! Lev.11.26 Lev.11.27 |  | Does a beast with neither sign need further examination?
A beast whose hoof is not divided and which does not chew the cud is unclean, as are those that walk on paws. A missing hoof sign is enough for the result, whatever the cud. -/
theorem noSign (clean chews divides : Prop) (signs : clean ↔ chews ∧ divides) : ¬ divides → ¬ clean :=
  fun hoof c => hoof (signs.1 c).2

/-! Lev.11.13 Lev.11.14 Lev.11.15 Lev.11.16 Lev.11.17 Lev.11.18 Lev.11.19 |  | Is the bat among the forbidden birds?
For birds the chapter gives a list of names rather than signs. The Douay list ends with the houp and the bat, so the bat is on it. -/
theorem bat :
    "bat" ∈ ["eagle", "griffon", "osprey", "kite", "vulture", "raven", "ostrich", "owl", "larus", "hawk",
      "screech owl", "cormorant", "ibis", "swan", "bittern", "porphyrion", "heron", "charadrion", "houp", "bat"] := by decide

/-! Lev.11.20 Lev.11.21 Lev.11.22 Lev.11.23 Lev.11.24 |  | Is every flying thing on four feet forbidden?
Flying things that go on four feet are abominable, but those with longer hind legs for leaping are excepted, such as the locust. One permitted locust refutes the unrestricted rule. -/
theorem hoppers {Creature : Type} (fourFeet abominable : Creature → Prop) (locust : Creature)
    (walks : fourFeet locust) (permitted : ¬ abominable locust) : ¬ ∀ c, fourFeet c → abominable c :=
  fun all => permitted (all locust walks)

/-! Lev.11.29 Lev.11.30 Lev.11.41 |  | Does the general rule reach the named creeping things?
After the list that includes the mole, verse 41 states that “all that creepeth upon the earth shall be abominable.” The general rule then covers each named creature that creeps. -/
theorem creeping {Creature : Type} (creeps abominable : Creature → Prop) (general : ∀ c, creeps c → abominable c)
    (mole : Creature) (h : creeps mole) : abominable mole :=
  general mole h

end Bible.RitesAndDistinctions

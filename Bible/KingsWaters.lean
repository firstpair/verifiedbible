namespace Bible.KingsWaters

/-! 1Ki.1.9 1Ki.1.10 | adonijah en-rogel solomon | Does the invitation at En-rogel include every royal son without exception?
The next line specifically excludes Solomon. Keeping the general description and the exception together rules out a literal universal invitation and forces Solomon outside the invited subgroup. -/
theorem invitations (son invited : String → Prop) (family : son "Solomon")
    (excluded : ¬ invited "Solomon") : ¬ ∀ p, son p → invited p :=
  fun all => excluded (all "Solomon" family)

/-! 1Ki.13.8 1Ki.13.9 1Ki.13.16 1Ki.13.17 |  | Does repeating the prohibition in a different order change its force?
The original report places bread and water first. The answer to the older prophet begins with returning. Permute the three restrictions and check that every compliant action remains compliant. -/
theorem command (bread water retrace : Prop) :
    (¬ bread ∧ ¬ water ∧ ¬ retrace) ↔ (¬ retrace ∧ ¬ bread ∧ ¬ water) :=
  ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

/-! 1Ki.13.18 1Ki.13.19 1Ki.13.22 |  | Can the meal satisfy the earlier instruction regardless of the route taken?
The narrator labels the new message deceptive and reports both eating and drinking. Either one suffices for a violation even if the route remains unknown. -/
theorem meal (bread water retrace : Prop) (ateOrDrank : bread ∨ water) :
    ¬ (¬ retrace ∧ ¬ bread ∧ ¬ water) := fun h => ateOrDrank.elim h.2.1 h.2.2

/-! 1Ki.17.10 1Ki.17.11 1Ki.19.6 | elijah zarephath | Which needs recur between the widow’s gate and Elijah’s later meal?
Water is requested before bread at the gate. The cake is listed before water in the later account. Read bread and cake as food and compare the categories in reverse order. -/
theorem requests :
    ["water","food"].reverse = ["food","water"] ∧
    ["water","food"] ≠ ["food","water"] := by decide

/-! 1Ki.18.4 1Ki.18.13 | obadiah elijah | Does Obadiah’s report describe a second hundred?
The narrator and the speaker describe the same two groups. If the first group is fifty and the total is one hundred, the second group is fixed. Reporting that partition twice adds no people. -/
theorem caves (a b total : Nat) (first : a = 50) (reported : total = 100)
    (partition : a + b = total) : b = 50 ∧ a = b ∧ total ≠ 2 * (a+b) := by omega

/-! 1Ki.18.5 | ahab obadiah | How can a search among springs and valleys succeed?
Searching two classes of places for grass has one success condition. A witness in the union is equivalent to a witness in at least one class, including a spring that lies in a valley. -/
theorem pasture (Site : Type) (spring valley grass : Site → Prop) :
    (∃ s, (spring s ∨ valley s) ∧ grass s) ↔
      (∃ s, spring s ∧ grass s) ∨ (∃ s, valley s ∧ grass s) := by
  constructor
  · rintro ⟨s,h,g⟩
    exact h.elim (fun a => .inl ⟨s,a,g⟩) (fun b => .inr ⟨s,b,g⟩)
  · rintro (⟨s,h,g⟩|⟨s,h,g⟩)
    · exact ⟨s,.inl h,g⟩
    · exact ⟨s,.inr h,g⟩

/-! 1Ki.18.32 1Ki.18.33 1Ki.18.34 1Ki.18.35 | elijah carmel-mount | How many fillings are counted at the altar?
Each of three rounds uses four bucketfuls. If a full bucket holds the same amount each time, the result is twelve such measures. The text does not give the volume of the bucket or the share reaching the trench. -/
theorem buckets (size : Nat) :
    (4 * size) + (4 * size) + (4 * size) = 12 * size := by omega

/-! 1Ki.18.43 1Ki.18.44 1Ki.18.45 | elijah ahab carmel-mount | Why does the first clear view fail to settle what happens later?
At the first look nothing is visible. At the seventh a small cloud rises. These observations refute a rule that extends a clear view to all later observations. -/
theorem lookout (cloud : Nat → Prop) (first : ¬ cloud 1) (seventh : cloud 7) :
    ¬ ∀ i j, i < j → ¬ cloud i → ¬ cloud j :=
  fun stable => stable 1 7 (by decide) first seventh

/-! 1Ki.22.27 1Ki.22.28 1Ki.22.37 1Ki.22.38 2Ch.18.26 2Ch.18.27 | ahab micaiah samaria | What follows from the king’s failure to return in peace?
Both accounts make a peaceful return the test of Micaiah’s words. The later report of the king’s death excludes that return. The conditional alone cannot prove the source of the prophecy from the failure to return. -/
theorem returnTest (peace spoken : Prop) (test : peace → ¬ spoken) :
    (spoken → ¬ peace) ∧ ¬ (∀ a b : Prop, (a → ¬ b) → ¬ a → b) :=
  ⟨fun word back => test back word,fun h => h False False (fun x => x.elim) id⟩

/-! 2Ki.2.19 2Ki.2.20 2Ki.2.21 2Ki.2.22 | elisha jericho | Can a favorable site guarantee good water?
The residents report a good location with bad water. The later report gives a different assessment of the water. The first observation defeats the proposed guarantee, while the pair distinguishes the two times. -/
theorem site (good water : Nat → Prop) (a b : Nat)
    (location : good a) (bad : ¬ water a) (healed : water b) :
    (¬ ∀ t, good t → water t) ∧ a ≠ b :=
  ⟨fun rule => bad (rule a location),fun eq => bad (eq.symm ▸ healed)⟩

/-! 2Ki.3.9 2Ki.3.16 2Ki.3.17 2Ki.3.20 | elisha edom | Does the promise require visible rain at the channel?
The travelers have run short of water. The promise combines water in the channel with neither wind nor rain seen by them. In that promised situation visible weather is unnecessary. This leaves the weather elsewhere unspecified. -/
theorem channel (water wind rain : Prop) (promise : water ∧ ¬ wind ∧ ¬ rain) :
    ¬ (water → wind ∨ rain) := fun h => (h promise.1).elim promise.2.1 promise.2.2

/-! 2Ki.3.19 2Ki.3.25 | moab | Which landscape terms recur in the prediction and report?
Compare only the categories of land and water in the two lines. Read the later list backwards to recover the order of trees, springs and fields in the earlier list. -/
theorem landscape : ["fields","springs","trees"].reverse = ["trees","springs","fields"] := by decide

/-! 2Ki.3.20 2Ki.3.22 2Ki.3.23 | moab edom | Does a red appearance establish what the observers think they see?
The narrator identifies water. The observers infer blood from the color in sunlight. Given that the observed water is not blood, this same observation defeats the inference. -/
theorem reflection (red water blood : Prop) (appearance : red) (account : water)
    (distinct : water → ¬ blood) : ¬ (red → blood) :=
  fun rule => distinct account (rule appearance)

/-! 2Ki.6.22 2Ki.6.23 | elisha samaria | Does the larger meal still meet the request for food and drink?
Elisha asks for bread and water and a return home. The narrative reports a feast, eating, drinking and departure. At the level of these three actions the extra provision does not cancel any part of the request. -/
theorem hospitality (food drink leave feast : Prop)
    (report : feast ∧ food ∧ drink ∧ leave) : (food ∧ drink) ∧ leave :=
  ⟨⟨report.2.1,report.2.2.1⟩,report.2.2.2⟩

/-! 2Ki.8.15 2Ki.10.32 | hazael israel | Is succession alone enough to date the later report about Hazael?
The first passage identifies the day after an earlier exchange. The second places events during a period. A day within that period can differ from the day of succession, even when both are associated with the same king. -/
theorem succession (exchange : Nat) :
    ∃ day, exchange + 1 ≤ day ∧ day ≠ exchange + 1 := ⟨exchange+2,by omega,by omega⟩

/-! 2Ki.18.31 2Ki.18.32 | hezekiah assyria | How long does the offer of water from one’s own cistern last?
The speaker limits the offer by the announced removal. A guarantee before that point does not entail a guarantee thereafter. A counterexample can agree on every earlier day. -/
theorem cistern (move : Nat) :
    ∃ own : Nat → Prop, (∀ d, d < move → own d) ∧ ¬ own move :=
  ⟨fun d => d < move,fun _ h => h,Nat.lt_irrefl move⟩

/-! 2Ki.19.24 | assyria | Does the boast about drinking and drying require a contradiction?
The line uses different descriptions for the waters. If one kind remains available and the other does not, the descriptions cannot refer to exactly the same set at the same time. -/
theorem boast (Source : Type) (wet : Source → Prop) (a b : Source)
    (available : wet a) (dry : ¬ wet b) : a ≠ b := fun eq => dry (eq ▸ available)

/-! 2Ki.19.29 Isa.37.30 | hezekiah | Which year brings sowing in the sign to Hezekiah?
The first two years describe what grows of itself. In the third the instructions change to sowing and reaping. Here “spring” refers to a crop. -/
theorem harvest (start : Nat) :
    (start + 2) - start = 2 ∧ start < start + 1 ∧ start + 1 < start + 2 := by omega

/-! 1Ch.16.32 | david | Does the invitation to rejoice stop with the fields and the sea?
The verse includes their contents. Any inhabitant of either domain is therefore included, regardless of whether the domains overlap. -/
theorem fullness (C : Type) (sea field called : C → Prop)
    (roar : ∀ c, sea c → called c) (joy : ∀ c, field c → called c) :
    ∀ c, sea c ∨ field c → called c := fun c h => h.elim (roar c) (joy c)

/-! 1Ch.18.8 | david solomon | Can all the brass be assigned to the Sea alone?
The account also names pillars and vessels. In a division of the material among these three uses, positive amounts for the latter two make the share of the Sea strictly smaller than the total. -/
theorem brass (total sea pillars vessels : Nat) (used : sea + pillars + vessels = total)
    (p : 0 < pillars) (v : 0 < vessels) : sea < total ∧ total - sea = pillars + vessels := by omega

/-! 1Ch.21.12 | david gad | Do the three alternatives have equal durations because they share a numeral?
Three years, three months and three days each carry the same count. With a month longer than a day and a year longer than a month the three durations are strictly ordered. -/
theorem periods (year month : Nat) (a : 1 < month) (b : month < year) :
    3 < 3 * month ∧ 3 * month < 3 * year := by omega

/-! 2Ch.20.2 2Ch.20.16 | jehoshaphat engedi | Are the messengers’ report and the later prediction simultaneous?
The messengers describe the present. The later speech locates its prediction at the head of the torrent tomorrow. Even when both speeches fall on the same day, their described events have different dates. -/
theorem reports (message speech : Nat) (order : message ≤ speech) :
    message < speech + 1 := by omega

/-! 2Ch.26.10 | uzziah | Does the account give one cistern for each animal?
The chronicler connects many cisterns with many cattle without supplying a ratio. Given any lower bound on both counts, a model above that bound can have fewer cisterns than animals. -/
theorem husbandry (bound : Nat) :
    ∃ cisterns cattle, bound < cisterns ∧ bound < cattle ∧ cisterns < cattle :=
  ⟨bound+1,bound+2,by omega,by omega,by omega⟩

/-! 2Ch.32.3 2Ch.32.4 | hezekiah | How does the scope of the report compare with the scope of the consultation?
The consultation mentions the external springs. The report adds a brook. Including the brook entails coverage of the first group, while a claim about the springs alone cannot establish a separate claim about the brook. -/
theorem scope (springs brook : Prop) :
    (springs ∧ brook → springs) ∧ ¬ (∀ a b : Prop, a → a ∧ b) :=
  ⟨And.left,fun h => (h True False trivial).2⟩

end Bible.KingsWaters

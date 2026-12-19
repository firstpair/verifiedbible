import Bible.Catalog

namespace Bible.EpisodeWitnesses

/-! Jdg.7.3 Jdg.7.4 Jdg.7.5 Jdg.7.6 Jdg.7.7 | gilead gideon midian | How many leave after the test at the water as distinct from the first dismissal?
Twenty-two thousand depart from Galaad. Of the ten thousand left, the three hundred who lap are chosen against Madian. Counting the remaining kneelers gives a second dismissal of 9,700. Together the two dismissals leave less than one in a hundred of the initial group. -/
theorem lapping (left : Catalog.Entry → Nat)
    (afterFear kneel initial : Nat)
    (chosen : Talmud.Person → Catalog.Entry → Nat)
    (fear : left Catalog.gilead = 22000)
    (remaining : afterFear = 10000)
    (start : initial = left Catalog.gilead + afterFear)
    (split : afterFear = chosen Catalog.gideon Catalog.midian + kneel)
    (lap : chosen Catalog.gideon Catalog.midian = 300) :
    initial = 32000 ∧ kneel = 9700 ∧ left Catalog.gilead + kneel = 31700 ∧
    100 * chosen Catalog.gideon Catalog.midian < initial := by
  omega

/-! 2Sa.23.13 2Sa.23.14 2Sa.23.15 2Sa.23.16 2Sa.23.17 1Ch.11.15 1Ch.11.16 1Ch.11.17 1Ch.11.18 1Ch.11.19 | david adullam philistia rephaim-valley bethlehem | What can be inferred about David’s request from the two accounts of the three captains?
Both reports distinguish the cave at Odollam, the Philistine camp in the valley and the cistern at Bethlehem. The three bring David the water from the place requested. He offers it without drinking it. Fulfilling the request for water therefore need not result in its consumption. -/
theorem cistern (cave request brought : Talmud.Person → Catalog.Entry)
    (camp garrison : Catalog.Entry → Catalog.Entry)
    (drank offered : Talmud.Person → Prop)
    (hold : cave Catalog.david = Catalog.adullam)
    (valley : camp Catalog.philistia = Catalog.«rephaim-valley»)
    (troops : garrison Catalog.philistia = Catalog.bethlehem)
    (longing : request Catalog.david = Catalog.bethlehem)
    (drawn : brought Catalog.david = garrison Catalog.philistia)
    (refusal : ¬drank Catalog.david)
    (gift : offered Catalog.david) :
    camp Catalog.philistia ≠ garrison Catalog.philistia ∧ cave Catalog.david ≠ brought Catalog.david ∧
    brought Catalog.david = request Catalog.david ∧ offered Catalog.david ∧
    ¬(∀ p, brought p = request p → drank p) := by
  have water : brought Catalog.david = request Catalog.david := by rw [drawn,troops,longing]
  refine ⟨?_,?_,water,gift,fun rule => refusal (rule _ water)⟩
  · rw [valley,troops]; decide
  · rw [hold,drawn,troops]; decide

/-! 1Ki.18.41 1Ki.18.42 1Ki.18.43 1Ki.18.44 1Ki.18.45 1Ki.18.46 | elijah ahab carmel-mount jezreel | Which report to Achab precedes the sight of the little cloud?
The announcement of rain precedes the ascent of Carmel. A report of nothing is followed by the sight of the cloud on the seventh occasion. The message to prepare the chariot still precedes the downpour and departure for Jezrahel. -/
theorem lookout (speaks : Talmud.Person → Talmud.Person → Nat)
    (climbs : Talmud.Person → Catalog.Entry → Nat)
    (look : Nat → Nat)
    (warning leave : Talmud.Person → Nat)
    (rain : Nat)
    (toCity : Talmud.Person → Catalog.Entry)
    (announce : speaks Catalog.elijah Catalog.ahab < climbs Catalog.elijah Catalog.«carmel-mount»)
    (ascent : climbs Catalog.elijah Catalog.«carmel-mount» < look 1)
    (order : ∀ i j, i < j → look i < look j)
    (cloud : look 7 < warning Catalog.ahab)
    (storm : warning Catalog.ahab < rain)
    (flight : rain < leave Catalog.ahab)
    (goal : toCity Catalog.ahab = Catalog.jezreel) :
    speaks Catalog.elijah Catalog.ahab < look 7 ∧ look 7 < rain ∧
    warning Catalog.ahab < leave Catalog.ahab ∧ toCity Catalog.ahab ≠ Catalog.«carmel-mount» := by
  have interval := order 1 7 (by decide)
  rw [goal]
  exact ⟨by omega,by omega,by omega,by decide⟩

/-! 2Ch.32.1 2Ch.32.2 2Ch.32.3 2Ch.32.4 | assyria sennacherib judah jerusalem hezekiah | What does stopping the springs outside Jerusalem imply about the water supply of the besiegers?
Ezechias acts when Sennacherib brings the Assyrian army against Jerusalem in Juda. Treat the springs outside and the brook as the sources specified. Under the stated assumption that a stopped source cannot supply the army, none of those sources can supply it. No premise says these exhaust the water inside the city. -/
theorem springHeads (king : Catalog.Entry → Talmud.Person)
    (attack : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (enemy : king Catalog.assyria = Catalog.sennacherib)
    (siege : attack Catalog.sennacherib Catalog.judah Catalog.jerusalem)
    (springs : Catalog.Entry → List Nat)
    (brook : Nat)
    (closed supplies : Talmud.Person → Nat → Prop)
    (work : ∀ x ∈ List.cons brook (springs Catalog.jerusalem), closed Catalog.hezekiah x)
    (rule : ∀ x, closed Catalog.hezekiah x → ¬supplies (king Catalog.assyria) x) :
    attack (king Catalog.assyria) Catalog.judah Catalog.jerusalem ∧ ¬supplies Catalog.sennacherib brook ∧
    ¬ ∃ x ∈ springs Catalog.jerusalem, supplies Catalog.sennacherib x := by
  rw [enemy] at rule ⊢
  refine ⟨siege,rule _ (work _ (by simp)),?_⟩
  rintro ⟨x,member,available⟩
  exact rule x (work _ (List.mem_cons_of_mem _ member)) available

/-! Heb.6.17 Heb.6.18 Heb.6.19 Heb.6.20 | jesus melchizedek | What connects the anchor image with the order of Melchisedech?
The passage says that hope enters within the veil. Jesus has entered as forerunner into that same place and is called a perpetual priest of the order of Melchisedech. The image supplies a common destination. The priestly order is predicated of the forerunner. -/
theorem anchor (inside hope : Nat)
    (enters : Talmud.Person → Nat)
    (order : Talmud.Person → Talmud.Person)
    (account : hope = inside)
    (forerunner : enters Catalog.jesus = inside)
    (priest : order Catalog.jesus = Catalog.melchizedek) :
    ∃ p, enters p = hope ∧ order p = Catalog.melchizedek ∧ p ≠ Catalog.melchizedek := by
  exact ⟨Catalog.jesus,forerunner.trans account.symm,priest,by decide⟩

end Bible.EpisodeWitnesses

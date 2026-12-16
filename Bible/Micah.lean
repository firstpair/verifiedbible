namespace Bible.Micah

/-! Mic.1.1 Mic.1.2 Mic.1.3 Mic.1.4 Mic.1.5 | micah-h4318k samaria jerusalem | Does addressing the whole earth accuse every hearer?
The summons calls a wide audience to witness a case. The questions name Samaria and Jerusalem. If even one hearer is outside those two cities, the scope of the summons exceeds that of the named charges. -/
theorem audience {Place : Type} (called : Place → Prop) (samaria jerusalem p : Place)
    (summons : ∀ x, called x) (outside : p ≠ samaria ∧ p ≠ jerusalem) :
    ∃ x, called x ∧ ¬ (x = samaria ∨ x = jerusalem) :=
  ⟨p, summons p, fun h => h.elim outside.1 outside.2⟩

/-! Mic.1.6 Mic.1.7 Mic.1.8 Mic.1.9 | micah-h4318k samaria jerusalem | Where does the reason for lament extend beyond Samaria?
The ruin of the city and its images is followed by a wound reaching the gate of Jerusalem. Treating the wound as confined to the first city contradicts that second location. -/
theorem wound {Place : Type} (reaches : Place → Prop) (s j : Place)
    (distinct : j ≠ s) (gate : reaches j) : ¬ ∀ x, reaches x → x = s :=
  fun only => distinct (only j gate)

/-! Mic.1.10 Mic.1.11 Mic.1.12 Mic.1.13 | micah-h4318k jerusalem | Can the directions about public mourning be applied everywhere alike?
The poem moves from a prohibition in Geth to gestures of grief and distress in other places as trouble reaches Jerusalem. If the orders differed by locality, no single constant order could represent them. -/
theorem towns {Town Order : Type} (order : Town → Order) (geth dust : Town)
    (contrast : order geth ≠ order dust) : ¬ ∃ o, ∀ t, order t = o := by
  rintro ⟨o, all⟩
  exact contrast ((all geth).trans (all dust).symm)

/-! Mic.1.14 Mic.1.15 Mic.1.16 | micah-h4318k | Does a successor taking possession mean the children remain?
The succession of place names ends with an heir coming and children going into captivity. Distinguish a new occupant from the children for whom the hearer mourns. -/
theorem heir {Person : Type} (present : Person → Prop) (heir child : Person)
    (arrives : present heir) (exile : ¬ present child) :
    heir ≠ child ∧ ¬ ∀ x, present x :=
  ⟨fun h => exile (h ▸ arrives), fun all => exile (all child)⟩

/-! Mic.2.1 Mic.2.2 Mic.2.3 Mic.2.4 Mic.2.5 | micah-h4318k | How does loss of an allotment reverse the seizure of fields?
The powerful seize property, then hear a lament over redistributed land and loss of a share. Under this reversal a successful seizure cannot guarantee a lasting allotment. -/
theorem land {Owner : Type} (takes allotted : Owner → Prop) (o : Owner)
    (seizure : takes o) (loss : ¬ allotted o) : ¬ ∀ p, takes p → allotted p :=
  fun rule => loss (rule o seizure)

/-! Mic.2.6 Mic.2.7 Mic.2.8 Mic.2.9 Mic.2.10 Mic.2.11 | micah-h4318k | Can a promise to the upright excuse those who drive families out?
A favorable assurance has an eligibility condition. Treat stripping travelers and evicting families as violations of upright conduct. A welcome message about wine cannot undo either violation. -/
theorem upright (upright strips evicts : Prop)
    (standard : upright → ¬ strips ∧ ¬ evicts) (charge : strips ∨ evicts) : ¬ upright :=
  fun good => charge.elim (standard good).1 (standard good).2

/-! Mic.2.12 Mic.2.13 | micah-h4318k | Who benefits when the way through the gate opens?
Gathering the remnant and leading the gathered flock through the gate give a route for each member of the remnant. The argument leaves the membership of the remnant open. -/
theorem gate {Person : Type} (remnant gathered passes : Person → Prop)
    (gather : ∀ p, remnant p → gathered p) (lead : ∀ p, gathered p → passes p) :
    ∀ p, remnant p → passes p :=
  fun p h => lead p (gather p h)

/-! Mic.3.1 Mic.3.2 Mic.3.3 Mic.3.4 | micah-h4318k | Does the duty to know justice guarantee an answer to the leaders’ cry?
The office gives the leaders a duty. Their mistreatment of the people supplies the stated reason for a refusal. A leader under judgment can still bear the duty. -/
theorem leaders (duty abuse heard : Prop) (office : duty) (charge : abuse)
    (refusal : abuse → ¬ heard) : duty ∧ ¬ (duty → heard) :=
  ⟨office, fun rule => refusal charge (rule office)⟩

/-! Mic.3.5 Mic.3.6 Mic.3.7 Mic.3.8 | micah-h4318k | How does the meal expose a dependent verdict?
Compare the same speaker with and without food. A switch from peace to hostility rules out a verdict independent of payment. Micah sets his commission to declare wrongdoing beside the silence of those seers. -/
theorem meal (peace : Bool → Prop) (fed : peace true) (refused : ¬ peace false) :
    ¬ ∀ a b, peace a ↔ peace b :=
  fun uniform => refused ((uniform true false).mp fed)

/-! Mic.3.9 Mic.3.10 Mic.3.11 Mic.3.12 | micah-h4318k jerusalem | Can the leaders’ confidence guarantee the city’s safety?
Those who build with blood and take fees also claim divine protection. The predicted ruin contradicts any rule that their profession of confidence suffices for safety. -/
theorem confidence (profess ruin : Prop) (claim : profess) (sentence : ruin) :
    ¬ (profess → ¬ ruin) :=
  fun rule => rule claim sentence

/-! Mic.4.1 Mic.4.2 Mic.4.3 Mic.4.4 | micah-h4318k jerusalem | What connects instruction at the mountain to safety under the vine?
The nations seek instruction, disputes come to judgment, and the vision ends with households unafraid. Model the two transitions explicitly for the communities in the vision. -/
theorem vine {Community : Type} (learn settle safe : Community → Prop)
    (hear : ∀ c, learn c → settle c) (peace : ∀ c, settle c → safe c) :
    ∀ c, learn c → safe c :=
  fun c h => peace c (hear c h)

/-! Mic.4.5 Mic.4.6 Mic.4.7 Mic.4.8 | micah-h4318k jerusalem | Does former weakness exclude a group from the promised restoration?
The pledge to walk in the Lord’s name is followed by the gathering of the afflicted and the return of rule. The lame who become a remnant furnish a counterexample to permanent exclusion. -/
theorem remnant {Group : Type} (weak gathered restored : Group → Prop) (g : Group)
    (past : weak g) (call : gathered g) (promise : ∀ x, gathered x → restored x) :
    ¬ ∀ x, weak x → ¬ restored x :=
  fun exclude => exclude g past (promise g call)

/-! Mic.4.9 Mic.4.10 | micah-h4318k | Can the place of exile also be the place of rescue?
The repeated word “there” locates deliverance in Babylon. Leaving the city and being redeemed in Babylon belong to different moments on the same journey. -/
theorem there {Place : Type} (exile rescue : Place → Prop) (babylon : Place)
    (arrival : exile babylon) (freedom : rescue babylon) :
    ∃ p, exile p ∧ rescue p :=
  ⟨babylon, arrival, freedom⟩

/-! Mic.4.11 Mic.4.12 Mic.4.13 | micah-h4318k | Do the nations know the purpose of their gathering?
They come expecting to see Zion disgraced. The harvest image gives the gathering another purpose. Taking that purpose as unknown to the participants separates participation from understanding. -/
theorem gathering (come know : Prop) (assembly : come) (hiddenPlan : ¬ know) :
    ¬ (come → know) :=
  fun rule => hiddenPlan (rule assembly)

/-! Mic.5.1 Mic.5.2 Mic.5.3 Mic.5.4 | micah-h4318k bethlehem | Can a small birthplace yield a ruler of wide reach?
Against the humiliation of the present judge, the promise names little Bethlehem and describes a shepherd great to the ends of the earth. Under that promise size cannot rule out such an origin. -/
theorem origin {Town : Type} (small sendsRuler : Town → Prop) (b : Town)
    (little : small b) (promise : sendsRuler b) : ¬ ∀ t, small t → ¬ sendsRuler t :=
  fun rule => rule b little promise

/-! Mic.5.5 Mic.5.6 | micah-h4318k assyria | Do seven shepherds and eight principal men necessarily mean fifteen different people?
The two groups are named in the response to Assyria. Count each shared member once. With overlap at most seven, eight through fifteen distinct people are possible, and fifteen requires disjoint groups. -/
theorem shepherds (overlap : Nat) (bound : overlap ≤ 7) :
    8 ≤ 7 + 8 - overlap ∧ 7 + 8 - overlap ≤ 15 ∧ (7 + 8 - overlap = 15 ↔ overlap = 0) := by
  omega

/-! Mic.5.7 Mic.5.8 Mic.5.9 | micah-h4318k | Must the dew and lion images describe different remnants?
Both comparisons name Jacob’s remnant among peoples. If each describes that same group, a rule making the two attributes incompatible fails on the group itself. -/
theorem images {Group : Type} (dew lion : Group → Prop) (g : Group)
    (first : dew g) (second : lion g) : ¬ ∀ x, dew x → ¬ lion x :=
  fun rule => rule g first second

/-! Mic.5.10 Mic.5.11 Mic.5.12 Mic.5.13 Mic.5.14 | micah-h4318k | Does removal of strongholds exhaust the announced changes?
Alongside cities and horses the oracle names divination, images and groves before turning to the nations. The removal of even one image outside the class of defenses rules out a reading confined to defenses. -/
theorem removals {Thing : Type} (removed defense : Thing → Prop) (image : Thing)
    (gone : removed image) (other : ¬ defense image) : ¬ ∀ x, removed x → defense x :=
  fun only => other (only image gone)

/-! Mic.6.1 Mic.6.2 Mic.6.3 Mic.6.4 Mic.6.5 | micah-h4318k egypt moses balak balaam | Why recall the Exodus and the encounter with Balak in a hearing?
The mountains hear a challenge to name a grievance. The reply recalls release from slavery and the exchange between Balak and Balaam. Even one remembered benefit defeats a claim of no benefits at all, while specific grievances would still need an answer. -/
theorem hearing {Event : Type} (benefit : Event → Prop) (release : Event)
    (freedom : benefit release) : ¬ ∀ e, ¬ benefit e :=
  fun none => none release freedom

/-! Mic.6.6 Mic.6.7 Mic.6.8 | micah-h4318k | Could multiplying offerings replace one missing duty?
The questions increase the proposed gift. The answer names doing justice, loving mercy and walking with God. Under this three-part test a larger offering cannot repair a missing condition. -/
theorem gifts (meets : Nat → Prop) (justice mercy walk : Prop)
    (test : ∀ n, meets n ↔ justice ∧ mercy ∧ walk)
    (gap : ¬ justice ∨ ¬ mercy ∨ ¬ walk) : ∀ n, ¬ meets n := by
  intro n h
  obtain ⟨j, m, w⟩ := (test n).mp h
  exact gap.elim (fun no => no j) (fun rest => rest.elim (fun no => no m) (fun no => no w))

/-! Mic.6.9 Mic.6.10 Mic.6.11 Mic.6.12 Mic.6.13 | micah-h4318k | What does a short measure prove about the balance?
The city hears charges about scant measures, false weights and deceit. If a seller delivers less than promised, adding the same tare to both sides preserves the shortfall. A common adjustment cannot vindicate the measure. -/
theorem scales (actual due tare : Nat) (shortfall : actual < due) :
    actual + tare < due + tare ∧ due + tare - (actual + tare) = due - actual := by
  omega

/-! Mic.6.14 Mic.6.15 Mic.6.16 | micah-h4318k | Which step fails between work and enjoyment?
The judgment on those following the house of Achab separates sowing from reaping and pressing olives from using oil. Either broken sequence refutes the corresponding guarantee of benefit. -/
theorem harvest (sow reap press useOil : Prop)
    (grain : sow ∧ ¬ reap) (oil : press ∧ ¬ useOil) :
    ¬ (sow → reap) ∧ ¬ (press → useOil) :=
  ⟨fun h => grain.2 (h grain.1), fun h => oil.2 (h oil.1)⟩

/-! Mic.7.1 Mic.7.2 Mic.7.3 Mic.7.4 | micah-h4318k | What if the best person found is still a brier?
The fruitless search ends in a comparison of even the best with a thorn. Treat uprightness as a threshold. If the highest score in the search falls short, every score in it falls short. -/
theorem brier {Person : Type} (score : Person → Nat) (best : Person) (standard : Nat)
    (top : ∀ p, score p ≤ score best) (fails : score best < standard) :
    ∀ p, score p < standard :=
  fun p => Nat.lt_of_le_of_lt (top p) fails

/-! Mic.7.5 Mic.7.6 Mic.7.7 | micah-h4318k | Does distrust within the household preclude every kind of trust?
The warning includes friends and family. The speaker then waits for God. One remaining object of trust suffices to distinguish that posture from universal distrust. -/
theorem trust {Object : Type} (trusts : Object → Prop) (god : Object)
    (hope : trusts god) : ¬ ∀ x, ¬ trusts x :=
  fun none => none god hope

/-! Mic.7.8 Mic.7.9 Mic.7.10 | micah-h4318k | Why is the enemy’s celebration premature?
The speaker acknowledges a fall and expects a later vindication. On that expectation the interval of darkness has an end, even while the present judgment stands. -/
theorem rise (dark : Nat → Prop) (now later : Nat) (afterward : now < later)
    (light : ¬ dark later) : ¬ ∀ t, now ≤ t → dark t :=
  fun always => light (always later (Nat.le_of_lt afterward))

/-! Mic.7.11 Mic.7.12 Mic.7.13 | micah-h4318k assyria | Can rebuilt walls and a desolate land belong to the same account?
The lines describe walls, roads of return from afar and a land suffering for its inhabitants’ deeds. If the conditions are incompatible at one place and time, then the reports require distinct settings. The model leaves open which feature differs. -/
theorem settings {Setting : Type} (built waste : Setting → Prop) (a b : Setting)
    (walls : built a) (land : waste b) (exclude : ∀ x, built x → ¬ waste x) : a ≠ b :=
  fun h => exclude b (h ▸ walls) land

/-! Mic.7.14 Mic.7.15 Mic.7.16 Mic.7.17 | micah-h4318k egypt | What makes the nations reconsider their strength?
The request for shepherding recalls the Exodus. The reply promises wonders and describes the nations falling silent. For each nation that sees them, the two steps lead from sight through shame to silence. -/
theorem wonders {Nation : Type} (sees ashamed silent : Nation → Prop)
    (a : ∀ n, sees n → ashamed n) (b : ∀ n, ashamed n → silent n) :
    ∀ n, sees n → silent n :=
  fun n h => b n (a n h)

/-! Mic.7.18 Mic.7.19 Mic.7.20 | micah-h4318k israel abraham | How far does the final image of the sea extend?
The closing prayer appeals to promises to Jacob and Abraham. Within the scope of “all our sins,” casting each sin into the depths and treating what is cast there as put away leaves no retained charge in that scope. -/
theorem depths {Charge : Type} (ours sunk retained : Charge → Prop)
    (mercy : ∀ c, ours c → sunk c) (removed : ∀ c, sunk c → ¬ retained c) :
    ¬ ∃ c, ours c ∧ retained c := by
  rintro ⟨c, h, kept⟩
  exact removed c (mercy c h) kept
end Bible.Micah

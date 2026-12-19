import Bible.Catalog

namespace Bible.MatthewMountain

/-! Mat.5.1 Mat.5.2 Mat.5.3 Mat.5.4 Mat.5.5 Mat.5.6 Mat.5.7 Mat.5.8 Mat.5.9 Mat.5.10 |  | Which promise frames the eight blessings taught on the mountain?
Seated before the disciples, Jesus begins with the poor in spirit and ends this series with those persecuted for justice. The two receive the same promise. Between them the meek, mourners, those hungry and thirsty for justice, the merciful, clean of heart and peacemakers receive six distinct promises. -/
theorem blessings :
    let sayings := [("poor in spirit","kingdom"),("meek","land"),("mourners","comfort"),
   ("hunger and thirst for justice","their fill"),("merciful","mercy"),("clean of heart","see God"),
   ("peacemakers","called children of God"),("persecuted for justice","kingdom")]
  (sayings.map Prod.fst).Nodup ∧ (sayings.map Prod.snd).eraseDups.length = 7 ∧
  (sayings.filter (fun p => p.2 == "kingdom")).map Prod.fst = ["poor in spirit","persecuted for justice"] := by
  decide

/-! Mat.5.4 Mat.5.5 |  | How can the same promises occur in the opposite order?
Greek and Russian print the mourners first. English, Latin and Italian print the meek first. Match each saying to its promise before reversing the order. The first promise changes places with the second, while the set of pairs remains the same. -/
theorem order :
    let meek := ("meek","land")
  let mourn := ("mourn","comfort")
  let editions := [[meek,mourn],[meek,mourn],[meek,mourn],[mourn,meek],[mourn,meek]]
  editions.map (fun xs => xs.head?.map Prod.snd) = [some "land",some "land",some "land",some "comfort",some "comfort"] ∧
  editions.all (fun xs => xs == [meek,mourn] || xs.reverse == [meek,mourn]) := by
  decide

/-! Mat.5.10 Mat.5.11 Mat.5.12 |  | Does the promise apply indiscriminately to every adverse report?
The address shifts from those persecuted for justice to the hearers who suffer insults, persecution and false charges for the speaker’s sake. In the case of a charge, the truth of the allegation and its motive matter. False charges for this cause suffice under the stated rule, but bare accusation alone does not meet it. -/
theorem slander (accused falsehood forMe reward : Prop)
    (promise : accused ∧ falsehood ∧ forMe → reward) :
    accused → ¬ reward → ¬ falsehood ∨ ¬ forMe := by
  grind

/-! Mat.5.13 Mat.5.14 Mat.5.15 Mat.5.16 |  | What goes wrong if the salt loses savour or the lamp is covered?
Salt deprived of savour is thrown out. A city on a hill is visible. The lamp belongs where it can serve the whole house. The final instruction gives a purpose for visibility, that others see the works and glorify the Father. Either loss of savour or concealment frustrates one of the two functions. -/
theorem lamp (flavour salts hidden lit see praise : Prop)
    (waste : ¬ flavour → ¬ salts)
    (bushel : hidden → ¬ lit)
    (works : see → lit)
    (aim : praise → see) : salts ∧ praise → ¬ (¬ flavour ∨ hidden) := by
  grind

/-! Mat.5.17 Mat.5.18 Mat.5.19 Mat.5.20 | pharisee | Does doing and teaching one command alone settle the condition on entry?
The passage places fulfilment and the endurance of even the least command beside a warning against breaking and teaching others to break it. The comparison with scribes and Pharisees supplies a separate necessary condition for entry. Equal measures fail the strict comparison even with one command kept and taught. -/
theorem least (justice : Catalog.Entry → Nat)
    (myJustice : Nat)
    (keeps teaches enters : Prop)
    (comparison : enters → justice Catalog.pharisee < myJustice) :
    keeps → teaches → myJustice = justice Catalog.pharisee → ¬ enters := by
  grind

/-! Mat.5.21 Mat.5.22 |  | Why is an inquiry confined to killing too narrow for the examples that follow?
Killing and anger both appear in connection with judgement. The two forms of speech receive further sanctions. A register with separate conduct and disposition columns can record four forms of conduct without needing four distinct dispositions. -/
theorem liability :
    let cases := [("kill","judgement"),("anger","judgement"),("Raca","council"),("fool","fire")]
  (cases.map Prod.fst).Nodup ∧ (cases.map Prod.snd).eraseDups.length = 3 ∧
  (cases.filter (fun c => c.2 == "judgement")).length = 2 := by
  decide

/-! Mat.5.23 Mat.5.24 |  | Is reaching the altar enough to fix the time of the offering?
On remembering the grievance, the worshipper leaves the gift there and goes to be reconciled. The return to offer comes after this. The gift can have reached the altar before the reconciliation without the offering itself being earlier. -/
theorem altar (arrive leave reconcile offer : Nat)
    (remember : arrive ≤ leave)
    (first : leave < reconcile)
    (thenOffer : reconcile < offer) : arrive < reconcile ∧ ¬ offer ≤ reconcile := by
  omega

/-! Mat.5.25 Mat.5.26 |  | What does the final farthing contribute to the warning about delay?
Agreement is urged on the road before the adversary hands one over to the judge, the judge to the officer and the officer to prison. In that last case one unpaid farthing suffices to keep the payment condition for release unmet. -/
theorem farthing (debt paid : Nat)
    (prison released : Prop)
    (condition : prison → released → debt ≤ paid) : prison → debt = paid + 1 → ¬ released := by
  grind

/-! Mat.5.27 Mat.5.28 Mat.5.29 Mat.5.30 |  | Why would an account limited to bodily acts miss the conduct described here?
The look directed by lust already counts as adultery of the heart. The examples of the eye and hand then compare losing a part with losing the whole. Even when an external act is absent, a deliberate look supplies the first classification. -/
theorem heart (looks lust outward heart : Prop)
    (teaching : looks → lust → heart)
    (occasion : looks ∧ lust ∧ ¬ outward) : heart ∧ ¬ (heart → outward) := by
  grind

/-! Mat.5.31 Mat.5.32 |  | What follows if the exception is left open in the saying on dismissal?
A bill of divorce figures in the earlier formulation. The next statement distinguishes the stated exception and also addresses a man marrying a dismissed woman. For the first clause, if dismissal is given and its stated consequence is denied, the exception must be in play. This reasoning supplies no converse for the exception. -/
theorem dismissal (bill dismiss exception consequence : Prop)
    (rule : dismiss → ¬ exception → consequence) :
    bill → dismiss → ¬ consequence → exception := by
  grind

/-! Mat.5.33 Mat.5.34 Mat.5.35 Mat.5.36 Mat.5.37 | jerusalem | Can an oath by Jerusalem escape the prohibition simply by changing the object?
The instruction moves from keeping an oath to avoiding the oath itself. Heaven, earth, Jerusalem and one’s head illustrate the scope. An affirmation that swears by the city still carries an oath even when the words mention neither heaven nor earth. -/
theorem oath (swearsBy : Catalog.Entry → Prop)
    (oath plain : Prop)
    (city : swearsBy Catalog.jerusalem → oath)
    (speech : plain → ¬ oath) : swearsBy Catalog.jerusalem → ¬ plain := by
  grind

/-! Mat.5.38 Mat.5.39 Mat.5.40 Mat.5.41 Mat.5.42 |  | How much distance is added by the English wording about a forced mile?
After the examples of a blow and a claim to a coat, the English says one compelled mile and “other two”. Latin and Italian also mark addition. Greek and Russian say to go two. Reading that last number as a total gives a different distance. Either reading goes beyond the compelled mile, as the neighbouring examples go beyond answering a claim in kind. -/
theorem mile (forced : Nat)
    (mile : forced = 1) :
    let additional := forced + 2
  let asTotal := 2
  forced < asTotal ∧ asTotal < additional ∧ additional - asTotal = 1 := by
  omega

/-! Mat.5.43 Mat.5.44 Mat.5.45 Mat.5.46 Mat.5.47 Mat.5.48 | gentile | Can reciprocal love alone account for the examples of sunshine and rain?
Jesus commands love and prayer even for enemies. Sun and rain reach both sides of a moral distinction. Publicans can love those who love them and the Gentiles can greet their own. In a case with an unreciprocating enemy, restricting kindness to those who return it fails to cover the command. -/
theorem rain (greetOwn : Catalog.Entry → Prop)
    (enemy reciprocates love rain : Nat → Prop)
    (custom : greetOwn Catalog.gentile)
    (both : ∀ i, rain i)
    (command : ∀ i, enemy i → love i)
    (witness : ∃ i, enemy i ∧ ¬ reciprocates i) :
    greetOwn Catalog.gentile ∧ ∃ i, rain i ∧ love i ∧ ¬ reciprocates i := by
  obtain ⟨i,h,n⟩ := witness
  exact ⟨custom,i,both i,command i h,n⟩

/-! Mat.5.16 Mat.6.1 Mat.6.2 Mat.6.3 Mat.6.4 Mat.6.5 Mat.6.6 Mat.6.16 Mat.6.17 Mat.6.18 |  | Does the instruction to let light shine conflict with giving, praying and fasting in secret?
Visibility and acting for the sake of being seen are different predicates. A trumpet, a conspicuous prayer and a disfigured face publicize the agent. The chamber, the hidden gift and the washed face point to a different aim. A visible good work can direct praise to the Father without seeking it for oneself. -/
theorem audience (seen praiseFather seekPraise : Prop)
    (light : seen ∧ praiseFather)
    (secret : ¬ seekPraise) : praiseFather ∧ ¬ (seen → seekPraise) := by
  grind

/-! Mat.6.7 Mat.6.8 | gentile | Must the Father learn a need from the length of the prayer?
The expectation attributed to the heathens concerns hearing through many words. The Father is said to know the need before the asking. At whatever point the first petition is spoken, knowledge is already earlier than its final word. -/
theorem words (expects : Catalog.Entry → Prop)
    (known start finish : Nat)
    (custom : expects Catalog.gentile)
    (prior : known < start)
    (duration : start ≤ finish) : expects Catalog.gentile ∧ ¬ finish ≤ known := by
  grind

/-! Mat.6.9 Mat.6.10 Mat.6.11 Mat.6.12 Mat.6.13 |  | What changes after the first three petitions of the prayer?
After the address to the Father the first petitions concern his name, kingdom and will. Read temptation and deliverance as separate petitions. The request for bread this day then opens a group of four including debts, temptation and deliverance. -/
theorem petitions :
    let petitions := [("thy","name"),("thy","kingdom"),("thy","will"),("us","bread"),
   ("us","forgiveness"),("us","temptation"),("us","deliverance")]
  (petitions.take 3).all (fun p => p.1 == "thy") ∧ (petitions.drop 3).all (fun p => p.1 == "us") ∧
  (petitions.drop 3).length = 4 ∧ (petitions.drop 3).head? = some ("us","bread") := by
  decide

/-! Mat.6.12 Mat.6.14 Mat.6.15 |  | How do the two comments about forgiveness constrain the petition about debts?
The positive clause runs from forgiving others to being forgiven. The negative clause runs from withholding forgiveness to its being withheld. With a single pair of predicates for these offences the second clause supplies the converse of the first by contraposition. -/
theorem debts (forgive forgiven : Prop)
    (yes : forgive → forgiven)
    (no : ¬ forgive → ¬ forgiven) : forgive ↔ forgiven := by
  grind

/-! Mat.6.19 Mat.6.20 Mat.6.21 |  | Why does the location of treasure place the heart on one side of the comparison?
Rust, moth and theft threaten the earthly store. The other store is described as beyond their reach. If the heart follows the treasure, an account locating the heart in the exposed store and the treasure in the secure one would assign contrary properties to a single location. -/
theorem treasure (heart treasure : Nat)
    (exposed : Nat → Prop)
    (follows : heart = treasure) : ¬ (exposed heart ∧ ¬ exposed treasure) := by
  grind

/-! Mat.6.22 Mat.6.23 Mat.6.24 |  | What two combinations are ruled out by the images of the eye and the two masters?
A single eye fills the body with light and an evil eye leaves it dark. Under exclusive readings of those conditions the two cannot both govern the same body. The separate saying about serving God and mammon also excludes divided allegiance. Neither exclusion establishes that one of the alternatives is chosen. -/
theorem masters (single evil lit servesGod servesMammon : Prop)
    (lamp : single → lit)
    (dark : evil → ¬ lit)
    (masters : ¬ (servesGod ∧ servesMammon)) : single ∧ servesGod → ¬ (evil ∨ servesMammon) := by
  grind

/-! Mat.6.25 Mat.6.26 Mat.6.27 |  | What do the feeding of birds and the extra cubit rule out?
Birds are fed without sowing, reaping or gathering in barns. Anxiety cannot add even one cubit to stature. Together the examples supply a case of provision without stockpiling and a limit on what anxiety can achieve. -/
theorem birds (fed stored : Prop)
    (before after : Nat)
    (air : fed ∧ ¬ stored)
    (cubit : after < before + 1) : ¬ (fed → stored) ∧ after ≤ before := by
  grind

/-! Mat.6.28 Mat.6.29 Mat.6.30 | solomon | Does a short life exclude surpassing even Solomon’s attire?
The lilies do not toil or spin. A flower surpasses Solomon in glory, while the vegetation of the field may be in the oven tomorrow. A day’s survival beyond today cannot be made a condition for such clothing. -/
theorem lilies (glory : Talmud.Person → Nat)
    (flower : Nat)
    (tomorrow : Prop)
    (comparison : glory Catalog.solomon < flower)
    (grass : ¬ tomorrow) : ¬ ∀ n, glory Catalog.solomon < n → tomorrow := by
  grind

/-! Mat.6.31 Mat.6.32 Mat.6.33 Mat.6.34 | gentile | Is anxiety about tomorrow a further requirement for the promised provision?
The heathens are said to seek these things. The Father already knows the needs. Seeking the kingdom and justice first carries the promise of provision. Deferring tomorrow’s care does not add another condition to that promise. -/
theorem needs (seekNeeds : Catalog.Entry → Prop)
    (known first provided anxious : Prop)
    (custom : seekNeeds Catalog.gentile)
    (knowledge : known)
    (promise : first → provided) :
    first ∧ ¬ anxious → seekNeeds Catalog.gentile ∧ known ∧ provided := by
  grind

/-! Mat.7.1 Mat.7.2 Mat.7.3 Mat.7.4 Mat.7.5 |  | What happens if the measure used on another is applied to the critic first?
The same measure returns to the judge. The critic notices a mote but overlooks a larger beam. Under a common threshold that catches the smaller obstruction, the larger one also qualifies for removal. The instruction gives priority to one’s own obstruction. -/
theorem measure (threshold mote beam : Nat)
    (spots : threshold ≤ mote)
    (larger : mote < beam) : threshold ≤ beam ∧ ¬ beam < threshold := by
  omega

/-! Mat.7.6 |  | Why does the warning mention both the pearls and their owner?
The saying about dogs and swine names two losses. The pearls can be trampled and the giver can be hurt. Avoiding one harm is insufficient for avoiding the whole described danger. -/
theorem pearls (trampled attacked : Prop) : ¬ (trampled ∨ attacked) ↔ ¬ trampled ∧ ¬ attacked := by
  grind

/-! Mat.7.7 Mat.7.8 |  | What would a failure to receive, find or gain entry imply under the three assurances?
The second saying repeats the three correspondences of asking, seeking and knocking. If any of the expected results is absent, the three antecedents cannot all have been met in the same case. -/
theorem ask (ask receive seek find knock admitted : Prop)
    (one : ask → receive)
    (two : seek → find)
    (three : knock → admitted) : ¬ receive ∨ ¬ find ∨ ¬ admitted → ¬ (ask ∧ seek ∧ knock) := by
  grind

/-! Mat.7.9 Mat.7.10 Mat.7.11 |  | Which pairs are unsuitable substitutions in the comparison about gifts?
Bread and fish are the requests. Stone and serpent appear as the corresponding rejected responses. Reversing the two bad gifts would lose the particular pairings that precede the comparison with the Father’s gifts. -/
theorem fish :
    let rejected := [("bread","stone"),("fish","serpent")]
  (rejected.map Prod.fst).Nodup ∧ (rejected.map Prod.snd).Nodup ∧ ("fish","serpent") ∈ rejected ∧ ("fish","stone") ∉ rejected := by
  decide

/-! Mat.7.12 |  | Which direction of action does the rule prescribe?
The proposed test begins with what one wants from another. The prescribed act reverses the roles. A willingness to act only after the other has acted adds a condition absent from this formulation. -/
theorem exchange (desiredAction does : Nat → Nat → Prop)
    (rule : ∀ i j, desiredAction i j → does j i)
    (i j : Nat)
    (desired : desiredAction j i)
    (waiting : ¬ does j i) : does i j ∧ ¬ (does i j → does j i) := by
  grind

/-! Mat.7.13 Mat.7.14 |  | Can a choice governed only by the size of the crowd be trusted to find the way to life?
The larger company uses the broad way leading to destruction and the smaller the narrow way to life. Choosing a route with at least as many travellers as every alternative forces the broad choice in this two-route comparison. -/
theorem gates (narrow broad : Nat)
    (more : narrow < broad)
    (chooseNarrow : Bool)
    (popular : broad ≤ if chooseNarrow then narrow else broad) : chooseNarrow = false := by
  cases chooseNarrow <;> simp_all [Nat.not_le_of_gt more]

/-! Mat.7.15 Mat.7.16 Mat.7.17 Mat.7.18 Mat.7.19 Mat.7.20 |  | How can the test by fruit expose a wolf in sheep’s clothing?
Sheep’s clothing may conceal a wolf. Grapes and figs illustrate recognition by yield. A good tree gives good fruit and an evil tree cannot give it. When a tree is one or the other, good fruit settles the classification irrespective of outward appearance. -/
theorem fruit (good evil fruit : Prop)
    (alternatives : good ∨ evil)
    (yieldGood : good → fruit)
    (yieldBad : evil → ¬ fruit) : fruit ↔ good := by
  grind

/-! Mat.7.21 Mat.7.22 Mat.7.23 |  | What evidence fails to settle admission in the final exchange?
Calling the speaker Lord and reporting prophecy, exorcism and mighty works are compatible in the account with rejection. Admission requires doing the Father’s will. A rejected claimant who fails that test defeats a rule based solely on the words and reported deeds. -/
theorem address (title reports will enters : Prop)
    (criterion : enters → will)
    (claimant : title ∧ reports ∧ ¬ will) : ¬ (title ∧ reports → enters) := by
  grind

/-! Mat.7.24 Mat.7.25 Mat.7.26 Mat.7.27 |  | With identical rain, floods and winds, what distinguishes the two houses?
Both hearers face the same weather. One acts and builds on rock, the other fails to act and builds on sand. Given the two stated outcomes in that storm, standing and acting coincide among those who hear. -/
theorem foundations (hears acts stands : Prop)
    (rock : hears ∧ acts → stands)
    (sand : hears ∧ ¬ acts → ¬ stands) : hears → (stands ↔ acts) := by
  grind

/-! Mat.7.28 Mat.7.29 | jesus pharisee | What comparison explains the crowd’s response after the teaching ends?
The people are astonished at the teaching of Jesus. They distinguish his manner of teaching with authority from that of the scribes and Pharisees. Their stated distinction rules out assigning the same manner to both parties. -/
theorem authority (speaker : Talmud.Person → Nat)
    (group : Catalog.Entry → Nat)
    (authority : Nat → Prop)
    (power : authority (speaker Catalog.jesus))
    (contrast : ¬ authority (group Catalog.pharisee)) :
    speaker Catalog.jesus ≠ group Catalog.pharisee := by
  grind

end Bible.MatthewMountain

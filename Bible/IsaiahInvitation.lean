import Bible.Catalog

namespace Bible.IsaiahInvitation

/-! Isa.55.1 Isa.55.2 Isa.55.3 | david | Can the invitation be accepted by someone with no money at all?
Thirsty people are called to the waters, including those without money. The question about spending turns toward hearing and the mercies of David. For an offer without price, even a person who could not meet any positive price has enough to accept. -/
theorem price (covenantOf : Talmud.Person → Prop)
    (promise : covenantOf Catalog.david)
    (money price : Nat)
    (poor : money = 0)
    (free : price = 0) :
    covenantOf Catalog.david ∧ price ≤ money ∧ ∀ p : Nat, 0 < p → ¬ p ≤ money := by
  exact ⟨promise,by omega,by omega⟩

/-! Isa.55.3 Isa.55.4 Isa.55.5 | david gentile israel | Does calling a nation require previous acquaintance with it?
The covenant with the mercies of David leads to the witness and leader for the nations. Nations previously unknown run at the call because of the Holy One of Israel. Prior familiarity therefore cannot be a prerequisite of the invitation. -/
theorem calling (merciesOf holyOneOf : Talmud.Person → Prop)
    (leaderFor : Catalog.Entry → Prop)
    (known called : Nat → Prop)
    (covenant : merciesOf Catalog.david)
    (witness : leaderFor Catalog.gentile)
    (reason : holyOneOf Catalog.israel)
    (nation : ∃ n, ¬ known n ∧ called n) :
    merciesOf Catalog.david ∧ leaderFor Catalog.gentile ∧ holyOneOf Catalog.israel ∧ ¬ (∀ n, called n → known n) := by
  grind

/-! Isa.55.6 Isa.55.7 Isa.55.8 Isa.55.9 |  | Is abandonment of a course enough to describe the requested return?
The hearer is to seek while the Lord is near. The wicked person is to leave both the way and the thought and return for mercy. A change of conduct that deliberately retains the named thought fails this combined instruction. -/
theorem ways (responds leavesWay leavesThought returns : Prop)
    (instruction : responds → leavesWay ∧ leavesThought ∧ returns) :
    leavesWay ∧ ¬ leavesThought → ¬ responds := by
  grind

/-! Isa.55.10 Isa.55.11 |  | How does the comparison with rain explain a word accomplishing its purpose?
Rain and snow water the earth, growth follows, and the same crop supplies seed and bread. The comparison to a word sent on a mission uses the completed purpose. If those two products jointly mark completion, withholding either would interrupt the sequence. -/
theorem rain (falls wet grows seed bread : Prop)
    (water : falls → wet)
    (soil : wet → grows)
    (crop : grows → seed ∧ bread) : ¬ seed ∨ ¬ bread → ¬ falls := by
  grind

/-! Isa.55.12 Isa.55.13 |  | Does one replacement account for both changes of vegetation?
The people go out in joy and the trees clap their hands. Fir and myrtle replace different earlier growths. A map recording only the first change could not supply both distinct results. -/
theorem sign (transforms : Nat → Nat)
    (shrub nettle fir myrtle : Nat)
    (first : transforms shrub = fir)
    (second : transforms nettle = myrtle)
    (distinct : fir ≠ myrtle) : shrub ≠ nettle := by
  grind

/-! Isa.56.1 Isa.56.2 Isa.56.3 Isa.56.4 Isa.56.5 |  | What makes an enduring name possible without children?
The opening joins justice to keeping the sabbath. The eunuch who keeps the covenant and chooses what pleases the Lord is promised a name better than sons and daughters. The promise therefore applies even where descent cannot carry the name. -/
theorem name (qualified named children : Nat → Prop)
    (promise : ∀ p, qualified p → named p)
    (one : ∃ p, qualified p ∧ ¬ children p) : ¬ (∀ p, named p → children p) := by
  grind

/-! Isa.56.6 Isa.56.7 Isa.56.8 | israel | Can the gathering of the scattered of Israel exclude every stranger from the house of prayer?
The children of strangers who adhere, keep the sabbath and hold the covenant are brought to the mountain. This is joined to a further gathering by the one who gathers Israel. A qualifying stranger suffices to disprove that exclusion. -/
theorem stranger (gathers : Talmud.Person → Prop)
    (stranger adheres keeps admitted : Nat → Prop)
    (people : gathers Catalog.israel)
    (house : ∀ p, stranger p → adheres p → keeps p → admitted p) :
    gathers Catalog.israel ∧ ((∃ p, stranger p ∧ adheres p ∧ keeps p) → ¬ (∀ p, admitted p → ¬ stranger p)) := by
  grind

/-! Isa.56.9 Isa.56.10 Isa.56.11 Isa.56.12 |  | What happens to warning if all the watchmen share the same failure?
The call to the beasts is followed by blind watchmen and dogs unable to bark. The shepherds pursue gain and plan further drinking. No increase in the number of watchers fixes a failure attributed to every one of them. -/
theorem watchmen (onWatch warns : Nat → Prop)
    (silent : ∀ p, onWatch p → ¬ warns p) : ¬ ∃ p, onWatch p ∧ warns p := by
  grind

/-! Isa.57.1 Isa.57.2 |  | What is the contrast between the response of the survivors and the fate of the just?
No one takes the loss to heart, and the upright is described as entering peace. A death ignored by those left behind can still be the occasion of rest for the one taken away. -/
theorem rest (regarded rests : Nat → Prop)
    (just : Nat)
    (absent : ¬ regarded just)
    (peace : rests just) : ¬ (∀ p, rests p → regarded p) := by
  grind

/-! Isa.57.3 Isa.57.4 Isa.57.5 Isa.57.6 Isa.57.7 Isa.57.8 |  | Does the worship under the tree describe every site in the charge?
The accusation names green trees, the torrent, a high mountain and a place behind the door. The portion by the torrent and the libations there supply a second setting if it differs from the hilltop. The proof states that difference as a premise. -/
theorem torrent (rites : Nat → Prop)
    (brook hill : Nat)
    (pour : rites brook)
    (offer : rites hill)
    (apart : brook ≠ hill) : ∃ a b, rites a ∧ rites b ∧ a ≠ b := by
  exact ⟨_,_,pour,offer,apart⟩

/-! Isa.57.9 Isa.57.10 Isa.57.11 Isa.57.12 Isa.57.13 |  | Does weariness necessarily bring the journeys to an end?
Ointment and distant messengers are followed by the weariness of many ways. The accused keeps going. When the appeal comes, the wind carries off the assembled helpers. Persistence thus does not secure the expected help. -/
theorem weary (weary persists helped : Prop)
    (road : weary ∧ persists)
    (wind : ¬ helped) : ¬ (weary → ¬ persists) ∧ ¬ (persists → helped) := by
  grind

/-! Isa.57.14 Isa.57.15 Isa.57.16 Isa.57.17 Isa.57.18 |  | Does dwelling on high prevent dwelling with the contrite?
Removing obstacles from the way precedes the promise to revive the humble. The speaker locates himself both on high and with the contrite. The later account of anger and healing likewise distinguishes two phases of care. -/
theorem contrite (high near revives : Prop)
    (dwelling : high ∧ near)
    (aim : near → revives) : revives ∧ ¬ (high → ¬ near) := by
  grind

/-! Isa.57.19 Isa.57.20 Isa.57.21 |  | Which distinction prevents a conflict between the double promise of peace and the restless sea?
Near and far describe distance. The denial of peace concerns wickedness, compared to a sea that cannot rest. If the peace is received by both groups without exception, neither group can contain a person still under that denial. The restriction on the recipients becomes visible. -/
theorem restless (near far peace wicked : Nat → Prop)
    (promise : ∀ p, near p ∨ far p → peace p)
    (sea : ∀ p, wicked p → ¬ peace p) : ∀ p, wicked p → ¬ near p ∧ ¬ far p := by
  grind

/-! Isa.58.1 Isa.58.2 Isa.58.3 Isa.58.4 Isa.58.5 | israel | What prevents the outward signs of fasting from settling the question of acceptance?
The trumpet call concerns the sins of Jacob’s house. Daily inquiry and an afflicted posture coexist with pressing debtors, quarrels and violence. Under the warning against such a fast, outward observance does not entail acceptance. -/
theorem fast (outward strife chosen : Talmud.Person → Prop)
    (complaint : outward Catalog.israel)
    (reason : strife Catalog.israel)
    (warning : ∀ h, strife h → ¬ chosen h) : ¬ (∀ h, outward h → chosen h) := by
  grind

/-! Isa.58.6 Isa.58.7 Isa.58.8 Isa.58.9 |  | What requirement remains after the oppressive bonds are removed?
Release of the burdened is followed by sharing bread, lodging the homeless and clothing those in need. An account of the chosen fast that includes both demands cannot treat release alone as enough when hospitality is refused. -/
theorem hospitality (released bread shelter clothing fulfilled : Prop)
    (need : fulfilled → released ∧ bread ∧ shelter ∧ clothing) :
    released ∧ (¬ bread ∨ ¬ shelter ∨ ¬ clothing) → ¬ fulfilled := by
  grind

/-! Isa.58.9 Isa.58.10 Isa.58.11 Isa.58.12 |  | What does the fountain add to the promise of a watered garden?
Removing oppression and satisfying the hungry precede the promise of guidance, a watered garden and a fountain whose waters never fail. Being watered at one moment is weaker than a supply continuing through all later moments. The next verse extends the image of repair to the ruins. -/
theorem spring (start : Nat) : ∃ wet : Nat → Prop, wet start ∧ ¬ (∀ t, start ≤ t → wet t) := by
  exact ⟨fun t => t = start,rfl,fun h => Nat.succ_ne_self start (h (start+1) (Nat.le_succ start))⟩

/-! Isa.58.13 Isa.58.14 | israel | Is calling the sabbath delightful the entire condition attached to Jacob’s inheritance?
The conditional also concerns honouring the day and refraining from one’s own pursuits. Under the stated promise, failure to receive the inheritance while delight and honour are assumed forces the remaining condition to fail. -/
theorem sabbath (delight honour restraint : Prop)
    (inheritsFrom : Talmud.Person → Prop)
    (promise : delight ∧ honour ∧ restraint → inheritsFrom Catalog.israel) :
    delight ∧ honour ∧ ¬ inheritsFrom Catalog.israel → ¬ restraint := by
  grind

/-! Isa.59.1 Isa.59.2 Isa.59.3 Isa.59.4 |  | Why does the lack of an answer fail to prove an inability to hear?
The opening denies a shortened hand or a heavy ear and gives separation by injustice as the explanation. Blood, falsehood and failed appeals to justice illustrate the breach. The account can therefore include capacity to hear alongside an unanswered plea. -/
theorem distance (able separated answered : Prop)
    (ear : able)
    (wrongs : separated)
    (effect : separated → ¬ answered) : ¬ (¬ answered → ¬ able) := by
  grind

/-! Isa.59.5 Isa.59.6 Isa.59.7 Isa.59.8 |  | Can the product of an unjust act be treated as an adequate covering?
Eggs and webs illustrate work producing danger or providing no clothing. The account then describes crooked paths whose users do not know peace. A person travelling such a path cannot use the absence of peace as proof that no work has been done. -/
theorem web (works crooked peace : Nat → Prop)
    (worker : ∃ p, works p ∧ crooked p)
    (road : ∀ p, crooked p → ¬ peace p) : ¬ (∀ p, ¬ peace p → ¬ works p) := by
  grind

/-! Isa.59.9 Isa.59.10 Isa.59.11 Isa.59.12 Isa.59.13 Isa.59.14 Isa.59.15 |  | Why does noon fail to settle whether the speakers can find their way?
They await light yet grope for the wall at noon and lament that judgment is far away. The confession names falsehood and truth fallen in the street. A time with daylight but no ability to navigate is the case needed to separate the two images. -/
theorem noon (daylight grope seeWay : Nat → Prop)
    (noon : Nat)
    (account : daylight noon ∧ grope noon)
    (blind : ∀ t, grope t → ¬ seeWay t) : ¬ (∀ t, daylight t → seeWay t) := by
  grind

/-! Isa.59.15 Isa.59.16 Isa.59.17 Isa.59.18 Isa.59.19 |  | What changes when no human intervenes?
The absence of an advocate is followed by the action of the Lord’s own arm. Breastplate, helmet and cloak lead into the recompense of the islands and the comparison with a driven stream. The absence of a human helper does not entail absence of rescue. -/
theorem armour (helper : Nat → Prop)
    (rescue : Prop)
    (alone : ¬ ∃ p, helper p)
    (arm : rescue) : ¬ (rescue → ∃ p, helper p) := by
  grind

/-! Isa.59.20 Isa.59.21 | jerusalem israel | How many generations are named before the promise continues for ever?
The redeemer comes to Sion and to those returning from iniquity in Jacob. The words remain in the mouth of the hearer, the seed and the seed’s seed. Numbering the hearer zero yields three explicitly named positions and no last generation under the continuing promise. -/
theorem generations (comesTo : Catalog.Entry → Talmud.Person → Prop)
    (words : Nat → Prop)
    (arrival : comesTo Catalog.jerusalem Catalog.israel)
    (covenant : ∀ n, words n) :
    comesTo Catalog.jerusalem Catalog.israel ∧ words 0 ∧ words 1 ∧ words 2 ∧ ¬ ∃ n, ∀ k, n < k → ¬ words k := by
  exact ⟨arrival,covenant _,covenant _,covenant _,fun ⟨n,h⟩ => h (n+1) (Nat.lt_succ_self n) (covenant _)⟩

/-! Isa.60.1 Isa.60.2 Isa.60.3 Isa.60.4 Isa.60.5 | jerusalem gentile | How can darkness over the peoples coexist with light for their journey?
Jerusalem is addressed as the place where glory rises. Nations walk by that light and wealth from the sea comes there. Light guiding those who approach may be located at their destination even when their starting point is dark. -/
theorem rising (shines : Catalog.Entry → Prop)
    (walkBy comesTo : Catalog.Entry → Catalog.Entry → Prop)
    (dawn : shines Catalog.jerusalem)
    (nations : walkBy Catalog.gentile Catalog.jerusalem)
    (gathering : comesTo Catalog.gentile Catalog.jerusalem) :
    ∃ city, shines city ∧ walkBy Catalog.gentile city ∧ comesTo Catalog.gentile city ∧ city ≠ Catalog.gentile := by
  exact ⟨_,dawn,nations,gathering,by decide⟩

/-! Isa.60.6 Isa.60.7 | midian ephah-h5891j sheba kedar nebaioth | Which names accompany the camels, and which the flocks and rams?
The dromedaries of Madian and Epha precede gold and frankincense brought from Saba. The flocks of Cedar and rams of Nabaioth are gathered for the altar. The first list uses three place keys and the second two ancestral keys for the groups. -/
theorem caravans :
    let caravan := [Catalog.midian,Catalog.«ephah-h5891j»,Catalog.sheba]
  let herds := [Catalog.kedar,Catalog.nebaioth]
  caravan.Nodup ∧ herds.Nodup ∧ caravan.length + herds.length = 5 ∧ caravan[2]? = some Catalog.sheba := by
  decide

/-! Isa.60.8 Isa.60.9 | tarshish israel | What would be missing in a cargo register containing only silver and gold?
The cloud and dove comparisons introduce the ships of the sea, indexed by Tharsis. Their purpose is to bring sons from afar with their silver and gold for the Holy One of Israel. The named passengers make an inventory of metals alone incomplete. -/
theorem cargo (serves : Catalog.Entry → Talmud.Person → Prop)
    (people silver gold : Catalog.Entry → Prop)
    (voyage : serves Catalog.tarshish Catalog.israel)
    (manifest : people Catalog.tarshish ∧ silver Catalog.tarshish ∧ gold Catalog.tarshish) :
    ∃ f, serves f Catalog.israel ∧ silver f ∧ gold f ∧ ¬ (silver f ∧ gold f → ¬ people f) := by
  grind

/-! Isa.60.10 Isa.60.11 Isa.60.12 | gentile | Do the continuously open gates eliminate the warning about a nation refusing service?
The children of strangers repair walls and the gates are to stay open for the wealth of the nations. The next warning still concerns refusal to serve. Access through the gates at every hour can coexist with a condition on survival. -/
theorem gates (admits : Catalog.Entry → Nat → Prop)
    (refuses perishes : Catalog.Entry → Prop)
    (gates : ∀ t, admits Catalog.gentile t)
    (warning : ∀ n, refuses n → perishes n) :
    refuses Catalog.gentile → ∀ t, admits Catalog.gentile t ∧ perishes Catalog.gentile := by
  exact fun h t => ⟨gates t,warning _ h⟩

/-! Isa.60.13 Isa.60.14 Isa.60.15 Isa.60.16 | lebanon jerusalem israel gentile | What unites the trees from Libanus, the homage of former enemies and the gifts of the Gentiles?
The trees adorn the sanctuary. Those who afflicted the city call it Sion of the Holy One of Israel. The city is sustained by the nations and recognizes the Mighty One of Jacob. The same recipient can be identified through all three relations. -/
theorem recognition (adorns supplies : Catalog.Entry → Catalog.Entry → Prop)
    (cityOf : Catalog.Entry → Talmud.Person → Prop)
    (wood : adorns Catalog.lebanon Catalog.jerusalem)
    (name : cityOf Catalog.jerusalem Catalog.israel)
    (nations : supplies Catalog.gentile Catalog.jerusalem) :
    ∃ c, adorns Catalog.lebanon c ∧ cityOf c Catalog.israel ∧ supplies Catalog.gentile c := by
  exact ⟨_,wood,name,nations⟩

/-! Isa.60.17 Isa.60.18 |  | Which two materials occur as both replacements and things replaced?
Brass replaces wood and yields to gold. Iron replaces stones and yields to silver. Reading the four substitutions together gives exactly two intermediate materials before the new names for walls and gates. -/
theorem metals :
    let changes := [("brass","gold"),("iron","silver"),("wood","brass"),("stones","iron")]
  let given := changes.map Prod.snd
  (changes.map Prod.fst).filter given.contains = ["brass","iron"] := by
  decide

/-! Isa.60.19 Isa.60.20 Isa.60.21 Isa.60.22 |  | What lights the city when day and night no longer supply its measure?
The Lord is named as lasting light. Mourning ends and even the smallest grows to a thousand in its time. Under the promise of continuous light, there is no last lit day even if a particular day is appointed for the growth. -/
theorem sun (light : Nat → Prop)
    (growth : Nat)
    (perpetual : ∀ d, light d) : ∀ d, ∃ u, d < u ∧ growth ≤ u ∧ light u := by
  exact fun d => ⟨max (d+1) growth,by omega,Nat.le_max_right _ _,perpetual _⟩

end Bible.IsaiahInvitation

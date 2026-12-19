import Bible.Catalog

namespace Bible.EzekielVine

/-! Ezk.13.1 Ezk.13.2 Ezk.13.3 Ezk.13.4 Ezk.13.5 Ezk.13.6 Ezk.13.7 | israel | Can use of the formula of a messenger prove that a prophet was sent?
The prophets described in Israel follow their own spirit. Like foxes among ruins they leave the breach open. They claim a word while the speaker denies sending them. A claimant lacking both commission and defensive work defeats the inference from the formula to either qualification. -/
theorem source (claim sent repaired : Talmud.Person → Nat → Prop)
    (falseProphet : ∃ p, claim Catalog.israel p ∧ ¬ sent Catalog.israel p ∧ ¬ repaired Catalog.israel p) :
    ¬ ∀ p, claim Catalog.israel p → sent Catalog.israel p ∨ repaired Catalog.israel p := by
  grind

/-! Ezk.13.8 Ezk.13.9 | israel | Which of three forms of standing remains for a prophet under this sentence?
The false vision brings exclusion from the council, the written register of Israel and entry into the land. The three denials together exclude any one of the three routes, even if the routes would otherwise be independent. -/
theorem register (council listed enter : Talmud.Person → Nat → Prop)
    (falseVision : Nat → Prop)
    (sentence : ∀ p, falseVision p → ¬ council Catalog.israel p ∧ ¬ listed Catalog.israel p ∧ ¬ enter Catalog.israel p) :
    ∀ p, council Catalog.israel p ∨ listed Catalog.israel p ∨ enter Catalog.israel p → ¬ falseVision p := by
  grind

/-! Ezk.13.10 Ezk.13.11 Ezk.13.12 Ezk.13.13 Ezk.13.14 Ezk.13.15 Ezk.13.16 | israel jerusalem | What do rain, hail and wind test about the claim of peace in Jerusalem?
A flimsy wall is coated while peace is announced. The downpour and storm bring it down and expose the foundation. In the image, surviving that test would be necessary for reliable protection. The coating and the prophets’ assurances can both be present when protection fails. -/
theorem plaster (announce : Talmud.Person → Catalog.Entry → Prop)
    (coated rain hail wind stands safe : Prop)
    (word : announce Catalog.israel Catalog.jerusalem)
    (scene : coated ∧ rain ∧ hail ∧ wind)
    (testWall : coated ∧ rain ∧ hail ∧ wind → ¬ stands)
    (need : safe → stands) : announce Catalog.israel Catalog.jerusalem ∧ coated ∧ ¬ safe := by
  grind

/-! Ezk.13.17 Ezk.13.18 Ezk.13.19 Ezk.13.20 Ezk.13.21 |  | What does release require if there is more than one means of capture?
The sewing of cushions and coverings accompanies false verdicts for bread and barley. Both means of capture are torn away. If a captive could still be held by either, eliminating both leaves no one held in that manner. -/
theorem release (cushion covering held : Nat → Prop)
    (means : ∀ p, held p → cushion p ∨ covering p)
    (torn : ∀ p, ¬ cushion p ∧ ¬ covering p) : ¬ ∃ p, held p := by
  grind

/-! Ezk.13.19 Ezk.13.22 Ezk.13.23 |  | How do the lies reverse the effects that the speech should have had?
An undeserved death sentence saddens the just, while false reassurance strengthens someone in evil. The latter is hindered from turning and living. When both effects occur, correcting just one leaves at least one harm. The final promise removes the practice of divination itself. -/
theorem inverted (grief encouragement : Prop)
    (both : grief ∧ encouragement) :
    ∀ stopGrief stopEncouragement : Prop, (¬ (grief ∧ ¬ stopGrief) ∧ ¬ (encouragement ∧ ¬ stopEncouragement)) ↔ (stopGrief ∧ stopEncouragement) := by
  grind

/-! Ezk.14.1 Ezk.14.2 Ezk.14.3 Ezk.14.4 Ezk.14.5 | israel | Can sitting before the prophet demonstrate that an elder has turned from idols?
Israel’s elders sit for an inquiry while carrying the stumbling block in their hearts. The answer addresses precisely that hidden allegiance. Their presence supplies a witness against treating attendance as sufficient evidence of repentance. -/
theorem inquiry (elder : Talmud.Person → Nat → Prop)
    (attends attached : Nat → Prop)
    (inquiry : ∃ p, elder Catalog.israel p ∧ attends p ∧ attached p) :
    ¬ ∀ p, elder Catalog.israel p → attends p → ¬ attached p := by
  grind

/-! Ezk.14.6 Ezk.14.7 Ezk.14.8 | israel | Does the call to turn and the warning about inquiry leave an exception for the stranger?
The warning to Israel applies both to a member of the house and to a sojourning proselyte who separates himself and comes with idols. Under those conditions switching the category of the inquirer cannot evade the stated answer. -/
theorem stranger (member stranger : Talmud.Person → Nat → Prop)
    (idols inquires answered : Nat → Prop)
    (house : ∀ p, member Catalog.israel p → idols p → inquires p → answered p)
    (guest : ∀ p, stranger Catalog.israel p → idols p → inquires p → answered p) :
    ∀ p, idols p → inquires p → ¬ answered p → ¬ member Catalog.israel p ∧ ¬ stranger Catalog.israel p := by
  grind

/-! Ezk.14.9 Ezk.14.10 Ezk.14.11 | israel | Does assigning the same iniquity to the inquirer and the erring prophet shift it all onto the latter?
The prophet is removed from Israel. Both bear their iniquity, with the aim that the people cease to stray. Equal positive assessments leave each liable, so substituting one bearer for both loses a charge. -/
theorem paired (charge : Talmud.Person → Nat → Nat)
    (client prophet : Nat)
    (different : client ≠ prophet)
    (same : charge Catalog.israel client = charge Catalog.israel prophet)
    (liable : 0 < charge Catalog.israel prophet) :
    ∃ p, p ≠ prophet ∧ 0 < charge Catalog.israel p ∧ charge Catalog.israel p + charge Catalog.israel prophet > charge Catalog.israel prophet := by
  exact ⟨client,different,by omega,by omega⟩

/-! Ezk.14.12 Ezk.14.13 Ezk.14.14 Ezk.14.15 Ezk.14.16 Ezk.14.17 Ezk.14.18 Ezk.14.19 Ezk.14.20 | noah daniel job | How far does the righteousness of Noe, Daniel and Job extend under each of the four trials?
The oracle successively considers famine, harmful beasts, sword and pestilence. Even the three named just men are said to deliver their own lives. The cases explicitly denying rescue of children preclude a general rule that the parent’s deliverance covers the household. -/
theorem threeMen (saved childSpared : Talmud.Person → Fin 4 → Prop)
    (own : ∀ p ∈ [Catalog.noah,Catalog.daniel,Catalog.job], ∀ t, saved p t)
    (lastTrial : ∀ p ∈ [Catalog.noah,Catalog.daniel,Catalog.job], ¬ childSpared p 3) :
    ∀ p ∈ [Catalog.noah,Catalog.daniel,Catalog.job], ¬ ∀ t, saved p t → childSpared p t := by
  intro p hp universal
  exact lastTrial p hp (universal 3 (own p hp 3))

/-! Ezk.14.20 Ezk.14.21 Ezk.14.22 Ezk.14.23 | jerusalem noah daniel job | Can the arrival of survivors with children coexist with the preceding limit on personal deliverance?
Jerusalem meets four judgements, yet survivors bring sons and daughters, whose conduct is seen. The earlier denial concerns rescue by someone else’s justice. An arriving family need not owe its survival to any of the named three. The relations are logically distinct. -/
theorem children (arrives : Catalog.Entry → Nat → Prop)
    (family : ∃ p, arrives Catalog.jerusalem p) :
    ∃ savedBy : Nat → Talmud.Person → Prop, ∃ p, arrives Catalog.jerusalem p ∧ ¬ savedBy p Catalog.noah ∧ ¬ savedBy p Catalog.daniel ∧ ¬ savedBy p Catalog.job := by
  obtain ⟨p,h⟩ := family
  exact ⟨fun _ _ => False,p,h,id,id,id⟩

/-! Ezk.15.1 Ezk.15.2 Ezk.15.3 Ezk.15.4 Ezk.15.5 |  | What premise makes the argument from whole vine wood to burnt wood work?
The vine wood is judged unfit even for a peg to hold a vessel. Both ends burn and the middle is charred. The inference relies on the premise that damage cannot confer the required suitability. With that premise, fitness after burning would contradict the initial assessment. -/
theorem less (whole charred peg : Prop)
    (initial : ¬ whole)
    (damage : charred → whole)
    (requiresWood : peg → charred) : ¬ charred ∧ ¬ peg := by
  grind

/-! Ezk.15.6 Ezk.15.7 Ezk.15.8 | jerusalem | Does coming out of one fire imply safety for the inhabitants of Jerusalem?
The comparison to vine wood ends in a second fire and a desolate land. If those leaving one fire encounter another, and safety requires escaping that second fire, getting out of the first is insufficient for safety. -/
theorem fires (leaves consumed safe : Catalog.Entry → Nat → Prop)
    (second : ∀ p, leaves Catalog.jerusalem p → consumed Catalog.jerusalem p)
    (security : ∀ p, safe Catalog.jerusalem p → ¬ consumed Catalog.jerusalem p) :
    ∀ p, leaves Catalog.jerusalem p → ¬ safe Catalog.jerusalem p := by
  grind

/-! Ezk.16.1 Ezk.16.2 Ezk.16.3 Ezk.16.4 Ezk.16.5 Ezk.16.44 Ezk.16.45 | jerusalem canaan amorites heth | How does the proverb about mother and daughter return to the opening address?
The charge to Jerusalem begins with birth in Chanaan, an Amorrhite father and a Cethite mother, indexed through Heth. The unwashed and unpitied infant belongs to the personification. The proverb repeats both parental descriptions. Comparing those terms requires no claim about the biological parents of individual residents. -/
theorem origins :
    let opening := (Catalog.jerusalem.slug,Catalog.canaan.slug,(Catalog.amorites.slug,Catalog.heth.slug))
  let proverb := (Catalog.heth.slug,Catalog.amorites.slug)
  opening.2.2 = proverb.swap ∧ opening.1 ≠ opening.2.1 ∧ proverb.1 ≠ proverb.2 := by
  decide

/-! Ezk.16.4 Ezk.16.5 Ezk.16.6 Ezk.16.7 Ezk.16.8 Ezk.16.9 |  | Can the later washing in water belong to the neglected infant’s birth care?
At birth there was no washing. The first passing brought the command to live, growth intervened, and a later passing brought covenant and cleansing. A first wash following those events cannot coincide with the birth even if the covenant and washing share a date. -/
theorem washing (birth first growth covenant wash : Nat)
    (sequenceOfLife : birth ≤ first ∧ first < growth ∧ growth < covenant ∧ covenant ≤ wash) :
    birth + 2 ≤ wash ∧ first < wash := by
  omega

/-! Ezk.16.10 Ezk.16.11 Ezk.16.12 Ezk.16.13 Ezk.16.14 Ezk.16.15 |  | Why does renown for beauty give no proof of its independent origin?
Clothing, ornaments, crown and food precede the queen’s renown. Beauty is credited to the giver’s adornment, after which trust is placed in that beauty. Even a causal link from adornment to renown does not show that renown would persist without adornment. -/
theorem renown : ¬ ∀ fame : Bool → Prop, fame true → fame false := by
  intro h
  exact Bool.noConfusion (h (fun gift => gift = true) rfl)

/-! Ezk.16.13 Ezk.16.16 Ezk.16.17 Ezk.16.18 Ezk.16.19 |  | Which foods recur when gifts are redirected to the images?
Garments become shrines and coverings, and gold and silver are made into images. Flour, honey and oil first appear as food and then as an offering. Reversing the last two in the description changes the order while leaving the complete selection intact. -/
theorem gifts :
    let food := ["fine flour","honey","oil"]
  let offering := ["fine flour","oil","honey"]
  food ≠ offering ∧ food.all offering.contains ∧ offering.all food.contains := by
  decide

/-! Ezk.16.20 Ezk.16.21 Ezk.16.22 Ezk.16.23 Ezk.16.24 Ezk.16.25 Ezk.16.43 |  | Which earlier scene makes the failure of memory a repeated charge?
The sacrifice of sons and daughters is followed by the charge of forgetting the blood and helplessness of youth. The public structures in the streets follow. The verdict again attributes provocation to forgetting youth. The two occurrences bracket the description of the streets. -/
theorem forgotten :
    let reproaches := [22,43]
  let streets := [24,25]
  streets.all (fun v => reproaches.head! < v && v < reproaches.getLast!) = true := by
  decide

/-! Ezk.16.26 Ezk.16.27 Ezk.16.28 Ezk.16.29 Ezk.16.30 | egypt philistia assyria chaldea canaan | Which neighbours are associated with continued dissatisfaction and which with shame?
The figure turns to Egypt, faces the daughters of the Philistines, then turns to Assyria and to Chaldeans in Chanaan. The last two recourses leave dissatisfaction, while the Philistines are described as ashamed. The first and last named partners have different keys even though both are drawn into the same charge. -/
theorem neighbours (turned ashamed satisfied : Catalog.Entry → Prop)
    (inLand : Catalog.Entry → Catalog.Entry → Prop)
    (egyptian : turned Catalog.egypt)
    (reaction : ashamed Catalog.philistia)
    (later : turned Catalog.assyria ∧ ¬ satisfied Catalog.assyria)
    (last : turned Catalog.chaldea ∧ inLand Catalog.chaldea Catalog.canaan ∧ ¬ satisfied Catalog.chaldea) :
    turned Catalog.egypt ∧ ashamed Catalog.philistia ∧ Catalog.egypt.slug ≠ Catalog.chaldea.slug ∧ ∃ x y, x.slug ≠ y.slug ∧ turned x ∧ turned y ∧ inLand y Catalog.canaan ∧ ¬ satisfied x ∧ ¬ satisfied y := by
  exact ⟨egyptian,reaction,by decide,Catalog.assyria,Catalog.chaldea,by decide,later.1,last.1,last.2.1,later.2,last.2.2⟩

/-! Ezk.16.30 Ezk.16.31 Ezk.16.32 Ezk.16.33 Ezk.16.34 |  | In which direction do the gifts move in the comparison with hire?
Public houses and the bringing in of strangers frame a reversal of the ordinary payment described in the passage. Jerusalem gives hire to attract others and receives none. Positive outgoing gifts with zero incoming gifts are incompatible with net receipt. -/
theorem payment (give receive : Nat)
    (hire : 0 < give)
    (noneReceived : receive = 0) : give - receive = give ∧ ¬ give ≤ receive := by
  omega

/-! Ezk.16.35 Ezk.16.36 Ezk.16.37 Ezk.16.38 Ezk.16.39 Ezk.16.40 Ezk.16.41 Ezk.16.42 |  | Does a former recipient of hire escape the assembly against the city?
The indictment joins expenditure and bloodshed. Those loved as well as those hated are gathered. Stripping, destruction and burning end the payments, followed by the end of indignation. The assembly contains the loved even without deciding whether anyone moved between the two groups. -/
theorem gathering (loved hated assembled : Nat → Prop)
    (callAll : ∀ p, loved p ∨ hated p → assembled p)
    (former : ∃ p, loved p) : ∃ p, loved p ∧ assembled p := by
  obtain ⟨p,h⟩ := former
  exact ⟨p,h,callAll p (.inl h)⟩

/-! Ezk.16.46 Ezk.16.47 Ezk.16.48 Ezk.16.49 Ezk.16.50 Ezk.16.51 Ezk.16.52 | sodom jerusalem samaria | How can the two sisters fare better by comparison while the text still charges Sodom with wrongdoing?
Samaria is on the left, Sodom on the right. Pride, abundance and refusal to help the poor are charged against Sodom. Samaria is said to have done less than half as much as Jerusalem. Reading the comparisons numerically gives both a strict ranking below Jerusalem and positive fault for Sodom, without ranking the sisters against one another. -/
theorem sisters (fault : Catalog.Entry → Nat)
    (younger : 0 < fault Catalog.sodom ∧ fault Catalog.sodom < fault Catalog.jerusalem)
    (elder : 2 * fault Catalog.samaria < fault Catalog.jerusalem) :
    fault Catalog.samaria < fault Catalog.jerusalem ∧ fault Catalog.sodom ≠ 0 ∧ fault Catalog.jerusalem ≥ 2 := by
  omega

/-! Ezk.16.53 Ezk.16.54 Ezk.16.55 Ezk.16.56 Ezk.16.57 Ezk.16.58 | sodom samaria jerusalem syria philistia | Which three places are promised restoration, and who is said to reproach the city?
Return to an earlier state is repeated for Sodom, Samaria and Jerusalem with their daughters. Pride once excluded mention of Sodom. When shame is exposed, daughters of Syria and of Palestine are named among the reproachers. The explicit rosters play different roles. -/
theorem threeReturns :
    let returns := [Catalog.sodom.slug,Catalog.samaria.slug,Catalog.jerusalem.slug]
  let reproach := [Catalog.syria.slug,Catalog.philistia.slug]
  returns.length = 3 ∧ reproach.length = 2 ∧ returns.any reproach.contains = false := by
  decide

/-! Ezk.16.59 Ezk.16.60 Ezk.16.61 Ezk.16.62 Ezk.16.63 |  | Can an everlasting covenant be evidence that the earlier oath was kept by the city?
The oath was despised and the covenant broken. The speaker nevertheless remembers the covenant of youth and promises an everlasting covenant, followed by recognition, shame and forgiveness. A new undertaking consistent with the earlier breach blocks that inference. -/
theorem covenant (kept remembered established known : Prop)
    (breach : ¬ kept)
    (memory : remembered)
    (promise : remembered → established)
    (result : established → known) : known ∧ ¬ (established → kept) := by
  grind

end Bible.EzekielVine

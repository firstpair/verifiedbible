import Bible.Catalog

namespace Bible.SirachWork

/-! Sir.34.1 Sir.34.2 Sir.34.3 Sir.34.4 Sir.34.5 Sir.34.6 Sir.34.7 Sir.34.8 |  | What exactly does the exception in the warning against trusting dreams permit us to infer?
Shadows and reflections illustrate the weakness of resemblance as evidence. The warning allows an exception for a vision sent from above, then contrasts the reliable word of the law. Under that warning a trusted dream requires the exception. The wording does not compel trust in everything presented as a dream. -/
theorem vision (dream sent trusts : Nat → Prop)
    (rule : ∀ d, dream d → ¬ sent d → ¬ trusts d) : ∀ d, dream d ∧ trusts d → sent d := by
  grind

/-! Sir.34.9 Sir.34.10 Sir.34.11 Sir.34.12 Sir.34.13 |  | How does the speaker’s own journey illustrate the pairing of experience and trial?
The argument commends learning through experience. The speaker then reports observing many customs in travel and surviving danger of death. One journey can supply both knowledge and danger, even when the traveller returns safely. -/
theorem journey (learned endangered returned : Nat → Prop)
    (journey : Nat)
    (report : learned journey ∧ endangered journey ∧ returned journey) :
    ¬ ∀ j, learned j → returned j → ¬ endangered j := by
  grind

/-! Sir.34.13 Sir.34.14 Sir.34.15 Sir.34.16 Sir.34.17 Sir.34.18 Sir.34.19 Sir.34.20 |  | Do the images of protection require an absence of trials?
The speaker has just described deliverance from danger. Hope and blessing are then linked with a stay against falling and a raising up of the soul. If a person in danger is upheld, protection can be present in a trial. A rule equating protection with never facing danger would fail in that case. -/
theorem rescued (danger rescued upheld : Nat → Prop)
    (one : ∃ p, danger p ∧ rescued p)
    (means : ∀ p, rescued p → upheld p) : ∃ p, upheld p ∧ danger p := by
  grind

/-! Sir.34.21 Sir.34.22 Sir.34.23 Sir.34.24 Sir.34.25 Sir.34.26 Sir.34.27 |  | Can an offering become acceptable merely because the giver calls it a sacrifice?
Goods wrongfully obtained stain the offering. Bread is the livelihood of the needy and withholding a worker’s wages is compared to bloodshed. When the gift comes from wages withheld, its designation as an offering cannot remove the obstacle of unjust acquisition. -/
theorem wages (withheld unjust offered approved : Nat → Prop)
    (wages : ∀ g, withheld g → unjust g)
    (rule : ∀ g, offered g → unjust g → ¬ approved g) :
    ∀ g, offered g ∧ approved g → ¬ withheld g := by
  grind

/-! Sir.34.28 Sir.34.29 Sir.34.30 Sir.34.31 |  | Which feature of the washing example carries over to the fast?
The passage contrasts building with demolition and prayer with cursing. It then describes washing after contact with the dead followed by renewed contact. A repeated act after an intervening remedy is later than both the earlier act and the remedy. The same order gives force to the question about returning to sin after fasting. -/
theorem undoing (act remedy again : Nat)
    (after : act < remedy)
    (relapse : remedy < again) : act + 2 ≤ again ∧ ¬ (act < again ∧ again < remedy) := by
  omega

/-! Sir.35.1 Sir.35.2 Sir.35.3 Sir.35.4 Sir.35.5 Sir.35.6 Sir.35.7 Sir.35.8 Sir.35.9 |  | Can the chapter describe sacrifice without specifying a material gift?
Keeping the law, turning away from injustice, giving thanks over flour and showing mercy all enter the discussion. Mercy itself is called a sacrifice. If a just deed of mercy is among those offerings, the rule about the just gives a memorial to such a deed. -/
theorem mercy (merciful sacrifice just remembered : Nat → Prop)
    (act : ∀ d, merciful d → sacrifice d)
    (memorial : ∀ d, just d → sacrifice d → remembered d) :
    ∀ d, just d ∧ merciful d → remembered d := by
  grind

/-! Sir.35.10 Sir.35.11 Sir.35.12 Sir.35.13 Sir.35.14 Sir.35.15 |  | Does the sevenfold image remove the limit set by the giver’s ability?
Firstfruits and tithes are to be given cheerfully and according to means. Within the image, scaling two gifts sevenfold preserves their order. It cannot make an excessive initial gift one that was within the giver’s means. The following restriction on unjust offerings also remains in place. -/
theorem sevenReturns (gift means : Nat) : 7 * gift ≤ 7 * means ↔ gift ≤ means := by
  omega

/-! Sir.35.16 Sir.35.17 Sir.35.18 Sir.35.19 Sir.35.20 Sir.35.21 Sir.35.22 |  | Why do the widow’s tears and a humble prayer have a direction in common?
The poor, wronged and fatherless are promised a hearing. The widow’s tears ascend from cheek to heaven, and humble prayer pierces the clouds. Giving either appeal a hearing excludes rejecting it merely because its speaker is lowly. -/
theorem appeal (widow humble heard : Nat → Prop)
    (cry : ∀ p, widow p → heard p)
    (clouds : ∀ p, humble p → heard p) : ¬ ∃ p, (widow p ∨ humble p) ∧ ¬ heard p := by
  grind

/-! Sir.35.22 Sir.35.23 Sir.35.24 Sir.35.25 Sir.35.26 | adam | How is the phrase about the works of Adam related to the wider judgment by deeds?
The judgment passage moves from the proud to people’s works, the wording about Adam and the cause of the people. It ends with rain in drought. Under the personal reading indexed here Adam is one case of the stated measure by deeds. The inference does not require treating Adam’s acts as those of everyone else. -/
theorem adam (judgedBy : Talmud.Person → Talmud.Person → Prop)
    (rule : ∀ p, judgedBy p p)
    (own : ∀ a b c, judgedBy a b → judgedBy a c → b = c) :
    judgedBy Catalog.adam Catalog.adam ∧ ∀ p, p ≠ Catalog.adam → ¬ judgedBy p Catalog.adam := by
  exact ⟨rule _,fun p h e => h (own p p _ (rule p) e)⟩

/-! Sir.36.1 Sir.36.2 Sir.36.3 Sir.36.4 Sir.36.5 |  | How are the positions of the nations and the speakers reversed in the prayer?
The petition recalls sanctification in the speakers before the nations and seeks magnification among the nations before the speakers. Together the two directions would let each group be witness to what happens in the other. The second direction is requested, so the conclusion is conditional. -/
theorem witnesses (witness : Nat → Nat → Prop)
    (us nations : Nat)
    (earlier : witness nations us)
    (distinct : us ≠ nations) :
    witness us nations → ∃ a b, a ≠ b ∧ witness a b ∧ witness b a := by
  exact fun h => ⟨_,_,distinct,h,earlier⟩

/-! Sir.36.6 Sir.36.7 Sir.36.8 Sir.36.9 Sir.36.10 Sir.36.11 Sir.36.12 Sir.36.13 Sir.36.14 | israel | How comprehensive is the request to gather Jacob’s tribes?
The plea for renewed signs and the defeat of hostile princes is followed by a request to gather all the tribes and show mercy to Israel as firstborn. Reading the name collectively, the absence of even one of those tribes would leave that request unfulfilled. -/
theorem gathering (tribe : Talmud.Person → Nat → Prop)
    (gathered : Nat → Prop)
    (answered : Prop)
    (scope : answered → ∀ t, tribe Catalog.israel t → gathered t) :
    (∃ t, tribe Catalog.israel t ∧ ¬ gathered t) → ¬ answered := by
  grind

/-! Sir.36.14 Sir.36.15 Sir.36.16 Sir.36.17 Sir.36.18 Sir.36.19 | jerusalem israel aaron | Whose city and whose blessing come at the close of the prayer?
Jerusalem and Sion name the holy city in paired petitions. Israel is the people in view. The prayer seeks testimony for the prophets, an answer according to Aaron’s blessing and a way of justice. Keeping the city as a place and the people under a house key preserves the two objects of mercy. -/
theorem cityAndBlessing (city : Catalog.Entry → Prop)
    (house : Talmud.Person → Prop)
    (blessing : Talmud.Person → Talmud.Person → Prop)
    (prayer : city Catalog.jerusalem ∧ house Catalog.israel)
    (measure : blessing Catalog.aaron Catalog.israel) :
    ∃ c h priest, city c ∧ house h ∧ blessing priest h ∧ priest ≠ h := by
  exact ⟨_,_,_,prayer.1,prayer.2,measure,by decide⟩

/-! Sir.36.20 Sir.36.21 Sir.36.22 Sir.36.23 |  | Why distinguish tasting from merely receiving food?
A stomach may receive every kind of meat while a palate distinguishes them. The author applies the distinction to testing speech and then to choice within a household. Acceptance of two items at the first stage leaves their relative merit unresolved. -/
theorem taste (receives : Nat → Prop)
    (worth : Nat → Nat)
    (allFood : ∀ x, receives x)
    (difference : ∃ x y, worth x < worth y) :
    ¬ ∀ x y, receives x → receives y → worth x = worth y := by
  intro h
  obtain ⟨x,y,p⟩ := difference
  exact Nat.ne_of_lt p (h _ _ (allFood _) (allFood _))

/-! Sir.36.24 Sir.36.25 Sir.36.26 Sir.36.27 Sir.36.28 |  | What connects the pillar image to the question about a wandering lodger?
The portrait of a good wife includes healing speech and rest. The final question describes a wanderer without rest. Under those descriptions a single household cannot both provide the stated rest and lack it in the same respect. -/
theorem rest (pillared rested wanders : Prop)
    (home : pillared → rested)
    (wandering : wanders → ¬ rested) : ¬ (pillared ∧ wanders) := by
  grind

/-! Sir.37.1 Sir.37.2 Sir.37.3 Sir.37.4 Sir.37.5 Sir.37.6 |  | What separates the name of friend from the fidelity asked of the reader in prosperity?
The speaker distinguishes a companion in name from one who remembers the friend. In one example a companion shares joy and then takes the opposite side in trouble. Both use of the name and presence at a celebration can therefore coexist with failure in distress. -/
theorem byName (claims rejoices standsBy : Nat → Prop)
    (caseOfNeed : ∃ p, claims p ∧ rejoices p ∧ ¬ standsBy p) :
    ¬ ∀ p, claims p ∧ rejoices p → standsBy p := by
  grind

/-! Sir.37.7 Sir.37.8 Sir.37.9 Sir.37.10 Sir.37.11 Sir.37.12 Sir.37.13 Sir.37.14 |  | What needs to be checked before treating a counsellor’s endorsement as independent?
The proposed adviser can have his own need and recommend a road while standing aside. The following cases pair particular interests with particular questions. A conflict in one subject suffices to rule out independence on every subject, even if other advice is sound. -/
theorem interests (interest independent : Nat → Nat → Prop)
    (criterion : ∀ p t, interest p t → ¬ independent p t) :
    ∀ p, (∃ t, interest p t) → ¬ ∀ t, independent p t := by
  grind

/-! Sir.37.15 Sir.37.16 Sir.37.17 Sir.37.18 Sir.37.19 Sir.37.20 Sir.37.21 |  | Why does the comparison with seven watchmen leave room for further counsel?
The trusted companion, inner counsel and prayer all precede action. The holy person is said sometimes to discern more than seven watchmen. One such case excludes permanent superiority of the watchmen, while the request for guidance can still apply to each decision. -/
theorem watchmen (discernment seven : Nat → Nat)
    (sometimes : ∃ t, seven t < discernment t) : ¬ ∀ t, discernment t ≤ seven t := by
  intro h
  obtain ⟨t,e⟩ := sometimes
  exact Nat.not_le_of_lt e (h t)

/-! Sir.37.22 Sir.37.23 Sir.37.24 Sir.37.25 Sir.37.26 Sir.37.27 Sir.37.28 Sir.37.29 | israel | How can wisdom outlive the limited days of the teacher?
The contrast between sophistry and a teacher’s fruit leads to numbered human days and the continuing days of Israel. The final promise concerns the teacher’s name. If the community continues to remember after the teacher’s last day, there is a time when the name remains and the person has died. -/
theorem remembered (continues remembers : Talmud.Person → Nat → Prop)
    (last : Nat)
    (people : ∀ t, continues Catalog.israel t)
    (honour : ∀ t, continues Catalog.israel t → remembers Catalog.israel t) :
    ∃ t, last < t ∧ remembers Catalog.israel t := by
  exact ⟨_,Nat.lt_succ_self last,honour _ (people _)⟩

/-! Sir.37.30 Sir.37.31 Sir.37.32 Sir.37.33 Sir.37.34 |  | What does the instruction to test oneself deny about a universal rule of preference?
The text distinguishes usefulness from liking and warns against excess. That some item fails to suit some person defeats a universal claim for that item. It leaves open the existence of a different item that suits everyone. -/
theorem diet (suits : Nat → Nat → Prop)
    (variation : ¬ ∀ p food, suits p food) : ∃ food, ¬ ∀ p, suits p food := by
  apply Classical.byContradiction
  intro h
  apply variation
  intro p food
  exact Classical.byContradiction fun n => h ⟨food,fun k => n (k p)⟩

/-! Sir.38.1 Sir.38.2 Sir.38.3 Sir.38.4 Sir.38.5 Sir.38.6 Sir.38.7 Sir.38.8 Exo.15.23 Exo.15.24 Exo.15.25 | marah | Which stages of the water at Mara supply the comparison in the praise of the physician?
The writer names the physician, earthly medicines and the apothecary before appealing to bitter water made sweet by wood. Exodus gives the site and order. The example distinguishes two states of one water source within a single account of what is provided. -/
theorem wood (bitter sweet : Catalog.Entry → Nat → Prop)
    (before after : Nat)
    (first : bitter Catalog.marah before)
    (last : sweet Catalog.marah after)
    (order : before < after) : ∃ site t u, bitter site t ∧ sweet site u ∧ t < u := by
  exact ⟨_,_,_,first,last,order⟩

/-! Sir.38.9 Sir.38.10 Sir.38.11 Sir.38.12 Sir.38.13 Sir.38.14 Sir.38.15 |  | How does the instruction to the sick person connect with the prayer attributed to the physician?
The passage calls for prayer and moral preparation, then making room for the physician. It also portrays the physicians praying about their work. On that sequence a claim that the entire observance leaves no place for the practitioner contradicts the instruction itself. -/
theorem twoPrayers (observes patientPrays admitsDoctor doctorPrays : Prop)
    (patient : observes → patientPrays ∧ admitsDoctor)
    (profession : admitsDoctor → doctorPrays) : observes → patientPrays ∧ doctorPrays := by
  grind

/-! Sir.38.16 Sir.38.17 Sir.38.18 Sir.38.19 Sir.38.20 Sir.38.21 Sir.38.22 Sir.38.23 Sir.38.24 Sir.22.13 |  | Can both mourning periods be the length of the same observance in the same sense?
Burial and tears are followed here by a call for comfort after a day or two. The earlier comparison used seven days for mourning. No single length meets both descriptions. A harmonization would have to distinguish the occasions or the type of mourning. -/
theorem daysOfGrief (days : Nat)
    (here : days = 1 ∨ days = 2) : days ≠ 7 ∧ 5 ≤ 7 - days := by
  omega

/-! Sir.38.25 Sir.38.26 Sir.38.27 Sir.38.28 Sir.38.29 Sir.38.30 Sir.38.31 |  | Why does the list of crafts place a limit on a scribe’s available leisure?
The farmer attends to furrows and cattle, the engraver to seals and the smith to the shape and polish of a vessel. The scribe’s work is said to require leisure. If the day is exhausted by the craft, there is no separate positive interval left in that same budget. -/
theorem attention (craft leisure day : Nat)
    (budget : craft + leisure ≤ day)
    (fullDay : day ≤ craft) : leisure = 0 := by
  omega

/-! Sir.38.32 Sir.38.33 Sir.38.34 Sir.38.35 Sir.38.36 Sir.38.37 Sir.38.38 Sir.38.39 |  | How can the potter be wise and still have no seat among the judges?
Turning, shaping and glazing exemplify wisdom in a craft needed by the city. The author excludes the craftspeople from the judicial bench while crediting them with sustaining the community. The example separates skill and civic necessity from membership in that office. -/
theorem potter (skilled needed judge : Nat → Prop)
    (potter : Nat)
    (craft : skilled potter)
    (city : needed potter)
    (seat : ¬ judge potter) : ¬ ∀ p, skilled p ∧ needed p → judge p := by
  grind

/-! Sir.39.1 Sir.39.2 Sir.39.3 Sir.39.4 Sir.39.5 Sir.39.6 Sir.39.7 |  | Which sources of understanding supplement the scribe’s reading of the ancients?
Prophets, sayings and hidden meanings occupy the scribe, who also serves before rulers, travels to observe conduct and prays. Even mastery of the written material alone would leave the latter two parts of the portrait open. -/
theorem scribe (studies travels prays portrait : Prop)
    (books : portrait → studies)
    (journey : portrait → travels)
    (devotion : portrait → prays) : ¬ (studies ∧ travels ∧ prays) → ¬ portrait := by
  grind

/-! Sir.39.8 Sir.39.9 Sir.39.10 Sir.39.11 Sir.39.12 Sir.39.13 Sir.39.14 Sir.39.15 |  | How do words compared to showers reach beyond the teacher’s own life?
Understanding is introduced conditionally as a gift. Words pour out in prayer and teaching. Praise in many nations and memory from generation to generation extend the result. If the gift leads to this public teaching, a later generation without memory would contradict the promised sequence. -/
theorem showers (gift teaches : Prop)
    (known : Nat → Prop)
    (outpouring : gift → teaches)
    (memory : teaches → ∀ g, known g) : (∃ g, ¬ known g) → ¬ gift := by
  grind

/-! Sir.39.16 Sir.39.17 Sir.39.18 Sir.39.19 Sir.39.20 Sir.39.21 |  | What do the flowers by the brook invite the listeners to do together?
The speaker turns from meditation to an address to the listeners. Fragrance and leaves are followed by the call for praise in speech and song. Treating that call as universal leaves no subgroup of listeners exempt from either part. -/
theorem bloom (hears speaks sings : Nat → Prop)
    (response : ∀ p, hears p → speaks p ∧ sings p) :
    ¬ ∃ p, hears p ∧ (¬ speaks p ∨ ¬ sings p) := by
  grind

/-! Sir.39.21 Sir.39.22 Sir.39.23 Sir.39.24 Sir.39.25 Sir.39.26 |  | How does the claim about sight extend beyond the command to the waters?
Waters stand at the word of command. The passage then declares the works of all flesh visible through time. A deed awaiting its proper occasion need not be hidden in the meantime. Under the stated scope there is no time at which a deed escapes that sight. -/
theorem visible (work : Nat → Prop)
    (seen : Nat → Nat → Prop)
    (throughTime : ∀ a, work a → ∀ t, seen a t) : ¬ ∃ t a, work a ∧ ¬ seen a t := by
  grind

/-! Sir.39.27 Sir.39.28 Sir.39.29 Sir.39.30 Sir.39.31 Sir.39.32 Sir.39.33 Sir.39.34 Sir.39.35 Sir.39.36 Sir.39.37 |  | How can fire be named among both necessities and instruments of judgment?
Overflow, flood and dry ground introduce different effects. Water and fire stand in the list of essentials. Fire reappears with hail, famine and death among the things ready for vengeance. That repeated item precludes treating the two lists as disjoint. -/
theorem fire (necessary forJudgment : Nat → Prop)
    (fire : Nat)
    (first : necessary fire)
    (second : forJudgment fire) : ¬ ∀ thing, necessary thing → ¬ forJudgment thing := by
  grind

/-! Sir.39.38 Sir.39.39 Sir.39.40 Sir.39.41 |  | Is approval at a fitting time the same as approval of all works at one time?
The conclusion of the meditation gives each work its due time and urges praise. Assigning two works different sole times of approval illustrates the logical distance between each having a time and all sharing one. -/
theorem dueSeason : ∃ fitting : Nat → Nat → Prop, (∀ w, ∃ t, fitting w t) ∧ ¬ ∃ t, ∀ w, fitting w t := by
  refine ⟨(· = ·),fun w => ⟨w,rfl⟩,?_⟩
  rintro ⟨t,h⟩
  have a := h 0
  have b := h 1
  omega

/-! Sir.40.1 Sir.40.2 Sir.40.3 Sir.40.4 Sir.40.5 Sir.40.6 Sir.40.7 Sir.40.8 | adam | Does wearing a crown lift the burden assigned to the children of Adam?
The yoke reaches from birth to death. The author ranges from purple to rough linen and includes the fears that survive into sleep. If both the enthroned person and the poor one belong to Adam’s line, neither station by itself excludes that burden. -/
theorem purple (child : Talmud.Person → Nat → Prop)
    (burdened : Nat → Prop)
    (king poor : Nat)
    (range : child Catalog.adam king ∧ child Catalog.adam poor)
    (common : ∀ p, child Catalog.adam p → burdened p) : burdened king ∧ burdened poor := by
  grind

/-! Sir.40.8 Sir.40.9 Sir.40.10 Sir.40.11 Sir.40.12 |  | Does the account of returning waters make every practice equally lasting?
Death and the flood lead to two returns, earth to earth and waters to the sea. The next line contrasts the erasure of bribery and injustice with enduring fidelity. An enduring practice cannot be classed among those erased if erasure ends persistence. -/
theorem returnAndEnd (erased endures : Nat → Prop)
    (bribery fidelity : Nat)
    (corruption : erased bribery)
    (faith : endures fidelity)
    (endRule : ∀ x, erased x → ¬ endures x) : bribery ≠ fidelity ∧ ¬ erased fidelity := by
  grind

/-! Sir.40.13 Sir.40.14 Sir.40.15 Sir.40.16 Sir.40.17 Sir.40.18 |  | Does growing beside water secure a plant against removal?
Unjust wealth is likened to a drying river. Weak roots and an uprooted weed by the bank stand against the continuance of mercy and the treasure of contented labour. The weed supplies a concrete case against taking proximity to water as sufficient for lasting growth. -/
theorem riverBank (byWater uprooted : Nat → Prop)
    (weed : ∃ p, byWater p ∧ uprooted p) : ¬ ∀ p, byWater p → ¬ uprooted p := by
  grind

/-! Sir.40.19 Sir.40.20 Sir.40.21 Sir.40.22 Sir.40.23 Sir.40.24 Sir.40.25 Sir.40.26 |  | Can the chain of comparisons be read as a single ranking of all the goods listed?
The writer places a third good above each pair, from a good wife above children and city building to reverence above riches and strength. Wise counsel is placed above both precious metals. That comparison bounds the better of the metals but gives no order between silver and gold. -/
theorem pairings (gold silver counsel : Nat)
    (one : gold < counsel)
    (two : silver < counsel) : max gold silver < counsel ∧ gold + silver < 2 * counsel := by
  omega

/-! Sir.40.26 Sir.40.27 Sir.40.28 Sir.40.29 Sir.40.30 Sir.40.31 Sir.40.32 |  | How does the final contrast about another person’s table relate to the description of reverence?
Fear of the Lord is pictured as a garden in which no help is lacking. The speaker then describes dependence on another table and the bitter end of begging. On a reading where need for external help distinguishes the two conditions, a person in the first cannot have the second condition at that moment. -/
theorem dependence (sufficient depends needsHelp : Prop)
    (garden : sufficient → ¬ needsHelp)
    (table : depends → needsHelp) : sufficient → ¬ depends := by
  grind

end Bible.SirachWork

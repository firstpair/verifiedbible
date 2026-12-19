import Bible.Catalog

namespace Bible.PsalmsThrone

/-! Psa.85.1 Psa.85.2 Psa.85.3 Psa.85.4 Psa.85.5 Psa.85.6 Psa.85.7 | david | What part of the general promise of mercy can the needy speaker claim?
The prayer for David asks for preservation and joy. Abundant mercy is ascribed to God for all who call. The prayer includes the speaker’s own call on the day of trouble, giving an instance within the scope of the general claim. -/
theorem dayOfTrouble (calls mercy : Talmud.Person → Prop)
    (trouble : calls Catalog.david)
    (allCallers : ∀ p, calls p → mercy p) : mercy Catalog.david ∧ ∃ p, calls p ∧ mercy p := by
  exact ⟨allCallers _ trouble,_,trouble,allCallers _ trouble⟩

/-! Psa.85.7 Psa.85.8 Psa.85.9 Psa.85.10 Psa.85.11 Psa.85.12 Psa.85.13 |  | How wide is the prediction of worship in the prayer for guidance?
The claim of incomparable works is followed by worship by all the nations God has made. The singer then asks to walk in truth and promises personal praise. The scope of the prediction rules out a created nation excluded from worship. -/
theorem nations (made worship glorify : Nat → Prop)
    (prediction : ∀ n, made n → worship n ∧ glorify n) :
    ¬ ∃ n, made n ∧ (¬ worship n ∨ ¬ glorify n) := by
  grind

/-! Psa.85.13 Psa.85.14 Psa.85.15 Psa.85.16 Psa.85.17 |  | What purpose does a visible sign serve in the closing plea?
Past deliverance is recalled as a violent assembly rises. The speaker invokes mercy and asks for a good sign that his enemies can see and that will put them to shame. If the sign is hidden from every adversary, the visual purpose fails. -/
theorem token (enemy sees ashamed : Nat → Prop)
    (opposition : ∃ p, enemy p)
    (purpose : ∀ p, enemy p → sees p ∧ ashamed p) : ∃ p, enemy p ∧ sees p ∧ ashamed p := by
  grind

/-! Psa.86.1 Psa.86.2 Psa.86.3 | korah jerusalem israel | Which comparison concerns Sion’s gates in the song of the sons of Core?
The city is founded on holy mountains. The song ranks its gates above the other dwellings of Jacob. The preference is between the gates and each member of a named group. A dwelling of equal rank would contradict the strict comparison. -/
theorem gates (celebrates : Talmud.Person → Catalog.Entry → Prop)
    (gates : Catalog.Entry → Nat)
    (inHouse : Nat → Talmud.Person → Prop)
    (rank : Nat → Nat)
    (title : celebrates Catalog.korah Catalog.jerusalem)
    (preference : ∀ d, inHouse d Catalog.israel → rank d < gates Catalog.jerusalem) :
    celebrates Catalog.korah Catalog.jerusalem ∧ ¬ ∃ d, inHouse d Catalog.israel ∧ rank d = gates Catalog.jerusalem := by
  grind

/-! Psa.86.3 Psa.86.4 Psa.86.5 Psa.86.6 Psa.86.7 | egypt babylon philistia tyre cush jerusalem | Which five regional headings belong to the roll call before Sion speaks?
Rahab carries the poetic Egypt heading beside Babylon. The foreigners correspond to Philistia in the parallel, followed by Tyre and the Ethiopians. The next lines turn to Sion and the register of peoples. The five headings can be listed without making Rahab here the woman of Jericho. -/
theorem registry (listed city : Catalog.Entry → Prop)
    (names : listed Catalog.egypt ∧ listed Catalog.babylon ∧ listed Catalog.philistia ∧ listed Catalog.tyre ∧ listed Catalog.cush)
    (register : city Catalog.jerusalem) :
    ∃ a b c d e, (listed a ∧ listed b ∧ listed c ∧ listed d ∧ listed e) ∧ city Catalog.jerusalem ∧ [a,b,c,d,e,Catalog.jerusalem].Nodup := by
  exact ⟨_,_,_,_,_,names,register,by decide⟩

/-! Psa.87.1 Psa.87.2 Psa.87.3 Psa.87.4 Psa.87.5 Psa.87.6 | korah heman-h1968g ezrahites | Does the heading’s double association make the cry a report by two separate speakers?
The title names the sons of Core and Eman the Ezrahite. The petition continues in the first person through day and night and speaks of one life near the pit. The two title associations can belong to a single prayer. -/
theorem night (forHouse : Nat → Talmud.Person → Prop)
    (attributed : Nat → Talmud.Person → Prop)
    (byname : Talmud.Person → Catalog.Entry → Prop)
    (song : Nat)
    (group : forHouse song Catalog.korah)
    (name : attributed song Catalog.«heman-h1968g»)
    (title : byname Catalog.«heman-h1968g» Catalog.ezrahites) :
    ∃ s p, forHouse s Catalog.korah ∧ attributed s p ∧ byname p Catalog.ezrahites ∧ p ≠ Catalog.korah := by
  exact ⟨_,_,group,name,title,by decide⟩

/-! Psa.87.6 Psa.87.7 Psa.87.8 Psa.87.9 Psa.87.10 Psa.87.17 Psa.87.18 Psa.87.19 |  | How can the speaker be surrounded and isolated at once?
The lower pit and waves signal distress. Acquaintances are removed even while terrors surround the speaker like water. The two claims quantify over different companions. Every surrounding terror can coexist with the absence of any friend. -/
theorem encircled (near friend terror : Nat → Prop)
    (waters : ∃ t, near t ∧ terror t)
    (alone : ¬ ∃ p, near p ∧ friend p) : ∃ t, near t ∧ terror t ∧ ¬ friend t := by
  grind

/-! Psa.87.10 Psa.87.11 Psa.87.12 Psa.87.13 Psa.87.14 Psa.87.15 Psa.87.16 |  | What distinction is made between the questions about the dead and the morning cry?
The singer asks whether mercy and wonders can be proclaimed in the land of forgetfulness. He then reports his own cry in the morning while still afflicted. A denial of praise by the dead would not by itself silence this living petitioner. -/
theorem forgetfulness (dead praises : Nat → Prop)
    (me : Nat)
    (limit : ∀ p, dead p → ¬ praises p)
    (voice : praises me) : ¬ dead me := by
  grind

/-! Psa.87.1 Psa.88.1 1Ki.4.31 | heman-h1968g ezrahites ethan-h0387g | Does the shared description Ezrahite identify a single singer?
The preceding title names Eman and this one Ethan. The comparison with Solomon also names Ethan the Ezrahite and Heman. The common byname can be predicated of two distinct persons without deciding their ancestry. -/
theorem ezrahites (called : Talmud.Person → Catalog.Entry → Prop)
    (earlier : called Catalog.«heman-h1968g» Catalog.ezrahites)
    (later : called Catalog.«ethan-h0387g» Catalog.ezrahites) :
    ¬ ∀ p q, called p Catalog.ezrahites → called q Catalog.ezrahites → p = q := by
  exact fun h => (by decide : Catalog.«heman-h1968g» ≠ Catalog.«ethan-h0387g») (h _ _ earlier later)

/-! Psa.88.1 Psa.88.2 Psa.88.3 Psa.88.4 Psa.88.5 Psa.88.6 | ethan-h0387g david | Who announces the oath and whose house is promised continuity?
The song for Ethan announces mercy through generations. The oath concerns the establishment of David’s seed and throne. Applying the promise to successive generations distinguishes its beneficiary from the singer of the announcement. -/
theorem twoGenerations (announces : Talmud.Person → Talmud.Person → Prop)
    (throne : Talmud.Person → Nat → Prop)
    (title : announces Catalog.«ethan-h0387g» Catalog.david)
    (promise : ∀ n, throne Catalog.david n) :
    ∃ p, announces Catalog.«ethan-h0387g» p ∧ p ≠ Catalog.«ethan-h0387g» ∧ ∀ n, throne p n ∧ throne p (n+1) := by
  exact ⟨_,title,by decide,fun n => ⟨promise _,promise _⟩⟩

/-! Psa.88.6 Psa.88.7 Psa.88.8 Psa.88.9 Psa.88.10 Psa.88.11 Psa.88.12 Psa.88.13 | tabor-mount hermon-mount | Does the reach of the hymn stop at the waves that are stilled?
After the question about likeness in the heavens the hymn describes rule over the sea and its motion. The creator of north and sea is praised by Thabor and Hermon. Both named mountains join the response, giving two distinct witnesses beyond the water image. -/
theorem waves (rejoices : Catalog.Entry → Prop)
    (northSea : Prop)
    (creation : northSea)
    (mountains : rejoices Catalog.«tabor-mount» ∧ rejoices Catalog.«hermon-mount») :
    northSea ∧ ∃ a b, (rejoices a ∧ rejoices b) ∧ a ≠ b := by
  exact ⟨creation,_,_,mountains,by decide⟩

/-! Psa.88.13 Psa.88.14 Psa.88.15 Psa.88.16 Psa.88.17 Psa.88.18 Psa.88.19 | israel | Who benefits from the justice and judgment of the throne?
An arm of might is paired with justice, mercy and truth. A people who know jubilation walk in light and rejoice. Their protection and king are traced to the Holy One of Israel. On that description the people’s joy and safety share one community. -/
theorem throne (knows walks rejoices protectedHouse : Talmud.Person → Prop)
    (people : knows Catalog.israel)
    (light : ∀ p, knows p → walks p ∧ rejoices p)
    (king : protectedHouse Catalog.israel) : ∃ p, walks p ∧ rejoices p ∧ protectedHouse p := by
  exact ⟨_,(light _ people).1,(light _ people).2,king⟩

/-! Psa.88.19 Psa.88.20 Psa.88.21 Psa.88.22 Psa.88.23 Psa.88.24 Psa.88.25 Psa.88.26 | david | Whose hand reaches the sea and whose right hand reaches the rivers?
The vision identifies David as the anointed servant. Help against enemies and the promise of mercy precede the two descriptions of reach. Sea and rivers are two objects of the same ruler’s authority. -/
theorem anointed (anointed helped sea rivers : Talmud.Person → Prop)
    (oil : anointed Catalog.david)
    (arm : helped Catalog.david)
    (scope : sea Catalog.david ∧ rivers Catalog.david) :
    ∃ p, anointed p ∧ helped p ∧ sea p ∧ rivers p := by
  exact ⟨_,oil,arm,scope⟩

/-! Psa.88.25 Psa.88.26 Psa.88.27 Psa.88.28 Psa.88.29 Psa.88.30 |  | How is firstborn rank explained by the next phrase?
The king invokes a father and is set above the kings of the earth. Read as a strict ordering of rank, this excludes a second king of equal rank within the comparison. Mercy and the endurance of the throne follow. -/
theorem firstborn (rank : Nat → Nat)
    (king : Nat → Prop)
    (chosen : Nat)
    (higher : ∀ k, king k → k ≠ chosen → rank k < rank chosen) :
    ∀ k, king k → rank k = rank chosen → k = chosen := by
  grind

/-! Psa.88.29 Psa.88.30 Psa.88.31 Psa.88.32 Psa.88.33 Psa.88.34 Psa.88.35 Psa.88.36 Psa.88.37 Psa.88.38 | david | Does a breach by the children cancel the oath to David?
A departure from the law brings the rod. The same passage denies withdrawal of mercy and breach of the covenant. Taking the conditional and the assurance together gives a case of discipline within an enduring promise. -/
theorem discipline (childOf : Nat → Talmud.Person → Prop)
    (breaks punished : Nat → Prop)
    (covenant : Talmud.Person → Prop)
    (rod : ∀ c, childOf c Catalog.david → breaks c → punished c)
    (oath : covenant Catalog.david) :
    ∀ c, childOf c Catalog.david → breaks c → punished c ∧ covenant Catalog.david := by
  grind

/-! Psa.88.34 Psa.88.35 Psa.88.36 Psa.88.37 Psa.88.38 Psa.88.39 Psa.88.40 Psa.88.41 Psa.88.42 Psa.88.43 Psa.88.44 Psa.88.45 Psa.88.46 |  | Which two voices must be distinguished at the turn to lament?
The oath says the covenant will not be profaned. The lament describes a rejected anointed one, a broken hedge, hostile victory and a fallen throne. Recording the assurance and reporting apparent overthrow is possible without asserting both contents in one voice. -/
theorem lament (maintained : Nat → Prop)
    (oath lament : Nat)
    (promise : maintained oath)
    (complaint : ¬ maintained lament) : oath ≠ lament := by
  grind

/-! Psa.88.46 Psa.88.47 Psa.88.48 Psa.88.49 Psa.88.50 Psa.88.51 Psa.88.52 Psa.88.53 | david | Why is the final question about David framed by the brevity of life?
The singer asks how long anger will last and who escapes death, then recalls the oath to David amid reproach. Every mortal petitioner has a limited horizon. No such person can be offered as the one who never sees death. The song ends in blessing. -/
theorem ancientMercies (asksAbout : Nat → Talmud.Person → Prop)
    (mortal : Nat → Prop)
    (plea : ∃ p, asksAbout p Catalog.david)
    (limit : ∀ p, mortal p) : ∃ p, asksAbout p Catalog.david ∧ mortal p := by
  grind

/-! Psa.89.1 Psa.89.2 Psa.89.3 Psa.89.4 Psa.89.5 Psa.89.6 | moses | How do the thousand years compare with a single night watch?
The prayer of Moses places a refuge before the mountains and compares a thousand years to yesterday or a watch. Grass grows and withers within a day. The comparison compresses a span in the observer’s reckoning. It gives no equality of the two durations in years. -/
theorem watch (compares : Talmud.Person → Nat → Nat → Prop)
    (watchYears : Nat)
    (shortWatch : watchYears < 1)
    (image : compares Catalog.moses 1000 watchYears) :
    ∃ n, compares Catalog.moses 1000 n ∧ n ≠ 1000 := by
  exact ⟨_,image,by omega⟩

/-! Psa.89.6 Psa.89.7 Psa.89.8 Psa.89.9 Psa.89.10 Psa.89.11 Psa.89.12 |  | How much longer is the stronger person’s span in the two figures given?
The prayer places human frailty in view of judgment, naming threescore and ten years and fourscore for the strong. The stated difference is one decade. It is a comparison of the two figures in the poem, with no universal upper bound on human life. -/
theorem lifetimes (usual strong : Nat)
    (one : usual = 3 * 20 + 10)
    (two : strong = 4 * 20) : strong - usual = 10 ∧ usual < strong := by
  omega

/-! Psa.89.12 Psa.89.13 Psa.89.14 Psa.89.15 Psa.89.16 Psa.89.17 |  | Does the final prayer look only to the generation that has endured sorrow?
The singer requests renewed mercy, joy after trouble and direction for work. The prayer singles out the servants’ children as well. An answer covering both groups must reach a child even where only a parent performed the work. -/
theorem hands (servant child guided : Nat → Prop)
    (request : ∀ p, servant p ∨ child p → guided p)
    (next : ∃ p, child p ∧ ¬ servant p) : ∃ p, guided p ∧ ¬ servant p := by
  grind

/-! Psa.90.1 Psa.90.2 Psa.90.3 Psa.90.4 Psa.90.5 Psa.90.6 | david israel | Which hours fall under the shelter in David’s canticle?
The one dwelling under the protection of the God of Jacob trusts under wings. The shield meets terror at night, a flying arrow by day and danger at noon. A daytime protection that omitted noon would fail the particular list. -/
theorem nightAndDay (shelteredByGodOf : Talmud.Person → Talmud.Person → Prop)
    (guarded : Talmud.Person → Nat → Prop)
    (night day noon : Nat)
    (dwelling : shelteredByGodOf Catalog.david Catalog.israel)
    (promise : ∀ p, shelteredByGodOf p Catalog.israel → guarded p night ∧ guarded p day ∧ guarded p noon) :
    guarded Catalog.david noon ∧ guarded Catalog.david night := by
  exact ⟨(promise _ dwelling).2.2,(promise _ dwelling).1⟩

/-! Psa.90.6 Psa.90.7 Psa.90.8 Psa.90.9 Psa.90.10 |  | Does the pair of figures force a count of eleven thousand different people?
One thousand fall at the side and ten thousand at the right. Adding counts of people requires accounting for any overlap. If the descriptions share even one person, the resulting number of distinct people is smaller than the simple sum. -/
theorem thousands (common distinct : Nat)
    (overlap : common ≤ 1000)
    (unionCount : distinct + common = 1000 + 10000) :
    10000 ≤ distinct ∧ (distinct = 11000 ↔ common = 0) := by
  omega

/-! Psa.90.9 Psa.90.10 Psa.90.11 Psa.90.12 Psa.90.13 |  | Which step comes within the charge to keep all the traveller’s ways?
The angels’ charge concerns all the ways of the one taking refuge. Bearing him up against a stone is one specified protection, followed by dangers from beasts. A path with a stone is still covered by the universal charge. -/
theorem paths (way stony kept : Nat → Prop)
    (charge : ∀ p, way p → kept p)
    (stone : ∃ p, way p ∧ stony p) : ∃ p, way p ∧ stony p ∧ kept p := by
  grind

/-! Psa.90.13 Psa.90.14 Psa.90.15 Psa.90.16 |  | Does promised presence in trouble entail that trouble never arises?
The closing voice promises deliverance to the one who hopes, an answer to a cry and companionship in distress, followed by honour and length of days. A real occasion of distress is compatible with that answer and companionship. -/
theorem inTrouble (calls troubled heard accompanied : Prop)
    (cry : calls ∧ troubled)
    (answer : calls → heard)
    (presence : troubled → accompanied) : heard ∧ accompanied ∧ ¬ (heard → ¬ troubled) := by
  grind

/-! Psa.91.1 Psa.91.2 Psa.91.3 Psa.91.4 Psa.91.5 Psa.91.6 |  | What alternates between morning and night in the sabbath song?
Praise on a ten-stringed instrument accompanies the declaration of mercy in the morning and truth at night. The joy in the works of God joins the occasions. Their differing times permit a single singer to be responsible for both declarations. -/
theorem sabbath (mercy truth : Nat → Prop)
    (morning night : Nat)
    (order : morning < night)
    (first : mercy morning)
    (second : truth night) : ∃ t u, t ≠ u ∧ mercy t ∧ truth u := by
  exact ⟨_,_,Nat.ne_of_lt order,first,second⟩

/-! Psa.91.6 Psa.91.7 Psa.91.8 Psa.91.9 Psa.91.10 Psa.91.11 Psa.91.12 Psa.91.13 Psa.91.14 Psa.91.15 Psa.91.16 | lebanon | Does the image of growth distinguish the wicked from the just by itself?
The wicked also spring up, like grass that perishes. The righteous are compared to palm and cedar of Libanus and still bear fruit in old age. Initial growth alone cannot distinguish the two forms of flourishing. -/
theorem oldFruit (grows bearsLate : Nat → Prop)
    (likeCedar : Nat → Catalog.Entry → Prop)
    (grass tree : Nat)
    (quick : grows grass ∧ ¬ bearsLate grass)
    (lasting : grows tree ∧ bearsLate tree)
    (image : likeCedar tree Catalog.lebanon) :
    grass ≠ tree ∧ likeCedar tree Catalog.lebanon ∧ ¬ ∀ p, grows p → bearsLate p := by
  grind

/-! Psa.92.1 Psa.92.2 Psa.92.3 Psa.92.4 Psa.92.5 |  | What is lifted up when the floods raise their voice?
A firm world and ancient throne open the song. The floods lift voice and wave. Even a great surge remains below the one on high. The rising motion of the waters therefore entails no reversal of the ordering at the crest. -/
theorem surges (first crest high : Nat)
    (rise : first < crest)
    (above : crest < high) : first < high ∧ ¬ high ≤ crest := by
  omega

/-! Psa.93.1 Psa.93.2 Psa.93.3 Psa.93.4 Psa.93.5 Psa.93.6 Psa.93.7 Psa.93.8 Psa.93.9 Psa.93.10 Psa.93.11 | israel | Which premise challenges the oppressors’ claim that the God of Jacob cannot hear?
After the killing of widow, stranger and orphan the wrongdoers claim their deeds go unseen. The reply asks whether the maker of the ear and eye lacks hearing and sight. On the stated connection between making and perceiving, the denial fails. -/
theorem ear (madeEar madeEye : Prop)
    (godOfHears godOfSees : Talmud.Person → Prop)
    (creator : madeEar ∧ madeEye)
    (first : madeEar → godOfHears Catalog.israel)
    (second : madeEye → godOfSees Catalog.israel) :
    ¬ (¬ godOfHears Catalog.israel ∨ ¬ godOfSees Catalog.israel) := by
  grind

/-! Psa.93.10 Psa.93.11 Psa.93.12 Psa.93.13 Psa.93.14 Psa.93.15 |  | What does instruction offer while a pit is being prepared?
Teaching leads to rest from evil days while the fate of the wicked is pending. The people are promised they will not be cast off. Rest during that interval requires no assertion that the final judgment has already taken place. -/
theorem instruction (taught rest pitReady judgment : Nat)
    (law : taught ≤ rest)
    (interval : rest < pitReady)
    (later : pitReady ≤ judgment) : taught < judgment ∧ rest < judgment := by
  omega

/-! Psa.93.15 Psa.93.16 Psa.93.17 Psa.93.18 Psa.93.19 |  | Is aid withheld until the endangered foot has already fallen?
The singer asks who will rise for him, recalls near disaster and locates mercy at the moment his foot slipped. Consolation accompanies many sorrows. One unstable step with help present refutes the idea that a firm footing is required to receive help. -/
theorem foot (slips aided : Nat → Prop)
    (step : ∃ t, slips t ∧ aided t) : ¬ ∀ t, aided t → ¬ slips t := by
  grind

/-! Psa.93.19 Psa.93.20 Psa.93.21 Psa.93.22 Psa.93.23 |  | Does the seat issuing a command thereby become a just authority?
An unjust seat uses commandment to frame harm and joins in condemning innocent blood. The singer appeals to a different refuge. If judgment against innocent blood excludes justice, the mere ability to issue a command cannot entail it. -/
theorem seat (commands condemnsInnocent just : Nat → Prop)
    (seat : Nat)
    (abuse : commands seat ∧ condemnsInnocent seat)
    (criterion : ∀ p, condemnsInnocent p → ¬ just p) : ¬ ∀ p, commands p → just p := by
  grind

/-! Psa.94.1 Psa.94.2 Psa.94.3 Psa.94.4 Psa.94.5 Psa.94.6 Psa.94.7 |  | How do sea and dry land support the invitation to worship?
Thanksgiving leads to the maker’s possession of mountains and sea, then to the forming of dry land and of the worshippers. Both environments are assigned to one maker. A rule assigning dry land to a different maker from the sea would fail here. -/
theorem landAndSea (made : Nat → Nat → Prop)
    (maker sea land people : Nat)
    (creation : made maker sea ∧ made maker land ∧ made maker people) :
    ¬ (∀ p, made p sea → ¬ made p land) ∧ ∃ p, made p people := by
  grind

/-! Psa.94.7 Psa.94.8 Psa.94.9 Psa.94.10 Psa.94.11 | meribah-h4809g massah | How is the present hearing distinguished from the forty years in the warning?
The call today is followed by the example of provocation and trial. The parallel supplies the desert names Meribah and Massah. A generation saw the works yet failed to know the ways. Forty years of witnessing give a counterexample to an automatic inference from sight to knowledge. -/
theorem today (memory : Catalog.Entry → Prop)
    (years : Nat)
    (saw knew : Prop)
    (places : memory Catalog.«meribah-h4809g» ∧ memory Catalog.massah)
    (duration : years = 40)
    (generation : saw ∧ ¬ knew) :
    (memory Catalog.«meribah-h4809g» ∧ memory Catalog.massah) ∧ ¬ (years = 40 ∧ saw → knew) := by
  grind

/-! Psa.95.1 Psa.95.2 Psa.95.3 Psa.95.4 Psa.95.5 Psa.95.6 | david | Which two dimensions of the new song go beyond the occasion of its title?
A canticle for David is associated with the house built after captivity. Proclamation of salvation is to continue day to day, while the wonders of the maker of heaven are declared among all peoples. The daily and geographic instructions complement one another. -/
theorem afterCaptivity (announces : Talmud.Person → Nat → Nat → Prop)
    (charge : ∀ d n, announces Catalog.david d n) :
    ∀ n, ¬ ∃ d, ¬ announces Catalog.david (d+1) n := by
  grind

/-! Psa.95.6 Psa.95.7 Psa.95.8 Psa.95.9 Psa.95.10 Psa.95.11 Psa.95.12 Psa.95.13 |  | Is the invitation to the courts the last widening of the audience?
The kindreds are summoned to bring offerings before the king. The prospect of judgment then calls heaven, earth, sea, fields and trees to rejoice. A field or sea included in that appeal need not be a human worshipper entering the courts. -/
theorem fields (invited human : Nat → Prop)
    (field sea : Nat)
    (appeal : invited field ∧ invited sea)
    (elements : ¬ human field ∧ ¬ human sea) : ¬ ∀ x, invited x → human x := by
  grind

/-! Psa.96.1 Psa.96.2 Psa.96.3 Psa.96.4 Psa.96.5 Psa.96.6 | david | What response is asked of islands when the land is restored?
The heading speaks of David’s restored land. Many islands are summoned to joy. The storm, lightnings and melting mountains lead to all peoples seeing glory. Local restoration therefore accompanies a wider call. -/
theorem islands (restored : Talmud.Person → Prop)
    (island rejoices : Nat → Prop)
    (title : restored Catalog.david)
    (lands : ∃ a b, a ≠ b ∧ island a ∧ island b)
    (call : ∀ i, island i → rejoices i) :
    restored Catalog.david ∧ ∃ a b, a ≠ b ∧ rejoices a ∧ rejoices b := by
  obtain ⟨a,b,h,u,v⟩ := lands
  exact ⟨title,a,b,h,call _ u,call _ v⟩

/-! Psa.96.6 Psa.96.7 Psa.96.8 Psa.96.9 Psa.96.10 Psa.96.11 Psa.96.12 | jerusalem judah | How does the response at Sion relate to that of the daughters of Juda?
After the warning to worshippers of images the poem names Sion hearing and rejoicing, then the daughters of Juda rejoicing at judgment. The call to love and hate evil ends with light and joy for the just. Two communities answer one act of judgment. -/
theorem hearing (cityHears cityGlad : Catalog.Entry → Nat → Prop)
    (daughtersGlad : Talmud.Person → Nat → Prop)
    (judgment : Nat)
    (response : cityHears Catalog.jerusalem judgment ∧ cityGlad Catalog.jerusalem judgment)
    (towns : daughtersGlad Catalog.judah judgment) :
    ∃ j, cityHears Catalog.jerusalem j ∧ daughtersGlad Catalog.judah j ∧ cityGlad Catalog.jerusalem j := by
  exact ⟨_,response.1,towns,response.2⟩

/-! Psa.97.1 Psa.97.2 Psa.97.3 Psa.97.4 | david israel | Does remembering Israel exclude a public revelation to others?
The psalm for David recalls mercy and truth toward the house of Israel and says salvation is revealed to the nations. What is remembered for one house is made known to the ends of the earth. The invitation to sing follows both statements. -/
theorem remembered (singsOf : Talmud.Person → Talmud.Person → Prop)
    (sees inHouse : Nat → Prop)
    (memory : singsOf Catalog.david Catalog.israel)
    (earth : ∀ p, sees p)
    (others : ∃ p, ¬ inHouse p) :
    singsOf Catalog.david Catalog.israel ∧ ∃ p, sees p ∧ ¬ inHouse p := by
  grind

/-! Psa.97.4 Psa.97.5 Psa.97.6 Psa.97.7 Psa.97.8 Psa.97.9 |  | Where does the song place its instruments and its clapping hands?
Harp, voice, trumpets and cornet precede the moving sea. Hands are then attributed to the rivers and rejoicing to the mountains as judgment approaches. The rivers’ response occurs after the instruments and before the concluding reason. -/
theorem clapping (harp horn sea rivers judgment : Nat)
    (music : harp < horn)
    (change : horn < sea ∧ sea < rivers)
    (reason : rivers < judgment) : harp < rivers ∧ horn < judgment := by
  omega

/-! Psa.98.1 Psa.98.2 Psa.98.3 Psa.98.4 Psa.98.5 | david jerusalem israel | What associates the king’s greatness in Sion with the call to adore?
The psalm for David locates greatness in Sion and the execution of justice in Jacob. The hearers are called to exalt the Lord and adore at his footstool. City and people are arguments of two different relations within the same song. -/
theorem footstool (singerOf subjectOfJustice : Talmud.Person → Nat → Prop)
    (city : Catalog.Entry → Nat → Prop)
    (song : Nat)
    (title : singerOf Catalog.david song)
    (zion : city Catalog.jerusalem song)
    (house : subjectOfJustice Catalog.israel song) :
    ∃ n, singerOf Catalog.david n ∧ city Catalog.jerusalem n ∧ subjectOfJustice Catalog.israel n := by
  exact ⟨_,title,zion,house⟩

/-! Psa.98.5 Psa.98.6 Psa.98.7 Psa.98.8 Psa.98.9 | moses aaron samuel | Which distinction among the three callers survives their common hearing?
Moses and Aaron are named among priests. Samuel is named among those calling on the name. All three call and receive an answer. The shared response gives no need to assign all three to the first list of offices. -/
theorem callers (priest calls heard : Talmud.Person → Prop)
    (two : priest Catalog.moses ∧ priest Catalog.aaron)
    (voices : calls Catalog.moses ∧ calls Catalog.aaron ∧ calls Catalog.samuel)
    (answer : ∀ p, calls p → heard p) :
    ∃ a b c, (priest a ∧ priest b) ∧ heard a ∧ heard b ∧ heard c ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,two,answer _ voices.1,answer _ voices.2.1,answer _ voices.2.2,by decide⟩

/-! Psa.99.1 Psa.99.2 Psa.99.3 Psa.99.4 Psa.99.5 |  | Who enters the gates in this invitation to praise?
The earth is called to serve with joy. The worshippers describe themselves as made by God and belonging to his flock. An account of the gate procession that required the entrants to have made themselves would exclude the singers who issue the invitation. -/
theorem flockAtGates (enters flock selfMade : Nat → Prop)
    (company : ∃ p, enters p ∧ flock p)
    (maker : ∀ p, flock p → ¬ selfMade p) : ∃ p, enters p ∧ ¬ selfMade p := by
  grind

/-! Psa.100.1 Psa.100.2 Psa.100.3 Psa.100.4 | david | What test of conduct precedes the selection of servants?
David’s song of mercy and judgment begins with a rule for the midst of his own house. What the eyes consider and the heart admits are named before the conduct of others. The judge is therefore within the reach of the household rule. -/
theorem house (inHouse bound : Talmud.Person → Talmud.Person → Prop)
    (home : inHouse Catalog.david Catalog.david)
    (rule : ∀ p, inHouse p Catalog.david → bound p Catalog.david) :
    bound Catalog.david Catalog.david ∧ ¬ (∀ p, bound p Catalog.david → p ≠ Catalog.david) := by
  grind

/-! Psa.100.4 Psa.100.5 Psa.100.6 Psa.100.7 Psa.100.8 |  | How do the positive and negative tests for servants constrain one another?
A private slanderer is excluded. Faithful walkers are invited to serve while pride bars residence and deceit is rejected. Where service entails residence, a proud candidate is excluded from service even if recommended by someone else. -/
theorem servants (proud resident serves : Nat → Prop)
    (house : ∀ p, serves p → resident p)
    (exclusion : ∀ p, proud p → ¬ resident p) : ∀ p, serves p → ¬ proud p := by
  grind

end Bible.PsalmsThrone

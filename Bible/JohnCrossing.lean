import Bible.Catalog

namespace Bible.JohnCrossing

/-! Jhn.6.1 Jhn.6.2 Jhn.6.3 Jhn.6.4 Jhn.6.16 Jhn.6.17 Jhn.6.18 Jhn.6.23 Jhn.21.1 | jesus chinnereth galilee judah capernaum rakkath | How many places must a reader distinguish when the boats come from Tiberias?
The opening gives two names of the sea and associates it with Galilee. The disciples descend to that water and set out toward Capharnaum before the rising wind. The other ships have a town of origin bearing the same name as the sea. At the last appearance the shore belongs to the sea again. -/
theorem tiberias (crosses : Talmud.Person → Catalog.Entry → Prop)
    (region goal : Catalog.Entry → Catalog.Entry)
    (feast : Talmud.Person → Prop)
    (origin : Catalog.Entry)
    (wind : Catalog.Entry → Prop)
    (first : crosses Catalog.jesus Catalog.chinnereth ∧ region Catalog.chinnereth = Catalog.galilee)
    (season : feast Catalog.judah)
    (night : goal Catalog.chinnereth = Catalog.capernaum ∧ wind Catalog.chinnereth)
    (boats : origin = Catalog.rakkath) :
    feast Catalog.judah ∧ ∃ sea, crosses Catalog.jesus sea ∧ region sea = Catalog.galilee ∧ goal sea = Catalog.capernaum ∧ wind sea ∧ sea ≠ origin := by
  exact ⟨season,_,first.1,first.2,night.1,night.2,by rw [boats]; decide⟩

/-! Jhn.6.5 Jhn.6.6 Jhn.6.7 Jhn.6.8 Jhn.6.9 Jhn.6.10 | jesus philip-g5376g andrew peter boy-barley | Can a count of the boy’s provisions be put directly beside Philip’s sum?
Philip speaks of money. Andrew, Simon Peter’s brother, points to a boy with loaves and fish. Even allowing the entire sum for bread alone, an equal allowance per seated man would be under one penny for every twenty. The calculation treats the reported five thousand as a round figure. It gives no market value for the boy’s provisions. -/
theorem units (asks names : Talmud.Person → Talmud.Person → Prop)
    (brother : Talmud.Person → Talmud.Person)
    (money loaves fish : Talmud.Person → Nat)
    (diners : Nat)
    (count : diners = 5000)
    (test : asks Catalog.jesus Catalog.«philip-g5376g» ∧ money Catalog.«philip-g5376g» = 200)
    (pointer : brother Catalog.andrew = Catalog.peter ∧ names Catalog.andrew Catalog.«boy-barley»)
    (stock : loaves Catalog.«boy-barley» = 5 ∧ fish Catalog.«boy-barley» = 2) :
    asks Catalog.jesus Catalog.«philip-g5376g» ∧ brother Catalog.andrew = Catalog.peter ∧ ∃ b, names Catalog.andrew b ∧ loaves b + fish b = 7 ∧ 20 * money Catalog.«philip-g5376g» < diners := by
  exact ⟨test.1,pointer.1,_,pointer.2,by omega,by omega⟩

/-! Jhn.6.10 Jhn.6.11 Jhn.6.12 Jhn.6.13 Jhn.6.14 Jhn.6.15 | jesus | Why can the command to gather fragments reach a crowd that is already satisfied?
Jesus gives thanks and distributes the loaves and fish. The gathering comes after people have eaten as much as they want. The twelve baskets concern the loaves. The account next records the crowd’s verdict about the sign and Jesus’ withdrawal. The count measures neither the number of diners nor a ration per person. -/
theorem remaining (thanks withdraws : Talmud.Person → Nat)
    (filled gather acclaim : Nat)
    (baskets : Nat)
    (meal : thanks Catalog.jesus < filled ∧ filled < gather)
    (left : baskets = 12)
    (response : gather < acclaim ∧ acclaim < withdraws Catalog.jesus) :
    ∃ p, thanks p < gather ∧ 0 < baskets ∧ filled < withdraws p ∧ gather < withdraws p := by
  exact ⟨Catalog.jesus,by omega,by omega,by omega,by omega⟩

/-! Jhn.6.16 Jhn.6.17 Jhn.6.18 Jhn.6.19 Jhn.6.20 Jhn.6.21 | chinnereth jesus | What does the estimate in furlongs locate within the crossing?
The wind has raised the sea and the disciples have been rowing when they see Jesus approaching on the water. Their fear precedes his address and their readiness to receive him. The two approximate figures are alternatives for the same stretch already rowed. Even treated as endpoints of an interval they cannot be added as successive legs. The account gives no distance for the final movement to land. -/
theorem oars (rows : Catalog.Entry → Nat)
    (approaches : Talmud.Person → Catalog.Entry → Prop)
    (addresses receives : Talmud.Person → Nat)
    (estimate : 25 ≤ rows Catalog.chinnereth ∧ rows Catalog.chinnereth ≤ 30)
    (sight : approaches Catalog.jesus Catalog.chinnereth)
    (order : addresses Catalog.jesus < receives Catalog.jesus) :
    ∃ sea, approaches Catalog.jesus sea ∧ rows sea ≠ 25 + 30 ∧ addresses Catalog.jesus < receives Catalog.jesus := by
  exact ⟨_,sight,by omega,order⟩

/-! Jhn.6.21 Jhn.6.22 Jhn.6.23 Jhn.6.24 Jhn.6.25 Jhn.6.26 | jesus rakkath chinnereth capernaum | Which part of the crowd’s question about the crossing does the reply leave open?
They did not see Jesus leave with the disciples. After the ships from Tiberias arrive the crowd crosses to look for him at Capharnaum. Finding him on that side sets an upper bound on his arrival. A reply about loaves and motives gives no hour. Even consecutive possible arrival times can satisfy the same later observation. -/
theorem arrival (boards : Talmud.Person → Prop)
    (cross : Catalog.Entry → Catalog.Entry → Prop)
    (found : Talmud.Person → Catalog.Entry → Nat)
    (source : Catalog.Entry)
    (absence : ¬ boards Catalog.jesus)
    (journey : source = Catalog.rakkath ∧ cross Catalog.chinnereth Catalog.capernaum)
    (room : 1 < found Catalog.jesus Catalog.capernaum) :
    source ≠ Catalog.chinnereth ∧ cross Catalog.chinnereth Catalog.capernaum ∧ ¬ boards Catalog.jesus ∧ ∃ t, t < found Catalog.jesus Catalog.capernaum ∧ t + 1 < found Catalog.jesus Catalog.capernaum := by
  exact ⟨by rw [journey.1]; decide,journey.2,absence,0,by omega,room⟩

/-! Jhn.6.26 Jhn.6.27 Jhn.6.28 Jhn.6.29 Jhn.6.30 Jhn.6.31 Jhn.6.32 Jhn.6.33 Jhn.6.34 Jhn.6.35 | jesus moses | Why does a request for lasting bread still leave a question of belief?
Jesus distinguishes food that perishes from the enduring gift, and describes belief in the one sent as the work in question. The crowd asks for a sign and recalls manna. The correction concerns Moses as giver of the true bread. The request for it always precedes the identification of the speaker as bread of life. Asking and believing are separable in the exchange. -/
theorem giver (teaches gives identifies : Talmud.Person → Prop)
    (request believes : Prop)
    (response : teaches Catalog.jesus ∧ ¬ gives Catalog.moses)
    (word : identifies Catalog.jesus)
    (exchange : request ∧ ¬ believes) :
    ∃ p, teaches p ∧ identifies p ∧ ¬ gives Catalog.moses ∧ ¬ (request → believes) := by
  exact ⟨_,response.1,word,response.2,by grind⟩

/-! Jhn.6.35 Jhn.6.36 Jhn.6.37 Jhn.6.38 Jhn.6.39 Jhn.6.40 Jhn.6.41 Jhn.6.42 Jhn.6.43 | judah jesus joseph-g2501g mary | What premise would turn knowledge of a family into an objection to descent from heaven?
Coming and believing are linked to promises of life and resurrection. The objection instead appeals to knowing father and mother. The directory indexes Joseph and Mary in that question. A claim of family acquaintance supplies no exclusion of the origin asserted unless that exclusion is assumed separately. -/
theorem parents (murmurs : Talmud.Person → Talmud.Person → Prop)
    (knownPair : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (origin : Talmud.Person → Prop)
    (objection : murmurs Catalog.judah Catalog.jesus)
    (family : knownPair Catalog.jesus Catalog.«joseph-g2501g» Catalog.mary)
    (word : origin Catalog.jesus) :
    murmurs Catalog.judah Catalog.jesus ∧ ¬ ∀ child f m, knownPair child f m → ¬ origin child := by
  exact ⟨objection,fun h => h _ _ _ family word⟩

/-! Jhn.6.44 Jhn.6.45 Jhn.6.46 Jhn.6.47 Jhn.6.48 Jhn.6.49 Jhn.6.50 Jhn.6.51 Jhn.6.52 |  | Can a believer be excluded from life by appeal to the death of the ancestors?
The requirement of drawing and the teaching about coming are followed by a promise to the believer. The death of those who ate manna is contrasted with the promise about living bread. With the promised life read the same way in verses 47 and 52, denial of it rules out each of the two sufficient conditions. -/
theorem twoPromises (believes eats lives : Prop)
    (faith : believes → lives)
    (bread : eats → lives) : ¬ lives → ¬ believes ∧ ¬ eats := by
  grind

/-! Jhn.6.53 Jhn.6.54 Jhn.6.55 Jhn.6.56 Jhn.6.57 Jhn.6.58 Jhn.6.59 Jhn.6.60 | judah jesus capernaum | Where is the promise of mutual abiding located relative to the search by ship?
The Jews ask how the gift can be made. Jesus answers with the conditions of eating and drinking, the promise of resurrection and the language of mutual abiding. The narrator locates this teaching in the synagogue at Capharnaum. Under the stated promise either missing direction of abiding defeats the joint antecedent. -/
theorem place (asks : Talmud.Person → Prop)
    (teaches : Talmud.Person → Catalog.Entry → Prop)
    (eats drinks inHim inThem : Prop)
    (dispute : asks Catalog.judah)
    (place : teaches Catalog.jesus Catalog.capernaum)
    (word : eats ∧ drinks → inHim ∧ inThem) :
    asks Catalog.judah ∧ teaches Catalog.jesus Catalog.capernaum ∧ (¬ inHim ∨ ¬ inThem → ¬ eats ∨ ¬ drinks) := by
  grind

/-! Jhn.6.61 Jhn.6.62 Jhn.6.63 Jhn.6.64 Jhn.6.65 Jhn.6.66 Jhn.6.67 Jhn.6.68 Jhn.6.69 Jhn.6.70 | jesus peter | Why does the question to the twelve follow the report that many left?
The disciples find the saying hard. Jesus speaks of spirit and life, unbelief and the gift required for coming. Many depart. Peter answers the question to the twelve by naming the source of the words of life. His answer and one departure suffice to distinguish the two responses to the same speaker. -/
theorem audience (questions answers leaves : Talmud.Person → Talmud.Person → Prop)
    (word : questions Catalog.jesus Catalog.peter)
    (reply : answers Catalog.peter Catalog.jesus ∧ ¬ leaves Catalog.peter Catalog.jesus)
    (departure : ∃ d, leaves d Catalog.jesus) :
    ∃ d, d ≠ Catalog.peter ∧ leaves d Catalog.jesus ∧ questions Catalog.jesus Catalog.peter ∧ answers Catalog.peter Catalog.jesus := by
  obtain ⟨d,h⟩ := departure
  exact ⟨d,by grind,h,word,reply.1⟩

/-! Jhn.6.65 Jhn.6.68 Jhn.6.69 Jhn.6.70 Jhn.6.71 Jhn.6.72 | peter jesus judas simon-g4613l | Which Simon answers and which Simon is named in the account of betrayal?
Simon Peter speaks to Jesus. The next Simon is named as the father of Judas Iscariot. The closing identification relates the warning about one of the twelve to Judas. It does not assign the betrayal to the father or to the disciple who answered. -/
theorem twoSimons (answers betrays : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (reply : answers Catalog.peter Catalog.jesus)
    (warning : betrays Catalog.judas Catalog.jesus)
    (family : father Catalog.judas = Catalog.«simon-g4613l») :
    ∃ p b, answers p Catalog.jesus ∧ betrays b Catalog.jesus ∧ p ≠ b ∧ p ≠ father b := by
  exact ⟨_,_,reply,warning,by decide,by rw [family]; decide⟩

end Bible.JohnCrossing

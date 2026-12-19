import Bible.Catalog

namespace Bible.JohnWell

/-! Jhn.4.1 Jhn.4.2 Jhn.4.3 Jhn.4.4 Jhn.4.5 Jhn.4.6 | pharisee jesus john judea samaria galilee sychar jacobs-well | How are the departure, destination and intermediate stop distinguished?
Jesus hears what has reached the Pharisees about his disciples and John. He leaves Judea for Galilee by way of Samaria. Sichar is a Samaritan city. The stop beside Jacob’s well belongs to the intervening region. The itinerary does not put the well in either terminal region. -/
theorem sichar (hearsOf : Catalog.Entry → Talmud.Person → Prop)
    (route : Talmud.Person → List Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (near : Catalog.Entry → Catalog.Entry → Prop)
    (news : hearsOf Catalog.pharisee Catalog.jesus ∧ hearsOf Catalog.pharisee Catalog.john)
    (way : route Catalog.jesus = [Catalog.judea,Catalog.samaria,Catalog.galilee])
    (town : region Catalog.sychar = Catalog.samaria)
    (site : near Catalog.«jacobs-well» Catalog.sychar) :
    hearsOf Catalog.pharisee Catalog.jesus ∧ hearsOf Catalog.pharisee Catalog.john ∧ ∃ t, near Catalog.«jacobs-well» t ∧ (route Catalog.jesus)[1]? = some (region t) ∧ region t ∉ [Catalog.judea,Catalog.galilee] := by
  exact ⟨news.1,news.2,_,site,by rw [way,town]; rfl,by rw [town]; decide⟩

/-! Jhn.4.5 Jhn.4.6 Jhn.4.7 Jhn.4.11 Jhn.4.12 | israel joseph jacobs-well sychar jesus woman-at-well | What two gifts are attached to Jacob near Sichar?
The narrator speaks of land given by Jacob to Joseph and locates the well where Jesus rests. The woman calls Jacob their father and speaks of his giving them the well, which also served children and cattle. The land and the well have a giver in common. The recipients are described differently. -/
theorem inheritance (landTo : Talmud.Person → Talmud.Person → Prop)
    (near : Catalog.Entry → Catalog.Entry → Prop)
    (credits : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (rests : Talmud.Person → Catalog.Entry → Prop)
    (field : landTo Catalog.israel Catalog.joseph)
    (town : near Catalog.«jacobs-well» Catalog.sychar)
    (visit : rests Catalog.jesus Catalog.«jacobs-well»)
    (account : credits Catalog.«woman-at-well» Catalog.israel Catalog.«jacobs-well») :
    ∃ p w, landTo p Catalog.joseph ∧ credits Catalog.«woman-at-well» p w ∧ near w Catalog.sychar ∧ rests Catalog.jesus w := by
  exact ⟨_,_,field,account,town,visit⟩

/-! Jhn.4.6 Jhn.4.7 Jhn.4.8 Jhn.4.9 Jhn.4.10 | jesus jacobs-well woman-at-well samaria judah | How does the proposed direction of the request reverse at the well?
Jesus rests while the disciples buy food. The woman of Samaria comes to draw and is surprised that a Jew asks her for a drink. The next saying considers her asking him instead. Modelling the second as a proposed request preserves the difference between what has happened and what might follow recognition. -/
theorem drink (atWell associated : Talmud.Person → Catalog.Entry → Prop)
    (jew : Talmud.Person → Talmud.Person → Prop)
    (asks proposed : Talmud.Person → Talmud.Person → Prop)
    (site : atWell Catalog.jesus Catalog.«jacobs-well»)
    (people : associated Catalog.«woman-at-well» Catalog.samaria ∧ jew Catalog.jesus Catalog.judah)
    (actual : asks Catalog.jesus Catalog.«woman-at-well»)
    (offer : proposed Catalog.«woman-at-well» Catalog.jesus) :
    ∃ p q, atWell p Catalog.«jacobs-well» ∧ associated q Catalog.samaria ∧ jew p Catalog.judah ∧ p ≠ q ∧ asks p q ∧ proposed q p := by
  exact ⟨_,_,site,people.1,people.2,by decide,actual,offer⟩

/-! Jhn.4.10 Jhn.4.11 Jhn.4.12 | woman-at-well jesus jacobs-well | What part of the woman’s objection depends on the ordinary means of drawing water?
The well is deep and the speaker has no vessel to draw with. Given a rule that ordinary drawing from this well requires equipment, the objection rules out that means for Jesus. The rule has no premise equating living water with water drawn by that means. -/
theorem bucket (asks : Talmud.Person → Talmud.Person → Prop)
    (draws : Talmud.Person → Catalog.Entry → Prop)
    (equipped : Talmud.Person → Prop)
    (question : asks Catalog.«woman-at-well» Catalog.jesus)
    (lack : ¬ equipped Catalog.jesus)
    (need : ∀ p, draws p Catalog.«jacobs-well» → equipped p) :
    asks Catalog.«woman-at-well» Catalog.jesus ∧ ¬ draws Catalog.jesus Catalog.«jacobs-well» := by
  exact ⟨question,fun h => lack (need _ h)⟩

/-! Jhn.4.13 Jhn.4.14 Jhn.4.15 | woman-at-well jesus jacobs-well | Why do the two descriptions of water resist identification on the stated test?
Jesus contrasts water followed by renewed thirst with the gift described as a spring to everlasting life. The woman asks for that gift to avoid returning to draw. Using future thirst after drinking as the test, the two sources cannot be identical under those two descriptions. -/
theorem thirst (asks : Talmud.Person → Talmud.Person → Prop)
    (thirstReturns : Catalog.Entry → Prop)
    (gift : Catalog.Entry)
    (request : asks Catalog.«woman-at-well» Catalog.jesus)
    (ordinary : thirstReturns Catalog.«jacobs-well»)
    (promise : ¬ thirstReturns gift) :
    asks Catalog.«woman-at-well» Catalog.jesus ∧ gift ≠ Catalog.«jacobs-well» := by
  grind

/-! Jhn.4.16 Jhn.4.17 Jhn.4.18 Jhn.4.19 | jesus woman-at-well | How can the answer about having no husband be called true after five marriages?
Jesus asks the woman to call her husband. He affirms her present answer and speaks of five past husbands. A past count of five and a present count of zero describe different times. The person with her now is expressly excluded from the present count. -/
theorem husbands (speaksTo : Talmud.Person → Talmud.Person → Prop)
    (past presentCount : Talmud.Person → Nat)
    (word : speaksTo Catalog.jesus Catalog.«woman-at-well»)
    (thenFive : past Catalog.«woman-at-well» = 5)
    (nowNone : presentCount Catalog.«woman-at-well» = 0) :
    ∃ p, speaksTo Catalog.jesus p ∧ past p > 0 ∧ presentCount p = 0 := by
  exact ⟨_,word,by omega,nowNone⟩

/-! Jhn.4.19 Jhn.4.20 Jhn.4.21 Jhn.4.22 Jhn.4.23 Jhn.4.24 | jesus woman-at-well judah jerusalem | What remains necessary when neither proposed place is made decisive?
The woman contrasts worship on this mountain with a claim about Jerusalem. Jesus mentions salvation from the Jews and speaks of an hour when neither place is the condition. The test about worship in spirit and truth requires both regardless of which location is considered. -/
theorem mountain (addresses : Talmud.Person → Talmud.Person → Prop)
    (mentions : Talmud.Person → Talmud.Person → Prop)
    (worship spirit truth : Catalog.Entry → Prop)
    (mountain : Catalog.Entry)
    (answer : addresses Catalog.jesus Catalog.«woman-at-well»)
    (source : mentions Catalog.jesus Catalog.judah)
    (rule : ∀ site, worship site → spirit site ∧ truth site) :
    addresses Catalog.jesus Catalog.«woman-at-well» ∧ mentions Catalog.jesus Catalog.judah ∧ ∀ site ∈ [mountain,Catalog.jerusalem], ¬ truth site ∨ ¬ spirit site → ¬ worship site := by
  exact ⟨answer,source,by grind⟩

/-! Jhn.4.25 Jhn.4.26 Jhn.4.27 Jhn.4.28 Jhn.4.29 Jhn.4.30 | jesus woman-at-well jacobs-well | How does the errand to draw water turn into an invitation to the town?
The woman names the expected Messias. Jesus identifies himself as the speaker. When the disciples return she leaves her waterpot and invites others to see a man who told her what she had done. The invitation concerns the same speaker she met beside the well. The people’s approach follows it. -/
theorem waterpot (speaks invitesToSee : Talmud.Person → Talmud.Person → Prop)
    (leavesPot : Talmud.Person → Catalog.Entry → Prop)
    (reply : speaks Catalog.jesus Catalog.«woman-at-well»)
    (pot : leavesPot Catalog.«woman-at-well» Catalog.«jacobs-well»)
    (appeal : invitesToSee Catalog.«woman-at-well» Catalog.jesus) :
    ∃ p q, speaks p q ∧ leavesPot q Catalog.«jacobs-well» ∧ invitesToSee q p := by
  exact ⟨_,_,reply,pot,appeal⟩

/-! Jhn.4.27 Jhn.4.31 Jhn.4.32 Jhn.4.33 Jhn.4.34 | jesus | Why does the question about someone bringing food fail to capture the answer?
The disciples ask Jesus to eat and wonder whether someone else has brought food. Jesus gives the will of his sender and the completion of the work as his food. A supply condition for an ordinary meal need not be a condition of doing this work. -/
theorem food (works meal brought : Talmud.Person → Prop)
    (ordinary : ∀ p, meal p → brought p)
    (task : works Catalog.jesus)
    (assumption : ¬ brought Catalog.jesus) :
    ¬ meal Catalog.jesus ∧ ¬ ∀ p, works p → brought p := by
  grind

/-! Jhn.4.35 Jhn.4.36 Jhn.4.37 Jhn.4.38 |  | How can the sower and reaper share joy without being the same worker?
The familiar four-month wait is contrasted with fields already white. One worker sows, another reaps and enters into the earlier labour. If joy belongs to each who shares in the harvest in either capacity, two different workers can rejoice over one harvest. -/
theorem harvest (sows reaps rejoices : Nat → Prop)
    (two : ∃ a b, a ≠ b ∧ sows a ∧ reaps b)
    (shared : ∀ p, sows p ∨ reaps p → rejoices p) : ∃ a b, a ≠ b ∧ rejoices a ∧ rejoices b := by
  obtain ⟨a,b,h,s,r⟩ := two
  exact ⟨a,b,h,shared a (.inl s),shared b (.inr r)⟩

/-! Jhn.4.28 Jhn.4.29 Jhn.4.30 Jhn.4.39 Jhn.4.40 Jhn.4.41 Jhn.4.42 Jhn.4.43 | woman-at-well samaria | Why does crediting the woman for an earlier report not conflict with the later account of belief?
Many Samaritans first believe on the woman’s word. They invite Jesus to stay and hear him themselves. The final words to the woman concern the basis on which they now believe. One person could trust her report first and later have independent testimony. There is no requirement that the two groups be disjoint. -/
theorem belief (reportsTo : Talmud.Person → Catalog.Entry → Prop)
    (days : Catalog.Entry → Nat)
    (news : reportsTo Catalog.«woman-at-well» Catalog.samaria)
    (stay : days Catalog.samaria = 2) :
    reportsTo Catalog.«woman-at-well» Catalog.samaria ∧ ∃ hearsDirectly : Nat → Prop, ¬ hearsDirectly 0 ∧ hearsDirectly (days Catalog.samaria) := by
  exact ⟨news,fun t => 0 < t,by decide,by rw [stay]; decide⟩

/-! Jhn.4.43 Jhn.4.44 Jhn.4.45 Jhn.4.46 Jhn.4.47 | jesus judea galilee jerusalem ruler-cana | Where had the Galileans seen the acts that prompted their welcome?
Jesus goes into Galilee after the two days. Those welcoming him there had themselves gone to the festival in Jerusalem. The ruler also hears of the movement from Judea into Galilee. Their reason for receiving a traveller thus refers to an earlier encounter away from the place of welcome. -/
theorem galileans (fromPlace toPlace : Talmud.Person → Catalog.Entry)
    (witnessedAt : Catalog.Entry → Catalog.Entry)
    (hearsOf : Talmud.Person → Talmud.Person → Prop)
    (journey : fromPlace Catalog.jesus = Catalog.judea ∧ toPlace Catalog.jesus = Catalog.galilee)
    (festival : witnessedAt Catalog.galilee = Catalog.jerusalem)
    (news : hearsOf Catalog.«ruler-cana» Catalog.jesus) :
    hearsOf Catalog.«ruler-cana» Catalog.jesus ∧ fromPlace Catalog.jesus = Catalog.judea ∧ witnessedAt (toPlace Catalog.jesus) ≠ toPlace Catalog.jesus := by
  exact ⟨news,journey.1,by rw [journey.2,festival]; decide⟩

/-! Jhn.4.46 Jhn.4.47 Jhn.4.48 Jhn.4.49 Jhn.4.50 Jhn.4.51 | jesus cana galilee son-capernaum capernaum ruler-cana | Does the ruler obtain the requested visit before trusting the word about his son?
The father comes to Cana of Galilee and urges Jesus to come down to his son at Capharnaum. He believes the word and goes on his way before servants meet him. The locations of the assurance and the sickness are distinct. The father’s departure on that assurance precedes the servants’ confirmation. -/
theorem towns (speaksAt sickAt : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (trusts meets : Talmud.Person → Nat)
    (town : speaksAt Catalog.jesus = Catalog.cana ∧ region Catalog.cana = Catalog.galilee)
    (boy : sickAt Catalog.«son-capernaum» = Catalog.capernaum ∧ father Catalog.«son-capernaum» = Catalog.«ruler-cana»)
    (way : trusts Catalog.«ruler-cana» < meets Catalog.«ruler-cana») :
    region (speaksAt Catalog.jesus) = Catalog.galilee ∧ ∃ child, sickAt child ≠ speaksAt Catalog.jesus ∧ trusts (father child) < meets (father child) := by
  exact ⟨by rw [town.1,town.2],Catalog.«son-capernaum»,by rw [boy.1,town.1]; decide,by rw [boy.2]; exact way⟩

/-! Jhn.4.50 Jhn.4.51 Jhn.4.52 Jhn.4.53 Jhn.4.54 Jhn.2.11 | son-capernaum ruler-cana jesus judea galilee cana | Which two reports allow the father to identify the same hour?
The servants say the fever left yesterday at the seventh hour. The father connects this with the hour of Jesus’ assurance. His household believes. John relates this second sign on the return from Judea to Galilee to the beginning of signs at Cana. Agreement of the two hours need not measure travel time. -/
theorem hour (feverLeft spoke : Talmud.Person → Nat)
    (recognizes : Talmud.Person → Prop)
    (journey : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (first : Talmud.Person → Catalog.Entry)
    (report : feverLeft Catalog.«son-capernaum» = 7)
    (comparison : recognizes Catalog.«ruler-cana» ∧ spoke Catalog.jesus = feverLeft Catalog.«son-capernaum»)
    (road : journey Catalog.jesus Catalog.judea Catalog.galilee)
    (start : first Catalog.jesus = Catalog.cana) :
    recognizes Catalog.«ruler-cana» ∧ spoke Catalog.jesus = 7 ∧ ∃ p, first p = Catalog.cana ∧ journey p Catalog.judea Catalog.galilee := by
  exact ⟨comparison.1,comparison.2.trans report,_,start,road⟩

end Bible.JohnWell

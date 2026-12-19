import Bible.Catalog

namespace Bible.MatthewCrossing

/-! Mat.8.1 Mat.8.2 Mat.8.3 Mat.8.4 | jesus moses | How can the cleansed man keep silence while offering testimony?
A man approaches after the descent from the mountain. Jesus touches him and answers his conditional appeal with an expression of will. The ensuing instructions restrict publicity while requiring inspection and the gift prescribed by Moses. Those demands can hold together when a public report is distinguished from showing the priest. -/
theorem testimony (touch willClean : Talmud.Person → Prop)
    (gift : Talmud.Person → Prop)
    (clean showPriest publicReport : Prop)
    (reply : touch Catalog.jesus ∧ willClean Catalog.jesus)
    (result : touch Catalog.jesus → willClean Catalog.jesus → clean)
    (order : clean → showPriest ∧ gift Catalog.moses ∧ ¬ publicReport) :
    clean ∧ gift Catalog.moses ∧ ¬ (showPriest → publicReport) := by
  grind

/-! Mat.8.5 Mat.8.6 Mat.8.7 Mat.8.8 Mat.8.9 Mat.8.10 Mat.8.13 | centurion-capernaum servant-capernaum capernaum jesus israel | What part of the centurion’s argument is tested by the hour of recovery?
The officer at Capharnaum describes a servant ill at home. He understands how an order given in one place can be effective elsewhere. Jesus praises his faith in comparison with what he has found in Israel. The servant recovers at the hour Jesus addresses the officer. Name the two different recipients of speech and healing. -/
theorem command (requests : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (praises : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (address : Talmud.Person → Talmud.Person → Nat)
    (recovery : Talmud.Person → Nat)
    (plea : requests Catalog.«centurion-capernaum» Catalog.«servant-capernaum» Catalog.capernaum)
    (faith : praises Catalog.jesus Catalog.«centurion-capernaum» Catalog.israel)
    (hour : address Catalog.jesus Catalog.«centurion-capernaum» = recovery Catalog.«servant-capernaum») :
    ∃ officer patient, officer ≠ patient ∧ requests officer patient Catalog.capernaum ∧ praises Catalog.jesus officer Catalog.israel ∧ recovery patient = address Catalog.jesus officer := by
  exact ⟨_,_,by decide,plea,faith,hour.symm⟩

/-! Mat.8.8 Mat.8.9 | centurion-capernaum | Does giving orders imply that the centurion is answerable to nobody?
The centurion says that he too is subject to authority and describes a soldier going, another coming and a servant acting on command. Being at the receiving end of one order is compatible with being at the giving end of another. -/
theorem orders (above : Talmud.Person → Talmud.Person → Prop)
    (subject : ∃ p, above p Catalog.«centurion-capernaum»)
    (commands : ∃ q, above Catalog.«centurion-capernaum» q) :
    ¬ ∀ p q, above p q → ¬ ∃ r, above r p := by
  grind

/-! Mat.8.11 Mat.8.12 | abraham isaac israel | What distinction does the table with the three patriarchs make?
Travellers from east and west sit with Abraham, Isaac and Jacob. The announcement of exclusion of children of the kingdom warns against treating that designation alone as a sufficient condition for a seat. -/
theorem guests (seated child : Nat → Prop)
    (withWhom : Nat → List Talmud.Person)
    (guests : ∃ p, seated p ∧ withWhom p = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (outside : ∃ q, child q ∧ ¬ seated q) :
    ∃ p q, withWhom p = [Catalog.abraham,Catalog.isaac,Catalog.israel] ∧ seated p ∧ child q ∧ p ≠ q := by
  obtain ⟨p,s,w⟩ := guests
  obtain ⟨q,c,n⟩ := outside
  exact ⟨_,_,w,s,c,fun h => n (h ▸ s)⟩

/-! Mat.8.14 Mat.8.15 | a-wife-of-peter peter motherinlaw-of-peter jesus | Whose hand is touched in Peter’s house?
The woman with the fever is related to Peter through his wife. The woman whose hand Jesus touches is the one who rises to serve. Following both family links avoids assigning the illness to Peter’s wife. -/
theorem household (wife mother touches : Talmud.Person → Talmud.Person → Prop)
    (served : Talmud.Person → Prop)
    (family : wife Catalog.«a-wife-of-peter» Catalog.peter ∧ mother Catalog.«motherinlaw-of-peter» Catalog.«a-wife-of-peter»)
    (recovery : touches Catalog.jesus Catalog.«motherinlaw-of-peter» ∧ served Catalog.«motherinlaw-of-peter») :
    ∃ w m, wife w Catalog.peter ∧ mother m w ∧ touches Catalog.jesus m ∧ served m ∧ m ≠ w := by
  exact ⟨_,_,family.1,family.2,recovery.1,recovery.2,by decide⟩

/-! Mat.8.16 Mat.8.17 | isaiah | How far does the evening account’s universal claim extend?
Many are brought for deliverance and all the sick there are healed. Matthew connects the action to the words of Isaias about bearing infirmities. Even with the universal description the domain is the sick presented in the scene. -/
theorem evening (brought sick healed : Nat → Prop)
    (quoted : Talmud.Person → Prop)
    (prophet : quoted Catalog.isaiah)
    (allHere : ∀ i, brought i → sick i → healed i) :
    quoted Catalog.isaiah ∧ ∀ i, sick i ∧ ¬ healed i → ¬ brought i := by
  grind

/-! Mat.8.18 Mat.8.19 Mat.8.20 Mat.8.21 Mat.8.22 Mat.8.23 | jesus | What does boarding the boat demonstrate about following Jesus?
Jesus orders a crossing. A scribe announces willingness and hears about having nowhere to rest. A disciple raises a prior obligation. Boarding identifies followers who actually depart. The account need not assign a place aboard to every speaker from the shore. -/
theorem follow (orders aboard : Talmud.Person → Prop)
    (disciples follow : Nat → Prop)
    (depart : orders Catalog.jesus ∧ aboard Catalog.jesus)
    (company : ∀ i, disciples i → aboard Catalog.jesus → follow i) :
    orders Catalog.jesus ∧ ∀ i, ¬ follow i → ¬ disciples i := by
  grind

/-! Mat.8.23 Mat.8.24 Mat.8.25 Mat.8.26 Mat.8.27 | jesus | Which words precede the calm in Matthew’s storm account?
When waves cover the boat Jesus is asleep. The disciples wake him and ask to be saved. Jesus questions their fear before commanding the winds and sea. Only after the calm do the men ask who he is. Both questions are located relative to the same intervention. -/
theorem storm (woken rebukes commands : Talmud.Person → Nat)
    (waves calm wonder : Nat)
    (sleep : waves < woken Catalog.jesus)
    (fear : woken Catalog.jesus ≤ rebukes Catalog.jesus)
    (wind : rebukes Catalog.jesus < commands Catalog.jesus)
    (sea : commands Catalog.jesus < calm)
    (question : calm < wonder) :
    waves < rebukes Catalog.jesus ∧ rebukes Catalog.jesus < calm ∧ calm < wonder ∧ commands Catalog.jesus < wonder := by
  omega

/-! Mat.8.28 Mat.8.29 | two-gerasa jesus gerasa | What stays constant across the five versions of the encounter on the far shore?
The two men come from the tombs and challenge Jesus. English, Latin and Italian have forms of Gerasa. Greek and Russian have forms of Gergesa. The shared geographical entry collects these readings. All five specify two men. Agreement on the count does not decide which place name is earlier. -/
theorem arrival (meets : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (tombs : meets Catalog.«two-gerasa» Catalog.jesus Catalog.gerasa) :
    let readings := [("Gerasens",2),("Gerasenorum",2),("Geraseni",2),("Гергесинскую",2),("γεργεσηνων",2)]
  meets Catalog.«two-gerasa» Catalog.jesus Catalog.gerasa ∧ (readings.map Prod.fst).Nodup ∧ (readings.map Prod.snd).eraseDups = [2] := by
  exact ⟨tombs,by decide,by decide⟩

/-! Mat.8.30 Mat.8.31 Mat.8.32 |  | Whose destruction in the water follows the permission to enter the herd?
The spirits ask to enter the swine. The command is given, the herd runs down the slope into the sea and every animal perishes. Quantifying over members of the herd rules out a surviving animal from it without extending this conclusion to the men or keepers. -/
theorem herd (swine ran drowned : Nat → Prop)
    (descent : ∀ i, swine i → ran i)
    (sea : ∀ i, swine i → ran i → drowned i) : ¬ ∃ i, swine i ∧ ¬ drowned i := by
  grind

/-! Mat.8.28 Mat.8.33 Mat.8.34 Mat.9.1 | two-gerasa jesus | Who reports the encounter, who asks for departure and who crosses again?
The keepers run into the city and include the story of the two men in their report. The city goes out to Jesus and asks him to leave. He enters the boat and crosses to his own city. These roles connect the two voyages without placing the messengers aboard. -/
theorem returnVoyage (report : Catalog.Entry → Nat)
    (request sail arrive : Talmud.Person → Nat)
    (keepers : report Catalog.«two-gerasa» < request Catalog.jesus)
    (city : request Catalog.jesus < sail Catalog.jesus)
    (voyage : sail Catalog.jesus < arrive Catalog.jesus) :
    report Catalog.«two-gerasa» < sail Catalog.jesus ∧ request Catalog.jesus < arrive Catalog.jesus := by
  omega

/-! Mat.9.1 Mat.9.2 Mat.9.3 Mat.9.4 Mat.9.5 Mat.9.6 Mat.9.7 Mat.9.8 | jesus | How does the paralysed man’s walk bear on the disputed claim?
After the crossing Jesus announces forgiveness. The scribes object inwardly. The command to rise and carry the bed supplies a visible event. Under the stated purpose of the sign, taking the walk as evidence for authority is distinct from seeing the forgiveness itself. -/
theorem visibleTest (claims commands : Talmud.Person → Prop)
    (walked evidence : Prop)
    (words : claims Catalog.jesus ∧ commands Catalog.jesus)
    (sign : ∀ p, claims p → commands p → walked → evidence)
    (home : walked) : ∃ p, claims p ∧ commands p ∧ evidence := by
  exact ⟨_,words.1,words.2,sign _ words.1 words.2 home⟩

/-! Mat.9.9 Mat.9.10 Mat.9.11 Mat.9.12 Mat.9.13 | matthew jesus pharisee | How does the call at the customs house answer the objection about the meal?
Matthew follows Jesus from the customs house. The Pharisees ask about eating with publicans and sinners. The physician comparison makes need a reason for attention, and the appeal to mercy gives the corresponding purpose. The tax collector supplies a concrete case against excluding all such people from the call. -/
theorem table (calls : Talmud.Person → Talmud.Person → Prop)
    (tax : Talmud.Person → Prop)
    (objects : Catalog.Entry → Talmud.Person → Prop)
    (customs : tax Catalog.matthew ∧ calls Catalog.jesus Catalog.matthew)
    (meal : objects Catalog.pharisee Catalog.jesus) :
    objects Catalog.pharisee Catalog.jesus ∧ ¬ ∀ p, tax p → ¬ calls Catalog.jesus p := by
  grind

/-! Mat.9.14 Mat.9.15 | john pharisee jesus | Can the present absence of fasting settle what the disciples will do later?
John’s disciples compare their practice with that of the Pharisees. Jesus gives the presence and removal of the bridegroom as different circumstances. A rule that made disciples’ practice constant across those circumstances would lose the temporal force of the answer. -/
theorem fasting (disciplesAsk : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (fast : Nat → Prop)
    (now later : Nat)
    (question : disciplesAsk Catalog.john Catalog.pharisee Catalog.jesus)
    (present : ¬ fast now)
    (removed : fast later) :
    disciplesAsk Catalog.john Catalog.pharisee Catalog.jesus ∧ now ≠ later ∧ ¬ ∀ i j, fast i → fast j := by
  grind

/-! Mat.9.16 Mat.9.17 |  | What is lost by putting new wine into old bottles?
Raw cloth on an old garment enlarges the rent. The second example specifies losses on both sides, the wine and the containers. If new wine is kept in either new or old bottles under those conditions, retaining either component requires the new containers. -/
theorem vessels (fresh wine bottles : Prop)
    (old : ¬ fresh → ¬ wine ∧ ¬ bottles)
    (new : fresh → wine ∧ bottles) : (wine ∨ bottles) ↔ (fresh ∧ wine ∧ bottles) := by
  grind

/-! Mat.9.18 Mat.9.19 Mat.9.20 Mat.9.21 Mat.9.22 Mat.9.23 Mat.9.24 Mat.9.25 Mat.9.26 | ruler-matthew rulers-daughter jesus woman-twelve-years | Which two people are addressed or described as daughter?
A ruler asks Jesus for his daughter. While Jesus follows him, a woman who has suffered for twelve years touches his garment and hears herself addressed as daughter. On reaching the house he takes the girl’s hand. Keeping the two recipients separate places one episode inside the other. -/
theorem interruption (parent speaksTo follows : Talmud.Person → Talmud.Person → Prop)
    (asks touch rise : Talmud.Person → Nat)
    (request : parent Catalog.«ruler-matthew» Catalog.«rulers-daughter» ∧ follows Catalog.jesus Catalog.«ruler-matthew»)
    (voice : speaksTo Catalog.jesus Catalog.«woman-twelve-years»)
    (first : asks Catalog.«ruler-matthew» < touch Catalog.«woman-twelve-years»)
    (second : touch Catalog.«woman-twelve-years» < rise Catalog.«rulers-daughter») :
    ∃ father girl woman, parent father girl ∧ follows Catalog.jesus father ∧ speaksTo Catalog.jesus woman ∧ girl ≠ woman ∧ asks father < touch woman ∧ touch woman < rise girl := by
  exact ⟨_,_,_,request.1,request.2,voice,by decide,first,second⟩

/-! Mat.9.18 Mat.9.23 Mat.9.24 Mat.9.25 Mat.9.26 | rulers-daughter | Do the five editions describe the girl in the same terms when the request is made?
The ruler’s speech in English, Latin, Italian and Greek reports a death. The Russian Synodal version has умирает, dying. Keep this difference separate from the later statement about sleep, the derision in the house and the account of the girl rising. -/
theorem report (raised : Talmud.Person → Prop)
    (ending : raised Catalog.«rulers-daughter») :
    let speech := [("dead",true),("defuncta est",true),("è morta",true),("умирает",false),("ετελευτησεν",true)]
  (speech.filter Prod.snd).length = 4 ∧ (speech.filter (fun s => !s.2)).map Prod.fst = ["умирает"] ∧ raised Catalog.«rulers-daughter» := by
  exact ⟨by decide,by decide,ending⟩

/-! Mat.9.27 Mat.9.28 Mat.9.29 Mat.9.30 Mat.9.31 | jesus david | What is the limit of the two men’s earlier assent?
Addressing Jesus as Son of David, both men affirm that he can restore sight. When their eyes are opened, they spread the news in spite of a strict charge. Agreement about his ability did not ensure observance of the later instruction. -/
theorem blindMen (appeal : Talmud.Person → Talmud.Person → Prop)
    (assent obey report : Prop)
    (cry : appeal Catalog.jesus Catalog.david)
    (reply : assent)
    (charge : obey → ¬ report)
    (news : report) : appeal Catalog.jesus Catalog.david ∧ ¬ (assent → obey) := by
  grind

/-! Mat.9.32 Mat.9.33 Mat.9.34 | israel pharisee | Which observation can survive the opposed reactions to the man’s speech?
The man speaks after the spirit leaves. The crowd calls it unprecedented in Israel. The Pharisees attribute the expulsion to the prince of devils. A disagreement about the agent does not require disagreement about the return of speech. -/
theorem attribution (unprecedented : Talmud.Person → Prop)
    (attributes deniesSpeech : Catalog.Entry → Prop)
    (speaks : Prop)
    (crowd : unprecedented Catalog.israel)
    (critics : attributes Catalog.pharisee)
    (event : speaks)
    (accepts : ∀ g, attributes g → ¬ deniesSpeech g) :
    unprecedented Catalog.israel ∧ speaks ∧ ¬ ∀ g, attributes g → deniesSpeech g := by
  grind

/-! Mat.9.35 Mat.9.36 Mat.9.37 Mat.9.38 | jesus | How many new workers would close a shortage in the harvest image?
As Jesus teaches and heals in towns and cities, he sees the crowds as sheep without a shepherd. The prayer asks for labourers for an abundant harvest. Model the shortfall in units of work one labourer can cover. The least sufficient addition is exactly the unmet demand. -/
theorem labour (asks : Talmud.Person → Prop)
    (work workers extra : Nat)
    (prayer : asks Catalog.jesus)
    (shortage : workers < work) :
    asks Catalog.jesus ∧ 0 < work - workers ∧ (work ≤ workers + extra ↔ work - workers ≤ extra) := by
  exact ⟨prayer,by omega,by omega⟩

end Bible.MatthewCrossing

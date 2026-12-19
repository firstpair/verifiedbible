import Bible.Catalog
import Bible.Corinth

namespace Bible.FirstCorinthFarewell

/-! 1Co.16.1 1Co.16.2 | galatia corinth | What is meant to be ready before the visit?
Paul extends the direction given in Galatia to the Corinthians. Setting something aside on the first day each week is meant to avoid a new collection at his arrival. If each of two weekly portions is ready and their sum meets the proposed gift, subtracting the provision leaves no amount to collect. The passage fixes no contribution rate. -/
theorem collection (instruction : Catalog.Entry → Nat)
    (first second target : Nat)
    (shared : instruction Catalog.galatia = instruction Catalog.corinth)
    (ready : target ≤ first + second) :
    instruction Catalog.corinth = instruction Catalog.galatia ∧ target - (first + second) = 0 := by
  exact ⟨shared.symm,by omega⟩

/-! 1Co.16.2 1Co.16.3 1Co.16.4 | jerusalem | What remains fixed if Paul's participation in the journey is undecided?
The Corinthians approve the bearers by letters and Paul proposes to send them to Jerusalem. His own travel with them is made conditional. Given an approved bearer, there is a proposed carrier for that destination in either case. The proof concerns the plan and does not record an arrival. -/
theorem delegates (approved accompanies : Nat → Prop)
    (sentTo : Nat → Catalog.Entry → Prop)
    (paulGoes : Prop)
    (choice : ∃ n, approved n)
    (mission : ∀ n, approved n → sentTo n Catalog.jerusalem)
    (company : paulGoes → ∀ n, approved n → accompanies n) :
    ∃ n, approved n ∧ sentTo n Catalog.jerusalem ∧ (paulGoes → accompanies n) := by
  obtain ⟨n,h⟩ := choice
  exact ⟨n,h,mission n h,fun p => company p n h⟩

/-! 1Co.16.5 1Co.16.6 1Co.16.7 1Co.16.8 1Co.16.9 | pentecost ephesus macedonia corinth | Which ordering is intended even though wintering at Corinth is uncertain?
Paul expects to stay in Ephesus until Pentecost and proposes to pass through Macedonia on his way to Corinth. He gives an open door and many adversaries together as circumstances in Ephesus. The proposed order of stops does not require turning a possible winter stay into a promise. -/
theorem itinerary (leave arrive festival : Catalog.Entry → Nat)
    (opportunity opposition : Catalog.Entry → Prop)
    (stay : festival Catalog.pentecost ≤ leave Catalog.ephesus)
    (journey : leave Catalog.ephesus ≤ arrive Catalog.macedonia)
    (sequence : arrive Catalog.macedonia < arrive Catalog.corinth)
    (setting : opportunity Catalog.ephesus ∧ opposition Catalog.ephesus) :
    festival Catalog.pentecost < arrive Catalog.corinth ∧ ¬ (∀ p, opportunity p → ¬ opposition p) := by
  exact ⟨by omega,fun h => h _ setting.1 setting.2⟩

/-! 1Co.16.10 1Co.16.11 1Co.16.12 | timothy apollos | Can a request to come be treated as a confirmed arrival?
Timothy's reception is conditional on his coming. Paul wants him conducted in peace. He also says that he urged Apollo to come but Apollo did not wish to do so at this time. One request without present willingness blocks a general inference to willingness. Timothy's reception remains conditional. -/
theorem visits (comes welcome urged willingNow : Talmud.Person → Prop)
    (timothy : comes Catalog.timothy → welcome Catalog.timothy)
    (apollo : urged Catalog.apollos ∧ ¬ willingNow Catalog.apollos) :
    (comes Catalog.timothy → welcome Catalog.timothy) ∧ ¬ (∀ p, urged p → willingNow p) := by
  exact ⟨timothy,fun h => apollo.2 (h _ apollo.1)⟩

/-! 1Co.16.13 1Co.16.14 |  | Is steadfastness outside the scope of the final direction about charity?
Paul asks for vigilance, firmness and strength, then directs that everything be done in charity. Taking the named actions as instances of the readers' conduct applies the final direction to each of them. No class of forceful action has been exempted. -/
theorem watch (action charitable : Nat → Prop)
    (watch stand strengthen : Nat)
    (named : action watch ∧ action stand ∧ action strengthen)
    (rule : ∀ n, action n → charitable n) :
    charitable watch ∧ charitable stand ∧ charitable strengthen := by
  exact ⟨rule _ named.1,rule _ named.2.1,rule _ named.2.2⟩

/-! 1Co.16.15 1Co.16.16 1Co.16.17 1Co.16.18 1Co.1.16 | house-stephanas stephanas achaia fortunatus achaicus | How does the household remembered at baptism reappear in the request for recognition?
The early recollection gives a household entry. At the close the household of Stephanas is associated with the firstfruits of Achaia and service. The three named visitors refresh the writer and readers. Apply the earlier service criterion to each visitor without assuming that Fortunatus or Achaicus belonged to the baptized household. -/
theorem household (head : Catalog.Entry → Talmud.Person)
    (firstfruitsOf : Catalog.Entry → Catalog.Entry → Prop)
    (serves acknowledge : Talmud.Person → Prop)
    (identity : head Catalog.«house-stephanas» = Catalog.stephanas)
    (place : firstfruitsOf Catalog.«house-stephanas» Catalog.achaia)
    (appeal : ∀ p, serves p → acknowledge p)
    (service : serves Catalog.stephanas ∧ serves Catalog.fortunatus ∧ serves Catalog.achaicus) :
    firstfruitsOf Catalog.«house-stephanas» Catalog.achaia ∧ ∀ p ∈ [head Catalog.«house-stephanas»,Catalog.fortunatus,Catalog.achaicus], acknowledge p := by
  rw [identity]
  exact ⟨place,Corinth.workers serves acknowledge appeal service⟩

/-! 1Co.16.19 1Co.16.20 1Co.16.21 | asia aquila priscilla paul | How do the two household greeters differ from the signer?
The churches of Asia send greetings, followed by Aquila and Priscilla with the church in their house and by all the brethren. The handwritten salutation names Paul. Keeping the three identities distinct permits a shared greeting without assigning the signature to either host. -/
theorem senders (sends : Catalog.Entry → Prop)
    (greets signs : Talmud.Person → Prop)
    (churches : sends Catalog.asia)
    (hosts : greets Catalog.aquila ∧ greets Catalog.priscilla)
    (signature : signs Catalog.paul) :
    sends Catalog.asia ∧ signs Catalog.paul ∧ ∃ a b, [a,b,Catalog.paul].Nodup ∧ greets a ∧ greets b := by
  exact ⟨churches,signature,Catalog.aquila,Catalog.priscilla,by decide,hosts⟩

/-! 1Co.16.22 1Co.16.23 1Co.16.24 | maranatha jesus | Does the warning narrow the expressed scope of the closing love?
The sentence with Maranatha gives a conditional warning about lack of love for Jesus. A wish for grace follows, and the writer extends his own love in Christ to all the readers. Even a reader satisfying the warning's condition falls within the last address. The two directions of love are distinct. -/
theorem closing (formula : Catalog.Entry → Prop)
    (loves addressedIn : Nat → Talmud.Person → Prop)
    (warned : Nat → Prop)
    (word : formula Catalog.maranatha)
    (warning : ∀ n, ¬ loves n Catalog.jesus → warned n)
    (allReaders : ∀ n, addressedIn n Catalog.jesus) :
    formula Catalog.maranatha ∧ ∀ n, ¬ loves n Catalog.jesus → warned n ∧ addressedIn n Catalog.jesus := by
  exact ⟨word,fun n h => ⟨warning n h,allReaders n⟩⟩

end Bible.FirstCorinthFarewell

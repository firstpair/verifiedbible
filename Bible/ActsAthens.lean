import Bible.Catalog

namespace Bible.ActsAthens

/-! Act.17.1 Act.17.2 Act.17.3 Act.17.4 | thessalonica judah paul jesus gentile silas amphipolis apollonia | Where does Paul argue from the scriptures for three sabbaths?
Amphipolis and Apollonia precede Thessalonica. There Paul argues in the synagogue that the Christ must suffer and rise and identifies him with Jesus. The report of adherence to Paul and Silas includes many Gentiles. The three named stops and three sabbaths do not distribute one sabbath to each stop. -/
theorem sabbaths (synagogueOf : Catalog.Entry → Talmud.Person → Prop)
    (sabbaths : Talmud.Person → Catalog.Entry → Nat)
    (preaches : Talmud.Person → Talmud.Person → Prop)
    (joins : Catalog.Entry → Talmud.Person → Prop)
    (there : synagogueOf Catalog.thessalonica Catalog.judah)
    (time : sabbaths Catalog.paul Catalog.thessalonica = 3)
    (message : preaches Catalog.paul Catalog.jesus)
    (adherence : joins Catalog.gentile Catalog.paul ∧ joins Catalog.gentile Catalog.silas) :
    [Catalog.amphipolis,Catalog.apollonia,Catalog.thessalonica].Nodup ∧ synagogueOf Catalog.thessalonica Catalog.judah ∧ sabbaths Catalog.paul Catalog.thessalonica ≠ 1 ∧ preaches Catalog.paul Catalog.jesus ∧ joins Catalog.gentile Catalog.paul ∧ joins Catalog.gentile Catalog.silas := by
  exact ⟨by decide,there,by omega,message,adherence⟩

/-! Act.17.5 Act.17.6 Act.17.7 Act.17.8 Act.17.9 | judah jason caesar jesus | Whom do the accusers bring before the rulers when they fail to find the visitors?
The crowd gathered by opponents among the Jews attacks Jason’s house. Failing to find the visitors they bring Jason and others before the city rulers. The accusation combines hospitality with a claim about another king, Jesus, contrary to Caesar’s decrees. The rulers take satisfaction and release Jason. A charge and a release alone give no finding of guilt. -/
theorem host (oppositionAmong host brought released : Talmud.Person → Prop)
    (charge : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (source : oppositionAmong Catalog.judah)
    (house : host Catalog.jason)
    (court : brought Catalog.jason ∧ charge Catalog.jason Catalog.caesar Catalog.jesus)
    (outcome : released Catalog.jason) :
    oppositionAmong Catalog.judah ∧ ∃ p, host p ∧ brought p ∧ charge p Catalog.caesar Catalog.jesus ∧ released p := by
  exact ⟨source,Catalog.jason,house,court.1,court.2,outcome⟩

/-! Act.17.10 Act.17.11 Act.17.12 Act.17.13 | paul berea silas gentile judah thessalonica | Is eagerness to hear incompatible with checking what is said?
Paul and Silas are sent by night to Berea. The synagogue audience receives the word eagerly and examines the scriptures daily. Believers include Gentile women. Opponents from Thessalonica also come to Berea. The example joins readiness and scrutiny in the same audience, even amid dispute. -/
theorem examination (sent : Talmud.Person → Catalog.Entry → Prop)
    (eager checksDaily believes : Catalog.Entry → Prop)
    (opposeFrom : Talmud.Person → Catalog.Entry → Prop)
    (party : sent Catalog.paul Catalog.berea ∧ sent Catalog.silas Catalog.berea)
    (answer : eager Catalog.berea ∧ checksDaily Catalog.berea)
    (faith : believes Catalog.gentile)
    (opposition : opposeFrom Catalog.judah Catalog.thessalonica) :
    sent Catalog.paul Catalog.berea ∧ sent Catalog.silas Catalog.berea ∧ believes Catalog.gentile ∧ opposeFrom Catalog.judah Catalog.thessalonica ∧ ¬ ∀ c, eager c → ¬ checksDaily c := by
  grind

/-! Act.17.13 Act.17.14 Act.17.15 | paul athens silas berea timothy | Does sending Paul toward the sea specify how he gets to Athens?
Paul is sent toward the sea. Silas and Timothy stay behind at Berea. His escorts bring him to Athens and carry back instructions for both companions to come quickly. No mode of travel is supplied for this leg. Both settings of a separate sailed flag preserve all the facts about the party and destination. -/
theorem seaBound (towardSea : Talmud.Person → Prop)
    (stays reaches : Talmud.Person → Catalog.Entry → Prop)
    (calls : Talmud.Person → Talmud.Person → Prop)
    (coast : towardSea Catalog.paul)
    (city : reaches Catalog.paul Catalog.athens)
    (others : stays Catalog.silas Catalog.berea ∧ stays Catalog.timothy Catalog.berea)
    (request : calls Catalog.paul Catalog.silas ∧ calls Catalog.paul Catalog.timothy) :
    ∀ sailed : Bool, ∃ leg : Talmud.Person × Catalog.Entry × Bool, leg = (Catalog.paul,Catalog.athens,sailed) ∧ towardSea leg.1 ∧ reaches leg.1 leg.2.1 ∧ stays Catalog.silas Catalog.berea ∧ stays Catalog.timothy Catalog.berea ∧ calls leg.1 Catalog.silas ∧ calls leg.1 Catalog.timothy := by
  intro sailed
  exact ⟨(Catalog.paul,Catalog.athens,sailed),rfl,coast,city,others.1,others.2,request⟩

/-! Act.17.16 Act.17.17 Act.17.18 Act.17.19 Act.17.20 Act.17.21 | paul athens judah jesus epicurean stoic areopagus | How do two philosophical groups enter the account of the Areopagus?
Waiting in Athens, Paul speaks in the synagogue and daily in the market. Epicureans and Stoics dispute with him on hearing Jesus and the resurrection. Different reactions lead to an inquiry at the Areopagus about the teaching. The shared dispute gives no basis for assigning one reported reaction to each school. -/
theorem novelty (waits takenTo : Talmud.Person → Catalog.Entry → Prop)
    (among preaches : Talmud.Person → Talmud.Person → Prop)
    (disputes : Catalog.Entry → Talmud.Person → Prop)
    (setting : waits Catalog.paul Catalog.athens ∧ among Catalog.paul Catalog.judah)
    (word : preaches Catalog.paul Catalog.jesus)
    (schools : disputes Catalog.epicurean Catalog.paul ∧ disputes Catalog.stoic Catalog.paul)
    (question : takenTo Catalog.paul Catalog.areopagus) :
    waits Catalog.paul Catalog.athens ∧ among Catalog.paul Catalog.judah ∧ preaches Catalog.paul Catalog.jesus ∧ takenTo Catalog.paul Catalog.areopagus ∧ ∃ a b, a ≠ b ∧ disputes a Catalog.paul ∧ disputes b Catalog.paul := by
  exact ⟨setting.1,setting.2,word,question,Catalog.epicurean,Catalog.stoic,by decide,schools⟩

/-! Act.17.22 Act.17.23 Act.17.24 Act.17.25 | paul areopagus athens | Why is an altar to the unknown God relevant to Paul’s address?
Speaking at the Areopagus to the Athenians, Paul uses the inscription to distinguish worship from knowledge. He proclaims the maker of all things as giver of life and breath, independent of human supply. The example at the altar blocks a general inference from worship to knowledge of its object. -/
theorem unknown (addressesAt : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (worships knows : Nat → Prop)
    (altar : Nat)
    (setting : addressesAt Catalog.paul Catalog.areopagus Catalog.athens)
    (inscription : worships altar ∧ ¬ knows altar)
    (gives needs : Prop)
    (account : gives ∧ ¬ needs) :
    addressesAt Catalog.paul Catalog.areopagus Catalog.athens ∧ gives ∧ ¬ needs ∧ ¬ ∀ a, worships a → knows a := by
  grind

/-! Act.17.26 Act.17.27 Act.17.28 Act.17.29 |  | What consequence does Paul draw from the poets’ description of humanity?
One human origin and appointed times and places lead into the call to seek God. Paul cites the poets’ description of people as offspring and denies that divinity is like a human engraving. Taking the stated consequence of kinship as a premise excludes each of gold, silver and stone as an adequate likeness. -/
theorem offspring (offspring gold silver stone : Prop)
    (poets : offspring)
    (inference : offspring → ¬ (gold ∨ silver ∨ stone)) : ¬ gold ∧ ¬ silver ∧ ¬ stone := by
  grind

/-! Act.17.30 Act.17.31 |  | Is the command to repent confined to a single city?
The contrast between former ignorance and the present call invokes an appointed day of judgement and the raising of the appointed man. The speech extends the call to all people everywhere. Applying both quantifiers leaves no place with an inhabitant exempt on account of location. -/
theorem scopeOfCall (inhabits called : Nat → Nat → Prop)
    (command : ∀ p c, inhabits p c → called p c) : ¬ ∃ c p, inhabits p c ∧ ¬ called p c := by
  grind

/-! Act.17.32 Act.17.33 Act.17.34 | paul areopagus dionysius damaris | Which reaction goes beyond a willingness to listen again?
At the mention of resurrection some mock and others ask to hear again. After Paul departs the account adds those who adhere and believe, including Dionysius the Areopagite and Damaris. The two named believers refute a reading limited to rejection by everyone. -/
theorem responses (leaves belongs : Talmud.Person → Catalog.Entry → Prop)
    (believes : Talmud.Person → Prop)
    (exit : leaves Catalog.paul Catalog.areopagus)
    (member : belongs Catalog.dionysius Catalog.areopagus)
    (named : believes Catalog.dionysius ∧ believes Catalog.damaris) :
    leaves Catalog.paul Catalog.areopagus ∧ ∃ a b, a ≠ b ∧ belongs a Catalog.areopagus ∧ believes a ∧ believes b := by
  exact ⟨exit,Catalog.dionysius,Catalog.damaris,by decide,member,named⟩

end Bible.ActsAthens

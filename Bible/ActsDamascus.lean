import Bible.Catalog

namespace Bible.ActsDamascus

/-! Act.9.1 Act.9.2 Act.9.3 Act.9.4 Act.9.5 | paul damascus jerusalem jesus | In which direction did Saul plan to take prisoners?
Saul seeks authority over men and women in Damascus, intending to bring them bound to Jerusalem. As he approaches Damascus a light surrounds him. Jesus identifies himself as the one Saul persecutes. The intended route of the prisoners reverses Saul’s approach. -/
theorem direction (seeks takesTo approaches : Talmud.Person → Catalog.Entry)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (letters : seeks Catalog.paul = Catalog.damascus ∧ takesTo Catalog.paul = Catalog.jerusalem)
    (road : approaches Catalog.paul = Catalog.damascus)
    (voice : addresses Catalog.jesus Catalog.paul) :
    addresses Catalog.jesus Catalog.paul ∧ seeks Catalog.paul = approaches Catalog.paul ∧ takesTo Catalog.paul ≠ approaches Catalog.paul := by
  rw [letters.1,letters.2,road]
  exact ⟨voice,rfl,by decide⟩

/-! Act.9.6 Act.9.7 Act.9.8 Act.9.9 | paul damascus | What changes about Saul’s arrival in Damascus?
He is told to go into the city for further instructions. His companions hear a voice and see no man. Saul opens his eyes yet sees nothing and is led by the hand. The interval without sight is also the interval without food or drink. Opening the eyes supplies no guarantee of sight. -/
theorem hand (entered : Talmud.Person → Catalog.Entry)
    (eyesOpen sees guided : Talmud.Person → Prop)
    (fast blind : Talmud.Person → Nat)
    (place : entered Catalog.paul = Catalog.damascus)
    (condition : eyesOpen Catalog.paul ∧ ¬ sees Catalog.paul)
    (help : guided Catalog.paul)
    (days : fast Catalog.paul = 3 ∧ blind Catalog.paul = 3) :
    entered Catalog.paul = Catalog.damascus ∧ guided Catalog.paul ∧ fast Catalog.paul = blind Catalog.paul ∧ ¬ ∀ p, eyesOpen p → sees p := by
  grind

/-! Act.9.10 Act.9.11 Act.9.12 | ananias damascus judas-g2455l straight paul tarsus | How do the two visions bring the visitor and the man praying together?
Ananias in Damascus is sent to Strait Street, to the house of Judas, to look for Saul of Tarsus. Saul has seen Ananias enter and lay hands on him. The person sent to that address is the visitor anticipated by the man there. -/
theorem address (city street origin : Talmud.Person → Catalog.Entry)
    (host expected sentTo : Talmud.Person → Talmud.Person)
    (whereAt : city Catalog.ananias = Catalog.damascus ∧ street Catalog.«judas-g2455l» = Catalog.straight)
    (who : origin Catalog.paul = Catalog.tarsus ∧ host Catalog.paul = Catalog.«judas-g2455l»)
    (command : sentTo Catalog.ananias = Catalog.paul)
    (vision : expected Catalog.paul = Catalog.ananias) :
    city (expected Catalog.paul) = Catalog.damascus ∧ street (host (sentTo Catalog.ananias)) = Catalog.straight ∧ origin (sentTo Catalog.ananias) = Catalog.tarsus ∧ expected (sentTo Catalog.ananias) = Catalog.ananias := by
  rw [command,vision,who.2]
  exact ⟨whereAt.1,whereAt.2,who.1,rfl⟩

/-! Act.9.10 Act.5.1 Act.23.2 Act.24.1 | ananias-g0367g ananias ananias-g0367i | Can one directory key carry the three roles called Ananias?
The man associated with Saphira in chapter 5, the disciple in Damascus and the high priest who later appears before Felix have a common printed name. Their three role keys are pairwise distinct. A lookup by that printed name must allow more than one result. -/
theorem threeAnanias (label : Talmud.Person → String)
    (a : label Catalog.«ananias-g0367g» = "Ananias")
    (b : label Catalog.ananias = "Ananias")
    (c : label Catalog.«ananias-g0367i» = "Ananias") :
    let persons := [Catalog.«ananias-g0367g»,Catalog.ananias,Catalog.«ananias-g0367i»]
  persons.Nodup ∧ persons.map label = ["Ananias","Ananias","Ananias"] := by
  exact ⟨by decide,by simp [a,b,c]⟩

/-! Act.9.13 Act.9.14 Act.9.15 Act.9.16 | ananias jerusalem paul gentile israel | How can the feared bearer of authority also be chosen to carry a name?
Ananias recalls harm in Jerusalem and authority to bind. The reply speaks of an elected vessel to bear the name before Gentiles, kings and the children of Israel and foretells suffering. The image of a vessel here concerns a person entrusted with a task. Prior harm and that task can be predicated of the same man. -/
theorem commissions (reports : Talmud.Person → Catalog.Entry → Prop)
    (harmed sentToKings suffers : Talmud.Person → Prop)
    (toPeople : Talmud.Person → Catalog.Entry → Prop)
    (toChildren : Talmud.Person → Talmud.Person → Prop)
    (fear : reports Catalog.ananias Catalog.jerusalem ∧ harmed Catalog.paul)
    (mission : toPeople Catalog.paul Catalog.gentile ∧ sentToKings Catalog.paul ∧ toChildren Catalog.paul Catalog.israel)
    (cost : suffers Catalog.paul) :
    reports Catalog.ananias Catalog.jerusalem ∧ ∃ p, harmed p ∧ toPeople p Catalog.gentile ∧ sentToKings p ∧ toChildren p Catalog.israel ∧ suffers p := by
  exact ⟨fear.1,Catalog.paul,fear.2,mission.1,mission.2.1,mission.2.2,cost⟩

/-! Act.9.17 Act.9.18 Act.9.19 | jesus ananias paul damascus | Where does baptism fall between the visit and the recovery of strength?
Ananias enters and calls Saul brother, naming Jesus as the one who sent him. Something like scales falls from Saul’s eyes, he sees, rises and is baptized. Food and renewed strength follow. The order in Damascus places the meal after baptism. -/
theorem restoration (sends : Talmud.Person → Talmud.Person → Prop)
    (city : Talmud.Person → Catalog.Entry)
    (visit sight rite food strength : Talmud.Person → Nat)
    (sent : sends Catalog.jesus Catalog.ananias)
    (there : city Catalog.paul = Catalog.damascus)
    (first : visit Catalog.ananias < sight Catalog.paul)
    (next : sight Catalog.paul < rite Catalog.paul)
    (last : rite Catalog.paul < food Catalog.paul ∧ food Catalog.paul ≤ strength Catalog.paul) :
    sends Catalog.jesus Catalog.ananias ∧ city Catalog.paul = Catalog.damascus ∧ visit Catalog.ananias < rite Catalog.paul ∧ rite Catalog.paul < strength Catalog.paul := by
  exact ⟨sent,there,by omega,by omega⟩

/-! Act.9.20 Act.9.21 Act.9.22 | paul jerusalem damascus jesus judah | Why are the synagogue hearers astonished?
The man remembered for attacking those who invoked the name in Jerusalem now preaches Jesus as Son of God, arguing among the Jews of Damascus that he is the Christ. The listeners’ question turns on the identity of that speaker with the earlier persecutor. -/
theorem sameMan (persecutedIn speaksIn : Talmud.Person → Catalog.Entry → Prop)
    (preaches amongChildrenOf : Talmud.Person → Talmud.Person → Prop)
    (past : persecutedIn Catalog.paul Catalog.jerusalem)
    (now : speaksIn Catalog.paul Catalog.damascus ∧ preaches Catalog.paul Catalog.jesus)
    (audience : amongChildrenOf Catalog.paul Catalog.judah) :
    ∃ p, persecutedIn p Catalog.jerusalem ∧ speaksIn p Catalog.damascus ∧ amongChildrenOf p Catalog.judah ∧ preaches p Catalog.jesus := by
  exact ⟨Catalog.paul,past,now.1,audience,now.2⟩

/-! Act.9.23 Act.9.24 Act.9.25 | paul judah | Why does a guard at every gate fail to exclude the escape?
The plot among the Jews is made known to Saul. The gates are watched by day and night. The disciples lower him in a basket through the wall at night. Even continuous watch at the gates leaves a route that does not pass a gate. -/
theorem basket (informed : Talmud.Person → Prop)
    (plotAmong : Talmud.Person → Prop)
    (watchedDay watchedNight : Prop)
    (gate escape : Nat → Prop)
    (news : informed Catalog.paul ∧ plotAmong Catalog.judah)
    (guard : watchedDay ∧ watchedNight)
    (wall : Nat)
    (basket : escape wall ∧ ¬ gate wall) :
    informed Catalog.paul ∧ plotAmong Catalog.judah ∧ watchedDay ∧ watchedNight ∧ ¬ ∀ route, escape route → gate route := by
  grind

/-! Act.9.26 Act.9.27 Act.9.28 | barnabas paul damascus jesus jerusalem | What evidence does Barnabas bring to a fearful group?
In Jerusalem the disciples initially doubt Saul is a disciple. Barnabas brings him to the apostles and describes the encounter and his bold speech in the name of Jesus in Damascus. His subsequent company with them in Jerusalem follows that introduction. -/
theorem introduction (introduced tellsOf : Talmud.Person → Talmud.Person → Prop)
    (sharedAt spokeAt : Talmud.Person → Catalog.Entry → Prop)
    (names : Talmud.Person → Talmud.Person → Prop)
    (escort : introduced Catalog.barnabas Catalog.paul)
    (report : tellsOf Catalog.barnabas Catalog.paul ∧ spokeAt Catalog.paul Catalog.damascus ∧ names Catalog.paul Catalog.jesus)
    (afterward : sharedAt Catalog.paul Catalog.jerusalem) :
    ∃ p, introduced Catalog.barnabas p ∧ tellsOf Catalog.barnabas p ∧ spokeAt p Catalog.damascus ∧ names p Catalog.jesus ∧ sharedAt p Catalog.jerusalem := by
  exact ⟨Catalog.paul,escort,report.1,report.2.1,report.2.2,afterward⟩

/-! Act.9.29 Act.9.30 Act.9.31 | paul gentile greeks-nt judea galilee samaria caesarea tarsus | Which two places are named in Saul’s removal from danger?
Saul addresses Gentiles and disputes with Greeks. When a threat becomes known the brethren bring him to Caesarea and send him to Tarsus. The following report of peace distinguishes three regions, Judea, Galilee and Samaria. Neither named stop is one of these regional labels. -/
theorem departure (addresses disputes : Talmud.Person → Catalog.Entry → Prop)
    (talk : addresses Catalog.paul Catalog.gentile ∧ disputes Catalog.paul Catalog.«greeks-nt») :
    let peaceful := [Catalog.judea,Catalog.galilee,Catalog.samaria]
  addresses Catalog.paul Catalog.gentile ∧ disputes Catalog.paul Catalog.«greeks-nt» ∧ [Catalog.caesarea,Catalog.tarsus].Nodup ∧ Catalog.caesarea ∉ peaceful ∧ Catalog.tarsus ∉ peaceful := by
  exact ⟨talk.1,talk.2,by decide,by decide,by decide⟩

end Bible.ActsDamascus

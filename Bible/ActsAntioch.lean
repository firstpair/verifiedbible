import Bible.Catalog

namespace Bible.ActsAntioch

/-! Act.11.1 Act.11.2 Act.11.3 Act.11.4 | judea gentile peter jerusalem | What aspect of Peter’s visit prompts the objection in Jerusalem?
The brethren in Judea hear that the Gentiles have received the word. The objection to Peter concerns his entering and eating with uncircumcised men. Peter answers by recounting the sequence. News of reception can thus coexist with objection to table fellowship. -/
theorem hearing (heard : Catalog.Entry → Catalog.Entry → Prop)
    (challenged : Talmud.Person → Catalog.Entry → Prop)
    (ate replies : Talmud.Person → Prop)
    (news : heard Catalog.judea Catalog.gentile)
    (charge : challenged Catalog.peter Catalog.jerusalem ∧ ate Catalog.peter)
    (answer : replies Catalog.peter) :
    heard Catalog.judea Catalog.gentile ∧ ∃ p, challenged p Catalog.jerusalem ∧ ate p ∧ replies p := by
  exact ⟨news,Catalog.peter,charge.1,charge.2,answer⟩

/-! Act.11.5 Act.11.6 Act.11.7 Act.11.8 Act.11.9 Act.11.10 Act.10.13 Act.10.14 Act.10.15 Act.10.16 | peter joppa | Which reply remains unchanged in Peter’s retelling?
In Joppe Peter sees the four-footed animals, beasts, creeping things and birds. The objection to the command to kill and eat draws the rule against calling common what God has cleansed. Both reports count three repetitions. For anything included under that rule a contrary classification entails denial of its cleansing. -/
theorem repeatedVision (atPrayer : Talmud.Person → Catalog.Entry → Prop)
    (first second : Nat)
    (cleansed common : Nat → Prop)
    (setting : atPrayer Catalog.peter Catalog.joppa)
    (counts : first = 3 ∧ second = 3)
    (reply : ∀ x, cleansed x → ¬ common x) :
    atPrayer Catalog.peter Catalog.joppa ∧ first = second ∧ ∀ x, common x → ¬ cleansed x := by
  grind

/-! Act.11.11 Act.11.12 Act.11.13 Act.11.14 | caesarea peter joppa | Do the three messengers exhaust the party that travels with Peter?
Three men from Caesarea arrive as the vision ends. Peter says that six brethren accompany him and repeats the host’s instructions to send to Joppe for him. Counting Peter separately and treating the groups as disjoint gives ten people, of whom seven are Peter and his companions. -/
theorem sixBrethren (sentFrom sentForAt : Catalog.Entry → Talmud.Person → Prop)
    (envoys brethren : Nat)
    (request : sentFrom Catalog.caesarea Catalog.peter ∧ sentForAt Catalog.joppa Catalog.peter)
    (counts : envoys = 3 ∧ brethren = 6) :
    sentFrom Catalog.caesarea Catalog.peter ∧ sentForAt Catalog.joppa Catalog.peter ∧ brethren + 1 = 7 ∧ envoys + brethren + 1 = 10 := by
  exact ⟨request.1,request.2,by omega,by omega⟩

/-! Act.11.15 Act.11.16 Act.11.17 Act.11.18 Act.1.5 | john jesus gentile | How does Peter answer his critics with the earlier saying on baptism?
As he begins to speak the Spirit comes on his hearers as on the first group. Peter recalls John’s water baptism and the promised baptism with the Spirit. He argues that the same gift given to those who believed in Jesus excludes his standing in the way. The hearers conclude that God grants repentance to the Gentiles too. -/
theorem remembrance (withWater trusted : Talmud.Person → Prop)
    (equalGift mayResist repentance : Catalog.Entry → Prop)
    (memory : withWater Catalog.john)
    (faith : trusted Catalog.jesus)
    (comparison : equalGift Catalog.gentile)
    (question : ∀ g, equalGift g → ¬ mayResist g)
    (conclusion : repentance Catalog.gentile) :
    withWater Catalog.john ∧ trusted Catalog.jesus ∧ ¬ mayResist Catalog.gentile ∧ repentance Catalog.gentile := by
  exact ⟨memory,faith,question _ comparison,conclusion⟩

/-! Act.11.19 Act.11.20 Act.11.21 | stephen phoenicia cyprus antioch judah cyrene greeks-nt jesus | Why must the account of the scattered preachers distinguish audiences?
The dispersion following Stephen’s death reaches Phenice, Cyprus and Antioch. One report limits preaching to the Jews. The next describes men from Cyprus and Cyrene speaking to Greeks too in Antioch and preaching Jesus. To treat the limitation as applying to every preacher at all times would exclude the second report. -/
theorem scope (afterDeath jewishAudience preached : Talmud.Person → Prop)
    (reached fromAmong : Catalog.Entry → Prop)
    (alsoTo : Catalog.Entry → Catalog.Entry → Prop)
    (cause : afterDeath Catalog.stephen)
    (places : reached Catalog.phoenicia ∧ reached Catalog.cyprus ∧ reached Catalog.antioch)
    (earlier : jewishAudience Catalog.judah)
    (origin : fromAmong Catalog.cyprus ∧ fromAmong Catalog.cyrene)
    (others : alsoTo Catalog.antioch Catalog.«greeks-nt» ∧ preached Catalog.jesus) :
    afterDeath Catalog.stephen ∧ reached Catalog.phoenicia ∧ reached Catalog.cyprus ∧ reached Catalog.antioch ∧ jewishAudience Catalog.judah ∧ fromAmong Catalog.cyprus ∧ fromAmong Catalog.cyrene ∧ preached Catalog.jesus ∧ ¬ (∀ place, reached place → ¬ alsoTo place Catalog.«greeks-nt») := by
  grind

/-! Act.11.22 Act.11.23 Act.11.24 Act.11.25 Act.11.26 | barnabas jerusalem antioch paul tarsus christians-nt | How does Saul come to spend a year teaching at Antioch?
The church in Jerusalem sends Barnabas to Antioch. He sees grace, encourages perseverance and goes to Tarsus for Saul. He brings Saul back and the two teach for a year. The city of the first naming of Christians is the destination of both Barnabas’s commission and his return with Saul. -/
theorem year (sentFrom sentTo : Talmud.Person → Catalog.Entry)
    (seeksIn bringsTo : Talmud.Person → Talmud.Person → Catalog.Entry)
    (firstNamed : Catalog.Entry → Catalog.Entry)
    (duration : Nat)
    (commission : sentFrom Catalog.barnabas = Catalog.jerusalem ∧ sentTo Catalog.barnabas = Catalog.antioch)
    (trip : seeksIn Catalog.barnabas Catalog.paul = Catalog.tarsus ∧ bringsTo Catalog.barnabas Catalog.paul = Catalog.antioch)
    (year : duration = 1)
    (name : firstNamed Catalog.«christians-nt» = Catalog.antioch) :
    sentFrom Catalog.barnabas = Catalog.jerusalem ∧ seeksIn Catalog.barnabas Catalog.paul = Catalog.tarsus ∧ duration = 1 ∧ sentTo Catalog.barnabas = firstNamed Catalog.«christians-nt» ∧ bringsTo Catalog.barnabas Catalog.paul = sentTo Catalog.barnabas := by
  grind

/-! Act.11.26 Act.26.28 1Pe.4.16 | christians-nt antioch agrippa paul | What connects the plural at Antioch with the two singular uses of Christian?
The first naming of the disciples, Agrippa’s reply to Paul and First Peter’s instruction about suffering as a Christian use one designation in three different settings. Recording the term Agrippa uses leaves open whether he adopts it himself. -/
theorem designation (firstAt : Catalog.Entry → Catalog.Entry)
    (reply : Talmud.Person → Talmud.Person → Catalog.Entry)
    (sufferAs : Catalog.Entry)
    (named : firstAt Catalog.«christians-nt» = Catalog.antioch)
    (word : reply Catalog.agrippa Catalog.paul = Catalog.«christians-nt»)
    (letter : sufferAs = Catalog.«christians-nt») :
    reply Catalog.agrippa Catalog.paul = sufferAs ∧ firstAt sufferAs = Catalog.antioch := by
  grind

/-! Act.11.27 Act.11.28 Act.11.29 Act.11.30 | jerusalem antioch agabus claudius judea barnabas paul | Which way do news and aid travel?
Prophets arrive in Antioch from Jerusalem. Agabus predicts a famine, which the account places under Claudius. Disciples determine relief according to ability and send it through Barnabas and Saul to the elders in Judea. The place receiving the warning becomes the point of departure of the aid. -/
theorem relief (origin warned dispatch destination : Catalog.Entry)
    (foretells reign agent : Talmud.Person → Prop)
    (incoming : origin = Catalog.jerusalem ∧ warned = Catalog.antioch)
    (dates : foretells Catalog.agabus ∧ reign Catalog.claudius)
    (aid : dispatch = Catalog.antioch ∧ destination = Catalog.judea)
    (pair : agent Catalog.barnabas ∧ agent Catalog.paul) :
    origin = Catalog.jerusalem ∧ foretells Catalog.agabus ∧ reign Catalog.claudius ∧ warned = dispatch ∧ destination = Catalog.judea ∧ agent Catalog.barnabas ∧ agent Catalog.paul := by
  grind

end Bible.ActsAntioch

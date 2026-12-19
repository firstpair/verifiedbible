import Bible.Catalog
import Bible.VoyageToRome

namespace Bible.ActsMalta

/-! Act.27.39 Act.27.44 Act.28.1 Act.28.2 | people-malta malta | When do the survivors learn the name of the land?
Before grounding the sailors see a creek without recognizing the land. After escape they learn the island is Melita. The islanders welcome all the survivors and kindle a fire in the rain and cold. Recognizing the place after the landing is compatible with not recognizing it on approach. -/
theorem islanders (home : Catalog.Entry → Catalog.Entry)
    (knownBefore knownAfter warmedAll : Catalog.Entry → Prop)
    (island : home Catalog.«people-malta» = Catalog.malta)
    (approach : ¬ knownBefore Catalog.malta)
    (arrival : knownAfter Catalog.malta)
    (fire : warmedAll Catalog.«people-malta») :
    warmedAll Catalog.«people-malta» ∧ knownAfter (home Catalog.«people-malta») ∧ ¬ ∀ place, knownAfter place → knownBefore place := by
  rw [island]
  exact ⟨fire,arrival,fun h => approach (h _ arrival)⟩

/-! Act.28.3 Act.28.4 Act.28.5 Act.28.6 | people-malta paul | How does a failed prediction change the islanders’ verdict?
A viper fastens on Paul’s hand as he gathers sticks. The people of Malta call him a murderer and expect swelling or sudden death. He shakes it off unharmed. After waiting they call him a god. Failure of their first prediction explains the change of report without proving the truth of either verdict. -/
theorem viper (firstVerdict laterVerdict : Catalog.Entry → Talmud.Person → Prop)
    (swells fallsDead : Talmud.Person → Prop)
    (initial : firstVerdict Catalog.«people-malta» Catalog.paul)
    (observation : ¬ swells Catalog.paul ∧ ¬ fallsDead Catalog.paul)
    (change : laterVerdict Catalog.«people-malta» Catalog.paul) :
    laterVerdict Catalog.«people-malta» Catalog.paul ∧ ¬ ∀ p, firstVerdict Catalog.«people-malta» p → swells p ∨ fallsDead p := by
  grind

/-! Act.28.7 Act.28.8 Act.28.9 Act.28.10 | publius father-publius paul people-malta | Which patient is distinguished from the island’s host?
Publius welcomes the party for three days. His father is sick with fever and a bloody flux. Paul enters, prays and lays hands on him. Others come for healing and the travellers later receive supplies. The father’s role key lets the patient be linked directly without assigning him the personal name of his son. -/
theorem father (father : Talmud.Person → Talmud.Person)
    (hostsDays : Talmud.Person → Nat)
    (visits : Talmud.Person → Talmud.Person → Prop)
    (supplies : Catalog.Entry → Prop)
    (home : hostsDays Catalog.publius = 3)
    (kin : father Catalog.publius = Catalog.«father-publius»)
    (care : visits Catalog.paul Catalog.«father-publius»)
    (provisions : supplies Catalog.«people-malta») :
    hostsDays Catalog.publius = 3 ∧ visits Catalog.paul (father Catalog.publius) ∧ father Catalog.publius ≠ Catalog.publius ∧ supplies Catalog.«people-malta» := by
  rw [kin]
  exact ⟨home,care,by decide,provisions⟩

/-! Act.28.11 Act.28.12 Act.28.13 Act.28.14 | ship-castors alexandria castors malta syracuse puteoli rhegium | Which intervals on the last sailing can be added directly?
The ship from Alexandria with the Castors as sign has wintered at Malta. After three months the party sails, stays three days at Syracusa and continues past Rhegium to Puteoli, where the brethren ask for seven days. The two stays total ten days. The three months and the travel between ports are outside that sum. -/
theorem castors (home sign winters : Catalog.Entry → Catalog.Entry)
    (days : Catalog.Entry → Nat)
    (waitMonths : Nat)
    (ship : home Catalog.«ship-castors» = Catalog.alexandria ∧ sign Catalog.«ship-castors» = Catalog.castors)
    (place : winters Catalog.«ship-castors» = Catalog.malta)
    (wait : waitMonths = 3)
    (first : days Catalog.syracuse = 3)
    (last : days Catalog.puteoli = 7) :
    home Catalog.«ship-castors» = Catalog.alexandria ∧ sign Catalog.«ship-castors» = Catalog.castors ∧ waitMonths = 3 ∧ [winters Catalog.«ship-castors»,Catalog.syracuse,Catalog.rhegium,Catalog.puteoli].drop 2 = [Catalog.rhegium,Catalog.puteoli] ∧ days Catalog.syracuse + days Catalog.puteoli = 10 := by
  rw [place]
  exact ⟨ship.1,ship.2,wait,VoyageToRome.ports days first last⟩

/-! Act.28.14 Act.28.15 Act.28.16 | paul rome forum-of-appius three-taverns | How does the welcome on the road differ from permission to lodge in Rome?
Brethren come from Rome to meet the travellers at Appii Forum and the Three Taverns. Paul gives thanks and takes courage. Once in Rome he is allowed to live apart with a soldier guarding him. Both meeting places precede the final address, and the permission is compatible with custody. -/
theorem meetings (lodges : Talmud.Person → Catalog.Entry)
    (guarded apart : Talmud.Person → Prop)
    (arrival : lodges Catalog.paul = Catalog.rome)
    (permission : apart Catalog.paul ∧ guarded Catalog.paul) :
    lodges Catalog.paul ∉ [Catalog.«forum-of-appius»,Catalog.«three-taverns»] ∧ Catalog.«forum-of-appius» ≠ Catalog.«three-taverns» ∧ ¬ ∀ p, apart p → ¬ guarded p := by
  rw [arrival]
  exact ⟨VoyageToRome.greetings.1,VoyageToRome.greetings.2,fun h => h _ permission.1 permission.2⟩

/-! Act.28.16 Act.28.17 Act.28.18 Act.28.19 Act.28.20 | paul rome judah jerusalem romans caesar israel | Does the appeal to Caesar amount to accusing Paul’s own nation?
After three days Paul summons the Jewish leaders at Rome. He describes delivery from Jerusalem into Roman custody and an examination finding no capital cause. Opposition led him to appeal to Caesar. He expressly denies a purpose to accuse his nation and links his chain with the hope of Israel. His account separates appeal from countercharge. -/
theorem chain (calls accuses hopeOf : Talmud.Person → Talmud.Person → Prop)
    (fromCity heldBy appealsTo presentAt : Talmud.Person → Catalog.Entry → Prop)
    (scene : presentAt Catalog.paul Catalog.rome ∧ calls Catalog.paul Catalog.judah)
    (history : fromCity Catalog.paul Catalog.jerusalem ∧ heldBy Catalog.paul Catalog.romans)
    (distinction : appealsTo Catalog.paul Catalog.caesar ∧ ¬ accuses Catalog.paul Catalog.judah)
    (chain : hopeOf Catalog.paul Catalog.israel) :
    presentAt Catalog.paul Catalog.rome ∧ calls Catalog.paul Catalog.judah ∧ fromCity Catalog.paul Catalog.jerusalem ∧ heldBy Catalog.paul Catalog.romans ∧ hopeOf Catalog.paul Catalog.israel ∧ ¬ ∀ p, appealsTo p Catalog.caesar → accuses p Catalog.judah := by
  grind

/-! Act.28.21 Act.28.22 Act.28.23 Act.28.24 | judea jesus moses | How does the absence of a letter coexist with disagreement after hearing Paul?
The leaders have received no letter from Judea concerning Paul and report no adverse account from arrivals. They ask to hear him. He expounds the kingdom and speaks of Jesus from the law of Moses and the prophets from morning to evening. Some believe and others do not. These responses require at least two hearers. -/
theorem reports (letterFrom : Catalog.Entry → Prop)
    (teachesFrom : Talmud.Person → Talmud.Person → Prop)
    (hears believes : Nat → Prop)
    (news : ¬ letterFrom Catalog.judea)
    (source : teachesFrom Catalog.jesus Catalog.moses)
    (someYes : ∃ p, hears p ∧ believes p)
    (someNo : ∃ p, hears p ∧ ¬ believes p) :
    ¬ letterFrom Catalog.judea ∧ teachesFrom Catalog.jesus Catalog.moses ∧ ∃ p q, p ≠ q ∧ hears p ∧ hears q := by
  obtain ⟨p,hp,bp⟩ := someYes
  obtain ⟨q,hq,bq⟩ := someNo
  exact ⟨news,source,p,q,fun h => bq (h ▸ bp),hp,hq⟩

/-! Act.28.25 Act.28.26 Act.28.27 Act.28.28 Act.28.29 Isa.6.9 Isa.6.10 | paul isaiah gentile judah | Which distinction in Isaias matters to the last speech in Acts?
Paul quotes the prophet on hearing without understanding and seeing without perceiving. He then announces salvation sent to Gentiles and says they will hear. The Jews leave still discussing among themselves. On the distinction made in the quotation, hearing alone supplies no general guarantee of understanding. -/
theorem hearing (quotes : Talmud.Person → Talmud.Person → Prop)
    (sentTo hears : Catalog.Entry → Prop)
    (disputes : Talmud.Person → Prop)
    (listens understands : Nat → Prop)
    (source : quotes Catalog.paul Catalog.isaiah)
    (contrast : ∃ p, listens p ∧ ¬ understands p)
    (turn : sentTo Catalog.gentile ∧ hears Catalog.gentile)
    (departure : disputes Catalog.judah) :
    quotes Catalog.paul Catalog.isaiah ∧ sentTo Catalog.gentile ∧ hears Catalog.gentile ∧ disputes Catalog.judah ∧ ¬ ∀ p, listens p → understands p := by
  grind

/-! Act.28.16 Act.28.30 Act.28.31 | paul jesus | What freedom does the closing description actually give Paul?
In Rome Paul lives with a guard. The last two verses give two whole years in rented quarters, reception of all who come and unimpeded teaching about Jesus Christ. Freedom to teach in that lodging is compatible with the custody reported on arrival. The closing description supplies no verdict on the appeal. -/
theorem lastWord (arrivedGuarded teaches : Talmud.Person → Prop)
    (years : Talmud.Person → Nat)
    (about : Talmud.Person → Talmud.Person → Prop)
    (comes received : Talmud.Person → Prop)
    (guard : arrivedGuarded Catalog.paul)
    (duration : years Catalog.paul = 2)
    (welcome : ∀ p, comes p → received p)
    (freedom : teaches Catalog.paul ∧ about Catalog.paul Catalog.jesus) :
    years Catalog.paul = 2 ∧ about Catalog.paul Catalog.jesus ∧ ¬ (∀ p, arrivedGuarded p → ¬ teaches p) ∧ ¬ ∃ p, comes p ∧ ¬ received p := by
  grind

end Bible.ActsMalta

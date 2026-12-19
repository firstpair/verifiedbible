import Bible.Catalog

namespace Bible.JohnShore

/-! Jhn.21.1 Jhn.21.2 Jhn.21.3 Mrk.1.19 | jesus chinnereth nathanael cana galilee zebedee james john-g2491h two-disciples-tiberias peter thomas | How is the count of seven obtained without counting a title or a father twice?
Three disciples are named, Thomas also as Didymus. The sons of Zebedee are identified as James and John by the comparison with Mark. Nathanael’s provenance is Cana in Galilee. The five personal keys are distinct. The two remaining disciples have a collective entry. No eighth seat is created for the description of the disciple who speaks in verse seven. -/
theorem seven (appears : Talmud.Person → Catalog.Entry → Prop)
    (home : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (sons : Talmud.Person → List Talmud.Person)
    (size : Catalog.Entry → Nat)
    (shore : appears Catalog.jesus Catalog.chinnereth)
    (place : home Catalog.nathanael = Catalog.cana ∧ region Catalog.cana = Catalog.galilee)
    (brothers : sons Catalog.zebedee = [Catalog.james,Catalog.«john-g2491h»])
    (others : size Catalog.«two-disciples-tiberias» = 2) :
    appears Catalog.jesus Catalog.chinnereth ∧ region (home Catalog.nathanael) = Catalog.galilee ∧ ([Catalog.peter,Catalog.thomas,Catalog.nathanael] ++ sons Catalog.zebedee).Nodup ∧ ([Catalog.peter,Catalog.thomas,Catalog.nathanael] ++ sons Catalog.zebedee).length + size Catalog.«two-disciples-tiberias» = 7 := by
  refine ⟨shore,by rw [place.1,place.2],?_⟩
  rw [brothers,others]
  decide

/-! Jhn.21.3 Jhn.21.4 Jhn.21.5 Jhn.21.6 Jhn.21.7 | jesus peter beloved-disciple chinnereth | Which two changes occur between the night’s failure and Peter’s leap?
Peter initiates the fishing. Jesus stands on the shore unrecognized in the morning. The command directs the cast to the right side. A catch too heavy to draw is followed by the disciple’s identification of the speaker to Peter. These events put the recognition after the catch and before Peter enters the sea. -/
theorem morning (instructs : Talmud.Person → Talmud.Person → Nat)
    (catchTime : Nat)
    (tells : Talmud.Person → Talmud.Person → Nat)
    (leaps : Talmud.Person → Catalog.Entry → Nat)
    (command : instructs Catalog.jesus Catalog.peter < catchTime)
    (voice : catchTime < tells Catalog.«beloved-disciple» Catalog.peter)
    (response : tells Catalog.«beloved-disciple» Catalog.peter < leaps Catalog.peter Catalog.chinnereth) :
    instructs Catalog.jesus Catalog.peter < tells Catalog.«beloved-disciple» Catalog.peter ∧ catchTime < leaps Catalog.peter Catalog.chinnereth := by
  omega

/-! Jhn.21.6 Jhn.21.7 Jhn.21.8 Jhn.21.9 Jhn.21.10 Jhn.21.11 | peter chinnereth jesus | How can the net be too heavy to draw and yet reach land intact?
The disciples cannot haul it in at the cast. After Peter enters the water, the others drag it in the boat for the short distance to land, about two hundred cubits. Peter draws it ashore after Jesus asks for some of the catch. The count at landing is 153 large fish. Drawing aboard and drawing ashore are distinct operations. -/
theorem dragging (swims : Talmud.Person → Catalog.Entry → Prop)
    (requests lands : Talmud.Person → Prop)
    (aboard torn : Prop)
    (count : Nat)
    (first : ¬ aboard)
    (route : swims Catalog.peter Catalog.chinnereth)
    (word : requests Catalog.jesus)
    (finalHaul : lands Catalog.peter ∧ count = 153 ∧ ¬ torn) :
    swims Catalog.peter Catalog.chinnereth ∧ requests Catalog.jesus ∧ count = 153 ∧ ¬ (lands Catalog.peter → aboard ∨ torn) := by
  grind

/-! Jhn.21.9 Jhn.21.10 Jhn.21.11 Jhn.21.12 Jhn.21.13 Jhn.21.14 Jhn.20.19 Jhn.20.26 | jesus peter | What is the unit of the count following the meal?
Bread and fish are present before Peter brings the catch ashore. Jesus gives bread and fish to the company. The account labels the appearance to the disciples the third. Taking the two earlier meetings with the group as the first two, that number counts group meetings. It need not assign an ordinal to every encounter with an individual. -/
theorem third (gives : Talmud.Person → Talmud.Person → Prop)
    (earlier total : Talmud.Person → Nat)
    (meal : gives Catalog.jesus Catalog.peter)
    (two : earlier Catalog.jesus = 2)
    (last : total Catalog.jesus = earlier Catalog.jesus + 1) :
    ∃ p, gives p Catalog.peter ∧ total p = 3 := by
  exact ⟨_,meal,by omega⟩

/-! Jhn.21.15 Jhn.21.16 Jhn.21.17 Jhn.1.42 | peter john-g2491k jesus john john-g2491h | How do John and Jona function in the three questions after the meal?
In the English call narrative Simon is called son of Jona. After the meal Jesus addresses him as son of John three times. The directory gives the father one key across these readings, distinct from the Baptist and from the son of Zebedee. The English commands speak twice of lambs and once of sheep. -/
theorem father (father : Talmud.Person → Talmud.Person)
    (questions : Talmud.Person → Talmud.Person → Nat)
    (lambs sheep : Talmud.Person → Nat)
    (family : father Catalog.peter = Catalog.«john-g2491k»)
    (dialogue : questions Catalog.jesus Catalog.peter = 3)
    (directions : lambs Catalog.peter = 2 ∧ sheep Catalog.peter = 1) :
    father Catalog.peter ≠ Catalog.john ∧ father Catalog.peter ≠ Catalog.«john-g2491h» ∧ lambs Catalog.peter + sheep Catalog.peter = questions Catalog.jesus Catalog.peter := by
  exact ⟨by rw [family]; decide,by rw [family]; decide,by omega⟩

/-! Jhn.21.15 Jhn.21.16 Jhn.21.17 Jhn.21.18 Jhn.21.19 Jhn.13.36 Jhn.13.37 Jhn.13.38 | jesus peter | How does the renewed command to follow relate to the earlier exchange with Peter?
Before the denial Jesus distinguishes present inability from later following. After the three questions he contrasts Peter’s freedom when younger with being led unwillingly when old. The narrator relates this to his death. The call after the meal and the earlier restriction apply to separate occasions. -/
theorem follow (refusal renewal : Talmud.Person → Talmud.Person → Nat)
    (meal : Nat)
    (earlier : refusal Catalog.jesus Catalog.peter < meal)
    (afterMeal : meal < renewal Catalog.jesus Catalog.peter) :
    refusal Catalog.jesus Catalog.peter < renewal Catalog.jesus Catalog.peter := by
  omega

/-! Jhn.21.20 Jhn.21.21 Jhn.21.22 Jhn.21.23 Jhn.13.23 Jhn.13.24 Jhn.13.25 Jhn.13.26 | beloved-disciple peter jesus | What does the narrator correct about the saying that spread among the brethren?
Peter sees the disciple who asked the question at supper and asks Jesus about him. The reply directs Peter to follow. The narrator distinguishes the words about remaining until the coming from the circulating assertion that the disciple would not die. The correction concerns what Jesus said. It gives no date of death. -/
theorem rumour (asksAbout : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (askedAtSupper follows : Talmud.Person → Prop)
    (rumour saidWouldNotDie : Talmud.Person → Prop)
    (link : askedAtSupper Catalog.«beloved-disciple» ∧ follows Catalog.«beloved-disciple»)
    (question : asksAbout Catalog.peter Catalog.jesus Catalog.«beloved-disciple»)
    (report : rumour Catalog.«beloved-disciple» ∧ ¬ saidWouldNotDie Catalog.«beloved-disciple») :
    ∃ d, askedAtSupper d ∧ follows d ∧ asksAbout Catalog.peter Catalog.jesus d ∧ rumour d ∧ ¬ saidWouldNotDie d := by
  exact ⟨_,link.1,link.2,question,report⟩

/-! Jhn.21.20 Jhn.21.24 Jhn.21.25 Jhn.20.30 Jhn.20.31 | beloved-disciple jesus | How can the closing testimony be affirmed without claiming an exhaustive book?
The disciple just described is identified with testimony and writing. The concluding statement about the many other deeds recalls the earlier notice of omitted signs. The trustworthiness claimed for the witness and the existence of unwritten deeds are consistent. No personal name for the witness follows from these descriptions. -/
theorem witness (attests writes trustworthy : Talmud.Person → Prop)
    (acts records : Talmud.Person → Nat → Prop)
    (statement : attests Catalog.«beloved-disciple» ∧ writes Catalog.«beloved-disciple» ∧ trustworthy Catalog.«beloved-disciple»)
    (omission : ∃ d, acts Catalog.jesus d ∧ ¬ records Catalog.«beloved-disciple» d) :
    ∃ w, attests w ∧ writes w ∧ trustworthy w ∧ ¬ ∀ d, acts Catalog.jesus d → records w d := by
  exact ⟨_,statement.1,statement.2.1,statement.2.2,by grind⟩

end Bible.JohnShore

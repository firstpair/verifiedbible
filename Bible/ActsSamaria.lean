import Bible.Catalog

namespace Bible.ActsSamaria

/-! Act.8.1 Act.8.2 Act.8.3 Act.8.4 | jerusalem judea samaria stephen paul | Does scattering the church stop the preaching?
The persecution starts in Jerusalem. The apostles are excepted from the dispersion into Judea and Samaria. Devout men mourn Stephen and Saul sends men and women to prison. The dispersed preach where they go. Given any member of this displaced group there is a preacher outside the apostolic exception. -/
theorem scattered (persecuted scatteredTo : Catalog.Entry → Prop)
    (mourned imprisons dispersed apostle preaches : Talmud.Person → Prop)
    (start : persecuted Catalog.jerusalem)
    (lands : scatteredTo Catalog.judea ∧ scatteredTo Catalog.samaria)
    (events : mourned Catalog.stephen ∧ imprisons Catalog.paul)
    (exceptional : ∀ p, apostle p → ¬ dispersed p)
    (mission : ∀ p, dispersed p → preaches p)
    (travellers : ∃ p, dispersed p) :
    persecuted Catalog.jerusalem ∧ scatteredTo Catalog.judea ∧ scatteredTo Catalog.samaria ∧ mourned Catalog.stephen ∧ imprisons Catalog.paul ∧ ∃ p, preaches p ∧ ¬ apostle p := by
  grind

/-! Act.8.5 Act.8.6 Act.8.7 Act.8.8 Act.8.9 Act.8.10 Act.8.11 | samaria simon-g4613m philip jesus | Can attention in Samaria by itself identify the message heard?
The people attend to Philip preaching Christ, see signs and rejoice over deliverance and healing. They had also listened to Simon on account of his magical practices. The speaker who earlier received attention and the one preaching Christ have different identities. -/
theorem attention (listens : Catalog.Entry → Talmud.Person → Prop)
    (preaches : Talmud.Person → Talmud.Person → Prop)
    (thenListened : listens Catalog.samaria Catalog.«simon-g4613m»)
    (nowListens : listens Catalog.samaria Catalog.philip)
    (word : preaches Catalog.philip Catalog.jesus) :
    preaches Catalog.philip Catalog.jesus ∧ ¬ ∀ a b, listens Catalog.samaria a → listens Catalog.samaria b → a = b := by
  exact ⟨word,fun h => (by decide : Catalog.«simon-g4613m» ≠ Catalog.philip) (h _ _ thenListened nowListens)⟩

/-! Act.8.12 Act.8.13 | philip jesus simon-g4613m | Who is now watching the signs with amazement?
Men and women believe Philip’s preaching in the name of Jesus Christ and receive baptism. Simon, formerly the object of wonder, believes, is baptized and stays with Philip, watching the signs. Simon supplies a particular instance of a baptized follower. -/
theorem simonFollows (proclaims follows : Talmud.Person → Talmud.Person → Prop)
    (baptized amazed : Talmud.Person → Prop)
    (word : proclaims Catalog.philip Catalog.jesus)
    (rite : baptized Catalog.«simon-g4613m»)
    (company : follows Catalog.«simon-g4613m» Catalog.philip)
    (reaction : amazed Catalog.«simon-g4613m») :
    ∃ p q, baptized p ∧ amazed p ∧ follows p q ∧ proclaims q Catalog.jesus := by
  exact ⟨Catalog.«simon-g4613m»,Catalog.philip,rite,reaction,company,word⟩

/-! Act.8.14 Act.8.15 Act.8.16 Act.8.17 | jerusalem samaria peter john-g2491h jesus | Which distinction does the visit from Jerusalem require?
On hearing that Samaria has received the word the apostles send Peter and John. Those baptized in Jesus’ name are described as still awaiting the Spirit. Prayer and the laying on of hands precede the reported reception. The earlier baptism and that reception cannot be assigned a single time here. -/
theorem sequence (sent : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (baptism : Talmud.Person → Nat)
    (prayer hands gift : Nat)
    (pair : sent Catalog.jerusalem Catalog.samaria Catalog.peter ∧ sent Catalog.jerusalem Catalog.samaria Catalog.«john-g2491h»)
    (before : baptism Catalog.jesus < prayer)
    (order : prayer ≤ hands ∧ hands ≤ gift) :
    sent Catalog.jerusalem Catalog.samaria Catalog.peter ∧ sent Catalog.jerusalem Catalog.samaria Catalog.«john-g2491h» ∧ baptism Catalog.jesus ≠ gift := by
  exact ⟨pair.1,pair.2,by omega⟩

/-! Act.8.18 Act.8.19 Act.8.20 Act.8.21 Act.8.22 Act.8.23 Act.8.24 | simon-g4613m peter | What does Simon’s proposed purchase fail to secure?
Seeing the gift follow the laying on of hands, Simon offers money for the power to confer it. Peter rejects the proposed purchase, calls for repentance and prayer and diagnoses bitterness. Simon then asks for intercession. An offer and a later request for prayer can both occur while the offer fails. -/
theorem price (offers asks : Talmud.Person → Prop)
    (rejects : Talmud.Person → Talmud.Person → Prop)
    (buys : Talmud.Person → Prop)
    (proposal : offers Catalog.«simon-g4613m»)
    (answer : rejects Catalog.peter Catalog.«simon-g4613m»)
    (rule : ∀ p, rejects Catalog.peter p → ¬ buys p)
    (response : asks Catalog.«simon-g4613m») :
    asks Catalog.«simon-g4613m» ∧ ¬ (∀ p, offers p → buys p) := by
  grind

/-! Act.8.14 Act.8.25 | jerusalem samaria | Does a return to Jerusalem erase testimony among the Samaritans?
The apostles sent from Jerusalem testify and return there. The account also mentions their preaching in many Samaritan districts. The return and preaching en route can both belong to this journey. -/
theorem samaritanReturn (sentFrom returned testified : Catalog.Entry → Prop)
    (start : sentFrom Catalog.jerusalem)
    (finish : returned Catalog.jerusalem)
    (work : testified Catalog.samaria) :
    (∃ p, sentFrom p ∧ returned p) ∧ ∃ q, q ≠ Catalog.jerusalem ∧ testified q := by
  exact ⟨⟨Catalog.jerusalem,start,finish⟩,Catalog.samaria,by decide,work⟩

end Bible.ActsSamaria

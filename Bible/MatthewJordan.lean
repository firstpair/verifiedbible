import Bible.Catalog

namespace Bible.MatthewJordan

/-! Mat.3.1 Mat.3.2 Mat.3.3 Mat.3.4 Mat.4.17 | isaiah john judea jesus | Whose description is the voice in the wilderness, and who repeats the call?
John in the desert of Judea wears camel hair and a leather girdle and eats locusts and wild honey. Matthew applies Isaias’ description of the voice to him. The opening proclamation of Jesus agrees with John’s on penance and the approaching kingdom. Shared words can identify a message without identifying its speaker. -/
theorem sameCall (voice : Talmud.Person → Talmud.Person)
    (place : Talmud.Person → Catalog.Entry)
    (call : Talmud.Person → String × String)
    (prophet : voice Catalog.isaiah = Catalog.john)
    (desert : place Catalog.john = Catalog.judea)
    (earlier : call Catalog.john = ("penance","kingdom near"))
    (later : call Catalog.jesus = ("penance","kingdom near")) :
    place (voice Catalog.isaiah) = Catalog.judea ∧ call (voice Catalog.isaiah) = call Catalog.jesus ∧ voice Catalog.isaiah ≠ Catalog.jesus := by
  rw [prophet,desert,earlier,later]
  decide

/-! Mat.3.5 Mat.3.6 | jerusalem jordan judea | How many regions send people to the one place of baptism?
Jerusalem, Judea and the country about Jordan supply three origins in the enumeration. Each party is baptized in the Jordan with confession. The river both identifies one of the regions and supplies the shared destination. -/
theorem banks (gathered : Catalog.Entry → Catalog.Entry → Prop)
    (city : gathered Catalog.jerusalem Catalog.jordan)
    (district : gathered Catalog.judea Catalog.jordan)
    (valley : gathered Catalog.jordan Catalog.jordan) :
    ∃ river, ∀ origin ∈ [Catalog.jerusalem,Catalog.judea,Catalog.jordan], gathered origin river := by
  refine ⟨Catalog.jordan,?_⟩
  simp [city,district,valley]

/-! Mat.3.7 Mat.3.8 Mat.3.9 Mat.3.10 | pharisee sadducee abraham | Does appeal to Abraham remove the demand for fruit?
The Pharisees and Sadducees hear the warning about fruit. God can raise children to Abraham from stones. The axe threatens every fruitless tree. Apply the warning to either audience even under the strongest assumption about ancestry. -/
theorem fruit (audience fruit spared : Catalog.Entry → Prop)
    (ancestor : Catalog.Entry → Talmud.Person → Prop)
    (both : audience Catalog.pharisee ∧ audience Catalog.sadducee)
    (axe : ∀ g, audience g → ¬ fruit g → ¬ spared g) :
    ∀ g, g = Catalog.pharisee ∨ g = Catalog.sadducee → ancestor g Catalog.abraham → spared g → fruit g := by
  grind

/-! Mat.3.11 Mat.3.12 |  | Does hearing of the one who comes after John settle the outcome of the winnowing?
John contrasts his water with baptism in Spirit and fire. His threshing image distinguishes gathering wheat from burning chaff. The common fact of passing through the floor does not determine the destination. The two outcomes in this model depend on the distinction made there. -/
theorem floor (wheat : Bool) :
    let destination := fun isWheat : Bool => if isWheat then "barn" else "fire"
  destination wheat = "barn" ↔ destination (!wheat) = "fire" := by
  cases wheat <;> decide

/-! Mat.3.13 Mat.3.14 Mat.3.15 Mat.3.16 Mat.3.17 | jesus galilee jordan john | Does John’s objection describe the baptism that takes place?
Jesus comes from Galilee to John at the Jordan. John would reverse the roles. Jesus asks him to permit the present order to fulfil justice, and John does. Jesus emerges from the water and the Spirit descends as a dove before the voice speaks of the Son. The recipient in the enacted order is the one who came from Galilee. -/
theorem direction (arrives : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (desired actual : Talmud.Person × Talmud.Person)
    (emerges addressed : Talmud.Person → Prop)
    (journey : arrives Catalog.jesus Catalog.galilee Catalog.jordan)
    (objection : desired = (Catalog.jesus,Catalog.john))
    (consent : actual = (Catalog.john,Catalog.jesus))
    (sign : emerges Catalog.jesus ∧ addressed Catalog.jesus) :
    desired = actual.swap ∧ desired ≠ actual ∧ arrives actual.2 Catalog.galilee Catalog.jordan ∧ emerges actual.2 ∧ addressed actual.2 := by
  rw [objection,consent]
  exact ⟨rfl,by decide,journey,sign⟩

/-! Mat.4.1 Mat.4.2 Mat.4.3 Mat.4.4 | jesus | What follows from forty days of hunger about bread as the sole source of life?
After the fast of forty days and nights the tempter offers a test of sonship by turning stones into bread. The reply speaks of every word from God. Model the distinction between hunger and the claim that bread alone guarantees life by allowing hunger while denying that guarantee. -/
theorem bread (hungry : Talmud.Person → Prop)
    (fast : hungry Catalog.jesus) :
    ∃ lives : Bool → Bool → Prop, hungry Catalog.jesus ∧ lives true true ∧ ¬ lives true false ∧ lives false true := by
  exact ⟨fun _ word => word = true,fast,rfl,by decide,rfl⟩

/-! Mat.4.5 Mat.4.6 Mat.4.7 | jesus | Can a promise of protection alone license a deliberate test?
The tempter at the pinnacle cites angelic help. Jesus answers with the prohibition on putting God to the test. If this leap would be a test, the cited protection and a licence to leap cannot be treated as equivalent. -/
theorem pinnacle (promised permitted tests : Talmud.Person → Prop)
    (angels : promised Catalog.jesus)
    (challenge : tests Catalog.jesus)
    (answer : ∀ p, tests p → ¬ permitted p) : ¬ ∀ p, promised p → permitted p := by
  grind

/-! Mat.4.8 Mat.4.9 Mat.4.10 Mat.4.11 | jesus | Does the offer of all the kingdoms imply that service is owed in exchange?
The gift is offered on condition of worship. Jesus invokes exclusive service of God and dismisses Satan. The angels minister afterwards. A conditional offer together with refusal leaves the consequent formally open. Neither delivery nor its denial follows from the conditional alone. -/
theorem condition (worship : Talmud.Person → Prop)
    (refusal : ¬ worship Catalog.jesus) :
    ∀ delivered : Prop, worship Catalog.jesus → delivered := by
  grind

/-! Mat.4.12 Mat.4.13 Mat.4.14 Mat.4.15 Mat.4.16 | jesus john nazareth capernaum zebulun naphtali isaiah jordan galilee gentile | Which two borders recur in the quotation at the move to Capharnaum?
Hearing of John’s arrest, Jesus withdraws to Galilee, leaving Nazareth for Capharnaum. The names Zabulon and Nephthalim recur in the citation of Isaias, beside the way of the sea, Jordan and Galilee of the Gentiles. The correspondence uses the two territorial names in the same order. -/
theorem shore (news : Talmud.Person → Talmud.Person → Prop)
    (move : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (borders : Catalog.Entry → List Talmud.Person)
    (words : Talmud.Person → List Talmud.Person × List Catalog.Entry)
    (heard : news Catalog.jesus Catalog.john)
    (journey : move Catalog.jesus Catalog.nazareth Catalog.capernaum)
    (land : borders Catalog.capernaum = [Catalog.zebulun,Catalog.naphtali])
    (quote : words Catalog.isaiah = ([Catalog.zebulun,Catalog.naphtali],[Catalog.jordan,Catalog.galilee,Catalog.gentile])) :
    ∃ p town, news p Catalog.john ∧ move p Catalog.nazareth town ∧ borders town = (words Catalog.isaiah).1 ∧ Catalog.galilee ∈ (words Catalog.isaiah).2 := by
  exact ⟨_,_,heard,journey,by rw [land,quote],by rw [quote] <;> decide⟩

/-! Mat.4.18 Mat.4.19 Mat.4.20 Mat.4.21 Mat.4.22 | jesus chinnereth peter andrew james john-g2491h zebedee | Which four fishermen follow, and which fifth person is present in the boat scene?
Jesus sees Simon Peter and Andrew casting a net in the Sea of Galilee. The next brothers, James and John, are mending nets aboard a ship with their father Zebedee. Both pairs follow. The father is in the second scene and outside the four named followers. -/
theorem netWork (callsBy : Talmud.Person → Catalog.Entry → Prop)
    (shore : callsBy Catalog.jesus Catalog.chinnereth) :
    let casting := [Catalog.peter,Catalog.andrew]
  let mending := [Catalog.james,Catalog.«john-g2491h»]
  let aboard := mending ++ [Catalog.zebedee]
  let follow := casting ++ mending
  callsBy Catalog.jesus Catalog.chinnereth ∧ follow.length = 4 ∧ follow.Nodup ∧ aboard.filter follow.contains = mending ∧ Catalog.zebedee ∉ follow := by
  exact ⟨shore,rfl,by decide,by decide,by decide⟩

/-! Mat.4.23 Mat.4.24 Mat.4.25 | jesus galilee syria decapolis jerusalem judea jordan | Does the reach of the report coincide with the five named sources of the crowd?
Jesus teaches, preaches and heals throughout Galilee. The news reaches Syria. Matthew separately enumerates Galilee, Decapolis, Jerusalem, Judea and the far side of Jordan as origins of followers. The two enumerations perform different work and leave open where particular sick people came from. -/
theorem crowds (teaches reported : Talmud.Person → Catalog.Entry → Prop)
    (work : teaches Catalog.jesus Catalog.galilee)
    (news : reported Catalog.jesus Catalog.syria) :
    let origins := [Catalog.galilee,Catalog.decapolis,Catalog.jerusalem,Catalog.judea,Catalog.jordan]
  (∃ p ∈ origins, teaches Catalog.jesus p) ∧ ∃ q, reported Catalog.jesus q ∧ q ∉ origins := by
  exact ⟨⟨_,by decide,work⟩,_,news,by decide⟩

end Bible.MatthewJordan

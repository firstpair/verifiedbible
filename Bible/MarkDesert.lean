import Bible.Catalog

namespace Bible.MarkDesert

/-! Mrk.1.1 Mrk.1.2 Mrk.1.3 Mrk.1.4 | isaiah john jesus | How do the two sayings prepare for John’s entry into the account?
Mark titles the message with Jesus Christ. The messenger is to prepare the way. The voice calls for preparation in the desert, where John appears preaching. In the Douay text the heading names Isaias. The inference matches the location and task, leaving the attribution of the individual sayings open. -/
theorem way (heading : Talmud.Person → Prop)
    (precedes : Talmud.Person → Talmud.Person → Prop)
    (desert voice : Talmud.Person → Prop)
    (title : heading Catalog.isaiah)
    (before : precedes Catalog.john Catalog.jesus)
    (here : desert Catalog.john)
    (reading : ∀ p, precedes p Catalog.jesus → desert p → voice p) :
    heading Catalog.isaiah ∧ ∃ p, voice p ∧ precedes p Catalog.jesus := by
  exact ⟨title,_,reading _ before here,before⟩

/-! Mrk.1.4 Mrk.1.5 Mrk.1.6 | judea john jordan jerusalem | Can Jerusalem and the countryside share a destination for baptism?
The report brings the country of Judea and the people of Jerusalem to John in the Jordan. The clothing and diet belong to the baptizer. The confession belongs to those who come. A common destination for the two descriptions need not give disjoint groups of visitors. -/
theorem banks (visit : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (wearsHair : Talmud.Person → Prop)
    (country : visit Catalog.judea Catalog.john Catalog.jordan)
    (city : visit Catalog.jerusalem Catalog.john Catalog.jordan)
    (clothes : wearsHair Catalog.john) :
    ∃ p river, wearsHair p ∧ ∀ source ∈ [Catalog.judea,Catalog.jerusalem], visit source p river := by
  refine ⟨_,Catalog.jordan,clothes,?_⟩
  simp [country,city]

/-! Mrk.1.7 Mrk.1.8 Mrk.1.9 | john jesus jordan nazareth galilee | How can the one described as mightier receive baptism from John?
John contrasts the water he uses with the promised baptism in the Holy Ghost. The next scene has Jesus coming from Nazareth of Galilee as recipient in the Jordan. The subject of the promise can be the recipient in this scene without reversing the acts. -/
theorem baptizers (water spirit : Talmud.Person → Talmud.Person → Prop)
    (fromTown : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (river : Talmud.Person → Catalog.Entry)
    (listener : Talmud.Person)
    (audience : water Catalog.john listener ∧ listener ≠ Catalog.jesus)
    (here : water Catalog.john Catalog.jesus ∧ river Catalog.jesus = Catalog.jordan)
    (there : fromTown Catalog.jesus = Catalog.nazareth ∧ region Catalog.nazareth = Catalog.galilee)
    (promised : spirit Catalog.jesus listener) :
    ∃ p, water Catalog.john p ∧ river p = Catalog.jordan ∧ region (fromTown p) = Catalog.galilee ∧
  ∃ q, q ≠ p ∧ water Catalog.john q ∧ spirit p q := by
  exact ⟨_,here.1,here.2,by rw [there.1,there.2],_,audience.2,audience.1,promised⟩

/-! Mrk.1.9 Mrk.1.10 Mrk.1.11 Mrk.1.12 Mrk.1.13 | john jordan jesus satan | What falls between the arrival at the Jordan and the forty days?
John baptizes Jesus, who comes up from the water, sees the descent and hears the voice. The Spirit drives him into the desert where the temptation by Satan is placed. Treating the next forty days as an interval shows why their length says nothing about the time before baptism. -/
theorem desert (baptized : Talmud.Person → Talmud.Person → Nat)
    (banks : Talmud.Person → Catalog.Entry)
    (tempts : Catalog.Entry → Talmud.Person → Prop)
    (emerges voice driven lastDay : Nat)
    (river : banks Catalog.john = Catalog.jordan)
    (first : baptized Catalog.john Catalog.jesus ≤ emerges)
    (comes : emerges ≤ voice ∧ voice ≤ driven)
    (stay : lastDay = driven + 40)
    (trial : tempts Catalog.satan Catalog.jesus) :
    banks Catalog.john = Catalog.jordan ∧ tempts Catalog.satan Catalog.jesus ∧ baptized Catalog.john Catalog.jesus + 40 ≤ lastDay := by
  grind

/-! Mrk.1.14 Mrk.1.15 | john jesus galilee | Which two responses accompany the announcement in Galilee?
The announcement follows John’s arrest. Jesus calls for both repentance and belief. Keeping the two calls together means that hearing the time announcement and accepting just one of the calls leaves part of the response outstanding. -/
theorem arrival (held went : Talmud.Person → Nat)
    (whereTo : Talmud.Person → Catalog.Entry)
    (repent believe : Prop)
    (afterwards : held Catalog.john < went Catalog.jesus)
    (place : whereTo Catalog.jesus = Catalog.galilee) :
    held Catalog.john < went Catalog.jesus ∧ whereTo Catalog.jesus = Catalog.galilee ∧ (¬ (repent ∧ believe) ↔ ¬ repent ∨ ¬ believe) := by
  grind

/-! Mrk.1.16 Mrk.1.17 Mrk.1.18 Mrk.1.19 Mrk.1.20 | jesus chinnereth peter andrew james john-g2491h zebedee zebedee-crew | Do the two calls leave Zebedee alone aboard?
At the Sea of Galilee Jesus sees Simon and Andrew casting and the two sons of Zebedee mending. All four follow. Their father remains with hired men. The register uses one group key for the workers, so no total for the crew follows. -/
theorem boats (calls : Talmud.Person → Talmud.Person → Prop)
    (shore : Talmud.Person → Catalog.Entry)
    (follows : Talmud.Person → Prop)
    (aboard : Talmud.Person → Catalog.Entry → Prop)
    (sea : shore Catalog.jesus = Catalog.chinnereth)
    (casting : calls Catalog.jesus Catalog.peter ∧ calls Catalog.jesus Catalog.andrew)
    (mending : calls Catalog.jesus Catalog.james ∧ calls Catalog.jesus Catalog.«john-g2491h»)
    (left : aboard Catalog.zebedee Catalog.«zebedee-crew»)
    (obey : ∀ p, calls Catalog.jesus p → follows p) :
    shore Catalog.jesus = Catalog.chinnereth ∧ (∀ p ∈ [Catalog.peter,Catalog.andrew,Catalog.james,Catalog.«john-g2491h»], follows p) ∧ ∃ crew, aboard Catalog.zebedee crew := by
  refine ⟨sea,?_,_,left⟩
  simp [obey _ casting.1,obey _ casting.2,obey _ mending.1,obey _ mending.2]

/-! Mrk.1.21 Mrk.1.22 Mrk.1.23 Mrk.1.24 Mrk.1.25 Mrk.1.26 Mrk.1.27 Mrk.1.28 Luk.4.33 Luk.4.34 Luk.4.35 | jesus nazareth capernaum man-in-synagogue galilee | Which two observations in Capharnaum prompt the question about authority?
The hearers contrast the teaching with that of the scribes. In the same synagogue they see the command of Jesus of Nazareth followed by the departure of the spirit. Luke reports that the man suffered no injury. Mark follows the news into Galilee. None of these descriptions makes the man the object of the command to leave. -/
theorem synagogue (origin : Talmud.Person → Catalog.Entry)
    (teaches knownIn : Talmud.Person → Catalog.Entry → Prop)
    (frees : Talmud.Person → Talmud.Person → Prop)
    (safe : Talmud.Person → Prop)
    (home : origin Catalog.jesus = Catalog.nazareth)
    (word : teaches Catalog.jesus Catalog.capernaum)
    (deed : frees Catalog.jesus Catalog.«man-in-synagogue»)
    (result : safe Catalog.«man-in-synagogue»)
    (reports : knownIn Catalog.jesus Catalog.galilee) :
    ∃ p, origin p = Catalog.nazareth ∧ teaches p Catalog.capernaum ∧ knownIn p Catalog.galilee ∧ ∃ q, frees p q ∧ safe q := by
  exact ⟨_,home,word,reports,_,deed,result⟩

/-! Mrk.1.16 Mrk.1.19 Mrk.1.29 Mrk.1.30 Mrk.1.31 | motherinlaw-of-peter peter andrew james john-g2491h | Which four fishermen are accounted for at the house after the synagogue?
The house is called Simon’s and Andrew’s. James and John come with them. Simon’s mother-in-law, initially in bed with a fever, rises and serves. Moving from the shore to the house preserves the two pairs while changing the roles assigned to them. -/
theorem house (kin : Talmud.Person → Talmud.Person → Prop)
    (serves : Talmud.Person → Prop)
    (relative : kin Catalog.«motherinlaw-of-peter» Catalog.peter)
    (well : serves Catalog.«motherinlaw-of-peter») :
    let owners := [Catalog.peter,Catalog.andrew]
  let others := [Catalog.james,Catalog.«john-g2491h»]
  (owners ++ others).Nodup ∧ (owners ++ others).length = 4 ∧ ∃ p, p ∈ owners ∧ kin Catalog.«motherinlaw-of-peter» p ∧ serves Catalog.«motherinlaw-of-peter» := by
  exact ⟨by decide,rfl,_,by simp,relative,well⟩

/-! Mrk.1.32 Mrk.1.33 Mrk.1.34 |  | What counts can be inferred from all the city gathering and many being healed?
Some at the door are bringing other people. Treat many as a lower bound on those healed. Even if every sick person brought receives help, adding just one healthy bearer makes the number of those gathered greater. The prohibition on speaking concerns another group again. -/
theorem door (healed bearers crowd lower : Nat)
    (many : lower ≤ healed)
    (together : healed + bearers ≤ crowd)
    (company : 0 < bearers) : lower < crowd ∧ healed < crowd := by
  omega

/-! Mrk.1.35 Mrk.1.36 Mrk.1.37 Mrk.1.38 Mrk.1.39 | peter jesus galilee | Did the search by Simon determine where the preaching would continue?
After the early prayer Simon and his companions find Jesus and report the search for him. His reply proposes neighbouring towns. Staying in one place is therefore too strong a consequence of the search. The account broadens to the synagogues of Galilee. -/
theorem search (finds : Talmud.Person → Talmud.Person → Prop)
    (stays : Talmud.Person → Prop)
    (travels : Talmud.Person → Catalog.Entry → Prop)
    (report : finds Catalog.peter Catalog.jesus)
    (reply : travels Catalog.jesus Catalog.galilee)
    (leaves : ∀ p, travels p Catalog.galilee → ¬ stays p) :
    ¬ ∀ p, finds Catalog.peter p → stays p := by
  grind

/-! Mrk.1.40 Mrk.1.41 Mrk.1.42 Mrk.1.43 Mrk.1.44 Mrk.1.45 Mat.8.2 Mat.8.3 Mat.8.4 Luk.5.12 Luk.5.13 Luk.5.14 | jesus leper-cleansed moses | Does the order to keep silence exclude the testimony to the priest?
The man asks for cleansing conditional on willingness. Jesus declares his will and touches him. The order to show himself and make the offering commanded by Moses specifies an audience. Mark distinguishes that order from the wider publicity which makes open entry into towns difficult. -/
theorem cleansing (cleans ordersSilence : Talmud.Person → Talmud.Person → Prop)
    (offering : Talmud.Person → Talmud.Person → Prop)
    (publishes : Talmud.Person → Prop)
    (touch : cleans Catalog.jesus Catalog.«leper-cleansed»)
    (charge : ordersSilence Catalog.jesus Catalog.«leper-cleansed»)
    (priest : offering Catalog.«leper-cleansed» Catalog.moses)
    (report : publishes Catalog.«leper-cleansed») :
    ∃ p, cleans Catalog.jesus p ∧ ordersSilence Catalog.jesus p ∧ offering p Catalog.moses ∧ publishes p := by
  exact ⟨_,touch,charge,priest,report⟩

end Bible.MarkDesert

import Bible.Catalog

namespace Bible.ActsCouncil

/-! Act.4.1 Act.4.2 Act.4.3 Act.4.4 Act.4.5 Act.2.41 | sadducee jesus jerusalem | Can the five thousand be added directly to the earlier three thousand?
The Sadducees object to preaching the resurrection in Jesus. The speakers are held until the meeting in Jerusalem next day while many hearers believe. The five thousand describe a resulting number of men. The earlier addition was about three thousand souls. Even treating the estimates as fixed numbers, any overlap makes eight thousand too high as a combined count. No amount of overlap is asserted. -/
theorem count (objects : Catalog.Entry → Talmud.Person → Prop)
    (meets : Catalog.Entry → Prop)
    (overlap distinct : Nat)
    (cause : objects Catalog.sadducee Catalog.jesus)
    (next : meets Catalog.jerusalem)
    (common : 0 < overlap)
    (account : distinct + overlap = 3000 + 5000) :
    objects Catalog.sadducee Catalog.jesus ∧ meets Catalog.jerusalem ∧ distinct < 8000 := by
  exact ⟨cause,next,by omega⟩

/-! Act.4.5 Act.4.6 Act.4.7 Act.4.8 Act.4.13 | jerusalem annas caiaphas john-g2491i alexander-g0223h peter john-g2491h | Why does the name John occur on both sides of the hearing?
Annas, Caiphas, John and Alexander are among those assembled. Peter answers and the council later considers the conduct of Peter and John. The high priest’s kinsman and the apostle have different keys. The lists therefore have no common member among these named entries. -/
theorem twoJohns (atCouncil : Catalog.Entry → Prop)
    (setting : atCouncil Catalog.jerusalem) :
    let council := [Catalog.annas,Catalog.caiaphas,Catalog.«john-g2491i»,Catalog.«alexander-g0223h»]
  let speakers := [Catalog.peter,Catalog.«john-g2491h»]
  atCouncil Catalog.jerusalem ∧ council.Nodup ∧ (council.filter fun p => speakers.contains p) = [] := by
  exact ⟨setting,by decide,by decide⟩

/-! Act.4.7 Act.4.8 Act.4.9 Act.4.10 Act.4.11 Act.4.12 Psa.117.22 | peter israel jesus nazareth man-beautiful-gate | What does Peter offer in response to the question about power or name?
Peter treats the inquiry as one about the healing of a particular man. He names Jesus of Nazareth before Israel and points to the man standing whole. The rejected stone and the assertion about salvation widen the argument. Under the latter assertion an alternative saving name would have to be the very one he names. -/
theorem authority (addresses : Talmud.Person → Talmud.Person → Prop)
    (well saving : Talmud.Person → Prop)
    (home : Talmud.Person → Catalog.Entry)
    (reply : addresses Catalog.peter Catalog.israel)
    (person : home Catalog.jesus = Catalog.nazareth)
    (evidence : well Catalog.«man-beautiful-gate»)
    (unique : ∀ p, saving p → p = Catalog.jesus) :
    addresses Catalog.peter Catalog.israel ∧ well Catalog.«man-beautiful-gate» ∧ ∀ p, saving p → home p = Catalog.nazareth := by
  exact ⟨reply,evidence,fun p h => by rw [unique p h,person]⟩

/-! Act.4.13 Act.4.14 Act.4.15 Act.4.16 Act.4.17 Act.4.18 | peter jesus john-g2491h man-beautiful-gate jerusalem | What difference is there between denying an event and forbidding further speech about it?
Peter and John are recognized as companions of Jesus. The healed man is present. The council calls the sign known in Jerusalem and says it cannot deny it. The order concerns further use of the name. A restriction on speaking is compatible with an acknowledgment of evidence. -/
theorem evidence (withPerson : Talmud.Person → Talmud.Person → Prop)
    (present : Talmud.Person → Prop)
    (known : Catalog.Entry → Prop)
    (deny forbid : Prop)
    (witnesses : withPerson Catalog.peter Catalog.jesus ∧ withPerson Catalog.«john-g2491h» Catalog.jesus)
    (man : present Catalog.«man-beautiful-gate»)
    (city : known Catalog.jerusalem)
    (decision : ¬ deny ∧ forbid) :
    withPerson Catalog.peter Catalog.jesus ∧ withPerson Catalog.«john-g2491h» Catalog.jesus ∧ present Catalog.«man-beautiful-gate» ∧ known Catalog.jerusalem ∧ ¬ (forbid → deny) := by
  grind

/-! Act.4.18 Act.4.19 Act.4.20 Act.4.21 Act.4.22 Act.4.23 | peter john-g2491h man-beautiful-gate jesus | Can the two speakers satisfy both the order and their stated duty?
The order excludes speaking in the name of Jesus. Peter and John respond about obedience to God and the things seen and heard. They are released after threats. The man healed is over forty. For speech within both descriptions, compliance with the ban and the asserted duty would give opposite results. -/
theorem obedience (responds : Talmud.Person → Prop)
    (age : Talmud.Person → Nat)
    (ban duty : Prop)
    (speech : Talmud.Person → Prop)
    (answer : responds Catalog.peter ∧ responds Catalog.«john-g2491h»)
    (history : 40 < age Catalog.«man-beautiful-gate»)
    (order : ban → ¬ speech Catalog.jesus)
    (testimony : duty → speech Catalog.jesus) :
    responds Catalog.peter ∧ responds Catalog.«john-g2491h» ∧ 41 ≤ age Catalog.«man-beautiful-gate» ∧ ¬ (ban ∧ duty) := by
  grind

/-! Act.4.23 Act.4.24 Act.4.25 Act.4.26 Act.4.27 Act.4.28 Psa.2.1 Psa.2.2 | david herod jesus pilate gentile israel | Which parts of the prayer describe creation and which describe the opposition?
The prayer first names heaven, earth, sea and their contents. It then quotes David about the Gentiles and rulers and applies the words to Herod, Pilate, the Gentiles and the people of Israel assembled against Jesus. The two rulers remain distinct from the peoples even where their actions coincide. -/
theorem sea (quotes : Talmud.Person → Prop)
    (opposes : Talmud.Person → Talmud.Person → Prop)
    (peopleAgainst : Catalog.Entry → Talmud.Person → Prop)
    (inSea created : Nat → Prop)
    (invocation : ∀ x, inSea x → created x)
    (citation : quotes Catalog.david)
    (leaders : opposes Catalog.herod Catalog.jesus ∧ opposes Catalog.pilate Catalog.jesus)
    (groups : peopleAgainst Catalog.gentile Catalog.jesus ∧ opposes Catalog.israel Catalog.jesus) :
    (¬ ∃ x, inSea x ∧ ¬ created x) ∧ quotes Catalog.david ∧ peopleAgainst Catalog.gentile Catalog.jesus ∧ opposes Catalog.israel Catalog.jesus ∧ ∃ a b, a ≠ b ∧ opposes a Catalog.jesus ∧ opposes b Catalog.jesus := by
  exact ⟨by grind,citation,groups.1,groups.2,_,_,by decide,leaders⟩

/-! Act.4.29 Act.4.30 Act.4.31 | jesus | Which part of the prayer receives an immediate narrative answer?
The petition asks for bold speech amid threats and for cures and signs in the name of Jesus. After the prayer the place shakes and the speakers are described as speaking confidently. The requested boldness is reported in the same scene. Its occurrence does not require a report that the threats have ceased. -/
theorem petition (signsAsked : Talmud.Person → Prop)
    (asksBold speaksBold : Prop)
    (request : signsAsked Catalog.jesus ∧ asksBold)
    (answer : speaksBold) : signsAsked Catalog.jesus ∧ ¬ (asksBold → ¬ speaksBold) := by
  grind

/-! Act.4.32 Act.4.33 Act.4.34 Act.4.35 Act.4.36 Act.4.37 | jesus barnabas cyprus tribe-levi | What example closes the account of common provision?
The apostles testify to the resurrection of Jesus. Sales supply needs. Joseph, called Barnabas and identified as a Levite from Cyprus, sells a field and lays the proceeds before the apostles. Place of birth and tribal identity are two descriptions of this seller. They do not denote two sellers. -/
theorem barnabas (testify sold gave : Talmud.Person → Prop)
    (born tribe : Talmud.Person → Catalog.Entry)
    (word : testify Catalog.jesus)
    (origin : born Catalog.barnabas = Catalog.cyprus ∧ tribe Catalog.barnabas = Catalog.«tribe-levi»)
    (exampleGiven : sold Catalog.barnabas ∧ gave Catalog.barnabas) :
    testify Catalog.jesus ∧ ∃ p, born p = Catalog.cyprus ∧ tribe p = Catalog.«tribe-levi» ∧ sold p ∧ gave p := by
  exact ⟨word,_,origin.1,origin.2,exampleGiven⟩

end Bible.ActsCouncil

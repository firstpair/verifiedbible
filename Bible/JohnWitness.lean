import Bible.Catalog

namespace Bible.JohnWitness

/-! Jhn.1.1 Jhn.1.2 Jhn.1.3 |  | What is the scope of the claim that nothing was made without the Word?
The opening identifies the Word as already present in the beginning and describes the relation to God. The next claim is universal over what was made. Its negative formulation excludes a made thing produced without the Word. Both formulations agree even if one does not assume that every object under discussion was made. -/
theorem beginning (made throughWord : Nat → Prop) :
    (∀ i, made i → throughWord i) ↔ ¬ ∃ i, made i ∧ ¬ throughWord i := by
  grind

/-! Jhn.1.4 Jhn.1.5 Jhn.1.6 Jhn.1.7 Jhn.1.8 Jhn.1.9 | john | Can the witness be identified with the light because belief comes through his testimony?
Life is called the light of men. The darkness does not comprehend it. John is sent to testify so that others may believe. The explicit denial that he is the light prevents the role of witness from identifying him with the subject of his witness. -/
theorem light (sent light : Talmud.Person → Prop)
    (testifies : Talmud.Person → Talmud.Person → Prop)
    (subject : Talmud.Person)
    (mission : sent Catalog.john ∧ testifies Catalog.john subject)
    (distinction : ¬ light Catalog.john)
    (trueLight : light subject) :
    sent Catalog.john ∧ testifies Catalog.john subject ∧ Catalog.john ≠ subject := by
  grind

/-! Jhn.1.9 Jhn.1.10 Jhn.1.11 Jhn.1.12 Jhn.1.13 |  | Do the claims of nonrecognition and reception require the same response from every person?
The world does not know its maker and his own fail to receive him. Those who do receive him are given power to become children of God. If at least one receives and one refuses, the two responses require distinct people. The promise to receivers does not require universal reception. -/
theorem reception (receives empowered : Nat → Prop)
    (both : (∃ x, receives x) ∧ ∃ y, ¬ receives y)
    (gift : ∀ x, receives x → empowered x) : ∃ x y, x ≠ y ∧ empowered x ∧ ¬ receives y := by
  obtain ⟨⟨x,h⟩,y,k⟩ := both
  exact ⟨x,y,fun e => k (e ▸ h),gift x h,k⟩

/-! Jhn.1.14 Jhn.1.15 Jhn.1.16 Jhn.1.17 Jhn.1.18 | john jesus moses | Who is associated with law, and who with grace and truth?
The Word made flesh dwells among the witnesses. John gives testimony and the narrator speaks of receiving from his fullness. The law is associated with Moses and grace and truth with Jesus Christ. The two latter gifts share a source in the text, distinct in the directory from the giver of the law and from the witness. -/
theorem fullness (law grace truth : Talmud.Person)
    (witnesses : Talmud.Person → Talmud.Person → Prop)
    (testimony : witnesses Catalog.john Catalog.jesus)
    (given : law = Catalog.moses ∧ grace = Catalog.jesus ∧ truth = Catalog.jesus) :
    witnesses Catalog.john grace ∧ grace = truth ∧ law ≠ grace ∧ Catalog.john ≠ truth := by
  rw [given.1,given.2.1,given.2.2]
  exact ⟨testimony,rfl,by decide,by decide⟩

/-! Jhn.1.19 Jhn.1.20 Jhn.1.21 Jhn.1.22 Jhn.1.23 Jhn.1.24 Isa.40.3 | judah tribe-levi jerusalem pharisee john isaiah jesus elijah | How can John give the delegation an answer after denying the proposed identities?
Priests and Levites are sent from Jerusalem by the Jews. The delegation is associated with the Pharisees. Asked to give an answer for those who sent them, John applies the description of the voice from Isaias. This supplies a role without identifying the witness as Christ or Elias. -/
theorem voice (sent : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (party : Catalog.Entry → Prop)
    (uses : Talmud.Person → Talmud.Person → Prop)
    (mission : sent Catalog.judah Catalog.«tribe-levi» Catalog.jerusalem)
    (delegates : party Catalog.pharisee)
    (words : uses Catalog.john Catalog.isaiah) :
    sent Catalog.judah Catalog.«tribe-levi» Catalog.jerusalem ∧ party Catalog.pharisee ∧ ∃ p, uses p Catalog.isaiah ∧ p ≠ Catalog.jesus ∧ p ≠ Catalog.elijah := by
  exact ⟨mission,delegates,_,words,by decide,by decide⟩

/-! Jhn.1.24 Jhn.1.25 Jhn.1.26 Jhn.1.27 Jhn.1.28 | pharisee john bethany-jordan jordan jesus elijah | Which part of the answer about baptism concerns someone unknown to the questioners?
The challenge cites the identities John has denied. He describes his baptism with water and speaks of one already standing among the hearers, whom they do not know. The scene is placed in Bethania beyond the Jordan. Presence among the hearers can precede their recognition. -/
theorem water (challenges : Catalog.Entry → Talmud.Person → Prop)
    (baptizes : Talmud.Person → Catalog.Entry → Prop)
    (beyond : Catalog.Entry → Catalog.Entry)
    (present known : Talmud.Person → Prop)
    (party : challenges Catalog.pharisee Catalog.john)
    (water : baptizes Catalog.john Catalog.«bethany-jordan»)
    (river : beyond Catalog.«bethany-jordan» = Catalog.jordan)
    (unrecognized : ∃ p, present p ∧ ¬ known p) :
    challenges Catalog.pharisee Catalog.john ∧ Catalog.john ∉ [Catalog.jesus,Catalog.elijah] ∧ (∃ place, baptizes Catalog.john place ∧ beyond place = Catalog.jordan) ∧ ¬ ∀ p, present p → known p := by
  exact ⟨party,by decide,⟨_,water,river⟩,by grind⟩

/-! Jhn.1.28 Jhn.11.1 Jhn.11.18 | john bethany-jordan jordan lazarus bethany mary-g3137j martha jerusalem | Which location called Bethania has a distance from Jerusalem in the narrative?
The baptism site is beyond the Jordan. The later village of Lazarus, Mary and Martha is placed about fifteen furlongs from Jerusalem. The name printed in the two settings is the same. The reader uses separate place keys so that the distance reported for the latter village is not automatically assigned to the site of John’s baptism. -/
theorem twoVillages (baptizes : Talmud.Person → Catalog.Entry → Prop)
    (beyond : Catalog.Entry → Catalog.Entry → Prop)
    (home : Talmud.Person → Catalog.Entry)
    (estimate : Catalog.Entry → Catalog.Entry → Nat)
    (river : baptizes Catalog.john Catalog.«bethany-jordan» ∧ beyond Catalog.«bethany-jordan» Catalog.jordan)
    (village : home Catalog.lazarus = Catalog.bethany ∧ home Catalog.«mary-g3137j» = Catalog.bethany ∧ home Catalog.martha = Catalog.bethany)
    (walk : estimate Catalog.bethany Catalog.jerusalem = 15) :
    ∃ a b, a ≠ b ∧ baptizes Catalog.john a ∧ beyond a Catalog.jordan ∧ (∀ p ∈ [Catalog.lazarus,Catalog.«mary-g3137j»,Catalog.martha], home p = b) ∧ estimate b Catalog.jerusalem = 15 := by
  exact ⟨Catalog.«bethany-jordan»,Catalog.bethany,by decide,river.1,river.2,by simp [village.1,village.2.1,village.2.2],walk⟩

/-! Jhn.1.29 Jhn.1.30 Jhn.1.31 Jhn.1.32 Jhn.1.33 Jhn.1.34 | john israel jesus | What observation completes the identifying sign given to John?
John calls Jesus the Lamb of God and explains his baptism as a means of manifestation to Israel. The sign he was given combines the descent of the Spirit and its remaining. A descent without the second condition would not complete that test. Both together support the testimony about baptism with the Holy Ghost. -/
theorem remains (revealsTo : Talmud.Person → Talmud.Person → Prop)
    (descends remains baptizes : Talmud.Person → Prop)
    (purpose : revealsTo Catalog.john Catalog.israel)
    (seen : descends Catalog.jesus ∧ remains Catalog.jesus)
    (sign : ∀ p, descends p → remains p → baptizes p) :
    revealsTo Catalog.john Catalog.israel ∧ ∃ p, descends p ∧ remains p ∧ baptizes p := by
  exact ⟨purpose,_,seen.1,seen.2,sign _ seen.1 seen.2⟩

/-! Jhn.1.35 Jhn.1.36 Jhn.1.37 Jhn.1.38 Jhn.1.39 Jhn.1.40 | andrew companion-andrew john jesus peter | How much of the pair’s identity is supplied after the question about lodging?
Two of John’s disciples hear him and follow Jesus to where he stays. The account gives the approximate hour and identifies Andrew by his brother Simon Peter. A role key preserves the other walker without supplying a personal name. Both hear one speaker and follow another. -/
theorem two (hears follows brother : Talmud.Person → Talmud.Person → Prop)
    (two : ∀ p ∈ [Catalog.andrew,Catalog.«companion-andrew»], hears p Catalog.john ∧ follows p Catalog.jesus)
    (name : brother Catalog.andrew Catalog.peter) :
    ∃ a b, a ≠ b ∧ brother a Catalog.peter ∧ hears a Catalog.john ∧ hears b Catalog.john ∧ follows a Catalog.jesus ∧ follows b Catalog.jesus := by
  have h := two Catalog.andrew (by simp)
  have k := two Catalog.«companion-andrew» (by simp)
  exact ⟨Catalog.andrew,Catalog.«companion-andrew»,by decide,name,h.1,k.1,h.2,k.2⟩

/-! Jhn.1.40 Jhn.1.41 Jhn.1.42 | andrew peter jesus john-g2491k john | Which two interpreted names belong to different people in Andrew’s introduction?
Andrew tells his brother that they have found the Messias, explained as Christ. He brings Simon to Jesus, who names Simon’s father Jona and announces Cephas, interpreted Peter. The first pair of terms applies to Jesus and the second to Simon. The directory also distinguishes the father from John the Baptist. -/
theorem interpretations (brings : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (introduction : brings Catalog.andrew Catalog.peter Catalog.jesus)
    (parent : father Catalog.peter = Catalog.«john-g2491k») :
    let names := [("Messias",Catalog.jesus),("Christ",Catalog.jesus),("Cephas",Catalog.peter),("Peter",Catalog.peter)]
  (names.map Prod.snd).eraseDups = [Catalog.jesus,Catalog.peter] ∧ brings Catalog.andrew Catalog.peter Catalog.jesus ∧ father Catalog.peter ≠ Catalog.john := by
  exact ⟨by decide,introduction,by rw [parent]; decide⟩

/-! Jhn.1.43 Jhn.1.44 Jhn.1.45 Jhn.1.46 Jhn.12.21 | philip-g5376g bethsaida peter andrew galilee jesus nathanael moses joseph-g2501g nazareth | Does Philip’s address to Nathanael name the same place as Philip’s own home?
Jesus sets out for Galilee and calls Philip. Philip shares Bethsaida with Andrew and Peter. When he invokes Moses and the prophets he describes Jesus as son of Joseph of Nazareth. Nathanael’s question concerns this second town. Philip answers by inviting him to see. -/
theorem towns (home : Talmud.Person → Catalog.Entry)
    (calls tells namesAsSon : Talmud.Person → Talmud.Person → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (quotes : Talmud.Person → Talmud.Person → Prop)
    (town : home Catalog.«philip-g5376g» = Catalog.bethsaida ∧ home Catalog.peter = Catalog.bethsaida ∧ home Catalog.andrew = Catalog.bethsaida)
    (district : region Catalog.bethsaida = Catalog.galilee)
    (invitation : calls Catalog.jesus Catalog.«philip-g5376g» ∧ tells Catalog.«philip-g5376g» Catalog.nathanael)
    (appeal : quotes Catalog.«philip-g5376g» Catalog.moses)
    (description : namesAsSon Catalog.jesus Catalog.«joseph-g2501g» ∧ home Catalog.jesus = Catalog.nazareth) :
    ∃ p, calls Catalog.jesus p ∧ tells p Catalog.nathanael ∧ quotes p Catalog.moses ∧ namesAsSon Catalog.jesus Catalog.«joseph-g2501g» ∧
  region (home p) = Catalog.galilee ∧ home p = home Catalog.andrew ∧ home p = home Catalog.peter ∧ home p ≠ home Catalog.jesus := by
  exact ⟨_,invitation.1,invitation.2,appeal,description.1,by rw [town.1,district],town.1.trans town.2.2.symm,town.1.trans town.2.1.symm,by rw [town.1,description.2]; decide⟩

/-! Jhn.1.45 Jhn.1.46 Jhn.1.47 Jhn.1.48 Jhn.1.49 Jhn.1.50 Jhn.1.51 Gen.28.12 | jesus nathanael philip-g5376g israel | Whose prior sight of whom is offered as the answer to Nathanael?
Jesus calls Nathanael an Israelite without guile and says he saw him under the fig tree before Philip’s call. Nathanael answers with the title King of Israel. A promise of greater sights follows, using the ascending and descending angels of the Genesis dream. The first sight and the promised one have different observers. -/
theorem figTree (saw called : Talmud.Person → Talmud.Person → Nat)
    (confesses : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (greater : Talmud.Person → Nat)
    (before : saw Catalog.jesus Catalog.nathanael < called Catalog.«philip-g5376g» Catalog.nathanael)
    (reply : confesses Catalog.nathanael Catalog.jesus Catalog.israel)
    (after : called Catalog.«philip-g5376g» Catalog.nathanael < greater Catalog.nathanael) :
    ∃ p, confesses p Catalog.jesus Catalog.israel ∧ p ≠ Catalog.jesus ∧ saw Catalog.jesus p + 2 ≤ greater p := by
  exact ⟨_,reply,by decide,by omega⟩

end Bible.JohnWitness

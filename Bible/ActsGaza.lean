import Bible.Catalog

namespace Bible.ActsGaza

/-! Act.8.26 Act.8.27 Act.8.28 | philip jerusalem gaza treasurer-ethiopia cush candace isaiah | Is Gaza given as the official’s destination?
The angel directs Philip to the road from Jerusalem to Gaza. The returning Ethiopian had gone to Jerusalem for worship. His office under Candace and his reading of Isaias identify the traveller. A road named by its endpoints does not determine his final destination. In particular, the country of origin is distinct from the road’s second endpoint. -/
theorem road (road : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (origin serves worshipped : Talmud.Person → Catalog.Entry)
    (reads : Talmud.Person → Talmud.Person → Prop)
    (way : road Catalog.philip Catalog.jerusalem Catalog.gaza)
    (court : origin Catalog.«treasurer-ethiopia» = Catalog.cush ∧ serves Catalog.«treasurer-ethiopia» = Catalog.candace)
    (visit : worshipped Catalog.«treasurer-ethiopia» = Catalog.jerusalem)
    (book : reads Catalog.«treasurer-ethiopia» Catalog.isaiah) :
    road Catalog.philip (worshipped Catalog.«treasurer-ethiopia») Catalog.gaza ∧ serves Catalog.«treasurer-ethiopia» = Catalog.candace ∧ reads Catalog.«treasurer-ethiopia» Catalog.isaiah ∧ origin Catalog.«treasurer-ethiopia» ≠ Catalog.gaza := by
  rw [visit,court.1]
  exact ⟨way,court.2,book,by decide⟩

/-! Act.8.28 Act.8.29 Act.8.30 Act.8.31 | treasurer-ethiopia isaiah philip | What question leads to an invitation into the chariot?
Philip runs alongside at the Spirit’s direction, hears the official reading Isaias and asks about understanding. The traveller says he needs someone to show him and invites Philip to sit beside him. Reading aloud and asking for guidance coincide in one reader. -/
theorem guide (reads hears invites : Talmud.Person → Talmud.Person → Prop)
    (needsGuide : Talmud.Person → Prop)
    (text : reads Catalog.«treasurer-ethiopia» Catalog.isaiah)
    (voice : hears Catalog.philip Catalog.«treasurer-ethiopia»)
    (reply : needsGuide Catalog.«treasurer-ethiopia»)
    (seat : invites Catalog.«treasurer-ethiopia» Catalog.philip) :
    ∃ p, reads p Catalog.isaiah ∧ hears Catalog.philip p ∧ needsGuide p ∧ invites p Catalog.philip := by
  exact ⟨Catalog.«treasurer-ethiopia»,text,voice,reply,seat⟩

/-! Act.8.32 Act.8.33 Act.8.34 Act.8.35 Isa.53.7 Isa.53.8 | treasurer-ethiopia isaiah philip jesus | Does the question about the sheep name the prophet as its subject?
The reading describes silence before the shearer, humiliation and life taken from the earth. The question distinguishes the prophet himself from someone else. Philip begins with that passage and preaches Jesus. The person Philip preaches is distinct from the writer named by the reader. -/
theorem speaker (reader author preacher subjectOfPreaching : Talmud.Person)
    (question : reader = Catalog.«treasurer-ethiopia» ∧ author = Catalog.isaiah)
    (answer : preacher = Catalog.philip ∧ subjectOfPreaching = Catalog.jesus) :
    reader = Catalog.«treasurer-ethiopia» ∧ preacher = Catalog.philip ∧ subjectOfPreaching ≠ author := by
  rw [answer.2,question.2]
  exact ⟨question.1,answer.1,by decide⟩

/-! Act.8.36 Act.8.37 | philip treasurer-ethiopia jesus | What condition does Philip give when they see water?
The traveller points out water and asks what hinders baptism. Philip’s reply in this reading makes wholehearted belief sufficient for permission. The man confesses Jesus Christ as Son of God. To apply the conditional one must also take the confession as expressing that belief. -/
theorem request (confesses permits : Talmud.Person → Talmud.Person → Prop)
    (believes : Talmud.Person → Prop)
    (reply : ∀ p, believes p → permits Catalog.philip p)
    (profession : confesses Catalog.«treasurer-ethiopia» Catalog.jesus) :
    ((confesses Catalog.«treasurer-ethiopia» Catalog.jesus → believes Catalog.«treasurer-ethiopia») → permits Catalog.philip Catalog.«treasurer-ethiopia») := by
  grind

/-! Act.8.36 Act.8.37 Act.8.38 Act.8.39 | philip treasurer-ethiopia | How many descend into the water and which one baptizes the other?
At the water the chariot stops. Both Philip and the eunuch go down into the water and come up. The narrator assigns Philip the act of baptizing the eunuch. This yields two distinct participants in the descent and an ordered pair for the baptism. -/
theorem water (descends ascends : Talmud.Person → Prop)
    (baptizes : Talmud.Person → Talmud.Person → Prop)
    (down : descends Catalog.philip ∧ descends Catalog.«treasurer-ethiopia»)
    (rite : baptizes Catalog.philip Catalog.«treasurer-ethiopia»)
    (up : ascends Catalog.philip ∧ ascends Catalog.«treasurer-ethiopia») :
    ∃ a b, a ≠ b ∧ descends a ∧ descends b ∧ baptizes a b ∧ ascends a ∧ ascends b := by
  exact ⟨Catalog.philip,Catalog.«treasurer-ethiopia»,by decide,down.1,down.2,rite,up⟩

/-! Act.8.39 Act.8.40 | treasurer-ethiopia philip ashdod caesarea | Whose onward route names Azotus and Caesarea?
After the ascent the traveller sees Philip no more and goes on rejoicing. Philip is found in Azotus and preaches as far as Caesarea. The two paths separate. The itinerary names places on Philip’s route without assigning them to the rejoicing traveller. -/
theorem separation (rejoices : Talmud.Person → Prop)
    (together : Talmud.Person → Talmud.Person → Prop)
    (found reaches : Talmud.Person → Catalog.Entry)
    (part : ¬ together Catalog.«treasurer-ethiopia» Catalog.philip)
    (joy : rejoices Catalog.«treasurer-ethiopia»)
    (path : found Catalog.philip = Catalog.ashdod ∧ reaches Catalog.philip = Catalog.caesarea) :
    ∃ a b, rejoices a ∧ ¬ together a b ∧ found b = Catalog.ashdod ∧ reaches b = Catalog.caesarea := by
  exact ⟨Catalog.«treasurer-ethiopia»,Catalog.philip,joy,part,path⟩

end Bible.ActsGaza

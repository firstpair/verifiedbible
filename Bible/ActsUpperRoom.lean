import Bible.Catalog
import Bible.LukePlain

namespace Bible.ActsUpperRoom

/-! Act.1.1 Act.1.2 Act.1.3 Luk.1.1 Luk.1.2 Luk.1.3 Luk.1.4 | theophilus jesus | What connects the opening retrospective to the earlier dedication?
The speaker addresses Theophilus about the former account of what Jesus began to do and teach up to his being taken up. Luke addresses Theophilus as well. The forty days in Acts concern appearances after the Passion. The common addressee can be tested without assigning a name to the author from these openings alone. -/
theorem recipient (first second : Talmud.Person)
    (subject : Talmud.Person → Prop)
    (days : Talmud.Person → Nat)
    (earlier : first = Catalog.theophilus)
    (now : second = Catalog.theophilus)
    (account : subject Catalog.jesus ∧ days Catalog.jesus = 40) :
    first = second ∧ ∃ p, subject p ∧ days p = 40 := by
  exact ⟨earlier.trans now.symm,_,account⟩

/-! Act.1.4 Act.1.5 Act.1.6 Act.1.7 Act.1.8 | john jerusalem israel judea samaria | Does waiting in Jerusalem imply knowing the time for restoring the kingdom?
The instruction to wait concerns the promise contrasted with John’s water baptism. The question concerns restoration to Israel. The answer withholds knowledge of times while promising power for witness in Jerusalem, Judea, Samaria and beyond. A place to wait and a field of activity can be specified while the date remains out of reach. -/
theorem promise (water : Talmud.Person → Prop)
    (wait witness : Catalog.Entry → Prop)
    (knowTime : Talmud.Person → Prop)
    (first : water Catalog.john)
    (place : wait Catalog.jerusalem)
    (limit : ¬ knowTime Catalog.israel)
    (scope : witness Catalog.jerusalem ∧ witness Catalog.judea ∧ witness Catalog.samaria) :
    water Catalog.john ∧ witness Catalog.judea ∧ witness Catalog.samaria ∧ ¬ (wait Catalog.jerusalem ∧ witness Catalog.jerusalem → knowTime Catalog.israel) := by
  grind

/-! Act.1.9 Act.1.10 Act.1.11 Act.1.12 | jesus galilee olives-mount jerusalem | What comes between the loss of sight and the return to Jerusalem?
The cloud takes Jesus from view. Two men in white address the men of Galilee and speak of his return. The company goes back from the mount of Olives to Jerusalem. The recorded return to the city belongs to the witnesses. It does not set the time of the return just announced. -/
theorem sight (hidden : Talmud.Person → Nat)
    (address : Catalog.Entry → Nat)
    (back : Catalog.Entry → Catalog.Entry → Nat)
    (first : hidden Catalog.jesus < address Catalog.galilee)
    (second : address Catalog.galilee < back Catalog.«olives-mount» Catalog.jerusalem) :
    hidden Catalog.jesus < back Catalog.«olives-mount» Catalog.jerusalem ∧ Catalog.«olives-mount» ≠ Catalog.jerusalem := by
  exact ⟨by omega,by decide⟩

def room : List Talmud.Person :=
  [Catalog.peter,Catalog.«john-g2491h»,Catalog.james,Catalog.andrew,Catalog.«philip-g5376g»,Catalog.thomas,
   Catalog.bartholomew,Catalog.matthew,Catalog.«james-g2385h»,Catalog.«simon-g4613g»,Catalog.«judas-g2455g»]

/-! Act.1.13 Luk.6.13 Luk.6.14 Luk.6.15 Luk.6.16 | alphaeus james-g2385h judas-g2455g james-g2385j peter john-g2491h james andrew philip-g5376g thomas bartholomew matthew simon-g4613g judas | How does the upper room list compare with Luke’s list of twelve?
The order differs. James of Alpheus and Jude the brother of James each count once. The names in their family descriptions do not add two apostles. The eleven distinct entries agree in membership with the earlier list after erasing Judas Iscariot. Jude is still present. -/
theorem eleven (father brother : Talmud.Person → Talmud.Person → Prop)
    (relations : father Catalog.alphaeus Catalog.«james-g2385h» ∧ brother Catalog.«judas-g2455g» Catalog.«james-g2385j») :
    room.take 6 = [Catalog.peter,Catalog.«john-g2491h»,Catalog.james,Catalog.andrew,Catalog.«philip-g5376g»,Catalog.thomas] ∧ room.drop 6 = [Catalog.bartholomew,Catalog.matthew,Catalog.«james-g2385h»,Catalog.«simon-g4613g»,Catalog.«judas-g2455g»] ∧ room.length = 11 ∧ room.Nodup ∧ (∀ p, p ∈ room ↔ p ∈ LukePlain.chosen.erase Catalog.judas) ∧ father Catalog.alphaeus Catalog.«james-g2385h» ∧ brother Catalog.«judas-g2455g» Catalog.«james-g2385j» := by
  refine ⟨rfl,rfl,rfl,by decide,?_,relations⟩
  intro p
  change p ∈ room ↔ p ∈ [Catalog.peter,Catalog.andrew,Catalog.james,Catalog.«john-g2491h»,Catalog.«philip-g5376g»,Catalog.bartholomew,Catalog.matthew,Catalog.thomas,Catalog.«james-g2385h»,Catalog.«simon-g4613g»,Catalog.«judas-g2455g»]
  simp only [room,List.mem_cons,List.not_mem_nil]
  grind

/-! Act.1.13 Act.1.14 Act.1.15 | mary jesus peter | Why are eleven and about one hundred and twenty different counts?
The list of apostles is followed by prayer with the women, Mary the mother of Jesus and his brethren. Peter later stands among about one hundred and twenty. The apostolic list alone does not count the larger assembly. Even the named mother supplies an entry outside that list. The larger number is approximate. -/
theorem assembly (mother : Talmud.Person → Talmud.Person → Prop)
    (prays : Talmud.Person → Prop)
    (kin : mother Catalog.mary Catalog.jesus)
    (company : prays Catalog.peter ∧ prays Catalog.mary) :
    Catalog.peter ∈ room ∧ prays Catalog.peter ∧ ∃ p, mother p Catalog.jesus ∧ prays p ∧ p ∉ room := by
  exact ⟨by decide,company.1,_,kin,company.2,by decide⟩

/-! Act.1.15 Act.1.16 Act.1.17 Act.1.18 Act.1.19 | peter david judas jesus akeldama jerusalem | What prior status does Peter assign to the guide of those who arrested Jesus?
Peter invokes words spoken through David about Judas. Judas had been numbered among the apostles and shared the ministry. The field becomes known in Jerusalem as Haceldama. Later loss of a place is compatible with prior membership. The earlier list in Luke and the present list supply a concrete difference. -/
theorem part (cites guidedAgainst : Talmud.Person → Talmud.Person → Prop)
    (knownIn : Catalog.Entry → Catalog.Entry → Prop)
    (speech : cites Catalog.peter Catalog.david)
    (guide : guidedAgainst Catalog.judas Catalog.jesus)
    (report : knownIn Catalog.akeldama Catalog.jerusalem) :
    cites Catalog.peter Catalog.david ∧ knownIn Catalog.akeldama Catalog.jerusalem ∧ ∃ p, p ∈ LukePlain.chosen ∧ p ∉ room ∧ guidedAgainst p Catalog.jesus := by
  exact ⟨speech,report,Catalog.judas,by decide,by decide,guide⟩

/-! Act.1.18 Act.1.19 Act.1.20 Act.1.21 Act.1.22 Psa.68.26 Psa.108.8 | john jesus | How can one citation call for desolation and the other for a successor?
The first citation concerns a dwelling. The second concerns a ministry. The proposed successor must have accompanied the group from John’s baptism to the taking up of Jesus and become a witness. An empty dwelling and a filled office do not conflict. Any identification of the two sets of occupants would conflict with the paired reading. -/
theorem office (inhabits succeeds : Talmud.Person → Prop)
    (sinceBaptism untilDeparture : Talmud.Person → Talmud.Person → Prop)
    (emptyHouse : ∀ p, ¬ inhabits p)
    (replacement : ∃ p, succeeds p ∧ sinceBaptism p Catalog.john ∧ untilDeparture p Catalog.jesus) :
    inhabits ≠ succeeds ∧ ∃ p, sinceBaptism p Catalog.john ∧ untilDeparture p Catalog.jesus := by
  obtain ⟨p,h,t⟩ := replacement
  exact ⟨fun e => emptyHouse p (e.symm ▸ h),p,t⟩

/-! Act.1.21 Act.1.22 Act.1.23 Act.1.24 Act.1.25 Act.1.26 | matthias joseph-g2501m judas | How does the lot restore the count without including both candidates?
The two proposed witnesses are Joseph called Barsabas and surnamed Justus, and Matthias. The prayer asks which one was chosen for the ministry vacated by Judas. Adding the man named by the lot gives twelve distinct persons. Neither the other candidate nor the former holder is included. -/
theorem lot (chosen : Talmud.Person)
    (result : chosen = Catalog.matthias) :
    let restored := room ++ [chosen]
  chosen ∈ [Catalog.«joseph-g2501m»,Catalog.matthias] ∧ restored.length = 12 ∧ restored.Nodup ∧ Catalog.«joseph-g2501m» ∉ restored ∧ Catalog.judas ∉ restored := by
  rw [result]
  decide

end Bible.ActsUpperRoom

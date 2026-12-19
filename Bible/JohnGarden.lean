import Bible.Catalog

namespace Bible.JohnGarden

/-! Jhn.20.1 Jhn.20.2 Jhn.20.3 Jhn.20.11 Jhn.20.12 Jhn.20.13 | mary-magdalene peter beloved-disciple jesus | Which part of Mary’s first report is observation and which part expresses uncertainty?
Mary Magdalen sees the stone removed while it is still dark. She reports to Peter and the disciple whom Jesus loved and later repeats that she does not know where the body lies. The model separates the state of the entrance from knowledge of a location. The claim about removal of the body is her initial interpretation. -/
theorem firstReport (seesStone : Talmud.Person → Prop)
    (tells knowsWhere : Talmud.Person → Talmud.Person → Prop)
    (observed : seesStone Catalog.«mary-magdalene»)
    (report : tells Catalog.«mary-magdalene» Catalog.peter ∧ tells Catalog.«mary-magdalene» Catalog.«beloved-disciple»)
    (limit : ¬ knowsWhere Catalog.«mary-magdalene» Catalog.jesus) :
    ∃ p, seesStone p ∧ tells p Catalog.peter ∧ tells p Catalog.«beloved-disciple» ∧ ¬ knowsWhere p Catalog.jesus := by
  exact ⟨_,observed,report.1,report.2,limit⟩

/-! Jhn.20.3 Jhn.20.4 Jhn.20.5 Jhn.20.6 Jhn.20.7 Jhn.20.8 | beloved-disciple peter | Who arrives first and who enters first?
Both run. The other disciple reaches the tomb before Peter and stoops to look but stays outside. Peter enters and sees the cloths and the napkin separately. Only then does the other disciple enter. One pair of events thus reverses the order of the other. -/
theorem order (arrival enters : Talmud.Person → Nat)
    (race : arrival Catalog.«beloved-disciple» < arrival Catalog.peter)
    (door : enters Catalog.peter < enters Catalog.«beloved-disciple») :
    ¬ ∀ p q, arrival p < arrival q → enters p ≤ enters q := by
  intro h
  have := h _ _ race
  omega

/-! Jhn.20.8 Jhn.20.9 Jhn.20.10 | beloved-disciple peter | What qualification follows the other disciple’s seeing and believing?
The narrator says that the first to arrive went in, saw and believed. He immediately adds that the disciples did not yet know the scripture concerning rising, then records their departure. The two statements can coexist without specifying more precisely the object of the initial belief. -/
theorem understanding (believed knewScripture returns : Talmud.Person → Prop)
    (first : believed Catalog.«beloved-disciple»)
    (limit : ¬ knewScripture Catalog.«beloved-disciple» ∧ ¬ knewScripture Catalog.peter)
    (home : returns Catalog.peter ∧ returns Catalog.«beloved-disciple») :
    returns Catalog.peter ∧ ¬ knewScripture Catalog.peter ∧ ¬ ∀ d, returns d ∧ believed d → knewScripture d := by
  grind

/-! Jhn.20.11 Jhn.20.12 Jhn.20.13 Jhn.20.14 Jhn.20.15 Jhn.20.16 | mary-magdalene jesus | What intervenes between seeing Jesus and recognizing him?
After seeing the two angels Mary turns and sees Jesus. She takes him for the gardener and asks about the body. Jesus speaks her name and she addresses him as Master. The order of the encounter supplies a case of sight before recognition. The count of the angels concerns a different sighting. -/
theorem name (sees recognizes : Talmud.Person → Talmud.Person → Nat)
    (calls : Talmud.Person → Talmud.Person → Nat)
    (angels : Talmud.Person → Nat)
    (two : angels Catalog.«mary-magdalene» = 2)
    (first : sees Catalog.«mary-magdalene» Catalog.jesus < calls Catalog.jesus Catalog.«mary-magdalene»)
    (response : calls Catalog.jesus Catalog.«mary-magdalene» ≤ recognizes Catalog.«mary-magdalene» Catalog.jesus) :
    ∃ p, angels p = 2 ∧ sees p Catalog.jesus < recognizes p Catalog.jesus := by
  exact ⟨_,two,by omega⟩

/-! Jhn.20.16 Jhn.20.17 Jhn.20.18 Jhn.20.2 | mary-magdalene jesus | How does Mary’s later message to the disciples differ from the first?
At the tomb Mary first reported ignorance of where the body lay. After the address by name Jesus sends her to the brethren with a message about ascending. She reports seeing the Lord and repeats what he said. What she can now attest has changed during the encounter. -/
theorem secondReport (sent seenLater knewEarlier reports : Talmud.Person → Talmud.Person → Prop)
    (before : ¬ knewEarlier Catalog.«mary-magdalene» Catalog.jesus)
    (word : sent Catalog.jesus Catalog.«mary-magdalene»)
    (afterward : seenLater Catalog.«mary-magdalene» Catalog.jesus ∧ reports Catalog.«mary-magdalene» Catalog.jesus) :
    ∃ p q, sent p q ∧ seenLater q p ∧ reports q p ∧ ¬ knewEarlier q p := by
  exact ⟨_,_,word,afterward.1,afterward.2,before⟩

/-! Jhn.20.19 Jhn.20.20 Jhn.20.21 Jhn.20.22 Jhn.20.23 | judah jesus | How are the two directions concerning sins related to the commission?
The doors are shut for fear of the Jews. Jesus shows his hands and side, repeats the greeting of peace, sends the disciples and breathes on them. Forgiving and retaining each have a stated consequence. If the consequences are incompatible in a single case, so are the two acts in that case. The exclusivity premise is made explicit. -/
theorem commission (fear sends : Talmud.Person → Prop)
    (forgive retain forgiven retained : Prop)
    (scene : fear Catalog.judah ∧ sends Catalog.jesus)
    (one : forgive → forgiven)
    (other : retain → retained)
    (exclusive : ¬ (forgiven ∧ retained)) :
    fear Catalog.judah ∧ sends Catalog.jesus ∧ ¬ (forgive ∧ retain) := by
  grind

/-! Jhn.20.24 Jhn.20.25 Jhn.20.26 Jhn.20.27 Jhn.20.28 Jhn.20.29 | thomas jesus | Does the reply to Thomas record every action invited in the preceding sentence?
Thomas was absent on the first visit. Eight days later he is present and invited to inspect the hands and side. After his confession the reply explicitly connects seeing with belief. The invitation itself cannot prove that he touched. The blessing also describes a class whose belief is independent of sight. -/
theorem thomas (absent sees believes invited : Talmud.Person → Talmud.Person → Prop)
    (first : absent Catalog.thomas Catalog.jesus)
    (offer : invited Catalog.jesus Catalog.thomas)
    (response : sees Catalog.thomas Catalog.jesus ∧ believes Catalog.thomas Catalog.jesus) :
    ∃ p, absent p Catalog.jesus ∧ invited Catalog.jesus p ∧ sees p Catalog.jesus ∧ believes p Catalog.jesus := by
  exact ⟨_,first,offer,response⟩

/-! Jhn.20.30 Jhn.20.31 | jesus | What limit does the author put on the record of signs?
Many signs before the disciples are expressly left unwritten. The selected signs are given a purpose concerning belief and life. One omitted sign suffices to exclude an exhaustive account. The author’s aim is expressed independently of how many readers achieve it. -/
theorem selection (did : Talmud.Person → Nat → Prop)
    (written : Nat → Prop)
    (aim : Talmud.Person → Prop)
    (others : ∃ s, did Catalog.jesus s ∧ ¬ written s)
    (purpose : aim Catalog.jesus) :
    aim Catalog.jesus ∧ ¬ ∀ s, did Catalog.jesus s → written s := by
  grind

end Bible.JohnGarden

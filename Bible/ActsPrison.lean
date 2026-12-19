import Bible.Catalog

namespace Bible.ActsPrison

/-! Act.5.1 Act.5.2 Act.5.3 Act.5.4 | peter ananias-g0367g sapphira | How does Peter distinguish control over the sale from deception about its proceeds?
Ananias sells with Saphira’s knowledge and keeps back part. Peter says the land was his and the price remained in his power. The issue of lying arises when the amount presented is treated as the whole. If part of a price is retained, the smaller sum cannot truthfully be described as the whole price even by its owner. -/
theorem price (asks knows : Talmud.Person → Talmud.Person → Prop)
    (owns : Talmud.Person → Prop)
    (price brought held : Nat)
    (meeting : asks Catalog.peter Catalog.«ananias-g0367g» ∧ knows Catalog.sapphira Catalog.«ananias-g0367g»)
    (power : owns Catalog.«ananias-g0367g»)
    (division : price = brought + held)
    (part : 0 < held) :
    asks Catalog.peter Catalog.«ananias-g0367g» ∧ knows Catalog.sapphira Catalog.«ananias-g0367g» ∧ owns Catalog.«ananias-g0367g» ∧ brought < price := by
  exact ⟨meeting.1,meeting.2,power,by omega⟩

/-! Act.5.2 Act.5.5 Act.5.6 Act.5.7 Act.5.8 Act.5.9 Act.5.10 Act.5.11 | sapphira ananias-g0367g peter | What could Saphira know before she was told what had happened to her husband?
Ananias falls and is buried. Saphira arrives about three hours later unaware of that outcome. She confirms the reported price when Peter questions her. Her earlier knowledge of the arrangement and her later ignorance of his death have different objects. The young men then return. -/
theorem threeHours (knewSale knewDeath questionedBy : Talmud.Person → Talmud.Person → Prop)
    (before : knewSale Catalog.sapphira Catalog.«ananias-g0367g»)
    (later : ¬ knewDeath Catalog.sapphira Catalog.«ananias-g0367g»)
    (question : questionedBy Catalog.sapphira Catalog.peter) :
    ∃ p q, questionedBy p Catalog.peter ∧ knewSale p q ∧ ¬ knewDeath p q := by
  exact ⟨_,_,question,before,later⟩

/-! Act.5.12 Act.5.13 Act.5.14 Act.5.15 Act.5.16 | solomon-s-portico jerusalem peter | How can reluctance to join the group coexist with an increase of believers?
The apostles gather at Solomon’s porch. The account distinguishes the rest, the people who esteem them and an increasing number who believe. The sick are brought into the streets in hope of Peter’s shadow, and people come from around Jerusalem. The two quantifiers require attention to their different domains. -/
theorem porch (gather visitors : Catalog.Entry → Prop)
    (shadow : Talmud.Person → Prop)
    (rest joins : Nat → Prop)
    (scene : gather Catalog.«solomon-s-portico» ∧ visitors Catalog.jerusalem ∧ shadow Catalog.peter)
    (reluctance : ∀ i, rest i → ¬ joins i)
    (addition : ∃ i, joins i) :
    gather Catalog.«solomon-s-portico» ∧ visitors Catalog.jerusalem ∧ shadow Catalog.peter ∧ ∃ i, joins i ∧ ¬ rest i := by
  obtain ⟨i,h⟩ := addition
  exact ⟨scene.1,scene.2.1,scene.2.2,i,h,fun r => reluctance i r h⟩

/-! Act.5.17 Act.5.18 Act.5.19 Act.5.20 Act.5.21 Act.5.22 Act.5.23 | sadducee israel | Why does the report from the prison undermine an ordinary test for custody?
The party of the Sadducees has the apostles detained. The doors open by night. At dawn the apostles teach while the council of Israel sends for them. The officers find a secured prison and guards at the doors but nobody inside. The two visible safeguards cannot guarantee that the prisoners are present. -/
theorem guard (detains : Catalog.Entry → Prop)
    (assembly : Talmud.Person → Prop)
    (shut guarded inside : Prop)
    (cause : detains Catalog.sadducee)
    (morning : assembly Catalog.israel)
    (inspection : shut ∧ guarded ∧ ¬ inside) :
    detains Catalog.sadducee ∧ assembly Catalog.israel ∧ ¬ (shut ∧ guarded → inside) := by
  grind

/-! Act.5.24 Act.5.25 Act.5.26 Act.5.27 Act.5.28 Act.5.29 | jerusalem peter | What does the council’s own complaint concede about the earlier ban?
A report places the prisoners teaching in the temple. Officers bring them back without violence. The council complains that Jerusalem has been filled with the teaching despite its prohibition. Peter appeals to obedience to God. On the council’s description its order was issued but failed to stop dissemination. -/
theorem returnToTemple (filled : Catalog.Entry → Prop)
    (answers : Talmud.Person → Prop)
    (ban : Prop)
    (complaint : ban ∧ filled Catalog.jerusalem)
    (reply : answers Catalog.peter) :
    answers Catalog.peter ∧ ¬ (ban → ¬ filled Catalog.jerusalem) := by
  grind

/-! Act.5.29 Act.5.30 Act.5.31 Act.5.32 Act.5.33 | peter jesus israel | What is the object of the testimony that provokes the council’s anger?
Peter and the apostles speak of Jesus raised and exalted and of repentance and forgiveness for Israel. They name themselves and the Holy Ghost as witnesses. The hostile reception is distinct from the content of the testimony. The speech and anger together rule out an assumption that testimony of this sort must persuade all its hearers. -/
theorem testimony (speaksOf : Talmud.Person → Talmud.Person → Prop)
    (offeredTo : Talmud.Person → Prop)
    (angry unanimousAssent : Prop)
    (word : speaksOf Catalog.peter Catalog.jesus ∧ offeredTo Catalog.israel)
    (reaction : angry ∧ ¬ unanimousAssent) :
    offeredTo Catalog.israel ∧ angry ∧ ¬ (speaksOf Catalog.peter Catalog.jesus → unanimousAssent) := by
  grind

/-! Act.5.34 Act.5.35 Act.5.36 Act.5.37 | gamaliel-g1059 pharisee israel theudas judas-g2455k galilee | What do the two examples in Gamaliel’s advice have in common?
Gamaliel, a Pharisee, addresses the men of Israel. He recounts the dispersal of the followers of Theodas and later of Judas of Galilee. The estimate of four hundred belongs to the first. Only the dispersal is shared in this comparison. It does not fix the number in the second movement. -/
theorem examples (member : Talmud.Person → Catalog.Entry → Prop)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (fromPlace : Talmud.Person → Catalog.Entry)
    (followersScattered : Talmud.Person → Prop)
    (setting : member Catalog.«gamaliel-g1059» Catalog.pharisee ∧ addresses Catalog.«gamaliel-g1059» Catalog.israel)
    (first : followersScattered Catalog.theudas)
    (later : fromPlace Catalog.«judas-g2455k» = Catalog.galilee ∧ followersScattered Catalog.«judas-g2455k») :
    member Catalog.«gamaliel-g1059» Catalog.pharisee ∧ addresses Catalog.«gamaliel-g1059» Catalog.israel ∧ ∃ p q, followersScattered p ∧ followersScattered q ∧ fromPlace q = Catalog.galilee ∧ p ≠ q := by
  exact ⟨setting.1,setting.2,_,_,first,later.2,later.1,by decide⟩

/-! Act.5.35 Act.5.36 Act.5.37 Act.5.38 Act.5.39 |  | What follows from Gamaliel’s alternatives without deciding the origin of the work?
If human the work will fail. If divine the council cannot overthrow it. Under the additional premise that these alternatives are exhaustive, a lasting work that the council can overthrow is excluded. His counsel to refrain does not require him to decide which source applies. -/
theorem advice (human divine fails canOverthrow : Prop)
    (alternatives : human ∨ divine)
    (first : human → fails)
    (second : divine → ¬ canOverthrow) : ¬ (¬ fails ∧ canOverthrow) := by
  grind

/-! Act.5.39 Act.5.40 Act.5.41 Act.5.42 | jesus | Does consent to the advice end the restrictions on teaching?
The apostles are beaten, ordered again to avoid speaking in the name of Jesus and released. They rejoice at bearing reproach and continue daily at the temple and in houses. Release therefore coexists with renewed prohibition and the prohibition with continued teaching in two settings. -/
theorem daily (forbid temple houses : Talmud.Person → Prop)
    (released : Prop)
    (order : released ∧ forbid Catalog.jesus)
    (conduct : temple Catalog.jesus ∧ houses Catalog.jesus) :
    released ∧ ¬ ∀ p, forbid p → ¬ temple p ∨ ¬ houses p := by
  grind

end Bible.ActsPrison

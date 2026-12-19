import Bible.Catalog

namespace Bible.LukeTemple

/-! Luk.2.1 Luk.2.2 Luk.2.3 | augustus quirinius syria | How does the account distinguish the authority for enrolment, the local governor and the destination of each person?
The decree is attributed to Augustus. The description of the enrolment identifies Cyrinus with Syria. The general direction concerns each person’s own city. The destination therefore depends on the individual. These roles alone give no absolute date for the decree. -/
theorem enrolment (decrees : Talmud.Person → Prop)
    (governs : Talmud.Person → Catalog.Entry → Prop)
    (own goes : Talmud.Person → Catalog.Entry)
    (word : decrees Catalog.augustus)
    (province : governs Catalog.quirinius Catalog.syria)
    (travel : ∀ p, goes p = own p) :
    decrees Catalog.augustus ∧ governs Catalog.quirinius Catalog.syria ∧ ∀ p q, own p ≠ own q → goes p ≠ goes q := by
  grind

/-! Luk.2.3 Luk.2.4 Luk.2.5 | joseph-g2501g nazareth galilee david bethlehem judea mary | Why can Joseph leave his city to be enrolled in his own city?
Mary accompanies Joseph from Nazareth in Galilee to Bethlehem in Judea. The explanation invokes descent from David. Distinguishing residence from the city assigned by family allows both descriptions of the journey. Under the stated rule the destination is the city of David. -/
theorem cities (resides ancestorCity destination : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (accompanies : Talmud.Person → Talmud.Person → Prop)
    (fromTown : resides Catalog.«joseph-g2501g» = Catalog.nazareth ∧ region Catalog.nazareth = Catalog.galilee)
    (family : destination Catalog.«joseph-g2501g» = ancestorCity Catalog.david)
    (toTown : ancestorCity Catalog.david = Catalog.bethlehem ∧ region Catalog.bethlehem = Catalog.judea)
    (pair : accompanies Catalog.mary Catalog.«joseph-g2501g») :
    ∃ p, accompanies Catalog.mary p ∧ region (resides p) = Catalog.galilee ∧ destination p = Catalog.bethlehem ∧ region (destination p) = Catalog.judea ∧ resides p ≠ destination p := by
  refine ⟨_,pair,?_⟩
  rw [fromTown.1,fromTown.2,family,toTown.1,toTown.2]
  decide

/-! Luk.2.6 Luk.2.7 Luk.2.8 Luk.2.9 Luk.2.10 Luk.2.11 Luk.2.12 | jesus shepherds-bethlehem david | Which two features would enable the shepherds to test the sign?
Mary wraps her firstborn and lays him in a manger because the inn has no room. The shepherds on night watch are told the city of David and a sign with both features. A child meeting only the first description would fail the conjunctive test. -/
theorem manger (wrapped manger : Talmud.Person → Prop)
    (hearsOfCityOf : Catalog.Entry → Talmud.Person → Prop)
    (birth : wrapped Catalog.jesus ∧ manger Catalog.jesus)
    (night : hearsOfCityOf Catalog.«shepherds-bethlehem» Catalog.david) :
    let sign := fun p => wrapped p ∧ manger p
  hearsOfCityOf Catalog.«shepherds-bethlehem» Catalog.david ∧ sign Catalog.jesus ∧ ∀ p, wrapped p → ¬ sign p → ¬ manger p := by
  exact ⟨night,birth,fun p w n m => n ⟨w,m⟩⟩

/-! Luk.2.13 Luk.2.14 Luk.2.15 Luk.2.16 Luk.2.17 Luk.2.18 | shepherds-bethlehem mary joseph-g2501g bethlehem | How does the visit test the announcement after the angels leave?
The heavenly multitude praises God. The shepherds then resolve to go to Bethlehem and see what they have heard. They find Mary, Joseph and the infant in the manger. The public report follows that observation. Their journey connects the announcement with the testimony of those who saw. -/
theorem visit (visits : Catalog.Entry → Catalog.Entry → Nat)
    (finds : Catalog.Entry → Talmud.Person → Nat)
    (tells : Catalog.Entry → Nat)
    (meeting : finds Catalog.«shepherds-bethlehem» Catalog.mary = finds Catalog.«shepherds-bethlehem» Catalog.«joseph-g2501g»)
    (order : visits Catalog.«shepherds-bethlehem» Catalog.bethlehem ≤ finds Catalog.«shepherds-bethlehem» Catalog.mary ∧ finds Catalog.«shepherds-bethlehem» Catalog.«joseph-g2501g» < tells Catalog.«shepherds-bethlehem») :
    ∃ group, visits group Catalog.bethlehem < tells group ∧ finds group Catalog.mary < tells group := by
  exact ⟨Catalog.«shepherds-bethlehem»,by omega,by omega⟩

/-! Luk.2.17 Luk.2.18 Luk.2.19 Luk.2.20 Luk.2.51 | mary shepherds-bethlehem | Which response to the first report recurs after the visit at age twelve?
The hearers wonder, the shepherds return praising and Mary keeps the words. The return to Nazareth later reports her keeping the words again. Two distinct occasions can share the same hearer and response even though the surrounding witnesses differ. -/
theorem memory (keeps : Talmud.Person → Nat → Prop)
    (returnsPraising : Catalog.Entry → Prop)
    (early late : Nat)
    (ordered : early < late)
    (first : keeps Catalog.mary early)
    (again : keeps Catalog.mary late)
    (field : returnsPraising Catalog.«shepherds-bethlehem») :
    returnsPraising Catalog.«shepherds-bethlehem» ∧ ∃ i j, i ≠ j ∧ keeps Catalog.mary i ∧ keeps Catalog.mary j := by
  exact ⟨field,_,_,Nat.ne_of_lt ordered,first,again⟩

/-! Luk.2.21 Luk.2.22 Luk.2.23 Luk.2.24 Luk.1.31 Lev.12.3 Lev.12.6 Lev.12.8 | jesus jerusalem moses | What is fixed at the naming and what choices remain for the later offering?
The name Jesus is given as previously announced. The visit to Jerusalem follows the days of purification according to Moses. The two birds may be a pair of turtledoves or two young pigeons. Either choice fixes the number at two. It does not tell us which species was offered. -/
theorem offering (named : Talmud.Person → Prop)
    (underLaw : Catalog.Entry → Talmud.Person → Prop)
    (turtles pigeons : Nat)
    (word : named Catalog.jesus)
    (visit : underLaw Catalog.jerusalem Catalog.moses)
    (birds : (turtles = 2 ∧ pigeons = 0) ∨ (turtles = 0 ∧ pigeons = 2)) :
    named Catalog.jesus ∧ underLaw Catalog.jerusalem Catalog.moses ∧ turtles + pigeons = 2 ∧ turtles ≠ pigeons := by
  exact ⟨word,visit,by omega,by omega⟩

/-! Luk.2.25 Luk.2.26 Luk.2.27 Luk.2.28 Luk.2.29 Luk.2.30 Luk.2.31 Luk.2.32 | simeon-g4826g jerusalem israel jesus gentile | What makes Simeon’s request for dismissal consistent with the promise?
Simeon in Jerusalem waits for the consolation of Israel. The promise rules out dying before seeing the Christ. Holding Jesus, he speaks of what his eyes have seen and of light for the Gentiles. After the sight the stated temporal obstacle to dismissal is gone. No date of death is supplied. -/
theorem eyes (city : Talmud.Person → Catalog.Entry)
    (waits : Talmud.Person → Talmud.Person → Prop)
    (light : Talmud.Person → Catalog.Entry → Prop)
    (sees : Talmud.Person → Talmud.Person → Nat)
    (now : Nat)
    (place : city Catalog.«simeon-g4826g» = Catalog.jerusalem)
    (hope : waits Catalog.«simeon-g4826g» Catalog.israel)
    (sight : sees Catalog.«simeon-g4826g» Catalog.jesus ≤ now)
    (word : light Catalog.jesus Catalog.gentile) :
    city Catalog.«simeon-g4826g» = Catalog.jerusalem ∧ waits Catalog.«simeon-g4826g» Catalog.israel ∧ light Catalog.jesus Catalog.gentile ∧ ∃ a b, now ≤ a ∧ a < b ∧ sees Catalog.«simeon-g4826g» Catalog.jesus ≤ a := by
  exact ⟨place,hope,word,now,now+1,Nat.le_refl _,by omega,sight⟩

/-! Luk.2.33 Luk.2.34 Luk.2.35 | simeon-g4826g joseph-g2501g mary israel | To whom does Simeon turn after blessing the parents?
Joseph and Mary wonder at the words. Simeon blesses them, then addresses Mary about falling and rising in Israel, a sign opposed and a sword through her own soul. A pair of recipients for the blessing can contain the particular addressee of the warning. -/
theorem sword (blesses warns : Talmud.Person → Talmud.Person → Prop)
    (aboutPeople : Talmud.Person → Talmud.Person → Prop)
    (pair : blesses Catalog.«simeon-g4826g» Catalog.«joseph-g2501g» ∧ blesses Catalog.«simeon-g4826g» Catalog.mary)
    (sword : warns Catalog.«simeon-g4826g» Catalog.mary)
    (sign : aboutPeople Catalog.«simeon-g4826g» Catalog.israel) :
    aboutPeople Catalog.«simeon-g4826g» Catalog.israel ∧ ∃ p ∈ [Catalog.«joseph-g2501g»,Catalog.mary], blesses Catalog.«simeon-g4826g» p ∧ warns Catalog.«simeon-g4826g» p := by
  exact ⟨sign,Catalog.mary,by simp,pair.2,sword⟩

/-! Luk.2.36 Luk.2.37 Luk.2.38 | anna phanuel tribe-asher asher | Does Anna’s tribal identification supply the same information as the name of her father?
Anna is the daughter of Phanuel and belongs to the tribe of Aser. Aser names the ancestor of the tribe. Keeping both fields allows a search by the tribal name while the immediate relationship points to Phanuel. She speaks about the child to people awaiting redemption. -/
theorem anna (father : Talmud.Person → Talmud.Person)
    (tribe : Talmud.Person → Catalog.Entry)
    (namedFor : Catalog.Entry → Talmud.Person)
    (names : father Catalog.anna = Catalog.phanuel ∧ tribe Catalog.anna = Catalog.«tribe-asher»)
    (ancestor : namedFor Catalog.«tribe-asher» = Catalog.asher) :
    namedFor (tribe Catalog.anna) = Catalog.asher ∧ father Catalog.anna ≠ namedFor (tribe Catalog.anna) := by
  rw [names.1,names.2,ancestor]
  decide

/-! Luk.2.36 Luk.2.37 Luk.2.38 | anna israel jerusalem | What are Anna’s hearers awaiting in the five reader editions?
The English, Latin and Italian texts speak of Israel. Russian and Greek name Jerusalem in their description of those awaiting redemption. The two groups of readings share the scene of Anna speaking. The count records the wording and does not require two disjoint audiences. -/
theorem redemption (speaker : Talmud.Person → Prop)
    (prophet : speaker Catalog.anna) :
    let peoples := [("Israel",Catalog.israel),("Israël",Catalog.israel),("Israele",Catalog.israel)]
  let city := [("Иерусалиме",Catalog.jerusalem),("ιερουσαλημ",Catalog.jerusalem)]
  speaker Catalog.anna ∧ peoples.length + city.length = 5 ∧ (peoples.map Prod.snd).eraseDups = [Catalog.israel] ∧
  (city.map Prod.snd).eraseDups = [Catalog.jerusalem] := by
  exact ⟨prophet,rfl,by decide,by decide⟩

/-! Luk.2.39 Luk.2.40 Luk.2.41 Luk.2.42 Luk.2.43 | nazareth galilee mary joseph-g2501g jesus jerusalem | Which two returns from Jerusalem should be distinguished?
The first return takes the family to Nazareth in Galilee after fulfilling the law. A later annual visit at age twelve ends with Joseph and Mary starting back while Jesus stays in Jerusalem. A return by the parents therefore need not mean an immediate return by the child. -/
theorem journeys (region : Catalog.Entry → Catalog.Entry)
    (stays : Talmud.Person → Catalog.Entry → Prop)
    (leaving : Talmud.Person → Prop)
    (home : region Catalog.nazareth = Catalog.galilee)
    (parents : leaving Catalog.mary ∧ leaving Catalog.«joseph-g2501g»)
    (child : stays Catalog.jesus Catalog.jerusalem)
    (apart : ∀ p, stays p Catalog.jerusalem → ¬ leaving p) :
    region Catalog.nazareth = Catalog.galilee ∧ leaving Catalog.mary ∧ leaving Catalog.«joseph-g2501g» ∧ ¬ leaving Catalog.jesus := by
  grind

/-! Luk.2.43 Luk.2.44 Luk.2.45 Luk.2.46 Luk.2.47 | jesus jerusalem | What went wrong with counting the travelling company as evidence of Jesus’ presence?
The parents suppose he is in the company. After a day’s journey they search among acquaintances and return to Jerusalem. The child is found among teachers after three days. The absence of the child from the travelling party defeats the initial assumption even before the discovery identifies the meeting place. -/
theorem search (suppose withGroup : Talmud.Person → Prop)
    (find : Talmud.Person → Catalog.Entry → Prop)
    (assumption : suppose Catalog.jesus)
    (absence : ¬ withGroup Catalog.jesus)
    (place : find Catalog.jesus Catalog.jerusalem) :
    find Catalog.jesus Catalog.jerusalem ∧ ¬ (∀ p, suppose p → withGroup p) := by
  grind

/-! Luk.2.47 Luk.2.48 Luk.2.49 Luk.2.50 Luk.2.51 Luk.2.52 | jesus mary nazareth | Can the astonishment of the hearers and the parents’ lack of understanding both hold?
The teachers hear answers. Mary speaks of the search and hears a question about the Father’s business. The parents do not understand this saying. Jesus returns to Nazareth and Mary keeps the words. Remembering a saying is thus compatible with not understanding it when heard. -/
theorem answers (asks : Talmud.Person → Talmud.Person → Prop)
    (keeps understands : Talmud.Person → Prop)
    (goes : Talmud.Person → Catalog.Entry → Prop)
    (reply : asks Catalog.jesus Catalog.mary)
    (memory : keeps Catalog.mary ∧ ¬ understands Catalog.mary)
    (home : goes Catalog.jesus Catalog.nazareth) :
    goes Catalog.jesus Catalog.nazareth ∧ ¬ (∀ p, asks Catalog.jesus p → keeps p → understands p) := by
  grind

end Bible.LukeTemple

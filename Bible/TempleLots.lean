import Bible.Catalog
import Bible.OneChroniclesCourses

namespace Bible.TempleLots

open OneChroniclesCourses

/-! 1Ch.24.7 1Ch.24.8 1Ch.24.9 1Ch.24.10 1Ch.24.11 1Ch.24.12 1Ch.24.13 1Ch.24.14 1Ch.24.15 1Ch.24.16 1Ch.24.17 1Ch.24.18 1Ch.24.19 Luk.1.5 Luk.1.8 Luk.1.9 Luk.1.23 Neh.12.4 | israel aaron jehoiarib jedaiah-h3048h harim seorim malchijah-h4441i mijamin-h4326g hakkoz-h6976h abijah-h0029l jeshua-h3442g shecaniah-h7935h eliashib-h0475h jakim huppah jeshebeab bilgah-h1083g immer hezir happizzez pethahiah jehezkel jachin-h3199j gamul delaiah-h1806h maaziah-h4590g zechariah elizabeth abijah-h0029m | Where does Zachary’s course occur in the older register?
Luke gives Abia as the course of Zachary and Aaron as the line of Elizabeth. Under the concordance identification the course is eighth among twenty-four. The distinct Abia with the returnees is absent from that list. The ordinal alone supplies no calendar date. -/
theorem eighth (lots : Talmud.Person → Talmud.Person → List Talmud.Person)
    (roll : lots Catalog.israel Catalog.aaron = [Catalog.jehoiarib,Catalog.«jedaiah-h3048h»,Catalog.harim,Catalog.seorim,
       Catalog.«malchijah-h4441i»,Catalog.«mijamin-h4326g»,Catalog.«hakkoz-h6976h»,
       Catalog.«abijah-h0029l»,Catalog.«jeshua-h3442g»,Catalog.«shecaniah-h7935h»,
       Catalog.«eliashib-h0475h»,Catalog.jakim,Catalog.huppah,Catalog.jeshebeab,
       Catalog.«bilgah-h1083g»,Catalog.immer,Catalog.hezir,Catalog.happizzez,Catalog.pethahiah,
       Catalog.jehezkel,Catalog.«jachin-h3199j»,Catalog.gamul,Catalog.«delaiah-h1806h»,
       Catalog.«maaziah-h4590g»])
    (course family : Talmud.Person → Talmud.Person)
    (priest : course Catalog.zechariah = Catalog.«abijah-h0029l»)
    (wife : family Catalog.elizabeth = Catalog.aaron) :
    let order := lots Catalog.israel (family Catalog.elizabeth)
    order.length = 24 ∧ (priestlyLots.zip order)[7]? = some ("Abia",course Catalog.zechariah) ∧
    order.idxOf (course Catalog.zechariah) + 1 = 8 ∧ Catalog.«abijah-h0029m» ∉ order := by
  have h := courses lots roll
  dsimp only at h ⊢
  rw [wife,priest]
  refine ⟨h.1,h.2.2.2.2.2.1,?_⟩
  rw [roll]
  decide

/-! 1Ch.25.1 1Ch.25.2 1Ch.25.3 1Ch.25.4 1Ch.25.5 1Ch.25.6 1Ch.25.9 1Ch.25.10 1Ch.25.11 1Ch.25.12 1Ch.25.13 1Ch.25.14 1Ch.25.15 1Ch.25.16 1Ch.25.17 1Ch.25.18 1Ch.25.19 1Ch.25.20 1Ch.25.21 1Ch.25.22 1Ch.25.23 1Ch.25.24 1Ch.25.25 1Ch.25.26 1Ch.25.27 1Ch.25.28 1Ch.25.29 1Ch.25.30 1Ch.25.31 | asaph zaccur joseph-h3130i nethaniah-h5418h asharelah jeduthun gedaliah-h1436i zeri jeshaiah hashabiah-h2811i mattithiah heman bukkiah mattaniah-h4983h uzziel-h5816j shebuel-h7619h jerimoth-h3406l hananiah-h2608p hanani-h2607h eliathah giddalti romamti-ezer joshbekashah mallothi hothir mahazioth shimei-musician | Who appears among the lots without being named in the three opening lists?
The three lists name twenty-three people. Matching the spelling pairs Sori and Isari, Asarela and Isreela, and Oziel and Azareel leaves Semeias alone at the tenth lot. The count does not state his father. -/
theorem tenth (under : Talmud.Person → List Talmud.Person)
    (order : List Talmud.Person)
    (a : under Catalog.asaph = [Catalog.zaccur,Catalog.«joseph-h3130i»,Catalog.«nethaniah-h5418h»,Catalog.asharelah])
    (b : under Catalog.jeduthun = [Catalog.«gedaliah-h1436i»,Catalog.zeri,Catalog.jeshaiah,Catalog.«hashabiah-h2811i»,
       Catalog.mattithiah])
    (c : under Catalog.heman = [Catalog.bukkiah,Catalog.«mattaniah-h4983h»,Catalog.«uzziel-h5816j»,Catalog.«shebuel-h7619h»,
       Catalog.«jerimoth-h3406l»,Catalog.«hananiah-h2608p»,Catalog.«hanani-h2607h»,Catalog.eliathah,
       Catalog.giddalti,Catalog.«romamti-ezer»,Catalog.joshbekashah,Catalog.mallothi,
       Catalog.hothir,Catalog.mahazioth])
    (d : order = [Catalog.«joseph-h3130i»,Catalog.«gedaliah-h1436i»,Catalog.zaccur,Catalog.zeri,
       Catalog.«nethaniah-h5418h»,Catalog.bukkiah,Catalog.asharelah,Catalog.jeshaiah,
       Catalog.«mattaniah-h4983h»,Catalog.«shimei-musician»,Catalog.«uzziel-h5816j»,
       Catalog.«hashabiah-h2811i»,Catalog.«shebuel-h7619h»,Catalog.mattithiah,
       Catalog.«jerimoth-h3406l»,Catalog.«hananiah-h2608p»,Catalog.joshbekashah,
       Catalog.«hanani-h2607h»,Catalog.mallothi,Catalog.eliathah,Catalog.hothir,
       Catalog.giddalti,Catalog.mahazioth,Catalog.«romamti-ezer»]) :
    let named := under Catalog.asaph ++ under Catalog.jeduthun ++ under Catalog.heman
    named.length = 23 ∧ order.length = 24 ∧ named.Nodup ∧ order.Nodup ∧
    named.filter (· ∉ order) = [] ∧ order.filter (· ∉ named) = [Catalog.«shimei-musician»] ∧
    order[9]? = some Catalog.«shimei-musician» := by
  rw [a,b,c,d]
  decide

/-! 1Ch.25.1 1Ch.25.2 1Ch.25.3 1Ch.25.4 1Ch.25.5 1Ch.25.6 1Ch.25.9 1Ch.25.10 1Ch.25.11 1Ch.25.12 1Ch.25.13 1Ch.25.14 1Ch.25.15 1Ch.25.16 1Ch.25.17 1Ch.25.18 1Ch.25.19 1Ch.25.20 1Ch.25.21 1Ch.25.22 1Ch.25.23 1Ch.25.24 1Ch.25.25 1Ch.25.26 1Ch.25.27 1Ch.25.28 1Ch.25.29 1Ch.25.30 1Ch.25.31 | shimei-musician gedaliah-h1436i zeri jeshaiah hashabiah-h2811i mattithiah | When would the tenth lot complete Idithun’s count?
Only under the additional premise that one of the twenty-four completes the five names and that all three rosters together exhaust the lots does the extra name have to be Semeias. The inference depends on those roster assumptions. -/
theorem sixth (named order : List Talmud.Person)
    (remaining : Talmud.Person)
    (gap : order.filter (· ∉ named) = [Catalog.«shimei-musician»])
    (allNamed : ∀ p ∈ order, p ∈ named ∨ p = remaining)
    (five : List Talmud.Person)
    (line : five = [Catalog.«gedaliah-h1436i»,Catalog.zeri,Catalog.jeshaiah,Catalog.«hashabiah-h2811i»,
       Catalog.mattithiah]) :
    remaining = Catalog.«shimei-musician» ∧ (five ++ [remaining]).length = 6 ∧ (five ++ [remaining]).Nodup := by
  have h : Catalog.«shimei-musician» ∈ order.filter (· ∉ named) := by rw [gap]; exact List.mem_cons_self
  simp only [List.mem_filter,decide_eq_true_eq] at h
  have e := ((allNamed _ h.1).resolve_left h.2).symm
  rw [e,line]
  decide

/-! 1Ch.23.3 1Ch.23.4 1Ch.23.5 1Ch.23.24 1Ch.23.25 1Ch.23.26 1Ch.23.27 1Ch.25.7 1Ch.25.8 1Ch.27.1 1Ch.27.2 1Ch.27.3 1Ch.27.4 1Ch.27.5 1Ch.27.6 1Ch.27.7 1Ch.27.8 1Ch.27.9 1Ch.27.10 1Ch.27.11 1Ch.27.12 1Ch.27.13 1Ch.27.14 1Ch.27.15 |  | How do the two rosters relate to the Levite service totals?
Each army company has as many places as the Levitical house service total. The sum of a year of companies is one thousand times the number of trained singers. These equalities compare numbers in separate registers without identifying their members. -/
theorem rotations (trained : Nat)
    (report : trained = 288) :
    companies.length = 12 ∧ companies = List.replicate 12 (levites.head?.map Prod.snd).get! ∧
    companies.sum = 1000*trained ∧ trained < 4000 ∧ (levites.map Prod.snd).sum = 38000 := by
  rw [report]
  decide

end Bible.TempleLots

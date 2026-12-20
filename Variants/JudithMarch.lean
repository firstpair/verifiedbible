import Bible.Catalog

/-! The boundaries in the summons, the king’s threat and the report
of fear along the coast are three different lists. -/
namespace Bible.Variants.JudithMarch
open Catalog

-- ru.Jdt.1.7 ru.Jdt.1.8 | The summons extends from Persia to the communities of Carmel and Gilead.
theorem summons (sends : Talmud.Person → Catalog.Entry → Prop)
    (message : ∀ p ∈ [persia,cilicia,damascus,carmelus,gilead],
      sends «nabuchodonosor-judith» p) :
    ∃ king, sends king persia ∧ sends king gilead ∧ sends king carmelus := by
  exact ⟨«nabuchodonosor-judith»,message _ (by decide),message _ (by decide),
    message _ (by decide)⟩

-- ru.Jdt.1.9 ru.Jdt.1.10 | The list passes the river of Egypt, Rameses and Goshen before Tanis and Memphis.
theorem egyptianPlaces :
    let route := [jordan,jerusalem,egypt,rameses,goshen,zoan,memphis,cush]
    (route.drop 2).take 5 = [egypt,rameses,goshen,zoan,memphis] ∧
      route.idxOf goshen < route.idxOf memphis ∧ route.Nodup := by
  decide

-- ru.Jdt.1.12 | The king threatens Moab, Ammon, Judah and Egypt as well as the northern districts.
theorem oath (threatens : Talmud.Person → Catalog.Entry → Prop)
    (territory : Talmud.Person → Catalog.Entry)
    (list : ∀ p ∈ [cilicia,damascus,syria,moab,ammon,territory judah,egypt],
      threatens «nabuchodonosor-judith» p) :
    ∃ king, threatens king syria ∧ threatens king moab ∧ threatens king ammon ∧
      threatens king (territory judah) ∧ threatens king egypt := by
  refine ⟨«nabuchodonosor-judith»,list _ ?_,list _ ?_,list _ ?_,list _ ?_,list _ ?_⟩ <;> simp

-- ru.Jdt.2.19 | Holofernes marches ahead of the king with the western expedition.
theorem advance (precedes : Talmud.Person → Talmud.Person → Prop)
    (order : precedes holofernes «nabuchodonosor-judith»)
    (asymmetry : ∀ x y, precedes x y → ¬ precedes y x) :
    ¬ precedes «nabuchodonosor-judith» holofernes :=
  asymmetry _ _ order

-- ru.Jdt.2.21 | The army turns after travelling three days from Nineveh.
theorem turn (departure : Catalog.Entry → Nat) (turnDay : Nat)
    (elapsed : turnDay = departure nineveh + 3) :
    departure nineveh < turnDay ∧ turnDay - departure nineveh = 3 := by
  omega

-- ru.Jdt.2.25 | The boundary of Japheth is located with respect to Arabia after the move through Cilicia.
theorem boundary (near : Catalog.Entry → Catalog.Entry → Prop)
    (pass : Catalog.Entry → Nat)
    (order : pass cilicia < pass «japheth-coast»)
    (location : near «japheth-coast» arabia) :
    ∃ p, near p arabia ∧ pass cilicia < pass p ∧ p ≠ cilicia :=
  ⟨«japheth-coast»,location,order,by decide⟩

-- ru.Jdt.2.28 | Sidon, Tyre, Ashdod and Ashkelon are four distinct places in the coastal alarm.
theorem coast (afraid : Catalog.Entry → Prop)
    (north : afraid sidon ∧ afraid tyre)
    (south : afraid ashdod ∧ afraid ashkelon) :
    [sidon,tyre,ashdod,ashkelon].Nodup ∧
      ∀ p ∈ [sidon,tyre,ashdod,ashkelon], afraid p := by
  refine ⟨by decide,?_⟩
  simp [north.1,north.2,south.1,south.2]

-- ru.Jdt.3.9 | The approach to Esdrelon brings the army near the pass into Judah.
theorem defile (opposite : Catalog.Entry → Talmud.Person → Prop)
    (reached : Talmud.Person → Catalog.Entry → Prop)
    (camp : reached holofernes esdrelon)
    (pass : opposite esdrelon judah) :
    ∃ place, reached holofernes place ∧ opposite place judah :=
  ⟨esdrelon,camp,pass⟩

-- ru.Jdt.4.1 | The commander in the report serves the king of Assyria.
theorem command (king : Catalog.Entry → Talmud.Person)
    (general : Talmud.Person → Talmud.Person)
    (court : king assyria = «nabuchodonosor-judith»)
    (office : general «nabuchodonosor-judith» = holofernes) :
    general (king assyria) = holofernes ∧ general (king assyria) ≠ king assyria := by
  rw [court,office]
  decide

-- ru.Jdt.4.6 ru.Jdt.4.7 ru.Jdt.4.8 | Joachim’s letter goes from Jerusalem to Bethulia to secure the approach to Judah.
theorem instructions (station : Talmud.Person → Catalog.Entry)
    (writes : Talmud.Person → Catalog.Entry → Prop)
    (guards : Catalog.Entry → Talmud.Person → Prop)
    (source : station «joachim-judith» = jerusalem)
    (order : writes «joachim-judith» bethulia)
    (obeyed : ∀ town, writes «joachim-judith» town → guards town judah) :
    ∃ priest town, station priest = jerusalem ∧ writes priest town ∧
      guards town judah ∧ town ≠ station priest := by
  exact ⟨«joachim-judith»,bethulia,source,order,obeyed _ order,by rw [source]; decide⟩

-- ru.Jdt.4.11 | The supplicants in Jerusalem include the people of Israel gathered at the temple.
theorem prayer (Person : Type) (resident : Person → Catalog.Entry → Prop)
    (among : Person → Talmud.Person → Prop) (prays : Person → Prop)
    (city : ∀ p, resident p jerusalem → prays p)
    (nation : ∀ p, among p israel → prays p) :
    ∀ p, resident p jerusalem ∨ among p israel → prays p :=
  fun p h => h.elim (city p) (nation p)

-- ru.Jdt.4.13 | The fast extends for days in both Jerusalem and the territory of Judah.
theorem fasting (days : Catalog.Entry → Nat)
    (territory : Talmud.Person → Catalog.Entry)
    (city : 1 < days jerusalem) (region : 1 < days (territory judah)) :
    2 ≤ min (days jerusalem) (days (territory judah)) := by
  omega

-- ru.Jdt.4.14 | Joachim serves and offers with the other priests.
theorem offerings (priest offers clothedInSackcloth : Talmud.Person → Prop)
    (office : priest «joachim-judith»)
    (service : ∀ p, priest p → offers p ∧ clothedInSackcloth p) :
    ∃ p, priest p ∧ offers p ∧ clothedInSackcloth p :=
  ⟨«joachim-judith»,office,service _ office⟩

-- ru.Jdt.5.3 | The question to the sons of Canaan distinguishes the size of the force from its leadership.
theorem inquiry (askedAboutSize askedAboutLeader : Catalog.Entry → Prop)
    (size : askedAboutSize canaan) (leader : askedAboutLeader canaan) :
    ∃ people, askedAboutSize people ∧ askedAboutLeader people :=
  ⟨canaan,size,leader⟩

-- ru.Jdt.5.15 ru.Jdt.5.16 | The Jordan crossing precedes the removal of the Girgashites and the long settlement.
theorem crossing (crosses removes : Catalog.Entry → Nat)
    (settlement : Nat) (river : crosses jordan < removes girgashite)
    (settled : removes girgashite ≤ settlement) :
    crosses jordan < settlement ∧ ¬ settlement ≤ crosses jordan := by
  omega

-- ru.Jdt.5.22 ru.Jdt.6.1 | The Moabites are present at both the outcry and the commander’s answer.
theorem audience (demands : Catalog.Entry → Talmud.Person → Prop)
    (present : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (cry : demands moab «achior-judith»)
    (answer : present moab holofernes «achior-judith») :
    ∃ group p, demands group p ∧ present group holofernes p :=
  ⟨moab,«achior-judith»,cry,answer⟩

-- ru.Jdt.6.2 | Holofernes questions Achior and the forces associated with Ephraim.
theorem challenge (questions : Talmud.Person → Talmud.Person → Prop)
    (addresses : Talmud.Person → Catalog.Entry → Prop)
    (person : questions holofernes «achior-judith»)
    (forces : addresses holofernes «tribe-ephraim») :
    ∃ speaker, questions speaker «achior-judith» ∧ addresses speaker «tribe-ephraim» :=
  ⟨holofernes,person,forces⟩

end Bible.Variants.JudithMarch

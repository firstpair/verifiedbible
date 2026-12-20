import Bible.Catalog
import Bible.FourRivers
import VerifiedTalmud.NoahsBirdsAndBeasts

namespace Bible.GenesisHeadwaters

open Talmud

/-! Gen.2.8 Gen.2.9 Gen.2.10 Gen.2.11 Gen.2.12 Gen.2.13 Gen.2.14 Gen.2.15 | eden pishon havilah-h2341g gihon cush tigris assyria euphrates | Which of the four heads has no neighboring land named in its description?
The river from Eden divides. Phison circles Hevilath and Gehon circles Ethiopia. Tigris goes by the Assyrians. The account gives only the name of the fourth river. Retain the four names in the order used for the comparison with Sirach. -/
theorem regions (waters : Catalog.Entry → List Catalog.Entry)
    (source : waters Catalog.eden = FourRivers.genesis) :
    let course : List (Catalog.Entry × Option Catalog.Entry) := [(Catalog.pishon,some Catalog.«havilah-h2341g»),(Catalog.gihon,some Catalog.cush),(Catalog.tigris,some Catalog.assyria),(Catalog.euphrates,none)]
    course.map Prod.fst = waters Catalog.eden ∧ (course.filter (fun p => p.2.isNone)).map Prod.fst = [Catalog.euphrates] ∧
    course.filterMap Prod.snd = [Catalog.«havilah-h2341g»,Catalog.cush,Catalog.assyria] := by
  rw [source]
  decide

/-! Gen.4.17 Gen.4.18 Gen.5.18 Gen.5.19 Gen.5.20 Gen.5.21 Gen.5.22 Gen.5.23 Gen.5.24 | enoch-h2585g cain enoch jared | Who gives his name to the city Cain builds?
Use the two fathers. Henoch the son of Cain gives his name to the city. Henoch son of Jared walks with God and is taken. Their common form in Douay cannot recover which father is meant. -/
theorem twoHenochs (father : Talmud.Person → Talmud.Person)
    (name : Talmud.Person → String)
    (city : String)
    (first : father Catalog.«enoch-h2585g» = Catalog.cain)
    (second : father Catalog.enoch = Catalog.jared)
    (a : name Catalog.«enoch-h2585g» = "Henoch")
    (b : name Catalog.enoch = "Henoch")
    (called : city = name Catalog.«enoch-h2585g») :
    city = name Catalog.enoch ∧ ¬ ∃ recover : String → Talmud.Person, ∀ p, name p = city → recover (name p) = father p := by
  have same := a.trans b.symm
  refine ⟨called.trans same,?_⟩
  rintro ⟨recover,h⟩
  have eq := (h _ called.symm).symm.trans ((congrArg recover same).trans (h _ (called.trans same).symm))
  rw [first,second] at eq
  exact (by decide : Catalog.cain ≠ Catalog.jared) eq

/-! Gen.6.13 Gen.6.14 Gen.6.15 Gen.6.16 Gen.6.22 Gen.7.1 Gen.7.2 Gen.7.3 Gen.7.4 Gen.7.5 Gen.7.6 Gen.7.7 Gen.7.8 Gen.7.9 Gen.7.11 Gen.7.13 Gen.7.14 Gen.7.15 Gen.7.16 Gen.7.23 | noah shem ham japheth | How many people enter the ark, and how many of them are named there?
The four names are Noe and the three sons. Count one wife for each, with the men and their wives distinct. The paired animals are outside this household count. -/
theorem people (sons : Talmud.Person → List Talmud.Person)
    (wife : Talmud.Person → Talmud.Person)
    (line : sons Catalog.noah = [Catalog.shem,Catalog.ham,Catalog.japheth])
    (apart : let men := List.cons Catalog.noah (sons Catalog.noah)
    (men ++ men.map wife).Nodup) :
    let men := List.cons Catalog.noah (sons Catalog.noah)
    let household := men ++ men.map wife
    men.length = 4 ∧ household.length = 8 ∧ household.Nodup ∧ Catalog.ham ∈ household := by
  rw [line] at apart ⊢
  exact ⟨rfl,rfl,apart,by simp⟩

/-! Gen.7.6 Gen.7.11 Gen.8.1 Gen.8.2 Gen.8.3 Gen.8.4 Gen.8.5 Gen.8.6 Gen.8.11 Gen.8.12 Gen.8.13 Gen.8.14 Gen.8.15 Gen.8.16 Gen.8.18 Gen.9.28 Gen.9.29 | noah ararat | How much of the life of Noe is placed after the flood?
The ark rests on the mountains of Armenia, the Ararat of the Hebrew text. Noe opens the covering in the next year. The stated 350 years after the flood are measured against 600 and a total of 950. The inspection belongs to a different year number. -/
theorem landfall (age : Talmud.Person → Nat → Nat)
    (lands : Talmud.Person → Catalog.Entry)
    (dry : lands Catalog.noah = Catalog.ararat)
    (first : age Catalog.noah 1 = 600)
    (next : age Catalog.noah 2 = 601)
    (last : age Catalog.noah 3 = 950) :
    lands Catalog.noah = Catalog.ararat ∧ age Catalog.noah 3 - age Catalog.noah 1 = 350 ∧
    age Catalog.noah 3 - age Catalog.noah 2 = 349 ∧ age Catalog.noah 1 < age Catalog.noah 2 := by
  exact ⟨dry,by omega,by omega,by omega⟩

/-! Gen.8.18 Gen.8.19 Gen.8.20 | noah | Does the reading of the clean animals at Noe’s altar require them to be domestic?
The cited rule in Zevachim includes a wild animal within the term for an animal. Holding the domestic flag false leaves the other condition as the precise test in that model. It says nothing about later requirements at the tabernacle. -/
theorem wild (wild : Bool) :
    NoahsBirdsAndBeasts.inPassage Catalog.noah = true ∧ NoahsBirdsAndBeasts.fitBeforeTabernacle false wild = true ↔ wild = true := by
  obtain ⟨⟨_,n,_⟩,h,_⟩ := NoahsBirdsAndBeasts.consequence false
  cases wild
  · decide
  · exact ⟨fun _ => rfl,fun _ => ⟨n,h⟩⟩

/-! Gen.9.8 Gen.9.9 Gen.9.10 Gen.9.11 Gen.9.12 Gen.9.13 Gen.9.14 Gen.9.15 Gen.9.16 Gen.9.17 Gen.9.18 Gen.9.22 | noah shem ham japheth canaan-h3667g | Whose inclusion shows that the covenant reaches beyond those leaving the ark?
Noe and his sons hear the address. Cham is identified as father of Chanaan. Because the covenant names descendants, the latter’s inclusion follows whether or not he is among the original hearers. -/
theorem descendants (addressed covered : Talmud.Person → Prop)
    (child : Talmud.Person → Talmud.Person → Prop)
    (family : ∀ p ∈ [Catalog.noah,Catalog.shem,Catalog.ham,Catalog.japheth], addressed p)
    (line : child Catalog.«canaan-h3667g» Catalog.ham)
    (promise : ∀ p q, addressed p → child q p → covered q) :
    covered Catalog.«canaan-h3667g» ∧ Catalog.«canaan-h3667g» ∉ [Catalog.noah,Catalog.shem,Catalog.ham,Catalog.japheth] := by
  exact ⟨promise Catalog.ham _ (family _ (by decide)) line,by decide⟩

/-! Gen.10.8 Gen.10.9 Gen.10.10 Gen.10.11 Gen.10.12 | nimrod babylon erech accad calneh assyria nineveh resen calah | What distinguishes Resen from the four cities at the beginning of Nemrod’s kingdom?
The first four are in Sennaar. The following lines name Assur and place Resen between Ninive and Chale. Division of this list leaves open the disputed subject of the verb about building. -/
theorem cities (first : Talmud.Person → List Catalog.Entry)
    (course : Catalog.Entry → List Catalog.Entry)
    (start : first Catalog.nimrod = [Catalog.babylon,Catalog.erech,Catalog.accad,Catalog.calneh])
    (places : course Catalog.assyria = [Catalog.nineveh,Catalog.resen,Catalog.calah]) :
    (first Catalog.nimrod).length = 4 ∧ (course Catalog.assyria)[1]? = some Catalog.resen ∧
    ((first Catalog.nimrod) ++ course Catalog.assyria).Nodup ∧ Catalog.resen ∉ first Catalog.nimrod := by
  rw [start,places]
  decide

/-! Gen.10.15 Gen.10.18 Gen.10.19 | canaan-h3667g sidon-h6721g canaan sidon gerar gaza sodom gomorrah admah zeboiim lasha | Which Sidon stands at the edge of Chanaan?
The account first mentions the firstborn of Chanaan. The description of limits begins with the settlement of the same name and ends with Lesa. These locations do not lengthen the preceding family list. -/
theorem border (firstborn : Talmud.Person → Talmud.Person)
    (line : firstborn Catalog.«canaan-h3667g» = Catalog.«sidon-h6721g»)
    (limits : Catalog.Entry → List Catalog.Entry)
    (extent : limits Catalog.canaan = [Catalog.sidon,Catalog.gerar,Catalog.gaza,Catalog.sodom,Catalog.gomorrah,Catalog.admah,Catalog.zeboiim,Catalog.lasha]) :
    firstborn Catalog.«canaan-h3667g» = Catalog.«sidon-h6721g» ∧ (limits Catalog.canaan).head? = some Catalog.sidon ∧
    (limits Catalog.canaan).getLast? = some Catalog.lasha ∧ (limits Catalog.canaan).length = 8 ∧ (limits Catalog.canaan).Nodup := by
  rw [extent]
  exact ⟨line,by decide,by decide,by decide,by decide⟩

end Bible.GenesisHeadwaters

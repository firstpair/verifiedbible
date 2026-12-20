import Bible.Catalog
import VerifiedTalmud.ReubenDidNotSin
import VerifiedTalmud.JacobAndTheAngelWhoWept

namespace Bible.CampsAndKin

open Talmud

/-! Gen.32.6 Gen.32.7 Gen.32.8 Gen.32.9 Gen.32.10 Gen.32.11 Gen.32.12 | israel abraham isaac jordan esau | How much does Jacob’s division protect against a single attack?
Jacob invokes Abraham and Isaac and recalls crossing the Jordan with a staff. He now has two camps. On his assumption that an attack by Esau destroys at most one, there must be one still free. Two attacks are outside this argument. -/
theorem twoCamps (prayer : Talmud.Person → List Talmud.Person)
    (fathers : prayer Catalog.israel = [Catalog.abraham,Catalog.isaac])
    (crossed : Talmud.Person → Catalog.Entry)
    (river : crossed Catalog.israel = Catalog.jordan)
    (hit : Talmud.Person → Bool → Prop)
    (one : ¬ (hit Catalog.esau true ∧ hit Catalog.esau false)) :
    (prayer Catalog.israel).length = 2 ∧ crossed Catalog.israel = Catalog.jordan ∧ ∃ camp, ¬ hit Catalog.esau camp := by
  rw [fathers]
  refine ⟨rfl,river,?_⟩
  by_cases h : hit Catalog.esau true
  · exact ⟨false,fun x => one ⟨h,x⟩⟩
  · exact ⟨true,h⟩

/-! Gen.32.22 Gen.32.23 Gen.32.24 Gen.32.25 Gen.32.26 Gen.32.27 Gen.32.28 Gen.32.29 Gen.32.30 Gen.32.31 Gen.32.32 Hos.12.3 Hos.12.4 | israel | Which way does the supplication run in the Talmud’s reading of Osee?
The account of the crossing, the struggle and Jacob’s injured thigh leads to a practice of the children of Israel. Osee recalls the struggle and a plea. In the imported interpretation Jacob is party one and the angel party two. Follow the defeated party to the recipient of the plea. -/
theorem atTheFord (recipient : Nat) :
    (JacobAndTheAngelWhoWept.overcame Catalog.israel).bind JacobAndTheAngelWhoWept.weptTo = some recipient ↔ recipient = 1 := by
  unfold Catalog.israel
  rw [JacobAndTheAngelWhoWept.textualCase.2]
  change JacobAndTheAngelWhoWept.weptTo 2 = some recipient ↔ _
  rw [JacobAndTheAngelWhoWept.consequence.2.1]
  simp [eq_comm]

/-! Gen.33.12 Gen.33.13 Gen.33.14 Gen.33.15 Gen.33.16 Gen.33.17 | israel seir esau succoth | Does the intention to go to Seir make Seir Jacob’s very next stop?
Jacob asks to proceed at the pace of the children and flocks, speaking of reaching Esau in Seir. The text places Esau in Seir and immediately reports Jacob at Socoth. A route can have distinct first and last stops. -/
theorem laterArrival (planned next : Talmud.Person → Catalog.Entry)
    (endPoint : planned Catalog.israel = Catalog.seir)
    (first : next Catalog.esau = Catalog.seir)
    (second : next Catalog.israel = Catalog.succoth) :
    planned Catalog.israel = next Catalog.esau ∧ next Catalog.israel ≠ planned Catalog.israel ∧
    ∃ route : List Catalog.Entry, route.head? = some (next Catalog.israel) ∧ route.getLast? = some (planned Catalog.israel) := by
  rw [endPoint,first,second]
  exact ⟨rfl,by decide,[Catalog.succoth,Catalog.seir],rfl,rfl⟩

/-! Gen.34.18 Gen.34.19 Gen.34.20 Gen.34.21 Gen.34.22 Gen.34.23 Gen.34.24 | israel dinah shechem-h7927h hamor | Can the son’s prompt compliance stand for the whole town’s agreement?
Sichem is eager for Jacob’s daughter before he and Hemor speak at the gate. In particular, compliance by that one person cannot by itself show that every man there agreed. -/
theorem firstActor (wants : Talmud.Person → Talmud.Person → Prop)
    (daughter : Talmud.Person → Talmud.Person)
    (line : daughter Catalog.israel = Catalog.dinah)
    (desire : wants Catalog.«shechem-h7927h» Catalog.dinah) :
    wants Catalog.«shechem-h7927h» (daughter Catalog.israel) ∧ ∃ willing : Talmud.Person → Prop, willing Catalog.«shechem-h7927h» ∧ ¬ willing Catalog.hamor := by
  rw [line]
  exact ⟨desire,fun p => p = Catalog.«shechem-h7927h»,rfl,by decide⟩

/-! Gen.35.22 Gen.35.23 Gen.35.24 Gen.35.25 Gen.35.26 | israel reuben simeon levi judah issachar zebulun joseph benjamin dan-h1835h naphtali gad asher bilhah | How can the notice about Ruben be followed by a count of twelve?
The discussion in Shabbat reads the notice about Bala alongside the full count. It understands the act as interference with her bed. Check the two people in that discussion and compare the list, retaining Ruben, to the imported count. Counting the sons does not itself adjudicate the interpretation. -/
theorem counted (sons : Talmud.Person → List Talmud.Person)
    (roll : sons Catalog.israel = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun,Catalog.joseph,Catalog.benjamin,Catalog.«dan-h1835h»,Catalog.naphtali,Catalog.gad,Catalog.asher])
    (n : Nat) :
    ReubenDidNotSin.act Catalog.reuben = some Catalog.bilhah ∧ Catalog.reuben ∈ sons Catalog.israel ∧ n = ReubenDidNotSin.counted (sons Catalog.israel).length ↔ n = 11 + 1 := by
  have h : (sons Catalog.israel).length = 12 := by rw [roll]; rfl
  rw [(ReubenDidNotSin.textualCase _).2 h,roll]
  exact ⟨fun a => a.2.2,fun a => ⟨ReubenDidNotSin.consequence.2,by decide,a⟩⟩

/-! Gen.30.23 Gen.30.24 Gen.30.25 Gen.35.16 Gen.35.17 Gen.35.18 Gen.35.19 Gen.35.22 Gen.35.23 Gen.35.24 Gen.35.25 Gen.35.26 | leah reuben simeon levi judah issachar zebulun rachel joseph benjamin bilhah dan-h1835h naphtali zilpah gad asher israel paddan mesopotamia bethlehem | How does the list by mothers change the earlier count of eleven sons?
The list adds Benjamin beside Joseph under Rachel. The closing description mentions Paddan in Mesopotamia. Distinguish that general heading from the particular birth on the road to Bethlehem. Here the birthplace relation is specific to Benjamin. -/
theorem byMother (sons : Talmud.Person → List Talmud.Person)
    (a : sons Catalog.leah = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun])
    (b : sons Catalog.rachel = [Catalog.joseph,Catalog.benjamin])
    (c : sons Catalog.bilhah = [Catalog.«dan-h1835h»,Catalog.naphtali])
    (d : sons Catalog.zilpah = [Catalog.gad,Catalog.asher])
    (heading : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (title : heading Catalog.israel = (Catalog.paddan,Catalog.mesopotamia))
    (road : Talmud.Person → Catalog.Entry)
    (born : road Catalog.benjamin = Catalog.bethlehem) :
    let family := sons Catalog.leah ++ sons Catalog.rachel ++ sons Catalog.bilhah ++ sons Catalog.zilpah
    family.Nodup ∧ family.length = 12 ∧ (family.erase Catalog.benjamin).length = 11 ∧
    ¬ (∀ p ∈ family, road p = (heading Catalog.israel).1) := by
  rw [a,b,c,d,title]
  refine ⟨by decide,rfl,by decide,fun all => ?_⟩
  have e := all Catalog.benjamin (by decide)
  rw [born] at e
  exact (by decide : Catalog.bethlehem ≠ Catalog.paddan) e

end Bible.CampsAndKin

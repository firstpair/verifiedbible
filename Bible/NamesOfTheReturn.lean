import Bible.Catalog

namespace Bible.NamesOfTheReturn

/-! Ezr.1.7 Ezr.1.8 | cyrus mithredath gazabar-father | Does identifying the treasurer also identify the father in the Douay wording?
Cyrus brings out the vessels. Douay names Mithridates as the son of Gazabar, and the Russian account calls Mithridates the treasurer. The same agent can bear the office and be the son named in the other reading. -/
theorem gazabar (agent treasurer father : Talmud.Person → Talmud.Person)
    (hand : agent Catalog.cyrus = Catalog.mithredath)
    (office : treasurer Catalog.cyrus = Catalog.mithredath)
    (parent : father Catalog.mithredath = Catalog.«gazabar-father») :
    agent Catalog.cyrus = treasurer Catalog.cyrus ∧ father (agent Catalog.cyrus) = Catalog.«gazabar-father» ∧
    father (agent Catalog.cyrus) ≠ treasurer Catalog.cyrus := by
  rw [hand,office,parent]
  exact ⟨rfl,rfl,by decide⟩

/-! Ezr.1.8 Ezr.1.11 Ezr.3.2 Ezr.5.14 Ezr.5.15 Ezr.5.16 | zerubbabel | Which conclusion depends on grouping Sassabasar with Zorobabel?
The account names the recipient of the vessels, the governor and the builder. Only the first two are called Sassabasar in these clauses. Identifying the man in the building party of chapter 3 with the recipient is exactly the extra condition for giving him all three roles. -/
theorem vessels (recipient governor builder : Talmud.Person)
    (governed : governor = recipient)
    (party : builder = Catalog.zerubbabel) :
    (recipient = builder ∧ governor = builder) ↔ recipient = Catalog.zerubbabel := by
  grind

/-! Ezr.2.2 Neh.7.7 Neh.8.9 Neh.10.1 | nehemiah-h5166g nehemiah hacaliah | Does the name at the head of the return list settle who holds the title Athersatha?
The return lists have Nehemia and Nehemias beside Zorobabel. The reading of the law and the subscriptions identify the governor as Nehemias, son of Hachelai. The name in the two rolls is distinguished from the name of the governor by role. -/
theorem nehemias (returned governor : Talmud.Person)
    (roll : returned = Catalog.«nehemiah-h5166g»)
    (signed : governor = Catalog.nehemiah)
    (father : Talmud.Person → Talmud.Person)
    (line : father governor = Catalog.hacaliah) :
    governor ≠ returned ∧ father governor = Catalog.hacaliah := by
  refine ⟨?_,line⟩
  rw [signed,roll]
  decide

/-! Ezr.2.36 Ezr.2.38 Ezr.10.18 Ezr.10.21 Ezr.10.22 | jeshua-h3442g harim pashhur | How many priestly houses have a man named Maasia in these three entries?
The list gives the houses of Josue, Harim and Pheshur. Even before considering a spelling, membership in these three different houses forces three distinct entries for any assignment of one house per person. -/
theorem maasia (house : Talmud.Person → Talmud.Person)
    (a b c : Talmud.Person)
    (one : house a = Catalog.«jeshua-h3442g»)
    (two : house b = Catalog.harim)
    (three : house c = Catalog.pashhur) : [a,b,c].Nodup ∧ ([a,b,c].map house).Nodup := by
  have h : ([a,b,c].map house).Nodup := by
    simp only [List.map_cons,List.map_nil,one,two,three]
    decide
  exact ⟨h.of_map house (fun _ _ ne eq => ne (congrArg house eq)),h⟩

/-! Ezr.10.23 Ezr.10.25 | kelaiah malchijah-h4441j malchijah-h4441k | Do two spellings always count two people, and two people always have different spellings?
Celaia is also called Calita. Two positions in the list of the sons of Pharos read Melchia. Counting distinct first and second coordinates gives the opposite result in the two pairs. -/
theorem twoWays :
    let levite := [("Celaia",Catalog.kelaiah),("Calita",Catalog.kelaiah)]
    let household := [("Melchia",Catalog.«malchijah-h4441j»),("Melchia",Catalog.«malchijah-h4441k»)]
    (levite.map Prod.fst).Nodup ∧ (levite.map Prod.snd).eraseDups = [Catalog.kelaiah] ∧
    (household.map Prod.snd).Nodup ∧ (household.map Prod.fst).eraseDups = ["Melchia"] := by
  decide

/-! Neh.9.4 Neh.9.5 | bani bunni-h1138g bani-h1137p | What changes between the two prayers when the spellings Bani and Bonni are kept separate?
The first roll has two occurrences of Bani with Bonni between them. In the next roll the catalog entry for the first Bani is printed Bonni. Comparing all three entries for the first verse prevents a silent transfer of the spelling from verse 5. -/
theorem bonni :
    let first := [("Bani",Catalog.bani),("Bonni",Catalog.«bunni-h1138g»),("Bani",Catalog.«bani-h1137p»)]
    let next := [("Bonni",Catalog.bani)]
    let picked := fun xs : List (String × Talmud.Person) => (xs.filter fun p => p.1 == "Bonni").map Prod.snd
    picked first = [Catalog.«bunni-h1138g»] ∧ picked next = [Catalog.bani] ∧
    (first.map Prod.snd).Nodup ∧ (picked first ++ picked next).Nodup := by
  decide

/-! Neh.12.6 Neh.12.7 Neh.12.19 Neh.12.21 | jedaiah uzzi-h5813l jedaiah-h3048i nethanel-h5417o | Can the two consecutive occurrences of Idaia share a single representative in the family roll?
The two entries at the end of the priestly roll are compared with the families represented by Azzi and Nathanael. Under this alignment the representatives differ. -/
theorem idaia (headOf : Talmud.Person → Talmud.Person)
    (one : headOf Catalog.jedaiah = Catalog.«uzzi-h5813l»)
    (two : headOf Catalog.«jedaiah-h3048i» = Catalog.«nethanel-h5417o») :
    headOf Catalog.jedaiah ≠ headOf Catalog.«jedaiah-h3048i» ∧
    ¬ ∃ p, ∀ k ∈ [Catalog.jedaiah,Catalog.«jedaiah-h3048i»], headOf k = p := by
  have diff : headOf Catalog.jedaiah ≠ headOf Catalog.«jedaiah-h3048i» := by
    rw [one,two]
    decide
  refine ⟨diff,?_⟩
  rintro ⟨p,h⟩
  exact diff ((h _ (by simp)).trans (h _ (by simp)).symm)

end Bible.NamesOfTheReturn

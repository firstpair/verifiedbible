import Bible.Catalog

namespace Bible.EstherDream

inductive Image where
  | fountain | river | light | sun | dragons
  deriving DecidableEq

def reading : Image → List Talmud.Person
  | .dragons => [Catalog.mordecai, Catalog.haman]
  | _ => [Catalog.esther]

/-! Est.11.5 Est.11.6 Est.11.7 Est.11.8 Est.11.9 Est.11.10 Est.11.11 Est.10.4 Est.10.5 Est.10.6 Est.10.7 Est.10.8 Est.10.9 | mordecai israel judah esther haman | How many people do the fountain, river, light and sun represent?
Mardochai identifies each stage of the changing image with Esther. The two dragons are Mardochai and Aman. He calls Israel his nation and identifies the threat to the Jews. Count people in the two images without counting the same queen four times. -/
theorem river (nation : Talmud.Person → Talmud.Person)
    (threat : Talmud.Person → Prop)
    (mine : nation Catalog.mordecai = Catalog.israel)
    (gathered : threat Catalog.judah) :
    let flowing := [Image.fountain,.river,.light,.sun].flatMap reading
    flowing.length = 4 ∧ flowing.eraseDups = [Catalog.esther] ∧
    reading .dragons = [Catalog.mordecai,Catalog.haman] ∧ Catalog.esther ∉ reading .dragons ∧
    ((flowing ++ reading .dragons).eraseDups).length = 3 ∧
    nation (reading .dragons)[0] = Catalog.israel ∧ threat Catalog.judah := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,mine,gathered⟩

/-! Est.2.5 Est.10.4 Est.10.5 Est.11.2 Est.11.3 Est.11.4 Est.11.12 | mordecai susa tribe-benjamin judah artaxerxes-esther | How does the chapter order differ from the order of the events in Mardochai’s account?
A Jew of the tribe of Benjamin living in Susan dreams in the second year of Artaxerxes and later recalls what he saw. Douay places his explanation in chapter ten and the dream in chapter eleven. This comparison concerns the order in a particular edition. -/
theorem order (yearOf : Talmud.Person → Talmud.Person → Nat)
    (saw recalled : Talmud.Person → Nat)
    (lives : Talmud.Person → Catalog.Entry → Prop)
    (tribe : Talmud.Person → Catalog.Entry → Prop)
    (belongs : Talmud.Person → Talmud.Person → Prop)
    (home : lives Catalog.mordecai Catalog.susa)
    (line : tribe Catalog.mordecai Catalog.«tribe-benjamin»)
    (people : belongs Catalog.mordecai Catalog.judah)
    (year : yearOf Catalog.mordecai Catalog.«artaxerxes-esther» = 2)
    (later : saw Catalog.mordecai < recalled Catalog.mordecai) :
    ∃ p, lives p Catalog.susa ∧ tribe p Catalog.«tribe-benjamin» ∧ belongs p Catalog.judah ∧
    yearOf p Catalog.«artaxerxes-esther» = 2 ∧ saw p < recalled p ∧ ¬ recalled p < saw p ∧ ¬ (11 : Nat) ≤ 10 := by
  exact ⟨Catalog.mordecai,home,line,people,year,later,by omega,by decide⟩

/-! Est.10.9 Est.10.10 Est.10.11 Est.10.12 | israel | Does a single appointed day identify the party to which a lot belongs?
One lot concerns Israel and the other concerns the nations. The two come to the same day. Even if a day can be recovered from a lot, the reverse assignment would have to give two different answers on that day. -/
theorem lots (forPeople : Talmud.Person → Nat)
    (forNations : Nat)
    (day lot : Nat → Nat)
    (two : forPeople Catalog.israel ≠ forNations)
    (same : day (forPeople Catalog.israel) = day forNations) :
    ¬ (lot (day (forPeople Catalog.israel)) = forPeople Catalog.israel ∧ lot (day forNations) = forNations) := by
  intro h
  exact two (h.1.symm.trans ((congrArg lot same).trans h.2))

/-! Est.10.13 Est.9.20 Est.9.21 Est.9.22 | israel adar mordecai ahasuerus judah | Do the interpretation and the letter of Mardochai leave any intervening date?
Compare the instruction to Israel with the letter to the Jews throughout the kingdom of Assuerus. Restrict the dates to Adar. The inclusive interval exhausts the two days of the celebration. -/
theorem date (festival : Talmud.Person → Catalog.Entry → Nat → Prop)
    (letter : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → List Nat)
    (days : ∀ d, festival Catalog.israel Catalog.adar d ↔ 14 ≤ d ∧ d ≤ 15)
    (written : letter Catalog.mordecai Catalog.ahasuerus Catalog.judah Catalog.adar = [14,15]) :
    ∀ d, festival Catalog.israel Catalog.adar d ↔ d ∈ letter Catalog.mordecai Catalog.ahasuerus Catalog.judah Catalog.adar := by
  intro d
  rw [days,written]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

/-! Est.11.1 | ptolemy-reign ptolemy-carrier ptolemy-father cleopatra-reign | Why does the name Ptolemy lead to three entries here?
Separate the dating formula, the son who carries the letter and the father of the translator. Three roles in a single verse do not prove three distinct historical individuals. Check distinct catalog records only. -/
theorem roles  : [Catalog.«ptolemy-reign», Catalog.«ptolemy-carrier», Catalog.«ptolemy-father»].Nodup := by
  decide

/-! Est.11.1 | ptolemy-reign cleopatra-reign dositheus-carrier levi ptolemy-carrier lysimachus-translator ptolemy-father purim jerusalem | How do the three uses of Ptolemy enter the translator’s attribution?
The joint reign dates the letter. Dositheus claims Levitical descent and carries it with his son. The carriers name Lysimachus son of Ptolemy as interpreter in Jerusalem. To infer the work itself one would also have to credit that report. -/
theorem reported (date : Talmud.Person → Talmud.Person → Nat)
    (son claims : Talmud.Person → Talmud.Person → Prop)
    (carry : List Talmud.Person → Catalog.Entry → Prop)
    (told : List Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (translated : Talmud.Person → Catalog.Entry → Prop)
    (stamp : date Catalog.«ptolemy-reign» Catalog.«cleopatra-reign» = 4)
    (origin : claims Catalog.«dositheus-carrier» Catalog.levi)
    (first : son Catalog.«ptolemy-carrier» Catalog.«dositheus-carrier»)
    (second : son Catalog.«lysimachus-translator» Catalog.«ptolemy-father»)
    (letter : carry [Catalog.«dositheus-carrier»,Catalog.«ptolemy-carrier»] Catalog.purim)
    (account : told [Catalog.«dositheus-carrier»,Catalog.«ptolemy-carrier»] Catalog.«lysimachus-translator» Catalog.jerusalem) :
    let pair := [Catalog.«dositheus-carrier»,Catalog.«ptolemy-carrier»]
    date Catalog.«ptolemy-reign» Catalog.«cleopatra-reign» = 4 ∧ claims Catalog.«dositheus-carrier» Catalog.levi ∧
    son pair[1] pair[0] ∧ carry pair Catalog.purim ∧ son Catalog.«lysimachus-translator» Catalog.«ptolemy-father» ∧
    ((told pair Catalog.«lysimachus-translator» Catalog.jerusalem → translated Catalog.«lysimachus-translator» Catalog.jerusalem) ↔
    translated Catalog.«lysimachus-translator» Catalog.jerusalem) := by
  exact ⟨stamp,origin,first,letter,second,fun h => h account,fun h _ => h⟩

/-! Est.12.1 Est.12.2 Est.12.3 Est.12.4 Est.12.5 Est.12.6 Est.2.21 Est.2.22 Est.2.23 Est.6.1 Est.6.2 Est.6.3 | mordecai artaxerxes-esther bigthan teresh esther ahasuerus haman hammedatha | What is remembered about the two porters in each account?
Mardochai warns Artaxerxes in the addition. Esther conveys the report in the account under Assuerus. Both concern Bagatha and Thara. Keep the written records distinct and separate the earlier gifts from the later question of honour. Aman son of Amadathi appears in the account of the grievance. -/
theorem memory (warn : Talmud.Person → Talmud.Person → List Talmud.Person → Prop)
    (angered father : Talmud.Person → Talmud.Person → Prop)
    (wrote : Talmud.Person → List Talmud.Person → Prop)
    (direct : warn Catalog.mordecai Catalog.«artaxerxes-esther» [Catalog.bigthan,Catalog.teresh])
    (throughQueen : warn Catalog.esther Catalog.ahasuerus [Catalog.bigthan,Catalog.teresh])
    (grievance : angered Catalog.haman Catalog.mordecai ∧ father Catalog.haman Catalog.hammedatha)
    (royal : wrote Catalog.«artaxerxes-esther» [Catalog.bigthan,Catalog.teresh])
    (personal : wrote Catalog.mordecai [Catalog.bigthan,Catalog.teresh]) :
    let porters := [Catalog.bigthan,Catalog.teresh]
    (∃ p, warn p Catalog.«artaxerxes-esther» porters ∧ p ≠ Catalog.esther) ∧
    warn Catalog.esther Catalog.ahasuerus porters ∧ angered Catalog.haman Catalog.mordecai ∧ father Catalog.haman Catalog.hammedatha ∧
    (∃ a b, wrote a porters ∧ wrote b porters ∧ a ≠ b) := by
  exact ⟨⟨Catalog.mordecai,direct,by decide⟩,throughQueen,grievance.1,grievance.2,⟨Catalog.«artaxerxes-esther»,Catalog.mordecai,royal,personal,by decide⟩⟩

end Bible.EstherDream

import Bible.Catalog

namespace Bible.LukeReadings

/-! Luk.3.23 Luk.3.28 Luk.3.29 | jesus joshua-g2424k | In which of the five editions do the two positions in the genealogy have exactly the same spelling?
The opening subject of the genealogy and the ancestor between Her and Eliezer are distinct entries. Only English repeats exactly the string Jesus. Latin changes the ending. Italian, Russian and Greek likewise have different strings in these positions. This comparison tests the printed forms without using spelling as a test of personal identity. -/
theorem forms :
    let readings := [("Jesus","Jesus"),("Jesus","Jesu"),("Gesù","Iesu"),("Иисус","Иосиев"),("ιησους","ιωση")]
  Catalog.jesus ≠ Catalog.«joshua-g2424k» ∧ (readings.filter fun r => decide (r.1 = r.2)) = [("Jesus","Jesus")] ∧ (readings.map Prod.snd).Nodup := by
  decide

/-! Luk.5.6 Luk.5.7 Luk.5.8 Luk.5.9 Luk.5.10 Luk.5.11 |  | How do the five accounts of the load identify the vessels at risk?
The signal brings help from the other ship. Each of the five reader editions uses a form of both with the boats. The final expressions describe danger of sinking. The narrative continues to a landing. Taking the English sequence, the boats brought to shore are the two filled boats. A definite sinking cannot be inferred from the danger alone. -/
theorem both (landed : Nat)
    (shore : landed = 2) :
    let loads := [("both the ships",2),("ambas naviculas",2),("ambedue le barchette",2),("обе лодки",2),("αμφοτερα τα πλοια",2)]
  (loads.map Prod.fst).Nodup ∧ (loads.map Prod.snd).eraseDups = [landed] ∧ loads.length = 5 := by
  rw [shore]
  decide

/-! Luk.8.26 Luk.8.27 Luk.8.37 Mat.8.28 Mrk.5.1 | jesus gerasa | Where do the place names at the landing coincide across the three Gospels?
The English, Latin and Italian texts use the same forms of Gerasa across these three passages. For Mark and Luke, Russian and Greek have forms of Gadara, while Matthew has forms of Gergesa. The directory groups the landing accounts under one comparison key. The proof counts agreement of the printed forms and leaves the location open. -/
theorem shore (landing : Talmud.Person → Catalog.Entry → Prop)
    (arrival : landing Catalog.jesus Catalog.gerasa) :
    let matthew := ["Gerasens","Gerasenorum","Geraseni","Гергесинскую","γεργεσηνων"]
  let mark := ["Gerasens","Gerasenorum","Geraseni","Гадаринскую","γαδαρηνων"]
  let luke := ["Gerasens","Gerasenorum","Geraseni","Гадаринскую","γαδαρηνων"]
  landing Catalog.jesus Catalog.gerasa ∧ mark = luke ∧ ((matthew.zip luke).filter fun r => decide (r.1 = r.2)).length = 3 ∧ matthew.drop 3 ≠ luke.drop 3 := by
  exact ⟨arrival,rfl,by decide,by decide⟩

/-! Luk.17.35 Luk.17.36 Luk.17.37 |  | How can three verse numbers agree while a search for the field scene misses its target?
English, Latin and Italian place the field beside the mill at verse 35 and give the question a separate verse. Russian and Greek separate the field at 36 and put the question beside its answer at 37. Both partitions recover the same four units in order. Looking at verse counts alone cannot detect this change. -/
theorem field :
    let first := [["mill","field"],["where"],["eagles"]]
  let second := [["mill"],["field"],["where","eagles"]]
  first.length = second.length ∧ first.flatten = second.flatten ∧ first[1]? = some ["where"] ∧ second[1]? = some ["field"] := by
  decide

/-! Luk.22.34 Luk.22.35 Luk.22.36 |  | How does the answer about going without a purse move across the editions?
The English, Latin and Italian readings put the introduction to the next question after the prediction to Peter and the answer at the beginning of verse 36. Russian and Greek put the introduction, question and answer together at verse 35. The denial prediction stays at verse 34 in both arrangements. -/
theorem nothing :
    let first := [["Peter","introduction"],["question"],["nothing","new instruction"]]
  let second := [["Peter"],["introduction","question","nothing"],["new instruction"]]
  first.flatten = second.flatten ∧ first[0]?.map List.head? = second[0]?.map List.head? ∧ first[2]?.bind List.head? = second[1]?.bind List.getLast? := by
  decide

/-! Luk.23.50 Luk.23.51 | joseph-g2501i arimathea judea judah | How does the description of Joseph’s city vary across the editions?
The English, Latin and Italian readers use names of Judea, and the Russian reader an adjective qualifying the city. The Greek uses a plural referring to the Jews. The directory maps the regional descriptions to Judea and the plural to the people under Judah. All identify Arimathea as Joseph’s city. -/
theorem city (town : Talmud.Person → Catalog.Entry)
    (home : town Catalog.«joseph-g2501i» = Catalog.arimathea) :
    let region := [("Judea",Catalog.judea),("Judææ",Catalog.judea),("Giudea",Catalog.judea),("Иудейского",Catalog.judea)]
  let people := [("ιουδαιων",Catalog.judah)]
  town Catalog.«joseph-g2501i» = Catalog.arimathea ∧ region.length + people.length = 5 ∧ (region.map Prod.snd).eraseDups = [Catalog.judea] ∧ people.map Prod.snd = [Catalog.judah] := by
  exact ⟨home,rfl,by decide,rfl⟩

/-! Luk.24.41 Luk.24.42 Luk.24.43 |  | Which parts of the fish meal appear in all five readings?
All five mention fish and a honeycomb in the offer. After the eating, English, Latin and Italian describe the giving of the remains, while the Russian and Greek sentences end with eating before the witnesses. A shorter account of the meal does not deny that anything remained. -/
theorem meal :
    let meal : List (String × String × Option String) := [("broiled fish","honeycomb",some "remains"),("piscis assi","favum mellis",some "reliquias"),
  ("pesce arrostito","favo di miele",some "avanzi"),("печеной рыбы","сотового меда",none),("ιχθυος οπτου","μελισσιου κηριου",none)]
  (meal.map Prod.fst).eraseDups.length = 5 ∧ (meal.map fun r => r.2.1).eraseDups.length = 5 ∧ (meal.filterMap fun r => r.2.2) = ["remains","reliquias","avanzi"] := by
  decide

end Bible.LukeReadings

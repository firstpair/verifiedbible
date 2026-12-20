import Bible.Catalog

namespace Bible.ZechariahTemple

/-! Zec.1.1 Zec.1.7 Zec.7.1 Zec.7.8 | zechariah-h2148v berechiah-h1296l iddo darius | How do the dates of the first two messages and the later question about fasting compare?
The two opening notices identify Zacharias through Barachias and Addo. In the second year of Darius three month numbers separate the opening and the night visions. The fast question belongs to the fourth year. No day is supplied for the first message. -/
theorem visionDates :
    let family := [Catalog.«zechariah-h2148v»,Catalog.«berechiah-h1296l»,Catalog.iddo]
    let dates : List (Talmud.Person × Talmud.Person × Nat × Nat × Option Nat) := [(Catalog.darius,Catalog.«zechariah-h2148v»,2,8,none),(Catalog.darius,Catalog.«zechariah-h2148v»,2,11,some 24),(Catalog.darius,Catalog.«zechariah-h2148v»,4,9,some 4)]
    family.Nodup ∧ (dates.map (fun d => (d.1,d.2.1))).eraseDups = [(Catalog.darius,family[0])] ∧
    dates[1].2.2.2.1 - dates[0].2.2.2.1 = 3 ∧ dates[2].2.2.1 - dates[1].2.2.1 = 2 ∧
    dates.filterMap (fun d => d.2.2.2.2) = [24,4] := by
  decide

/-! Zec.1.12 Zec.1.14 Zec.1.16 Zec.1.17 Zec.1.19 Zec.1.21 Zec.2.2 Zec.2.4 | gentile judah israel jerusalem | Does the measuring line require a wall around the rebuilt city?
The plea concerns Jerusalem and the cities of Judah. The horns of the nations scattered Judah, Israel and Jerusalem. The promise gives Jerusalem a building line and a new population, while the vision of measurement anticipates habitation without walls. -/
theorem line (scatters : Catalog.Entry → Talmud.Person → Prop)
    (hit line walls inhabited : Catalog.Entry → Prop)
    (people : scatters Catalog.gentile Catalog.judah ∧ scatters Catalog.gentile Catalog.israel)
    (city : hit Catalog.jerusalem)
    (build : line Catalog.jerusalem)
    (crowd : inhabited Catalog.jerusalem)
    (openCity : ¬ walls Catalog.jerusalem) :
    scatters Catalog.gentile Catalog.judah ∧ scatters Catalog.gentile Catalog.israel ∧ hit Catalog.jerusalem ∧
    ¬ (∀ c, line c → inhabited c → walls c) := by
  exact ⟨people.1,people.2,city,fun rule => openCity (rule _ build crowd)⟩

/-! Zec.2.7 Zec.2.10 Zec.2.12 Zec.5.11 Zec.6.10 | jerusalem babylon judah | Must the two images of dwelling be located in the same land?
The daughter of Sion is called to flee Babylon. Judah and Jerusalem are chosen. The house for the vision of the vessel is to be built in Sennaar, indexed with Babylonia. In the following scene captives come out of Babylon. Distinguish that building site from the chosen city. -/
theorem houses (chosen : Talmud.Person → Catalog.Entry → Prop)
    (flee : Catalog.Entry → Catalog.Entry → Prop)
    (vessel exiles : Catalog.Entry → Prop)
    (call : flee Catalog.jerusalem Catalog.babylon)
    (choice : chosen Catalog.judah Catalog.jerusalem)
    (house : vessel Catalog.babylon)
    (arrival : exiles Catalog.babylon) :
    ∃ c land, chosen Catalog.judah c ∧ flee c land ∧ vessel land ∧ exiles land ∧ c ≠ land := by
  exact ⟨_,_,choice,call,house,arrival,by decide⟩

/-! Zec.3.1 Zec.3.2 Zec.3.3 Zec.3.6 Zec.3.7 Zec.3.8 Zec.3.9 Zec.6.11 | joshua-h3091j jehozadak satan jerusalem | What would a failure to keep the courts imply under the charge given to Jesus the high priest?
The priest is the son of Josedec. Satan is the adversary, and the answer recalls the choice of Jerusalem. Under the conditional promise accompanying the change of garments, failure to keep the courts would exclude the conjunction of walking in the ways and observing the charge. -/
theorem priest (father : Talmud.Person → Talmud.Person)
    (opposes : Catalog.Entry → Talmud.Person → Prop)
    (chosen : Catalog.Entry → Prop)
    (walks obeys keeps : Talmud.Person → Prop)
    (name : father Catalog.«joshua-h3091j» = Catalog.jehozadak)
    (accuser : opposes Catalog.satan Catalog.«joshua-h3091j»)
    (city : chosen Catalog.jerusalem)
    (charge : walks Catalog.«joshua-h3091j» → obeys Catalog.«joshua-h3091j» → keeps Catalog.«joshua-h3091j») :
    chosen Catalog.jerusalem ∧ ∃ p, father p = Catalog.jehozadak ∧ opposes Catalog.satan p ∧
    (¬ keeps p → ¬ (walks p ∧ obeys p)) := by
  exact ⟨city,_,name,accuser,fun no both => no (charge both.1 both.2)⟩

/-! Zec.3.9 Zec.4.6 Zec.4.7 Zec.4.8 Zec.4.9 Zec.4.10 | zerubbabel joshua-h3091j | Do the two mentions of seven eyes identify the same human participant?
The stone is set before the priest. The hands that laid the foundation will finish the work, and the plummet is seen with Zorobabel. The repeated number does not turn the builder into the priest. -/
theorem stone (lays finishes : Talmud.Person → Prop)
    (start : lays Catalog.zerubbabel)
    (endWork : finishes Catalog.zerubbabel) :
    let scenes := [(Catalog.«joshua-h3091j»,"stone",7),(Catalog.zerubbabel,"plummet",7)]
    (scenes.map (fun row => row.2.2)).eraseDups = [7] ∧ (scenes.map Prod.fst).Nodup ∧
    ∃ p, lays p ∧ finishes p ∧ p ≠ scenes[0].1 := by
  exact ⟨by decide,by decide,_,start,endWork,by decide⟩

/-! Zec.6.10 Zec.6.11 Zec.6.12 Zec.6.13 Zec.6.14 | heldai tobijah jedaiah-h3048j josiah-h2977h zephaniah-h6846i joshua-h3091j jehozadak | How many names change in the list concerning the crowns?
Compare Holdai with Helem and Josias with Hem. STEP assigns the same key to each pair. Tobias and Idaias keep their spelling and the last man is identified by Sophonias in both lists. The priest crowned is outside all four pairs. -/
theorem memorial :
    let arrived := [("Holdai",Catalog.heldai),("Tobias",Catalog.tobijah),("Idaias",Catalog.«jedaiah-h3048j»),("Josias",Catalog.«josiah-h2977h»)]
    let memory := [("Helem",Catalog.heldai),("Tobias",Catalog.tobijah),("Idaias",Catalog.«jedaiah-h3048j»),("Hem",Catalog.«josiah-h2977h»)]
    let changed := (arrived.zip memory).filter (fun p => p.1.1 != p.2.1)
    let fathers := [(Catalog.«josiah-h2977h»,Catalog.«zephaniah-h6846i»),(Catalog.«joshua-h3091j»,Catalog.jehozadak)]
    arrived.map Prod.snd = memory.map Prod.snd ∧ changed.map (fun p => p.1.2) = [Catalog.heldai,Catalog.«josiah-h2977h»] ∧
    (fathers.map Prod.fst).filter (arrived.map Prod.snd).contains = [Catalog.«josiah-h2977h»] ∧ (fathers.map Prod.snd).Nodup := by
  decide

/-! Zec.7.1 Zec.7.2 Zec.7.3 Zec.7.7 Zec.7.8 Zec.8.19 | sharezer-h8272h bethel regem-melech judah jerusalem negeb shephelah | Which fast in the list answers the delegation’s question?
The delegation of Sarasar and Rogommelech asks about the fifth month. STEP reads Bethel in the line about the house of God. The appeal recalls Jerusalem, the south and the plain. In the promised change for Judah the month under discussion is second among four. -/
theorem fast (asks : Talmud.Person → Catalog.Entry → Nat → Prop)
    (feast : Talmud.Person → Nat → Prop)
    (first : asks Catalog.«sharezer-h8272h» Catalog.bethel 5)
    (second : asks Catalog.«regem-melech» Catalog.bethel 5)
    (joy : ∀ m ∈ [4,5,7,10], feast Catalog.judah m) :
    [Catalog.jerusalem,Catalog.negeb,Catalog.shephelah].Nodup ∧ ∃ m, [4,5,7,10][1]? = some m ∧
    asks Catalog.«sharezer-h8272h» Catalog.bethel m ∧ asks Catalog.«regem-melech» Catalog.bethel m ∧ feast Catalog.judah m := by
  exact ⟨by decide,5,rfl,first,second,joy _ (by decide)⟩

/-! Zec.8.2 Zec.8.3 Zec.8.4 Zec.8.8 Zec.8.13 Zec.8.15 Zec.8.19 Zec.8.22 Zec.8.23 | judah israel gentile jerusalem | Does seeking a Jewish guide make the pilgrims the same group as the residents?
The promise addresses the houses of Judah and Israel. Jerusalem receives returning inhabitants and visitors from the nations. Count the ten visitors grasping one garment as a party with one guide, assuming the guide is additional. Their destination can be shared without merging the roles. -/
theorem languages (blessed : Talmud.Person → Prop)
    (visits : Catalog.Entry → Catalog.Entry → Prop)
    (guides : Talmud.Person → Catalog.Entry → Prop)
    (hosts : blessed Catalog.judah ∧ blessed Catalog.israel)
    (seek : visits Catalog.gentile Catalog.jerusalem)
    (skirt : guides Catalog.judah Catalog.gentile)
    (visitors : List Nat)
    (guide : Nat)
    (ten : visitors.length = 10)
    (apart : guide ∉ visitors)
    (diff : visitors.Nodup) :
    blessed Catalog.judah ∧ blessed Catalog.israel ∧ guides Catalog.judah Catalog.gentile ∧ visits Catalog.gentile Catalog.jerusalem ∧
    (List.cons guide visitors).Nodup ∧ (List.cons guide visitors).length = 11 := by
  exact ⟨hosts.1,hosts.2,skirt,seek,List.nodup_cons.mpr ⟨apart,diff⟩,by simp [ten]⟩

end Bible.ZechariahTemple

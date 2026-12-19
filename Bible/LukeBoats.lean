import Bible.Catalog

namespace Bible.LukeBoats

/-! Luk.5.1 Luk.5.2 Luk.5.3 Luk.5.4 | jesus chinnereth peter | Which of the two ships receives both instructions about distance from shore?
At Genesareth the crews are washing their nets. Jesus chooses Simon’s ship to address the crowd. He first asks to draw back a little and later tells Simon to go into the deep. The two instructions belong to successive phases of the same voyage. -/
theorem pulpit (lake : Talmud.Person → Catalog.Entry)
    (teaches sends : Talmud.Person → Talmud.Person → Prop)
    (offshore deep : Talmud.Person → Nat)
    (place : lake Catalog.jesus = Catalog.chinnereth)
    (choice : teaches Catalog.jesus Catalog.peter)
    (command : sends Catalog.jesus Catalog.peter)
    (dist : 0 < offshore Catalog.peter ∧ offshore Catalog.peter < deep Catalog.peter) :
    lake Catalog.jesus = Catalog.chinnereth ∧ ∃ owner, teaches Catalog.jesus owner ∧ sends Catalog.jesus owner ∧ 1 < deep owner := by
  exact ⟨place,_,choice,command,by omega⟩

/-! Luk.5.4 Luk.5.5 Luk.5.6 | peter jesus | Does a fruitless night set an upper bound for the next cast?
Simon reports that they took nothing through the night. He agrees to lower the net at Jesus’ word. The catch exceeds what the net can bear. Even with no estimate of its capacity, the later haul strictly exceeds the night’s total. -/
theorem nets (obeys : Talmud.Person → Talmud.Person → Prop)
    (night haul : Talmud.Person → Nat)
    (capacity : Nat)
    (response : obeys Catalog.peter Catalog.jesus)
    (noneTaken : night Catalog.peter = 0)
    (breaks : capacity < haul Catalog.peter) :
    ∃ p, obeys p Catalog.jesus ∧ night p < haul p := by
  exact ⟨_,response,by omega⟩

/-! Luk.5.6 Luk.5.7 Luk.5.10 | peter james john-g2491h | Why does sharing the catch across two boats still leave both in danger?
Simon signals the partners in the second ship, identified shortly afterward as James and John. Both boats are so full they are close to sinking. If each remaining margin is positive but below a common safety target, no redistribution of that same load can restore the target in both boats. -/
theorem partners (signals : Talmud.Person → Talmud.Person → Prop)
    (help : signals Catalog.peter Catalog.james ∧ signals Catalog.peter Catalog.«john-g2491h»)
    (a b target : Nat)
    (near : 0 < a ∧ a < target ∧ 0 < b ∧ b < target) :
    signals Catalog.peter Catalog.james ∧ signals Catalog.peter Catalog.«john-g2491h» ∧ 0 < a + b ∧ ¬ ∃ x y : Nat, x + y = a + b ∧ target ≤ x ∧ target ≤ y := by
  exact ⟨help.1,help.2,by omega,by rintro ⟨x,y,h⟩; omega⟩

/-! Luk.5.7 Luk.5.8 Luk.5.9 Luk.5.10 Luk.5.11 | james zebedee john-g2491h peter jesus | Who is addressed in the singular, and who follows once the boats reach shore?
Peter asks Jesus to depart. Astonishment includes James and John, sons of Zebedee. The reassurance and the promise of catching men are addressed to Simon. At the landing the three named partners belong to the group that leaves everything and follows. -/
theorem shore (son follows : Talmud.Person → Talmud.Person → Prop)
    (called amazed : Talmud.Person → Prop)
    (family : son Catalog.james Catalog.zebedee ∧ son Catalog.«john-g2491h» Catalog.zebedee)
    (reply : called Catalog.peter)
    (witnesses : ∀ p ∈ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»], amazed p ∧ follows p Catalog.jesus) :
    called Catalog.peter ∧ amazed Catalog.peter ∧ follows Catalog.peter Catalog.jesus ∧ (∀ p ∈ [Catalog.james,Catalog.«john-g2491h»], son p Catalog.zebedee ∧ amazed p ∧ follows p Catalog.jesus) := by
  refine ⟨reply,(witnesses _ (by simp : Catalog.peter ∈ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»])).1,(witnesses _ (by simp : Catalog.peter ∈ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»])).2,?_⟩
  intro p hp
  exact ⟨by simp at hp; rcases hp with rfl | rfl; exact family.1; exact family.2,witnesses p (List.mem_cons_of_mem _ hp)⟩

/-! Luk.5.12 Luk.5.13 Luk.5.14 Luk.5.15 Luk.5.16 Lev.14.2 Lev.14.3 Lev.14.4 | jesus leper-cleansed moses | What can be inferred from the spreading report about the instruction given to the leper?
Jesus wills the cleansing, directs the man to the priest with the offering prescribed by Moses and charges him to tell no one. The report nonetheless spreads while Jesus withdraws to pray. The spread alone does not identify the healed man as its source. -/
theorem report (cleans : Talmud.Person → Talmud.Person → Prop)
    (rule : Talmud.Person → Talmud.Person → Prop)
    (news : Prop)
    (cured : cleans Catalog.jesus Catalog.«leper-cleansed»)
    (rite : rule Catalog.moses Catalog.«leper-cleansed»)
    (spread : news) :
    ∃ p, cleans Catalog.jesus p ∧ rule Catalog.moses p ∧ ∃ speaks : Talmud.Person → Prop, ¬ (news → speaks p) := by
  exact ⟨_,cured,rite,fun _ => False,fun h => h spread⟩

/-! Luk.5.17 Luk.5.18 Luk.5.19 Luk.5.20 | pharisee galilee judea jerusalem bearers-of-bed paralytic-on-bed jesus | How does lowering the bed solve the particular obstacle the bearers face?
Pharisees and teachers are present from Galilee, Judea and Jerusalem. Unable to reach Jesus through the crowd, the men go up and lower the paralytic through the tiles. Their second route achieves the same objective without making the first route passable. -/
theorem roof (attend : Catalog.Entry → Prop)
    (origins : List Catalog.Entry)
    (crowd : attend Catalog.pharisee ∧ origins = [Catalog.galilee,Catalog.judea,Catalog.jerusalem])
    (carried : Catalog.Entry → Talmud.Person → Prop)
    (door : Talmud.Person → Prop)
    (beforeJesus : Talmud.Person → Talmud.Person → Prop)
    (bed : carried Catalog.«bearers-of-bed» Catalog.«paralytic-on-bed»)
    (blocked : ¬ door Catalog.«paralytic-on-bed»)
    (lowered : beforeJesus Catalog.«paralytic-on-bed» Catalog.jesus) :
    attend Catalog.pharisee ∧ origins.length = 3 ∧ ∃ p, carried Catalog.«bearers-of-bed» p ∧ beforeJesus p Catalog.jesus ∧ ¬ door p := by
  exact ⟨crowd.1,by rw [crowd.2]; rfl,_,bed,lowered,blocked⟩

/-! Luk.5.20 Luk.5.21 Luk.5.22 Luk.5.23 Luk.5.24 Luk.5.25 Luk.5.26 | pharisee jesus paralytic-on-bed | Which part of the reply to the Pharisees can the observers check immediately?
Jesus answers the objection about forgiveness by commanding the paralytic to rise, take his bed and go home. Those actions supply the visible sign. The step from that sign to authority to forgive uses the link Jesus proposes, which is a separate premise. -/
theorem visible (objects : Catalog.Entry → Prop)
    (orders : Talmud.Person → Talmud.Person → Prop)
    (rises carries home : Talmud.Person → Prop)
    (authority : Talmud.Person → Prop)
    (charge : objects Catalog.pharisee)
    (words : orders Catalog.jesus Catalog.«paralytic-on-bed»)
    (seen : rises Catalog.«paralytic-on-bed» ∧ carries Catalog.«paralytic-on-bed» ∧ home Catalog.«paralytic-on-bed»)
    (sign : ∀ a p, orders a p → rises p → carries p → home p → authority a) :
    objects Catalog.pharisee ∧ authority Catalog.jesus := by
  exact ⟨charge,sign _ _ words seen.1 seen.2.1 seen.2.2⟩

/-! Luk.5.27 Luk.5.28 Luk.5.29 Luk.5.30 Luk.5.31 Luk.5.32 | matthew jesus pharisee | What two roles does Levi take after leaving the customs house?
Levi follows and then gives a feast in his house. The Pharisees’ complaint about the guests elicits the physician comparison. Under the stated mission of calling sinners to penance, the very class of guests named in the objection can be among those sought. -/
theorem feast (follows hosts : Talmud.Person → Talmud.Person → Prop)
    (complaint : Catalog.Entry → Prop)
    (guest sinner sought : Nat → Prop)
    (levi : follows Catalog.matthew Catalog.jesus ∧ hosts Catalog.matthew Catalog.jesus)
    (objection : complaint Catalog.pharisee)
    (table : ∃ i, guest i ∧ sinner i)
    (mission : ∀ i, sinner i → sought i) :
    (∃ p, follows p Catalog.jesus ∧ hosts p Catalog.jesus) ∧ complaint Catalog.pharisee ∧ ∃ i, guest i ∧ sought i := by
  obtain ⟨i,g,s⟩ := table
  exact ⟨⟨_,levi⟩,objection,i,g,mission i s⟩

/-! Luk.5.33 Luk.5.34 Luk.5.35 | john pharisee | Can the answer about the bridegroom support the same fasting practice at both times?
John’s disciples and those of the Pharisees supply examples of frequent fasting. The answer distinguishes the time of the bridegroom’s presence from the days after his removal. Assigning different practices to those two occasions rules out a constant practice for the guests. -/
theorem fast (frequent : Talmud.Person → Prop)
    (school : Catalog.Entry → Prop)
    (fasting : Nat → Prop)
    (now later : Nat)
    (comparison : frequent Catalog.john ∧ school Catalog.pharisee)
    (presence : ¬ fasting now)
    (absence : fasting later) :
    frequent Catalog.john ∧ school Catalog.pharisee ∧ later ≠ now ∧ ¬ ∀ t, fasting t := by
  grind

/-! Luk.5.36 Luk.5.37 Luk.5.38 Luk.5.39 |  | Does preserving the new wine in new bottles settle the drinker’s preference?
The garment image describes both damage and a mismatch. The wine image supplies a pairing that saves both contents and container. The last saying gives the old wine drinker’s immediate preference. Successful preservation can coexist with reluctance to choose the new wine. -/
theorem containers (newBottle keepsWine keepsBottle wantsNew : Prop)
    (burst : ¬ newBottle → ¬ keepsWine ∧ ¬ keepsBottle)
    (preserve : newBottle → keepsWine ∧ keepsBottle)
    (drinker : ¬ wantsNew) :
    (newBottle ↔ keepsWine ∧ keepsBottle) ∧ (newBottle → ¬ (keepsWine → wantsNew)) := by
  grind

end Bible.LukeBoats

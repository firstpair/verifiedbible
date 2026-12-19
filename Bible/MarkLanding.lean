import Bible.Catalog

namespace Bible.MarkLanding

/-! Mrk.5.1 Mrk.5.2 Mrk.5.3 Mrk.5.4 Mrk.5.5 Mrk.5.6 | jesus gerasa man-gerasa | What has changed when the man runs to Jesus at the landing?
The boat arrives in the Gerasene country. Earlier attempts to restrain the man in the tombs broke down repeatedly. Now the movement is his own. A record of broken restraints and a voluntary approach can concern a single person at two different times. -/
theorem meeting (lands : Talmud.Person → Catalog.Entry)
    (approach : Talmud.Person → Talmud.Person → Nat)
    (broken : Talmud.Person → Nat → Prop)
    (shore : lands Catalog.jesus = Catalog.gerasa)
    (past : ∃ i j, i < j ∧ broken Catalog.«man-gerasa» i ∧ broken Catalog.«man-gerasa» j ∧ j < approach Catalog.«man-gerasa» Catalog.jesus) :
    lands Catalog.jesus = Catalog.gerasa ∧ ∃ i, broken Catalog.«man-gerasa» i ∧ i + 2 ≤ approach Catalog.«man-gerasa» Catalog.jesus := by
  obtain ⟨i,j,h,b,_,e⟩ := past
  exact ⟨shore,i,b,by omega⟩

/-! Mrk.5.6 Mrk.5.7 Mrk.5.8 Mrk.5.9 Mrk.5.10 Mrk.5.15 Luk.8.30 Luk.8.36 | man-gerasa jesus legion | Does the reply “Legion” supply the personal name of the man?
Jesus addresses the spirit and asks for a name. The answer is explained by plurality. Luke likewise reports healing from the legion. In a typed record the name of the spirits occupies a different field from the identity of the man who approaches Jesus and is later seen sitting. -/
theorem legion (approaches : Talmud.Person → Talmud.Person → Prop)
    (afflicts : Catalog.Entry → Talmud.Person → Prop)
    (many : Catalog.Entry → Prop)
    (ran : approaches Catalog.«man-gerasa» Catalog.jesus)
    (answer : afflicts Catalog.legion Catalog.«man-gerasa» ∧ many Catalog.legion) :
    ∃ p : Talmud.Person, approaches p Catalog.jesus ∧ ∃ group : Catalog.Entry, many group ∧ afflicts group p := by
  exact ⟨_,ran,_,answer.2,answer.1⟩

/-! Mrk.5.10 Mrk.5.11 Mrk.5.12 Mrk.5.13 | jesus legion | What does the approximate figure at the water’s edge count?
Jesus grants the request to enter the swine. The herd rushes into the sea. The approximate two thousand applies to the swine. Even in a model requiring at least one spirit per animal, a herd of that size can accommodate two different totals of spirits. -/
theorem herd (permits : Talmud.Person → Catalog.Entry → Prop)
    (leave : permits Catalog.jesus Catalog.legion)
    (animals : Nat)
    (positive : 0 < animals) :
    permits Catalog.jesus Catalog.legion ∧ ∃ a b, animals ≤ a ∧ animals ≤ b ∧ a < b ∧ b = 2 * animals := by
  exact ⟨leave,animals,2 * animals,by omega,by omega,by omega,rfl⟩

/-! Mrk.5.13 Mrk.5.14 Mrk.5.15 Mrk.5.16 Mat.8.32 Mat.8.33 Mat.8.34 Luk.8.33 Luk.8.34 Luk.8.35 Luk.8.36 | herdsmen-gerasa man-gerasa jesus two-gerasa | How does news of the loss reach people away from the shore?
In all three accounts the keepers run and report. Matthew adds the two men to the report. Mark and Luke describe people coming to see the man and hearing the witnesses. The movement of the keepers from the herd precedes the movement of the hearers toward Jesus. -/
theorem keepers (flight report : Catalog.Entry → Nat)
    (seen : Talmud.Person → Talmud.Person → Nat)
    (two : Catalog.Entry → Catalog.Entry → Prop)
    (away : flight Catalog.«herdsmen-gerasa» ≤ report Catalog.«herdsmen-gerasa»)
    (news : report Catalog.«herdsmen-gerasa» < seen Catalog.«man-gerasa» Catalog.jesus)
    (detail : two Catalog.«herdsmen-gerasa» Catalog.«two-gerasa») :
    ∃ g, two g Catalog.«two-gerasa» ∧ flight g < seen Catalog.«man-gerasa» Catalog.jesus := by
  exact ⟨_,detail,Nat.lt_of_le_of_lt away news⟩

/-! Mrk.5.15 Mrk.5.16 Mrk.5.17 Mrk.5.18 Mrk.5.19 Mrk.5.20 Luk.8.38 Luk.8.39 | jesus man-gerasa decapolis | Are the requests at the second embarkation compatible with one another?
The people ask Jesus to leave. The recovered man asks to go with him. The departure satisfies the first request. Sending the man to his friends declines the second and leads to a report in the Decapolis. Luke describes the same request and the later report throughout the city. The boat is the point where their paths diverge. -/
theorem embarkation (leaves aboard : Talmud.Person → Prop)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (reports : Talmud.Person → Catalog.Entry → Prop)
    (sailed : leaves Catalog.jesus ∧ aboard Catalog.jesus)
    (appeal : asks Catalog.«man-gerasa» Catalog.jesus)
    (sent : ¬ aboard Catalog.«man-gerasa» ∧ reports Catalog.«man-gerasa» Catalog.decapolis) :
    leaves Catalog.jesus ∧ ¬ (∀ p, asks p Catalog.jesus → aboard p) ∧ ∃ p, reports p Catalog.decapolis ∧ p ≠ Catalog.jesus := by
  exact ⟨sailed.1,fun h => sent.1 (h _ appeal),_,sent.2,by decide⟩

/-! Mrk.5.21 Mrk.5.22 Mrk.5.23 Mrk.5.24 Mrk.5.25 Mrk.5.35 Mrk.5.36 | jairus daughter-jairus jesus woman-twelve-years | Which journey has already begun when news comes from the house?
After Jesus crosses back, Jairus asks him to come while his daughter is still alive. The encounter with the woman intervenes on the way. The report of death follows that first request and precedes the instruction to believe. Reporting a death later does not change what the father asked initially. -/
theorem interruption (landing asks encountered news : Talmud.Person → Nat)
    (father : Talmud.Person → Talmud.Person → Prop)
    (child : father Catalog.jairus Catalog.«daughter-jairus»)
    (sea : landing Catalog.jesus ≤ asks Catalog.jairus)
    (road : asks Catalog.jairus < encountered Catalog.«woman-twelve-years»)
    (report : encountered Catalog.«woman-twelve-years» < news Catalog.«daughter-jairus») :
    ∃ p, father p Catalog.«daughter-jairus» ∧ landing Catalog.jesus ≤ asks p ∧ asks p + 2 ≤ news Catalog.«daughter-jairus» := by
  exact ⟨_,child,sea,by omega⟩

/-! Mrk.5.25 Mrk.5.26 Mrk.5.27 Mrk.5.28 Mrk.5.29 Mrk.5.30 | woman-twelve-years jesus | How does the woman’s prediction relate to her own observation?
The woman has spent everything and grown worse over twelve years. She predicts recovery upon touching Jesus’ garment and then experiences the change herself. The implication can be applied to this event without turning her prediction into a rule for every touch in the crowd. -/
theorem garment (touches : Talmud.Person → Talmud.Person → Prop)
    (wellBefore wellAfter : Talmud.Person → Prop)
    (history : ¬ wellBefore Catalog.«woman-twelve-years»)
    (hope : touches Catalog.«woman-twelve-years» Catalog.jesus → wellAfter Catalog.«woman-twelve-years»)
    (act : touches Catalog.«woman-twelve-years» Catalog.jesus) :
    ∃ p, ¬ wellBefore p ∧ touches p Catalog.jesus ∧ wellAfter p := by
  exact ⟨_,history,act,hope act⟩

/-! Mrk.5.30 Mrk.5.31 Mrk.5.32 Mrk.5.33 Mrk.5.34 | woman-twelve-years jesus | What distinguishes the answer to the question about the touch from ordinary pressure in a crowd?
The disciples appeal to the throng. Jesus continues looking and the woman comes forward to tell the truth. If more than one person makes contact but only she gives this testimony, contact cannot characterize the answer uniquely. -/
theorem crowd (touches tells : Talmud.Person → Talmud.Person → Prop)
    (crowd : ∃ p, p ≠ Catalog.«woman-twelve-years» ∧ touches p Catalog.jesus)
    (reply : tells Catalog.«woman-twelve-years» Catalog.jesus)
    (one : ∀ p, tells p Catalog.jesus → p = Catalog.«woman-twelve-years») :
    tells Catalog.«woman-twelve-years» Catalog.jesus ∧ ¬ (∀ p, touches p Catalog.jesus → tells p Catalog.jesus) := by
  grind

/-! Mrk.5.35 Mrk.5.36 Mrk.5.37 Mrk.5.38 Mrk.5.39 Mrk.5.40 | peter james john-g2491h jairus jesus daughter-jairus | Who can be counted in the smaller company taken into the room?
After Jesus speaks to Jairus, three disciples are admitted to follow. The parents join them in the room after the mourners are put out. Counting the disciples and parents yields five besides Jesus and the girl. The calculation assumes the mother is distinct from the four named companions. -/
theorem room (mother : Talmud.Person)
    (other : mother ∉ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.jairus,Catalog.jesus,Catalog.«daughter-jairus»]) :
    let company := mother :: [Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.jairus]
  company.length = 5 ∧ (company ++ [Catalog.jesus,Catalog.«daughter-jairus»]).Nodup := by
  refine ⟨rfl,List.nodup_cons.mpr ⟨other,by decide⟩⟩

/-! Mrk.5.25 Mrk.5.34 Mrk.5.39 Mrk.5.40 Mrk.5.41 Mrk.5.42 Mrk.5.43 | woman-twelve-years daughter-jairus | Which two spans of twelve years meet in this story?
The woman is addressed as daughter after twelve years of illness. The girl in the house is Jairus’s daughter and is twelve years old when she rises and walks. The order to give her food and the instruction about publicity concern the girl. Equal durations do not identify the two people. -/
theorem twelve (age illFor : Talmud.Person → Nat)
    (feed : Talmud.Person → Prop)
    (years : illFor Catalog.«woman-twelve-years» = 12 ∧ age Catalog.«daughter-jairus» = 12)
    (food : feed Catalog.«daughter-jairus») : ∃ p q, p ≠ q ∧ illFor p = age q ∧ feed q := by
  exact ⟨Catalog.«woman-twelve-years»,_,by decide,years.1.trans years.2.symm,food⟩

end Bible.MarkLanding

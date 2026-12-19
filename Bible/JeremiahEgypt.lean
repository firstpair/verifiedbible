import Bible.Catalog

namespace Bible.JeremiahEgypt

/-! Jer.42.1 Jer.42.2 Jer.42.3 Jer.42.4 Jer.42.5 Jer.42.6 | johanan kareah jeremiah jezaniah hoshaiah | Can the petitioners reserve a right to refuse an unwelcome direction?
Johanan and Jezonias, identified by their fathers Caree and Osaias, approach Jeremias with the remnant. Jeremias undertakes full disclosure. The answer promises obedience whether the direction seems good or evil. Those two cases exhaust the possible evaluations. -/
theorem unqualified (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (likes obeys : Nat → Prop)
    (party : asks Catalog.johanan Catalog.kareah Catalog.jeremiah ∧ asks Catalog.jezaniah Catalog.hoshaiah Catalog.jeremiah)
    (good : ∀ n, likes n → obeys n)
    (bad : ∀ n, ¬ likes n → obeys n) :
    asks Catalog.johanan Catalog.kareah Catalog.jeremiah ∧ asks Catalog.jezaniah Catalog.hoshaiah Catalog.jeremiah ∧ ∀ n, obeys n := by
  refine ⟨party.1,party.2,?_⟩
  intro n
  by_cases h : likes n
  · exact good n h
  · exact bad n h

/-! Jer.42.7 Jer.42.8 Jer.42.9 Jer.42.10 Jer.42.11 Jer.42.12 | jeremiah johanan kareah israel babylon | How early can the promise of safety from the king of Babylon have reached the petitioners?
After ten days the word comes to Jeremias. He calls Johanan son of Caree and the others to hear Israel’s God promise mercy if they stay. Taking the reception of the answer as a lower bound on its announcement preserves the waiting interval. -/
theorem tenDays (request : Nat)
    (receipt : Talmud.Person → Nat)
    (answer : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (waited : receipt Catalog.jeremiah = request + 10)
    (thenCalled : receipt Catalog.jeremiah ≤ answer Catalog.johanan Catalog.kareah Catalog.israel Catalog.babylon) :
    10 ≤ answer Catalog.johanan Catalog.kareah Catalog.israel Catalog.babylon - request := by
  omega

/-! Jer.42.13 Jer.42.14 Jer.42.15 Jer.42.16 Jer.42.17 Jer.42.18 | israel jerusalem judah egypt | What becomes of the two reasons given for settling in Egypt?
The remnant of Juda wants a place without sword or hunger. The answer in the name of Israel’s God recalls Jerusalem and carries both dangers to the proposed destination. Hence the plan cannot achieve either advertised exclusion under those terms. -/
theorem pursuingSword (settle : Talmud.Person → Catalog.Entry → Prop)
    (sword hunger : Catalog.Entry → Prop)
    (recalls : Talmud.Person → Catalog.Entry → Prop)
    (exampleCity : recalls Catalog.israel Catalog.jerusalem)
    (warning : settle Catalog.judah Catalog.egypt → sword Catalog.egypt ∧ hunger Catalog.egypt) :
    recalls Catalog.israel Catalog.jerusalem ∧ (¬ sword Catalog.egypt ∨ ¬ hunger Catalog.egypt → ¬ settle Catalog.judah Catalog.egypt) := by
  grind

/-! Jer.42.19 Jer.42.20 Jer.42.21 Jer.42.22 Jer.42.5 Jer.42.6 | judah egypt | Where does the promised obedience break down?
The answer forbidding the remnant of Juda to enter Egypt has been declared. Once the hearers disregard that particular instruction their unconditional pledge fails, regardless of their attitude to other directions. -/
theorem selfDeception (given obeyed : Talmud.Person → Catalog.Entry → Prop)
    (declared : given Catalog.judah Catalog.egypt)
    (refusal : ¬ obeyed Catalog.judah Catalog.egypt) :
    ¬ ∀ c, given Catalog.judah c → obeyed Catalog.judah c := by
  grind

/-! Jer.43.1 Jer.43.2 Jer.43.3 Jer.43.4 Jer.42.1 | jezaniah hoshaiah johanan kareah jeremiah judah egypt | What changes between the petitioners’ list and the reply accusing Jeremias?
The Douay gives Jezonias son of Osaias first and Azarias son of Osaias in the reply. The directory uses one entry for the two readings. Projecting to the indexed people preserves the two pairs, while keeping the spelling field exposes the difference. Johanan of Juda opposes the warning against Egypt in the reply. -/
theorem twoForms :
    let speakers := fun s : String => (s,(Catalog.jezaniah,Catalog.hoshaiah),(Catalog.johanan,Catalog.kareah))
  let reply := (Catalog.jeremiah,Catalog.judah,Catalog.egypt,speakers "Azarias")
  reply.2.2.2.2 = (speakers "Jezonias").2 ∧ reply.2.2.2.1 ≠ (speakers "Jezonias").1 := by
  decide

/-! Jer.43.2 Jer.43.3 Jer.43.4 | johanan baruch neriah chaldea babylon judah | Does refusal to stay in Juda establish the charge against Baruch?
Johanan and his companions attribute the message to Baruch son of Nerias and allege a plan to hand them to the Chaldeans for removal to Babylon. The allegation and their refusal can both be recorded without endorsing the alleged plan. -/
theorem allegation :
    ∃ accuses : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop, ∃ plots stays : Talmud.Person → Talmud.Person → Prop, accuses Catalog.johanan Catalog.baruch Catalog.neriah Catalog.chaldea Catalog.babylon ∧ ¬ stays Catalog.johanan Catalog.judah ∧ ¬ plots Catalog.baruch Catalog.johanan := by
  exact ⟨fun _ _ _ _ _ => True,fun _ _ => False,fun _ _ => False,trivial,id,id⟩

/-! Jer.43.4 Jer.43.5 Jer.43.6 Jer.43.7 Jer.43.8 | nebuzaradan gedaliah ahikam shaphan johanan kareah jeremiah baruch neriah judah egypt tahpanhes | Who is among the people actually taken to Taphnis?
Johanan son of Caree leads the remnant from Juda into Egypt. The list recalls those entrusted by Nabuzardan to Godolias son of Ahicam son of Saphan and expressly includes Jeremias and Baruch son of Nerias. The next word comes to Jeremias there. -/
theorem arrival :
    let earlier := (Catalog.nebuzaradan,Catalog.gedaliah,Catalog.ahikam,Catalog.shaphan)
  let party := ((Catalog.johanan,Catalog.kareah),[Catalog.jeremiah,Catalog.baruch],Catalog.neriah)
  let route := (Catalog.judah,Catalog.egypt,Catalog.tahpanhes)
  earlier.2.1 ∉ party.2.1 ∧ Catalog.jeremiah ∈ party.2.1 ∧ Catalog.baruch ∈ party.2.1 ∧ route.2.2 = Catalog.tahpanhes := by
  decide

/-! Jer.43.8 Jer.43.9 Jer.43.10 Jer.43.11 | israel jeremiah hophra judah tahpanhes nebuchadnezzar babylon egypt | Which spot underlies the predicted throne?
In Taphnis Jeremias is to hide stones at Pharaoh’s house in sight of the men of Juda. The message of Israel’s God assigns a future throne over them to Nabuchodonosor of Babylon in Egypt. The sign requires a common site across a change of ruler. -/
theorem stones (stones : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (throne : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (announces : Talmud.Person → Nat → Prop)
    (sign : announces Catalog.israel (stones Catalog.jeremiah Catalog.hophra Catalog.judah Catalog.tahpanhes))
    (over : throne Catalog.nebuchadnezzar Catalog.babylon Catalog.egypt = stones Catalog.jeremiah Catalog.hophra Catalog.judah Catalog.tahpanhes) :
    announces Catalog.israel (throne Catalog.nebuchadnezzar Catalog.babylon Catalog.egypt) := by
  rw [over]
  exact sign

/-! Jer.43.11 Jer.43.12 Jer.43.13 | on egypt | What does the specific mention of the house of the sun add to the general warning?
The warning about Egyptian temples is followed by the breaking of statues at the house of the sun, indexed as On. A rule covering temples within Egypt applies to that site under the location reading. The claim of a peaceful departure does not undo that judgment. -/
theorem sun (site : Catalog.Entry → Catalog.Entry → Prop)
    (burns : Catalog.Entry → Prop)
    (peaceful : Prop)
    (location : site Catalog.on Catalog.egypt)
    (warning : ∀ t, site t Catalog.egypt → burns t) :
    peaceful → peaceful ∧ burns Catalog.on := by
  grind

/-! Jer.44.1 Jer.44.2 Jer.44.3 Jer.44.4 Jer.44.5 Jer.44.6 | migdol tahpanhes memphis pathros jeremiah judah egypt israel jerusalem | Why cannot the audience in Egypt be restricted to the place of the stones?
The word of Jeremias names Magdal, Taphnis, Memphis and Phatures, then recalls what the God of Israel did in Jerusalem and Juda. The address includes the first and last places even if attention has previously centred on Taphnis. -/
theorem addresses (toTown : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (warning : Talmud.Person → Catalog.Entry → Prop)
    (scope : ∀ c ∈ [Catalog.migdol,Catalog.tahpanhes,Catalog.memphis,Catalog.pathros], toTown Catalog.jeremiah Catalog.judah Catalog.egypt c)
    (past : warning Catalog.israel Catalog.jerusalem) :
    warning Catalog.israel Catalog.jerusalem ∧ toTown Catalog.jeremiah Catalog.judah Catalog.egypt Catalog.migdol ∧ toTown Catalog.jeremiah Catalog.judah Catalog.egypt Catalog.pathros := by
  exact ⟨past,scope _ (by simp),scope _ (by simp)⟩

/-! Jer.44.7 Jer.44.8 Jer.44.9 Jer.44.10 | israel judah jerusalem egypt | Why does moving to Egypt fail to remove the charge concerning the streets of Jerusalem?
The appeal to Juda in Israel’s name links earlier conduct in the capital with renewed offerings in the new country. If repentance excludes repeating that practice in any land, one instance in Egypt defeats the claim even after departure. -/
theorem memory (warns : Talmud.Person → Talmud.Person → Prop)
    (acts : Talmud.Person → Catalog.Entry → Prop)
    (repents : Talmud.Person → Prop)
    (appeal : warns Catalog.israel Catalog.judah)
    (past : acts Catalog.judah Catalog.jerusalem)
    (now : acts Catalog.judah Catalog.egypt)
    (test : repents Catalog.judah → ¬ acts Catalog.judah Catalog.egypt) :
    warns Catalog.israel Catalog.judah ∧ acts Catalog.judah Catalog.jerusalem ∧ ¬ repents Catalog.judah := by
  grind

/-! Jer.44.11 Jer.44.12 Jer.44.13 Jer.44.14 Jer.44.26 Jer.44.27 Jer.44.28 | israel jerusalem egypt judah | How can the announcement of no return except by flight coexist with a few returning?
The warning to Juda in Egypt recalls the visitation of Jerusalem. The exception is restrictive. All returnees have fled, and a few are said to come home. With one actual returnee the two claims entail at least one fugitive, without guaranteeing return to every fugitive. -/
theorem few (warning : Talmud.Person → Catalog.Entry → Prop)
    (returns : Nat → Catalog.Entry → Talmud.Person → Prop)
    (flees : Nat → Prop)
    (precedent : warning Catalog.israel Catalog.jerusalem)
    (only : ∀ i, returns i Catalog.egypt Catalog.judah → flees i)
    (someBack : ∃ i, returns i Catalog.egypt Catalog.judah) :
    warning Catalog.israel Catalog.jerusalem ∧ ∃ i, flees i ∧ returns i Catalog.egypt Catalog.judah := by
  grind

/-! Jer.44.15 Jer.44.16 Jer.44.17 Jer.44.18 Jer.44.19 | pathros egypt jeremiah judah jerusalem | Does the reported change in prosperity identify its cause?
The respondents to Jeremias in Phatures in Egypt recall offerings in Juda and Jerusalem while food was abundant. They report lack after they ceased. Both phases fit a model where an independent change in supplies determines abundance. The sequence alone cannot exclude it. -/
theorem sequence (responds : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (offerings : Talmud.Person → Catalog.Entry → Bool → Prop)
    (answer : responds Catalog.pathros Catalog.egypt Catalog.jeremiah)
    (times : offerings Catalog.judah Catalog.jerusalem true ∧ ¬ offerings Catalog.judah Catalog.jerusalem false) :
    responds Catalog.pathros Catalog.egypt Catalog.jeremiah ∧ ∃ supplies : Bool → Prop, supplies true ∧ ¬ supplies false ∧ ∀ t, supplies t ↔ offerings Catalog.judah Catalog.jerusalem t := by
  refine ⟨answer,fun t => t = true,rfl,by decide,?_⟩
  intro t
  cases t <;> simp [times.1,times.2]

/-! Jer.44.20 Jer.44.21 Jer.44.22 Jer.44.23 Jer.44.24 Jer.44.25 | jeremiah judah jerusalem israel egypt | What does the reply of Jeremias concede about the performance of vows?
The earlier offerings in Juda and Jerusalem are recalled as cause for judgment. In Egypt the people are said to have carried out the vows they made. In the reply in Israel’s name that performance is consistent with continuing guilt. -/
theorem vows (recalls : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (vow kept : Talmud.Person → Catalog.Entry → Prop)
    (warned : Talmud.Person → Talmud.Person → Prop)
    (past : recalls Catalog.jeremiah Catalog.judah Catalog.jerusalem)
    (charge : warned Catalog.israel Catalog.judah)
    (act : vow Catalog.judah Catalog.egypt ∧ kept Catalog.judah Catalog.egypt) :
    recalls Catalog.jeremiah Catalog.judah Catalog.jerusalem ∧ ¬ (∀ p c, vow p c → kept p c → ¬ warned Catalog.israel p) := by
  grind

/-! Jer.44.26 Jer.44.27 Jer.44.28 Jer.44.29 Jer.44.30 | hophra egypt zedekiah judah nebuchadnezzar babylon | What is shared by the fates of Ephree and Sedecias in the sign?
The sign compares the king of Egypt with the king of Juda handed to Nabuchodonosor of Babylon. The common property is delivery to an enemy seeking the king’s life. The comparison supplies no need to name the same adversary for both. -/
theorem pharaoh (rules : Talmud.Person → Catalog.Entry → Prop)
    (overHouse : Talmud.Person → Talmud.Person → Prop)
    (seeks receives : Talmud.Person → Talmud.Person → Prop)
    (setting : rules Catalog.hophra Catalog.egypt ∧ overHouse Catalog.zedekiah Catalog.judah ∧ rules Catalog.nebuchadnezzar Catalog.babylon)
    (earlier : seeks Catalog.nebuchadnezzar Catalog.zedekiah ∧ receives Catalog.nebuchadnezzar Catalog.zedekiah)
    (sign : ∃ a, seeks a Catalog.hophra ∧ receives a Catalog.hophra) :
    rules Catalog.hophra Catalog.egypt ∧ overHouse Catalog.zedekiah Catalog.judah ∧ rules Catalog.nebuchadnezzar Catalog.babylon ∧ ∀ k ∈ [Catalog.zedekiah,Catalog.hophra], ∃ a, seeks a k ∧ receives a k := by
  refine ⟨setting.1,setting.2.1,setting.2.2,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨_,earlier⟩
  · exact sign

/-! Jer.45.1 Jer.36.1 Jer.36.4 | jeremiah baruch neriah jehoiakim josiah judah | Does the placement of the address to Baruch after the flight supply a later regnal date?
The short address explicitly returns to the fourth year of Joakim son of Josias in Juda and to Baruch son of Nerias taking the words of Jeremias. Its stated date agrees with the earlier dictation heading despite the different positions of the chapters. -/
theorem scribe :
    let record := (Catalog.jeremiah,Catalog.baruch,Catalog.neriah,Catalog.jehoiakim,Catalog.josiah,Catalog.judah,4)
  let chapters := [(36,record),(45,record)]
  (chapters.map Prod.fst) = [36,45] ∧ chapters.map Prod.snd = [record,record] ∧ (36 : Nat) < 45 := by
  exact ⟨rfl,rfl,by decide⟩

/-! Jer.45.2 Jer.45.3 Jer.45.4 Jer.45.5 Jer.39.18 | israel baruch ebed-melech | What do the assurances to Baruch and Abdemelech have in common?
Baruch laments his weariness and is told to desist from seeking great things. The message of Israel’s God promises him his life wherever he goes. The Ethiopian had also received a promise of life. The shared assurance concerns survival and need not imply ease. -/
theorem life (assures : Talmud.Person → Talmud.Person → Prop)
    (weary : Talmud.Person → Prop)
    (scribe : assures Catalog.israel Catalog.baruch ∧ weary Catalog.baruch)
    (rescuer : assures Catalog.israel Catalog.«ebed-melech») :
    assures Catalog.israel Catalog.«ebed-melech» ∧ ¬ (∀ p, assures Catalog.israel p → ¬ weary p) := by
  grind

end Bible.JeremiahEgypt

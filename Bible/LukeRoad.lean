import Bible.Catalog

namespace Bible.LukeRoad

/-! Luk.9.1 Luk.9.2 Luk.9.3 Luk.9.4 Luk.9.5 Luk.9.6 |  | How many coats can a company of twelve carry under the instructions for the journey?
The twelve receive authority to heal and a commission to preach. The instructions exclude a staff, bag, bread and money, and disallow a second coat. With the company divided between those with a coat and those without, the total cannot exceed twelve. Reception determines whether they stay or depart. -/
theorem travelling (clothed withoutCoat coats : Nat)
    (twelve : clothed + withoutCoat = 12)
    (one : coats = clothed) : coats ≤ 12 ∧ (coats = 12 ↔ withoutCoat = 0) := by
  omega

/-! Luk.9.7 Luk.9.8 Luk.9.9 Luk.9.18 Luk.9.19 Luk.9.20 | herod john elijah peter jesus | How much of the answer to Jesus’ first question has already reached Herod?
Reports to Herod name John, Elias and one of the old prophets. Herod recalls beheading John. The disciples give the same named alternatives before Peter gives his own answer about Jesus. John here is the Baptist. The report that he has risen is represented as a report. -/
theorem voices (heard : Talmud.Person → Talmud.Person → Prop)
    (named : Talmud.Person → Prop)
    (beheaded confesses : Talmud.Person → Talmud.Person → Prop)
    (palace : heard Catalog.herod Catalog.john ∧ heard Catalog.herod Catalog.elijah)
    (memory : beheaded Catalog.herod Catalog.john)
    (crowd : named Catalog.john ∧ named Catalog.elijah)
    (reply : confesses Catalog.peter Catalog.jesus) :
    confesses Catalog.peter Catalog.jesus ∧ ∃ p q, p ≠ q ∧ beheaded Catalog.herod p ∧ heard Catalog.herod p ∧ named p ∧ heard Catalog.herod q ∧ named q := by
  exact ⟨reply,_,_,show Catalog.john ≠ Catalog.elijah by decide,memory,palace.1,crowd.1,palace.2,crowd.2⟩

/-! Luk.9.10 Luk.9.11 Luk.9.12 Luk.9.13 | jesus bethsaida | Does the withdrawal to a desert place imply dismissal when the day declines?
The apostles report back. Jesus withdraws with them near Bethsaida and receives the people who follow. The twelve suggest dispersal for food and lodging. The reply assigns the meal to them. Withdrawal, reception and the decision to feed the crowd occur in the same place. -/
theorem bethsaida (withdraws welcomes feeds : Talmud.Person → Catalog.Entry → Prop)
    (retreat : withdraws Catalog.jesus Catalog.bethsaida)
    (crowd : welcomes Catalog.jesus Catalog.bethsaida)
    (answer : feeds Catalog.jesus Catalog.bethsaida) :
    ∃ d, withdraws Catalog.jesus d ∧ welcomes Catalog.jesus d ∧ feeds Catalog.jesus d := by
  exact ⟨_,retreat,crowd,answer⟩

/-! Luk.9.13 Luk.9.14 Luk.9.15 Luk.9.16 Luk.9.17 | jesus bethsaida | How many companies of fifty correspond to the rounded count near Bethsaida?
Jesus takes five loaves and two fishes. All eat and twelve baskets of fragments remain. The number of men is approximate. If every company is full, a hundred companies correspond exactly to five thousand men. A change of one company in either direction changes that figure by fifty. Basket counts measure something else. -/
theorem companies (distributes : Talmud.Person → Catalog.Entry → Nat → Nat → Prop)
    (meal : distributes Catalog.jesus Catalog.bethsaida 5 2)
    (men companies : Nat)
    (full : men = 50 * companies) :
    distributes Catalog.jesus Catalog.bethsaida 5 2 ∧ (men = 5000 ↔ companies = 100) ∧ (companies ≠ 100 → men ≤ 4950 ∨ 5050 ≤ men) := by
  exact ⟨meal,by omega,by omega⟩

/-! Luk.9.20 Luk.9.21 Luk.9.22 Luk.9.23 Luk.9.24 Luk.9.25 Luk.9.26 Luk.9.27 | peter jesus | Can an initial confession substitute for daily following?
Peter answers the question of identity. A charge of silence and the prediction of suffering follow. The subsequent instruction to all includes taking up the cross daily. In a model of that instruction a missed day prevents fulfilment of the daily condition even if the confession has been made. -/
theorem cross (confesses : Talmud.Person → Talmud.Person → Prop)
    (follows : Talmud.Person → Prop)
    (takes : Talmud.Person → Nat → Prop)
    (reply : confesses Catalog.peter Catalog.jesus)
    (rule : ∀ p, follows p → ∀ day, takes p day) :
    confesses Catalog.peter Catalog.jesus ∧ ∀ p, (∃ day, ¬ takes p day) → ¬ follows p := by
  exact ⟨reply,fun p ⟨d,n⟩ f => n (rule p f d)⟩

/-! Luk.9.28 Luk.9.29 Luk.9.30 Luk.9.31 Luk.9.32 Luk.9.33 | moses jerusalem elijah peter john-g2491h james jesus | Do the three names on Peter’s proposed tabernacles name the three disciples on the mountain?
Peter, John and James go up to pray. Moses and Elias speak of the death to be accomplished in Jerusalem. Peter proposes three shelters for Jesus and his two visitors. The two lists have the same length and no common member. -/
theorem mountain (speaksOf : Talmud.Person → Catalog.Entry → Prop)
    (conversation : speaksOf Catalog.moses Catalog.jerusalem ∧ speaksOf Catalog.elijah Catalog.jerusalem) :
    let witnesses := [Catalog.peter,Catalog.«john-g2491h»,Catalog.james]
  let recipients := [Catalog.jesus,Catalog.moses,Catalog.elijah]
  witnesses.length = recipients.length ∧ (witnesses ++ recipients).Nodup ∧ (∀ p ∈ recipients.tail, speaksOf p Catalog.jerusalem) := by
  dsimp
  exact ⟨rfl,by decide,by simp [conversation.1,conversation.2]⟩

/-! Luk.9.32 Luk.9.33 Luk.9.34 Luk.9.35 Luk.9.36 | peter moses elijah jesus | How does the scene when the voice is heard differ from Peter’s proposal?
Peter has seen two men standing with Jesus. The cloud interrupts his proposal. The voice identifies one Son to hear and Jesus is found alone. At least one person present in the earlier scene is therefore absent from the later one. The disciples initially keep silence. -/
theorem cloud (sees : Talmud.Person → Talmud.Person → Prop)
    (remains : Talmud.Person → Prop)
    (first : sees Catalog.peter Catalog.moses ∧ sees Catalog.peter Catalog.elijah)
    (alone : ∀ p, remains p ↔ p = Catalog.jesus) :
    remains Catalog.jesus ∧ ∀ p ∈ [Catalog.moses,Catalog.elijah], sees Catalog.peter p ∧ ¬ remains p := by
  refine ⟨(alone _).mpr rfl,?_⟩
  intro p hp
  rw [alone]
  simp at hp
  rcases hp with rfl | rfl
  · exact ⟨first.1,by decide⟩
  · exact ⟨first.2,by decide⟩

/-! Luk.9.37 Luk.9.38 Luk.9.39 Luk.9.40 Luk.9.41 Luk.9.42 Luk.9.43 | father-after-descent boy-after-descent jesus | Which failed appeal precedes the return of the boy to his father?
On the descent a father describes the affliction of his only son and the failure of a previous request to the disciples. As the child approaches he falls. Jesus rebukes the spirit, heals the child and gives him back to his father. The same child is identified throughout both appeals. -/
theorem onlyChild (child : Talmud.Person → Talmud.Person)
    (previous : Talmud.Person → Prop)
    (restores : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (onlyOne : child Catalog.«father-after-descent» = Catalog.«boy-after-descent»)
    (failed : ¬ previous Catalog.«boy-after-descent»)
    (healed : restores Catalog.jesus Catalog.«boy-after-descent» Catalog.«father-after-descent») :
    ∃ p, ¬ previous (child p) ∧ restores Catalog.jesus (child p) p := by
  refine ⟨Catalog.«father-after-descent»,?_⟩
  rw [onlyOne]
  exact ⟨failed,healed⟩

/-! Luk.9.43 Luk.9.44 Luk.9.45 Luk.9.46 Luk.9.47 Luk.9.48 | jesus | What can the disciples’ amazement and subsequent argument fail to show?
After the healing Jesus speaks about his delivery into human hands. The disciples fail to understand and fear to ask. Their debate about greatness receives an answer in the child beside him. Receiving the child in his name leads through two steps to receiving the one who sent him. -/
theorem greatness (welcomesChild welcomesSender : Nat → Prop)
    (welcomes : Nat → Talmud.Person → Prop)
    (first : ∀ i, welcomesChild i → welcomes i Catalog.jesus)
    (next : ∀ i, welcomes i Catalog.jesus → welcomesSender i) :
    ∀ i, ¬ welcomesSender i → ¬ welcomesChild i := by
  exact fun i h c => h (next i (first i c))

/-! Luk.9.49 Luk.9.50 | john-g2491h jesus | Does failure to travel with the group suffice to forbid another worker?
John reports forbidding someone who uses Jesus’ name but does not follow with them. Jesus reverses the instruction and supplies a criterion of opposition. A worker outside the company who is not against it can count as being for it. -/
theorem outsider (reports : Talmud.Person → Talmud.Person → Prop)
    (withGroup against forUs : Prop)
    (news : reports Catalog.«john-g2491h» Catalog.jesus)
    (outsider : ¬ withGroup)
    (peace : ¬ against)
    (reply : ¬ against → forUs) :
    reports Catalog.«john-g2491h» Catalog.jesus ∧ ¬ (forUs → withGroup) := by
  grind

/-! Luk.9.51 Luk.9.52 Luk.9.53 Luk.9.54 Luk.9.55 Luk.9.56 | samaria jerusalem james john-g2491h | What changes when a Samaritan village refuses reception?
The journey is directed toward Jerusalem. The destination is given as the reason for refusal in Samaria. James and John propose fire. Jesus rebukes the proposal and they go on to another village. Changing the stopping place need not change the destination. -/
theorem village (route : Catalog.Entry → Catalog.Entry)
    (first next : Catalog.Entry)
    (proposes : Talmud.Person → Prop)
    (district : Catalog.Entry → Catalog.Entry)
    (place : district first = Catalog.samaria)
    (aim : route first = Catalog.jerusalem)
    (sons : proposes Catalog.james ∧ proposes Catalog.«john-g2491h»)
    (moved : first ≠ next)
    (same : route next = route first) :
    proposes Catalog.james ∧ proposes Catalog.«john-g2491h» ∧ ∃ a b, district a = Catalog.samaria ∧ a ≠ b ∧ route a = Catalog.jerusalem ∧ route b = Catalog.jerusalem := by
  exact ⟨sons.1,sons.2,first,next,place,moved,aim,same.trans aim⟩

/-! Luk.9.57 Luk.9.58 Luk.9.59 Luk.9.60 Luk.9.61 Luk.9.62 | jesus | What condition does the last answer add to beginning the work?
The three exchanges on the road concern lodging, delay for burial and a farewell at home. Jesus ends with a ploughman. Having already put a hand to the plough is consistent with looking back. Fitness under the stated rule rules out that combination. -/
theorem plough (teaches : Talmud.Person → Prop)
    (begun looksBack fit : Nat → Prop)
    (road : teaches Catalog.jesus)
    (rule : ∀ i, begun i → looksBack i → ¬ fit i) :
    teaches Catalog.jesus ∧ ∀ i, fit i → begun i → ¬ looksBack i := by
  exact ⟨road,fun i f b l => rule i b l f⟩

end Bible.LukeRoad

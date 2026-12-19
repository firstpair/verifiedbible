import Bible.Catalog

namespace Bible.LukePounds

/-! Luk.19.1 Luk.19.2 Luk.19.3 Luk.19.4 Luk.19.5 Luk.19.6 | jesus jericho zacchaeus | How does the person who wanted to see become the person asked to receive a guest?
In Jericho Zacheus cannot see Jesus over the crowd, so he runs ahead and climbs a tree. Jesus looks up, calls him by name and asks to stay in his house. The direction of attention reverses and the man who sought a view becomes the host. -/
theorem tree (passes : Talmud.Person → Catalog.Entry → Prop)
    (wantsToSee calls welcomes : Talmud.Person → Talmud.Person → Prop)
    (town : passes Catalog.jesus Catalog.jericho)
    (aim : wantsToSee Catalog.zacchaeus Catalog.jesus)
    (word : calls Catalog.jesus Catalog.zacchaeus)
    (home : welcomes Catalog.zacchaeus Catalog.jesus) :
    ∃ p h, passes p Catalog.jericho ∧ wantsToSee h p ∧ calls p h ∧ welcomes h p := by
  exact ⟨_,_,town,aim,word,home⟩

/-! Luk.19.7 Luk.19.8 Luk.19.9 Luk.19.10 | jesus zacchaeus abraham | If both pledges come from the stated goods, what bound applies to the amount wrongfully taken?
Zacheus pledges half his goods to the poor and fourfold restitution for any wrong. Jesus names him a son of Abraham in the reply to the complaint. Assuming no overlap and no outside funds, the wrong covered by the pledge can be at most an eighth of the estate. No actual amount of wrongdoing is assumed. -/
theorem restitution (namesSon : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (reply : namesSon Catalog.jesus Catalog.zacchaeus Catalog.abraham)
    (goods gift wrong : Nat)
    (half : goods = 2 * gift)
    (funds : gift + 4 * wrong ≤ goods) :
    namesSon Catalog.jesus Catalog.zacchaeus Catalog.abraham ∧ 8 * wrong ≤ goods := by
  exact ⟨reply,by omega⟩

/-! Luk.19.11 Luk.19.12 Luk.19.13 Luk.19.14 Luk.19.15 Luk.19.28 | jerusalem | Why does the story of a distant kingdom interrupt the approach to Jerusalem?
Near Jerusalem some expect immediate manifestation. The story distinguishes departure to receive authority, the citizens’ opposition, activity by the servants and an accounting after return. The interval between departure and account makes room for trade before the reckoning. -/
theorem interval (near : Catalog.Entry → Prop)
    (leaves trades returns accounts : Nat)
    (road : near Catalog.jerusalem)
    (order : leaves < trades ∧ trades < returns ∧ returns ≤ accounts) :
    near Catalog.jerusalem ∧ leaves + 2 ≤ accounts := by
  exact ⟨road,by omega⟩

/-! Luk.19.13 Luk.19.15 Luk.19.16 Luk.19.17 Luk.19.18 Luk.19.19 |  | What proportion between gains and cities is shared by the first two servants?
Ten pounds are entrusted to ten servants. The first two speak of a pound each. Their reported gains of ten and five correspond to ten and five cities. The first receives twice the cities of the second. These two reports account for only two of the ten original servants. -/
theorem cities (gain cities : Fin 2 → Nat)
    (reports : gain 0 = 10 ∧ gain 1 = 5)
    (award : ∀ i, cities i = gain i) : cities 0 = 2 * cities 1 ∧ cities 0 + cities 1 = 15 := by
  rw [award,award,reports.1,reports.2]
  decide

/-! Luk.19.20 Luk.19.21 Luk.19.22 Luk.19.23 |  | What alternative to active trading is proposed to the fearful servant?
The servant returns the pound kept in a napkin. The reply asks why he did not put it out for a return. For any positive increment that alternative would give more than simple safekeeping. The calculation assumes no specific rate. -/
theorem napkin (principal kept interest : Nat)
    (original : principal = 1)
    (napkin : kept = principal)
    (positive : 0 < interest) : kept < principal + interest ∧ 2 ≤ principal + interest := by
  omega

/-! Luk.19.24 Luk.19.25 Luk.19.26 Luk.19.27 Luk.19.14 |  | How does the order to transfer the pound affect the combined holding?
The bystanders say that the recipient already has ten pounds. The transfer of the single pound changes the two balances while preserving their total. The final order concerning opponents of the reign recalls the separate delegation of citizens. It does not enter the arithmetic of the transfer. -/
theorem transfer (rich poor : Nat)
    (before : rich = 10 ∧ poor = 1) :
    rich + 1 = 11 ∧ poor - 1 = 0 ∧ rich + 1 + (poor - 1) = rich + poor := by
  omega

/-! Luk.19.28 Luk.19.29 Luk.19.30 Luk.19.31 Luk.19.32 Luk.19.33 Luk.19.34 Luk.19.35 | bethphage bethany olives-mount jerusalem jesus | How does the instruction anticipate the owners’ question on the approach to Jerusalem?
Near Bethphage and Bethania at Olivet, two disciples are sent for a tied colt. The owners ask why they are untying it and receive the reason supplied beforehand. The animal is brought to Jesus. The matching replies do not require naming the two disciples. -/
theorem colt (route : Talmud.Person → Catalog.Entry → Prop)
    (way : ∀ d ∈ [Catalog.bethphage,Catalog.bethany,Catalog.«olives-mount»,Catalog.jerusalem], route Catalog.jesus d)
    (instructed given need : String)
    (word : instructed = need)
    (reply : given = need) :
    route Catalog.jesus Catalog.«olives-mount» ∧ route Catalog.jesus Catalog.jerusalem ∧ given = instructed := by
  exact ⟨way _ (by simp),way _ (by simp),reply.trans word.symm⟩

/-! Luk.19.35 Luk.19.36 Luk.19.37 Luk.19.38 Luk.19.39 Luk.19.40 | jesus olives-mount pharisee | Can the proposed silencing of the disciples guarantee silence at the descent?
Jesus rides amid garments spread along the way. The disciples acclaim the king near the descent of Olivet. Pharisees want a rebuke. The reply allows a second voice if the disciples fall silent. Under that conditional the two sources cannot both be silent. -/
theorem stones (rides : Talmud.Person → Catalog.Entry → Prop)
    (objects : Catalog.Entry → Prop)
    (voices stones : Prop)
    (descent : rides Catalog.jesus Catalog.«olives-mount»)
    (request : objects Catalog.pharisee)
    (answer : ¬ voices → stones) :
    rides Catalog.jesus Catalog.«olives-mount» ∧ objects Catalog.pharisee ∧ ¬ (¬ voices ∧ ¬ stones) := by
  grind

/-! Luk.19.41 Luk.19.42 Luk.19.43 Luk.19.44 | jesus jerusalem | Which events are future when Jesus weeps over Jerusalem?
Jesus sees the city and speaks of what makes for peace as hidden from it. The prediction describes surrounding the city before its overthrow. The reason given looks back to failure to recognize the time of visitation. The lament and the siege occupy distinct times. -/
theorem visitation (weeps : Talmud.Person → Catalog.Entry → Nat)
    (surrounded destroyed : Catalog.Entry → Nat)
    (days : weeps Catalog.jesus Catalog.jerusalem < surrounded Catalog.jerusalem)
    (endOfSiege : surrounded Catalog.jerusalem < destroyed Catalog.jerusalem) :
    weeps Catalog.jesus Catalog.jerusalem + 2 ≤ destroyed Catalog.jerusalem := by
  omega

/-! Luk.19.45 Luk.19.46 Luk.19.47 Luk.19.48 Isa.56.7 Jer.7.11 |  | What distinguishes the intended use of the temple from the scene Jesus confronts?
The paired citations contrast prayer with a den of thieves. Buyers and sellers are put out. Daily teaching continues even as the authorities seek to destroy Jesus and find no course because the people are listening. Intention to act and present opportunity are distinct. -/
theorem temple (intended actual : String)
    (prayer den : String)
    (first : intended = prayer)
    (second : actual = den)
    (different : prayer ≠ den)
    (seek canAct : Prop)
    (plan : seek)
    (crowd : ¬ canAct) : intended ≠ actual ∧ ¬ (seek → canAct) := by
  grind

end Bible.LukePounds

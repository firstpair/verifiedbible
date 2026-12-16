
namespace Bible.Apocalypse

/-! Rev.12.9 Rev.12.12 Rev.12.13 Rev.12.14 | satan | Why is the same descent described as relief and danger?
The warning distinguishes the place left behind from the places entered. An event that removes the accuser from heaven can expose both earth and sea. -/
theorem shortTime (castOut heavenSafe earthExposed seaExposed : Prop)
    (relief : castOut → heavenSafe) (warning : castOut → earthExposed ∧ seaExposed)
    (fall : castOut) : heavenSafe ∧ earthExposed ∧ seaExposed := by
  exact ⟨relief fall, warning fall⟩

/-! Rev.12.15 Rev.12.16 Rev.12.17 | satan | Why does the river fail to carry the woman away?
In the vision the earth swallows the river. Require water to reach the woman for this particular threat to succeed. The dragon’s intention alone cannot imply success. -/
theorem river (sent swallowed reached swept : Prop)
    (barrier : sent → swallowed → ¬ reached) (needs : swept → reached)
    (attack : sent) (help : swallowed) : ¬ swept := by
  exact fun h => barrier attack help (needs h)

/-! Rev.12.18 Rev.13.1 Rev.13.2 | satan | Can the ten crowns be divided equally among the seven heads?
At the shore John sees crowns on the horns. Ten crowns allow one per horn, while equal whole shares among the seven heads are impossible. -/
theorem shore (share : Nat) : (10 * share = 10 ↔ share = 1) ∧ 7 * share ≠ 10 := by
  omega

/-! Rev.10.6 Rev.14.7 |  | Which part of the summons includes the springs?
The summons extends creation language from heaven, earth and sea to the fountains. A list containing just the first three omits an explicit object of the proclamation. -/
theorem creator (place : String) : place ∈ ["heaven","earth","sea","springs"] ∧
    place ∉ ["heaven","earth","sea"] ↔ place = "springs" := by
  simp
  constructor
  · rintro ⟨h,n⟩
    rcases h with a|b|c|d
    · exact False.elim (n.1 a)
    · exact False.elim (n.2.1 b)
    · exact False.elim (n.2.2 c)
    · exact d
  · rintro rfl
    decide

/-! Rev.8.8 Rev.8.9 Rev.16.3 |  | Do the trumpet and vial describe the same fraction of sea life?
Under a common positive count a third cannot equal the whole. The comparison leaves open the population at each vision. -/
theorem sea (whole third : Nat) (h : whole = 3 * third) : third = whole ↔ whole = 0 := by
  omega

/-! Rev.16.4 Rev.16.5 Rev.16.6 Rev.16.7 |  | What premise connects the change in the rivers to the verdict?
The angel of the waters appeals to the shedding of blood. The judgment of fitness depends on a stated principle of recompense, beyond the change in the water. -/
theorem judgment (shed drink fitting : Prop) (principle : shed ∧ drink → fitting)
    (charge : shed) (vial : drink) : fitting ∧ ¬ (shed ∧ drink ∧ ¬ fitting) := by
  have h := principle ⟨charge,vial⟩
  exact ⟨h,fun bad => bad.2.2 h⟩

/-! Rev.17.1 Rev.17.15 |  | What does the angel say the many waters signify?
Represent the three collective descriptions in the explanation as alternatives. Membership in that list is independent of the order of the names. -/
theorem waters (term : String) : term ∈ ["peoples","nations","tongues"] ↔
    term = "nations" ∨ term = "tongues" ∨ term = "peoples" := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun h => h.elim (fun p => .inr (.inr p)) (fun q => q.elim Or.inl (fun t => .inr (.inl t))),
    fun h => h.elim (fun n => .inr (.inl n)) (fun q => q.elim (fun t => .inr (.inr t)) Or.inl)⟩

/-! Rev.18.11 Rev.18.12 Rev.18.13 Rev.18.14 Rev.18.15 Rev.18.16 Rev.18.17 Rev.18.18 Rev.18.19 | babylon | How can one lost buyer affect many cargoes?
Model the merchants’ complaint that nobody buys their goods. When every listed cargo has no buyer, even one sale of a listed item would contradict the complaint. -/
theorem market {Cargo Buyer : Type} (goods : List Cargo) (buys : Buyer → Cargo → Prop) :
    (∀ item ∈ goods, ∀ buyer, ¬ buys buyer item) ↔
    ¬ ∃ buyer item, item ∈ goods ∧ buys buyer item := by
  constructor
  · rintro h ⟨b,i,m,sale⟩
    exact h i m b sale
  · exact fun h i m b sale => h ⟨b,i,m,sale⟩

/-! Rev.18.19 Rev.18.20 Rev.18.21 | babylon | Can the millstone comparison alone predict the city’s disappearance?
Keep the sign and its interpretation distinct. Even when the stone sinks, obtaining a prediction about Babylon requires the stated transfer from sign to city. -/
theorem millstone (sinks disappears : Prop) (sign : sinks) :
    (sinks → disappears) ↔ disappears := by
  exact ⟨fun rule => rule sign,fun h _ => h⟩

/-! Rev.20.7 Rev.20.8 Rev.20.9 Rev.20.10 | gog magog satan | What does the comparison with sand establish about the gathering?
Treat the crowd as numerous. The account describes both its surrounding the camp and its dispersal. This instance refutes any universal guarantee of success based on numbers. -/
theorem sand {Crowd : Type} (many surround prevail : Crowd → Prop) (gathering : Crowd)
    (sand : many gathering) (camp : surround gathering) (endOfVision : ¬ prevail gathering) :
    ¬ ∀ c, many c ∧ surround c → prevail c := by
  exact fun rule => endOfVision (rule gathering ⟨sand,camp⟩)

/-! Rev.19.20 Rev.20.9 Rev.20.10 Rev.20.14 Rev.20.15 Rev.21.8 | satan sheol | Do all references to the pool of fire give the same condition?
The text names figures directly and also gives a rule for those absent from the book. Two sufficient grounds for inclusion do not imply that the grounds coincide. -/
theorem pool (named absent included : Prop) (figures : named → included)
    (book : absent → included) : (named ∨ absent → included) ∧
    (¬ included → ¬ named ∧ ¬ absent) := by
  exact ⟨fun h => h.elim figures book,fun h => ⟨fun n => h (figures n),fun a => h (book a)⟩⟩

/-! Rev.20.13 Rev.20.14 Rev.20.15 | sheol | Is anyone returned by the sea left outside the judgment?
Apply the universal judgment to the union of those released by sea, death and Hades. The origin of a person cannot exclude them from that union. -/
theorem dead {Person : Type} (sea death hades judged : Person → Prop)
    (all : ∀ p, sea p ∨ death p ∨ hades p → judged p) :
    ¬ ∃ p, sea p ∧ ¬ judged p := by
  rintro ⟨p,s,n⟩
  exact n (all p (.inl s))

/-! Rev.21.1 Rev.21.2 Rev.22.1 Rev.22.2 | john-g2491h jerusalem the-lamb | Does the absence of the sea exclude the river in the city?
Take the two observations together. The vision of the river rules out treating the presence of any river as sufficient for the presence of a sea. -/
theorem newCity (sea river : Prop) (gone : ¬ sea) (shown : river) : ¬ (river → sea) := by
  exact fun rule => gone (rule shown)

/-! Rev.21.6 Rev.21.7 Rev.21.8 Rev.22.17 | alpha omega | Do the invitation and promise reach someone both thirsty and willing?
Read the two invitations separately. Either ground suffices to come under the corresponding invitation. The promise of inheritance has a separate condition. -/
theorem waterOfLife (thirst willing invited overcome inherit : Prop) (call : thirst → invited)
    (offer : willing → invited) (promise : overcome → inherit) :
    (thirst ∨ willing) ∧ overcome → invited ∧ inherit := by
  exact fun ⟨request,victory⟩ => ⟨request.elim call offer,promise victory⟩

/-! Rev.21.12 Rev.21.13 Rev.21.14 | jerusalem israel the-lamb | Do the four sides account for the gates bearing tribal names?
Three gates face each of four directions. After the east and north are counted, the south and west contribute six more, giving twelve in all. -/
theorem gates (east north south west : Nat) (e : east = 3) (n : north = 3)
    (s : south = 3) (w : west = 3) : south + west = 6 ∧ east + north + south + west = 12 := by
  omega

end Bible.Apocalypse

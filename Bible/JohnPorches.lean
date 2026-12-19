import Bible.Catalog

namespace Bible.JohnPorches

/-! Jhn.5.1 Jhn.5.2 Jhn.5.3 Jhn.1.44 | jesus jerusalem judah bethesda sheep-gate philip-g5376g bethsaida | Which Bethsaida can have five porches without being the town named in the call of Philip?
The English text gives the pond the names Probatica and Bethsaida. The directory groups this reading with Bethesda and links the Sheep Gate as a location supplied by the parallel tradition. The pond in Jerusalem and the town of Andrew, Peter and Philip have separate keys. Sharing a printed name leaves them distinct. -/
theorem porches (goes : Talmud.Person → Catalog.Entry → Prop)
    (festival : Talmud.Person → Prop)
    (within near : Catalog.Entry → Catalog.Entry → Prop)
    (porches : Catalog.Entry → Nat)
    (home : Talmud.Person → Catalog.Entry)
    (visit : goes Catalog.jesus Catalog.jerusalem ∧ festival Catalog.judah)
    (place : within Catalog.bethesda Catalog.jerusalem ∧ near Catalog.bethesda Catalog.«sheep-gate»)
    (five : porches Catalog.bethesda = 5)
    (town : home Catalog.«philip-g5376g» = Catalog.bethsaida) :
    goes Catalog.jesus Catalog.jerusalem ∧ festival Catalog.judah ∧ ∃ pond, within pond Catalog.jerusalem ∧ near pond Catalog.«sheep-gate» ∧ porches pond = 5 ∧ pond ≠ home Catalog.«philip-g5376g» := by
  exact ⟨visit.1,visit.2,_,place.1,place.2,five,by rw [town]; decide⟩

/-! Jhn.5.3 Jhn.5.4 Jhn.5.5 Jhn.5.6 Jhn.5.7 | jesus man-bethesda | Why does the man’s explanation about the water concern order of arrival?
The account assigns the benefit after the water moves to the first entrant. Jesus asks the man who has been ill for thirty-eight years whether he wishes to be healed. The answer describes another person getting down ahead of him while he is coming. This defeats a first-place test, without saying how long each individual wait lasted. -/
theorem first (asks : Talmud.Person → Talmud.Person → Prop)
    (illYears arrival : Talmud.Person → Nat)
    (word : asks Catalog.jesus Catalog.«man-bethesda»)
    (years : illYears Catalog.«man-bethesda» = 38)
    (ahead : ∃ p, arrival p < arrival Catalog.«man-bethesda») :
    ∃ p, asks Catalog.jesus p ∧ illYears p = 38 ∧ ¬ (∀ q, arrival p ≤ arrival q) := by
  exact ⟨_,word,years,by grind⟩

/-! Jhn.5.7 Jhn.5.8 Jhn.5.9 | jesus man-bethesda | Does the immediate cure require the man first to win a race into the pond?
The man describes being overtaken. The instruction he receives from Jesus is to rise, take the bed and walk. He does so immediately after being made whole. If he never entered first on the occasion described, the cure defeats a general requirement of first entry for every cure. No rule about the water’s own operation needs to be denied. -/
theorem walking (orders : Talmud.Person → Talmud.Person → Prop)
    (first cured walks : Talmud.Person → Prop)
    (word : orders Catalog.jesus Catalog.«man-bethesda»)
    (assumption : ¬ first Catalog.«man-bethesda»)
    (response : cured Catalog.«man-bethesda» ∧ walks Catalog.«man-bethesda») :
    orders Catalog.jesus Catalog.«man-bethesda» ∧ ¬ ∀ p, cured p ∧ walks p → first p := by
  grind

/-! Jhn.5.9 Jhn.5.10 Jhn.5.11 Jhn.5.12 Jhn.5.13 Jhn.5.14 Jhn.5.15 | judah man-bethesda jesus | Which answer about carrying the bed was possible before the man knew who had healed him?
The Jews object to carrying the bed on the Sabbath. The man initially identifies the speaker by what he did. Jesus had withdrawn. Only after a later encounter in the temple does the man name him to the questioners. Knowing what the healer said can precede knowing his identity. -/
theorem identity (asks : Talmud.Person → Talmud.Person → Prop)
    (heard knowsLater knewAtFirst : Talmud.Person → Talmud.Person → Prop)
    (challenge : asks Catalog.judah Catalog.«man-bethesda»)
    (earlier : heard Catalog.«man-bethesda» Catalog.jesus ∧ ¬ knewAtFirst Catalog.«man-bethesda» Catalog.jesus)
    (later : knowsLater Catalog.«man-bethesda» Catalog.jesus) :
    ∃ p h, asks Catalog.judah p ∧ heard p h ∧ ¬ knewAtFirst p h ∧ knowsLater p h := by
  exact ⟨_,_,challenge,earlier.1,earlier.2,later⟩

/-! Jhn.5.15 Jhn.5.16 Jhn.5.17 Jhn.5.18 Jhn.5.19 Jhn.5.20 | judah jesus | How is the second ground of the dispute related to the first?
The Sabbath healing prompts persecution. Jesus speaks of his Father’s work and his own. The response adds an accusation concerning equality. The explanation makes what the Son does depend on what he sees the Father doing. An action outside that scope is excluded by the stated rule. -/
theorem work (opposes : Talmud.Person → Talmud.Person → Prop)
    (acts sees : Nat → Prop)
    (challenge : opposes Catalog.judah Catalog.jesus)
    (rule : ∀ a, acts a → sees a) :
    opposes Catalog.judah Catalog.jesus ∧ ¬ ∃ a, acts a ∧ ¬ sees a := by
  grind

/-! Jhn.5.20 Jhn.5.21 Jhn.5.22 Jhn.5.23 |  | Which implication about honour follows from the negative statement in the text?
After the sayings about life and judgment the reason given is that all may honour the Son as they honour the Father. The negative statement excludes honour of the Father without honour of the Son. Its contrapositive is the implication in that direction. The reverse would need a further premise. -/
theorem honour (father son : Prop) : (¬ son → ¬ father) ↔ (father → son) := by
  grind

/-! Jhn.5.24 Jhn.5.25 Jhn.5.26 Jhn.5.27 |  | What two outcomes are promised to the hearer who believes the sender?
The hearer who believes is described as already possessing life and as passing from death to life without coming into judgment. The next sentences connect the voice with life and discuss the authority to judge. Under the first promise judgment or lack of life each excludes the joint condition of hearing and believing. -/
theorem hearing (hears believes life judged : Prop)
    (promise : hears ∧ believes → life ∧ ¬ judged) : judged ∨ ¬ life → ¬ hears ∨ ¬ believes := by
  grind

/-! Jhn.5.28 Jhn.5.29 Jhn.5.30 |  | Does a common hearing imply a common outcome for those in the graves?
The summons extends to all in the graves. Those who have done good and those who have done evil are assigned different outcomes. Granting one example of each, the same hearing occurs on both sides. Hearing alone does not distinguish the two cases. -/
theorem graves (grave hears toLife : Nat → Prop)
    (call : ∀ i, grave i → hears i)
    (good : ∃ i, grave i ∧ toLife i)
    (evil : ∃ i, grave i ∧ ¬ toLife i) : ∃ i j, hears i ∧ hears j ∧ toLife i ∧ ¬ toLife j := by
  obtain ⟨i,g,h⟩ := good
  obtain ⟨j,e,k⟩ := evil
  exact ⟨i,j,call i g,call j e,h,k⟩

/-! Jhn.5.31 Jhn.5.32 Jhn.5.33 Jhn.5.34 Jhn.5.35 Jhn.5.36 | john | Does saying that the works give greater testimony deny that John testified at all?
The passage turns from self-testimony to another witness. John responded to an inquiry and is called a burning lamp in which the hearers rejoiced for a time. The works are ranked higher. Granting positive weight to John’s testimony and more to the works establishes both without reducing John’s contribution to zero. -/
theorem lamp (weight : Talmud.Person → Nat)
    (works : Nat)
    (lamp : 0 < weight Catalog.john)
    (greater : weight Catalog.john < works) : 2 ≤ works ∧ weight Catalog.john ≠ 0 := by
  omega

/-! Jhn.5.37 Jhn.5.38 Jhn.5.39 Jhn.5.40 Jhn.5.41 Jhn.5.42 Jhn.5.43 Jhn.5.44 |  | What gap does the charge about searching the scriptures identify?
The scriptures are said to give testimony. The hearers look there for life while refusing to come to the one attested. Receiving honour from one another is also contrasted with seeking honour from God. On the reading that they are already searching, search and refusal coexist. -/
theorem search (searches trustsText comes : Prop)
    (reading : searches ∧ trustsText)
    (charge : ¬ comes) : ¬ (searches ∧ trustsText → comes) := by
  grind

/-! Jhn.5.45 Jhn.5.46 Jhn.5.47 | moses jesus | How does the last question turn confidence in Moses into a test of belief?
Moses is the person in whom the hearers trust and the one said to accuse them. The argument is that believing Moses would lead to believing Jesus because Moses wrote of him. Given a failure of the latter belief, the inference is to a failure in the former despite professed confidence. -/
theorem accuser (trusts believes : Talmud.Person → Prop)
    (writesOf : Talmud.Person → Talmud.Person → Prop)
    (confidence : trusts Catalog.moses)
    (text : writesOf Catalog.moses Catalog.jesus)
    (condition : ∀ p q, writesOf p q → believes p → believes q)
    (refusal : ¬ believes Catalog.jesus) : trusts Catalog.moses ∧ ¬ believes Catalog.moses := by
  exact ⟨confidence,fun h => refusal (condition _ _ text h)⟩

end Bible.JohnPorches

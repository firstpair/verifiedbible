import Bible.Catalog

namespace Bible.TemptationAndAccusation

/-! Mat.4.1 Mat.4.3 Mat.4.5 Mat.4.8 Mat.4.10 Mat.4.11 Luk.4.2 Luk.4.3 Luk.4.5 Luk.4.6 Luk.4.8 Luk.4.9 Luk.4.12 Luk.4.13 | satan | Do Matthew and Luke report the three temptations in the same order?
Both begin with bread and finish with the devil leaving. Matthew puts the temple before the kingdoms, while Luke puts the kingdoms before the temple. Exchanging the last two temptations accounts for the difference without moving the departure. -/
theorem order :
    let matthew := [(Catalog.satan,"bread"),(Catalog.satan,"temple"),(Catalog.satan,"kingdoms")]
    let luke := [(Catalog.satan,"bread"),(Catalog.satan,"kingdoms"),(Catalog.satan,"temple")]
    matthew.take 1 ++ matthew.tail.reverse = luke ∧ matthew ≠ luke ∧
      matthew.getLast? = luke[1]? ∧ luke.getLast? = matthew[1]? := by
  decide

/-! Mat.4.10 Mat.16.23 Mrk.8.33 Luk.4.8 | satan | Which rebukes use the same words before the address to Satan?
In Matthew and Mark the rebuke is spoken to Peter. Matthew’s account of the temptation uses Satan as a direct address. The Greek Luke in this reader includes the words “go behind me, Satan” where Douay begins the answer with the citation. The comparison tests for the vocative in the four replies. -/
theorem address :
    let reply := fun (k : Catalog.Entry) => if k = Catalog.satan then "σατανα" else ""
    let first := ["υπαγε","σατανα"]
    let peter := ["υπαγε","οπισω","μου","σατανα"]
    let mark := ["υπαγε","οπισω","μου","σατανα"]
    let luke := ["υπαγε","οπισω","μου","σατανα","γεγραπται","γαρ"]
    [first,peter,mark,luke.take 4].filterMap List.getLast? = List.replicate 4 (reply Catalog.satan) ∧
      first ≠ peter ∧ peter = mark ∧ mark = luke.take 4 := by
  decide

/-! Mat.10.25 Mat.12.24 Mat.12.26 Mat.12.27 Mrk.3.22 Mrk.3.23 Mrk.3.26 | satan | What is the consequence of attributing the expulsions to the ruler of the same kingdom?
The label applied to the householder appears again as an accusation about the power behind the expulsions. The reply argues that a kingdom at war with itself cannot stand. If its ruler expels himself, the two premises together exclude stability. -/
theorem divided (expels : Catalog.Entry → Catalog.Entry → Prop)
    (divided stands : Catalog.Entry → Prop)
    (split : expels Catalog.satan Catalog.satan → divided Catalog.satan)
    (fall : divided Catalog.satan → ¬ stands Catalog.satan) :
    stands Catalog.satan → ¬ expels Catalog.satan Catalog.satan := by
  exact fun stable act => fall (split act) stable

/-! Mat.13.39 Luk.8.12 Mrk.4.15 | satan | Does the identification of the enemy make sowing the weeds and removing the word the same action?
The explanation of the weeds identifies the enemy as the devil. At the wayside, Luke calls the taker the devil and Mark calls him Satan. A common agent can add unwanted seed and remove good seed. In a count with both actions positive the two kinds of seed change in opposite directions. -/
theorem seed (sown removed : Catalog.Entry → Nat)
    (weeds good : Nat)
    (adds : 0 < sown Catalog.satan)
    (takes : 0 < removed Catalog.satan)
    (enough : removed Catalog.satan ≤ good) :
    weeds < weeds + sown Catalog.satan ∧ good - removed Catalog.satan < good := by
  omega

/-! Mat.25.41 Heb.2.14 1Jn.3.8 | satan | What is to be destroyed in the statements about the devil and his works?
Matthew identifies those for whom the fire was prepared. Hebrews speaks of destroying the one with power over death. First John names the works of the devil. Merely assigning the same source to these works does not equate the destruction of the works with that of their agent. -/
theorem object (works : Catalog.Entry → Nat → Prop) :
    ∃ (undo : Nat → Prop) (destroy : Catalog.Entry → Prop),
      (∀ w, works Catalog.satan w → undo w) ∧ ¬ destroy Catalog.satan := by
  exact ⟨works Catalog.satan,fun _ => False,fun _ h => h,id⟩

/-! Jhn.8.44 Act.13.10 1Jn.3.8 1Jn.3.10 | satan | Does the phrase “child of the devil” supply a biological genealogy?
The sayings concern lying, deceit, sin, justice and love. In a model that classifies by conduct, calling someone a child of the devil can follow from conduct even with no assertion of physical parentage. -/
theorem child (deceit : Talmud.Person → Prop)
    (p : Talmud.Person)
    (act : deceit p) :
    ∃ named parent : Catalog.Entry → Talmud.Person → Prop, (∀ q, named Catalog.satan q ↔ deceit q) ∧
      named Catalog.satan p ∧ ¬ parent Catalog.satan p := by
  exact ⟨fun _ => deceit,fun _ _ => False,fun _ => Iff.rfl,act,id⟩

/-! Jhn.13.2 Jhn.13.4 Jhn.13.5 Jhn.13.26 Jhn.13.27 Act.5.3 | satan judas ananias-g0367g | Can the prompting at supper and the entry after the morsel be collapsed into a single event?
The prompting of Judas precedes the washing and the later gift of the morsel. The entry is dated after the morsel. Peter’s question in Acts separately concerns the heart of Ananias. Ordering the Johannine notices by the reported stages separates them without merging the two men. -/
theorem supper (prompt enter : Catalog.Entry → Talmud.Person → Nat)
    (wash morsel : Nat)
    (first : prompt Catalog.satan Catalog.judas < wash)
    (later : wash < morsel)
    (last : morsel < enter Catalog.satan Catalog.judas) :
    prompt Catalog.satan Catalog.judas + 3 ≤ enter Catalog.satan Catalog.judas ∧ Catalog.judas ≠ Catalog.«ananias-g0367g» := by
  exact ⟨by omega,by decide⟩

/-! Act.10.37 Act.10.38 | satan jesus | What does Peter’s report after the mention of John’s baptism imply for an unhealed case?
Within the group under discussion Peter says Jesus healed all who were oppressed by the devil. The contrapositive applies inside that same group. It makes no claim about a person outside it. -/
theorem healing (within : Talmud.Person → Prop)
    (oppressed : Catalog.Entry → Talmud.Person → Prop)
    (healed : Talmud.Person → Talmud.Person → Prop)
    (all : ∀ p, within p → oppressed Catalog.satan p → healed Catalog.jesus p) :
    ∀ p, within p → ¬ healed Catalog.jesus p → ¬ oppressed Catalog.satan p := by
  exact fun p member no affliction => no (all p member affliction)

/-! Eph.4.27 Eph.6.11 Jas.4.7 1Pe.5.8 1Pe.5.9 | satan | Does the promised flight follow from watching alone?
The letters distinguish vigilance, standing against deceit, refusing an opening and active resistance. James connects flight with resistance. A watchful person who has yet to resist is compatible with the promise and no flight so far. -/
theorem resist :
    ∃ watch resist flee : Catalog.Entry → Prop, watch Catalog.satan ∧
      (resist Catalog.satan → flee Catalog.satan) ∧ ¬ resist Catalog.satan ∧ ¬ flee Catalog.satan := by
  exact ⟨fun _ => True,fun _ => False,fun _ => False,True.intro,id,id,id⟩

/-! 1Ti.3.6 1Ti.3.7 1Ti.6.9 2Ti.2.26 | satan | Are all three warnings about a snare descriptions of an irreversible condition?
The instructions about appointment and the warning about riches identify risks. The second letter speaks of recovery from the snare. A captive who recovers rules out the claim that every earlier captivity lasts at every later time. -/
theorem snare (held : Catalog.Entry → Nat → Prop)
    (capture escape : Nat)
    (earlier : capture < escape)
    (prisoner : held Catalog.satan capture)
    (free : ¬ held Catalog.satan escape) :
    ¬ ∀ t u, t < u → held Catalog.satan t → held Catalog.satan u := by
  exact fun h => free (h _ _ earlier prisoner)

/-! Rev.2.9 Rev.2.10 Rev.2.13 Rev.2.24 Rev.3.9 | satan | Can the description applied to opponents in two letters be transferred to every community addressed?
The two polemical passages are addressed to Smyrna and Philadelphia. The seat is mentioned in the message to Pergamum, and the depths in that to Thyatira. The threatened imprisonment belongs to the first message. The four contexts prevent applying one description to every city or to a people as a whole. -/
theorem cities :
    let contexts := [(Catalog.satan,"Smyrna","opponents"),(Catalog.satan,"Smyrna","prison"),
      (Catalog.satan,"Pergamum","seat"),(Catalog.satan,"Thyatira","depths"),(Catalog.satan,"Philadelphia","opponents")]
    let atWord := fun (word : String) => (contexts.filter fun r => r.2.2 == word).map (·.2.1)
    atWord "opponents" = ["Smyrna","Philadelphia"] ∧ atWord "prison" = ["Smyrna"] ∧
      (contexts.map (·.2.1)).eraseDups.length = 4 ∧ "Pergamum" ∉ atWord "opponents" := by
  decide

/-! Rev.12.9 Rev.12.14 Rev.12.15 Rev.12.16 Rev.12.17 | satan | How does the rescue from the river affect the identity of the dragon’s next target?
The passage first identifies the dragon with the ancient serpent and Satan. The earth swallows the river sent after the woman. The next attack is directed against the rest of her seed. With those two targets distinguished, the change can be expressed without positing a different attacker. -/
theorem river (target : Catalog.Entry → Nat → String)
    (river war : Nat)
    (first : target Catalog.satan river = "woman")
    (second : target Catalog.satan war = "rest of her seed") : river ≠ war := by
  intro h
  subst war
  rw [first] at second
  contradiction

end Bible.TemptationAndAccusation

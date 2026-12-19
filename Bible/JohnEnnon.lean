import Bible.Catalog

namespace Bible.JohnEnnon

/-! Jhn.3.1 Jhn.3.2 Jhn.3.3 | nicodemus pharisee judah jesus | What inference does the night visitor draw from the signs?
Nicodemus is a Pharisee and ruler of the Jews. He addresses Jesus as a teacher come from God and says no one could do these signs without God being with him. The conclusion drawn from the signs applies to the performer. The ensuing question about birth turns to the person wishing to see the kingdom. -/
theorem signs (belongs : Talmud.Person → Catalog.Entry → Prop)
    (rules visits : Talmud.Person → Talmud.Person → Prop)
    (signs accompanied : Talmud.Person → Prop)
    (office : belongs Catalog.nicodemus Catalog.pharisee ∧ rules Catalog.nicodemus Catalog.judah)
    (night : visits Catalog.nicodemus Catalog.jesus)
    (seen : signs Catalog.jesus)
    (claim : ∀ p, ¬ accompanied p → ¬ signs p) :
    ∃ n p, belongs n Catalog.pharisee ∧ rules n Catalog.judah ∧ visits n p ∧ accompanied p := by
  exact ⟨_,_,office.1,office.2,night,by grind⟩

/-! Jhn.3.3 Jhn.3.4 Jhn.3.5 Jhn.3.6 Jhn.3.7 | nicodemus jesus | How do the conditions about seeing and entering differ in the answer to Nicodemus?
The first reply requires birth again to see the kingdom. The question about a second entry into the womb receives an answer about water and the Holy Ghost. Taking water and Spirit together as the stipulated birth in the second reply, lack of either defeats entry. Neither conditional by itself establishes a converse. -/
theorem water (asks : Talmud.Person → Talmud.Person → Prop)
    (question : asks Catalog.nicodemus Catalog.jesus)
    (born sees water spirit enters : Prop)
    (first : ¬ born → ¬ sees)
    (second : ¬ (water ∧ spirit) → ¬ enters) :
    asks Catalog.nicodemus Catalog.jesus ∧ (sees → born) ∧ (enters → water ∧ spirit) := by
  grind

/-! Jhn.3.8 Jhn.3.9 Jhn.3.10 Jhn.3.11 Jhn.3.12 | nicodemus israel jesus | Which two kinds of knowledge are left apart in the comparison with hearing?
One can hear the voice and still have no account of its origin or destination. Nicodemus asks how these things can be. Jesus addresses him as a teacher of Israel, then contrasts testimony with reception. A report of hearing need not settle either endpoint. -/
theorem voice (teaches asks : Talmud.Person → Talmud.Person → Prop)
    (office : teaches Catalog.nicodemus Catalog.israel)
    (reply : asks Catalog.jesus Catalog.nicodemus)
    (hears origin destination : Prop)
    (image : hears ∧ ¬ origin ∧ ¬ destination) :
    teaches Catalog.nicodemus Catalog.israel ∧ asks Catalog.jesus Catalog.nicodemus ∧ ¬ (hears → origin ∨ destination) := by
  grind

/-! Jhn.3.13 Jhn.3.14 Jhn.3.15 Jhn.3.16 Num.21.8 Num.21.9 | moses | Which elements of the desert account enter the comparison about life?
Moses raises the serpent in the wilderness. In Numbers the person bitten looks and lives. John compares the lifting up and connects belief with eternal life. The shared implication pattern allows both conclusions when both conditions hold, but it does not identify the two actions or the two kinds of life. -/
theorem raised (lifts : Talmud.Person → Prop)
    (desert : lifts Catalog.moses)
    (looks survives believes hasLife : Prop)
    (old : looks → survives)
    (new : believes → hasLife) :
    lifts Catalog.moses ∧ (¬ survives ∨ ¬ hasLife → ¬ (looks ∧ believes)) := by
  grind

/-! Jhn.3.16 Jhn.3.17 Jhn.3.18 Jhn.3.36 |  | How does the last verse of the chapter relate life to the earlier contrast about judgment?
Giving the Son is directed to salvation. The earlier passage separates belief without judgment from unbelief already judged. The last verse pairs belief with life and unbelief with not seeing life. Using the two stated alternatives gives an equivalence between life and absence of judgment within this model. -/
theorem judgment (believes judged life : Prop)
    (first : believes → ¬ judged)
    (other : ¬ believes → judged)
    (last : believes → life)
    (warning : ¬ believes → ¬ life) : life ↔ ¬ judged := by
  grind

/-! Jhn.3.19 Jhn.3.20 Jhn.3.21 |  | Can the two responses to the light occur together under the stated rules?
The explanation of judgment identifies a preference for darkness and avoidance of exposure. One who does truth comes to the light. In the model of these contrasting responses, someone doing both would be required both to approach and to avoid the light at once. -/
theorem exposure (evil truth comes : Prop)
    (hide : evil → ¬ comes)
    (manifestTruth : truth → comes) : ¬ (evil ∧ truth) := by
  grind

/-! Jhn.3.22 Jhn.3.23 Jhn.3.24 Jhn.3.25 Jhn.3.26 Jhn.4.1 Jhn.4.2 | jesus judea john jordan judah | How is the account of baptism in Judea qualified in the next chapter?
Jesus comes to Judea with the disciples. John is baptizing near Salim, and the dispute with the Jews over purification prompts a report of crowds going to the one beyond Jordan. The next chapter distinguishes baptism attributed to Jesus’ ministry from the act performed by his disciples. The distinction gives a counterexample to equating the two predicates. -/
theorem agency (comes : Talmud.Person → Catalog.Entry → Prop)
    (dispute : Talmud.Person → Talmud.Person → Prop)
    (ministry personally : Talmud.Person → Prop)
    (journey : comes Catalog.jesus Catalog.judea)
    (river : comes Catalog.john Catalog.jordan)
    (question : dispute Catalog.john Catalog.judah)
    (report : ministry Catalog.jesus)
    (qualification : ¬ personally Catalog.jesus) :
    comes Catalog.jesus Catalog.judea ∧ comes Catalog.john Catalog.jordan ∧ dispute Catalog.john Catalog.judah ∧ ¬ ∀ p, ministry p → personally p := by
  grind

/-! Jhn.3.22 Jhn.3.23 Jhn.3.24 | aenon salim john | What makes Ennon a suitable second site in the account?
John is still free and baptizes at Ennon near Salim. Abundant water is the reason given for choosing the site. The time marker places the activity before imprisonment. It does not give a date for the arrest or say that Salim is the river named elsewhere. -/
theorem waterSite (baptizes : Talmud.Person → Catalog.Entry → Nat)
    (prison : Talmud.Person → Nat)
    (near : Catalog.Entry → Catalog.Entry → Prop)
    (muchWater : Catalog.Entry → Prop)
    (location : near Catalog.aenon Catalog.salim)
    (reason : muchWater Catalog.aenon)
    (time : baptizes Catalog.john Catalog.aenon < prison Catalog.john) :
    ∃ site, site ≠ Catalog.salim ∧ near site Catalog.salim ∧ muchWater site ∧ baptizes Catalog.john site < prison Catalog.john := by
  exact ⟨_,by decide,location,reason,time⟩

/-! Jhn.3.26 Jhn.3.27 Jhn.3.28 Jhn.3.29 Jhn.3.30 | john jesus | How can the report of others going to Jesus be a cause of joy for John?
John reminds his listeners of his earlier denial and of his appointment to go before Christ. The friend rejoices at the bridegroom’s voice. The saying about increase and decrease gives opposite directions for the two roles. An increase on one side need not specify the amount lost on the other. -/
theorem friend (before after : Talmud.Person → Nat)
    (rejoices : Talmud.Person → Prop)
    (friend : rejoices Catalog.john)
    (reply : before Catalog.jesus < after Catalog.jesus ∧ after Catalog.john < before Catalog.john) :
    rejoices Catalog.john ∧ before Catalog.jesus + after Catalog.john + 2 ≤ after Catalog.jesus + before Catalog.john := by
  exact ⟨friend,by omega⟩

/-! Jhn.3.31 Jhn.3.32 Jhn.3.33 Jhn.3.34 Jhn.3.35 Jhn.3.36 |  | Does describing the one who receives testimony commit the speaker to a count of recipients?
The passage places the testimony of one from above against its nonreception, then describes the receiver as setting a seal to God’s truth. A conditional description alone does not assert that a recipient exists. The conditional would hold even if no one received the testimony. The later contrast about life supplies the stakes of receiving the message. -/
theorem testimony (attests : Nat → Prop) :
    ∃ receives : Nat → Prop, (∀ i, receives i → attests i) ∧ ¬ ∃ i, receives i := by
  exact ⟨fun _ => False,fun _ h => h.elim,fun ⟨_,h⟩ => h⟩

end Bible.JohnEnnon

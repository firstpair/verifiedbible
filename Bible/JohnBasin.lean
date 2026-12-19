import Bible.Catalog

namespace Bible.JohnBasin

/-! Jhn.13.1 Jhn.13.2 Jhn.13.3 Jhn.13.4 Jhn.13.5 | judas simon-g4613l jesus | Which actions prepare the basin before the disciples’ feet are washed?
The account of love to the end names Judas son of Simon in connection with betrayal and describes Jesus’ knowledge of his departure. He rises, lays aside his garments, girds himself with a towel and puts water into the basin. The order places both towel and water before the washing begins. -/
theorem basin (father : Talmud.Person → Talmud.Person)
    (rises towel water washes : Talmud.Person → Nat)
    (identity : father Catalog.judas = Catalog.«simon-g4613l»)
    (actions : rises Catalog.jesus < towel Catalog.jesus ∧ towel Catalog.jesus < water Catalog.jesus ∧ water Catalog.jesus < washes Catalog.jesus) :
    father Catalog.judas = Catalog.«simon-g4613l» ∧ ∃ p, rises p < water p ∧ towel p < washes p := by
  exact ⟨identity,Catalog.jesus,by omega,by omega⟩

/-! Jhn.13.6 Jhn.13.7 Jhn.13.8 Jhn.13.9 Jhn.13.10 | jesus peter | Does Peter’s change of request follow in full from the warning?
Jesus tells Peter that without being washed he will have no part with him. If Peter is to have a part, washing is necessary. Peter asks for hands and head as well. The distinction between a bath and washing the feet shows why the additional request requires a further premise. -/
theorem part (washes shares : Talmud.Person → Talmud.Person → Prop)
    (extraNeeded : Talmud.Person → Prop)
    (word : ¬ washes Catalog.jesus Catalog.peter → ¬ shares Catalog.peter Catalog.jesus)
    (aim : shares Catalog.peter Catalog.jesus)
    (reply : ¬ extraNeeded Catalog.peter) :
    washes Catalog.jesus Catalog.peter ∧ ¬ ∀ p, washes Catalog.jesus p → extraNeeded p := by
  grind

/-! Jhn.13.10 Jhn.13.11 Jhn.13.12 Jhn.13.21 Jhn.13.26 | peter judas jesus | Who accounts for the qualification about being clean?
Jesus qualifies the statement about the group. The narrator relates the exception to knowledge of the betrayer, later identified by the dipped bread. With Judas among those in view and the betrayer excepted, the universal form of the statement is excluded. The inference makes no claim about the order in which feet were washed. -/
theorem exception (member clean : Talmud.Person → Prop)
    (betrays : Talmud.Person → Talmud.Person → Prop)
    (group : member Catalog.peter ∧ member Catalog.judas)
    (identification : betrays Catalog.judas Catalog.jesus)
    (exceptionRule : ∀ p, betrays p Catalog.jesus → ¬ clean p) :
    member Catalog.peter ∧ ¬ ∀ p, member p → clean p := by
  exact ⟨group.1,fun h => exceptionRule _ identification (h _ group.2)⟩

/-! Jhn.13.12 Jhn.13.13 Jhn.13.14 Jhn.13.15 Jhn.13.16 Jhn.13.17 |  | What link does the example establish between rank and obligation?
The teacher acknowledges the titles Master and Lord and appeals to his washing the disciples’ feet. The example imposes a mutual obligation on the disciples. Knowledge and performance then enter a promise of blessing. The obligation alone cannot be substituted for doing what was shown. -/
theorem exampleGiven (teacherWashes mutualDuty knows does blessed : Prop)
    (pattern : teacherWashes → mutualDuty)
    (act : teacherWashes)
    (promise : knows ∧ does → blessed) : mutualDuty ∧ (knows ∧ ¬ blessed → ¬ does) := by
  grind

/-! Jhn.13.18 Jhn.13.19 Jhn.13.20 Psa.40.10 |  | How far does reception of an envoy extend despite the warning about betrayal?
The saying about shared bread anticipates betrayal and is given before the event. The next saying joins receiving a person sent with receiving the speaker and then his sender. Combining those two implications makes refusal of the sender incompatible with receiving that envoy in the sense specified. -/
theorem reception (envoy speaker sender : Prop)
    (first : envoy → speaker)
    (second : speaker → sender) : ¬ sender → ¬ envoy := by
  grind

/-! Jhn.13.21 Jhn.13.22 Jhn.13.23 Jhn.13.24 Jhn.13.25 Jhn.13.26 | peter beloved-disciple jesus judas simon-g4613l | Which disciple is asked to put the question and who receives the bread?
The announcement causes uncertainty. Simon Peter signals to the disciple beside Jesus. That disciple asks. Jesus gives the dipped bread to Judas Iscariot, son of Simon. The three roles are indexed separately. The account supplies no personal name for the disciple Peter addresses. -/
theorem question (signals asks gives : Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (request : signals Catalog.peter Catalog.«beloved-disciple»)
    (word : asks Catalog.«beloved-disciple» Catalog.jesus)
    (answer : gives Catalog.jesus Catalog.judas)
    (family : father Catalog.judas = Catalog.«simon-g4613l») :
    ∃ d p, signals Catalog.peter d ∧ asks d Catalog.jesus ∧ gives Catalog.jesus p ∧ father p = Catalog.«simon-g4613l» ∧ d ≠ p ∧ father p ≠ Catalog.peter := by
  exact ⟨_,_,request,word,answer,family,by decide,by rw [family]; decide⟩

/-! Jhn.13.26 Jhn.13.27 Jhn.13.28 Jhn.13.29 Jhn.13.30 | jesus judas satan | Does giving the identifying sign mean that those at table understand the instruction?
After the morsel the narrator describes Satan entering Judas. Jesus speaks to Judas, who goes out into the night. Those at table fail to understand the purpose. The common purse suggests purchases or a gift to the poor. A public sign and a misunderstood instruction can occur together. -/
theorem morsel (gives tells : Talmud.Person → Talmud.Person → Prop)
    (enters : Catalog.Entry → Talmud.Person → Prop)
    (othersUnderstandOrderTo : Talmud.Person → Prop)
    (sign : gives Catalog.jesus Catalog.judas)
    (account : enters Catalog.satan Catalog.judas)
    (word : tells Catalog.jesus Catalog.judas)
    (limit : ¬ othersUnderstandOrderTo Catalog.judas) :
    enters Catalog.satan Catalog.judas ∧ ¬ ∀ p, gives Catalog.jesus p ∧ tells Catalog.jesus p → othersUnderstandOrderTo p := by
  grind

/-! Jhn.13.30 Jhn.13.31 Jhn.13.32 Jhn.13.33 Jhn.13.34 Jhn.13.35 Jhn.7.33 Jhn.7.34 | judah jesus | What is repeated to a new audience and what marks that audience out?
After the departure Jesus speaks of glory and repeats to the disciples the limitation earlier told to the Jews about where he is going. The new command concerns love of one another. The promise concerns recognition by others. The repeated saying alone is not identified as that mark. -/
theorem newCommand (earlier : Talmud.Person → Prop)
    (repeats : Talmud.Person → Prop)
    (love recognized : Prop)
    (old : earlier Catalog.judah)
    (now : repeats Catalog.jesus)
    (markOf : love → recognized) :
    earlier Catalog.judah ∧ repeats Catalog.jesus ∧ (¬ recognized → ¬ love) := by
  grind

/-! Jhn.13.36 Jhn.13.37 Jhn.13.38 Jhn.18.17 Jhn.18.25 Jhn.18.26 Jhn.18.27 | peter jesus | What distinction between now and later is made before Peter offers his life?
Jesus distinguishes inability to follow now from a future following. Peter responds with a pledge. The answer instead predicts three denials before the cock crows. John later records a first denial at the door and two more at the fire. These make up the stated count without deciding when the future following occurs. -/
theorem beforeCockcrow (now later : Talmud.Person → Talmud.Person → Prop)
    (door fire : Talmud.Person → Nat)
    (reply : ¬ now Catalog.peter Catalog.jesus ∧ later Catalog.peter Catalog.jesus)
    (first : door Catalog.peter = 1)
    (next : fire Catalog.peter = 2) :
    later Catalog.peter Catalog.jesus ∧ ¬ now Catalog.peter Catalog.jesus ∧ door Catalog.peter + fire Catalog.peter = 3 := by
  exact ⟨reply.2,reply.1,by omega⟩

end Bible.JohnBasin

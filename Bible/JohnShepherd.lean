import Bible.Catalog

namespace Bible.JohnShepherd

/-! Jhn.10.1 Jhn.10.2 Jhn.10.3 Jhn.10.4 Jhn.10.5 Jhn.10.6 | jesus | Which observation distinguishes the shepherd from a stranger in the proverb?
Entry through the door distinguishes the shepherd from the intruder. The sheep then recognize a voice and follow the shepherd while fleeing a stranger. A follower of a given voice excludes that speaker from the stranger class under the stated contrast. Jesus’ listeners do not yet understand the saying. -/
theorem voice (tells : Talmud.Person → Prop)
    (stranger follows : Nat → Prop)
    (shepherd : Nat)
    (account : tells Catalog.jesus)
    (flock : follows shepherd)
    (flight : ∀ p, stranger p → ¬ follows p) : tells Catalog.jesus ∧ ¬ stranger shepherd := by
  grind

/-! Jhn.10.6 Jhn.10.7 Jhn.10.8 Jhn.10.9 Jhn.10.10 | jesus | How does the second explanation connect entering with going out?
Jesus identifies himself as the door. The entrant is promised safety, movement both in and out, and pasture. The thief’s destructive aim is contrasted with abundant life. On this description going out to pasture is compatible with the safety promised on entry. -/
theorem door (door : Talmud.Person → Prop)
    (enters safe goesOut pasture : Prop)
    (saying : door Catalog.jesus)
    (promise : enters → safe ∧ goesOut ∧ pasture) :
    door Catalog.jesus ∧ (enters → ¬ (safe → ¬ goesOut) ∧ pasture) := by
  grind

/-! Jhn.10.11 Jhn.10.12 Jhn.10.13 Jhn.10.14 Jhn.10.15 |  | What does the approach of the wolf reveal about a hireling?
The hireling abandons the flock and the wolf scatters it. The good shepherd knows the sheep and gives his life. If a hireling would flee at the approach of the wolf, a keeper who stays under that very condition fails the test for a hireling. Mere safety in the absence of danger would not do the same work. -/
theorem wolf (hireling wolf flees : Prop)
    (test : hireling ∧ wolf → flees) : wolf ∧ ¬ flees → ¬ hireling := by
  grind

/-! Jhn.10.14 Jhn.10.15 Jhn.10.16 |  | Does the promise of one fold make the other sheep original members of this fold?
The speaker claims sheep outside this fold and describes their future hearing and gathering. A sheep that belongs to him can be outside the initial fold and within the final one. The two membership predicates then differ on a specific sheep. -/
theorem otherSheep (mine now later hears : Nat → Prop)
    (other : ∃ s, mine s ∧ ¬ now s)
    (gather : ∀ s, mine s → hears s ∧ later s) :
    (∃ s, ¬ now s ∧ hears s ∧ later s) ∧ now ≠ later := by
  obtain ⟨s,m,n⟩ := other
  exact ⟨⟨s,n,gather s m⟩,fun h => n (h.symm ▸ (gather s m).2)⟩

/-! Jhn.10.17 Jhn.10.18 |  | How can receiving a command and laying down life freely appear together?
The speaker claims authority both to lay down life and to take it up. He denies that another takes it away and adds that he received the command from the Father. These claims provide a case of a command without seizure. Treating every command as an act of seizure would contradict that case. -/
theorem power (command lays takes seized : Prop)
    (authority : lays ∧ takes)
    (account : command ∧ ¬ seized) : lays ∧ takes ∧ ¬ (command → seized) := by
  grind

/-! Jhn.10.19 Jhn.10.20 Jhn.10.21 Jhn.9.6 Jhn.9.7 | man-siloe judah | What earlier deed supplies a question for one side of the division?
There is renewed disagreement among the Jews. One group objects even to listening. Others cite the words and ask about opening blind eyes. The earlier man’s sight after washing supplies the deed to be explained. The two judgments on whether to listen cannot be assigned to a single undivided audience. -/
theorem division (member : Talmud.Person → Nat → Prop)
    (reject : Nat → Prop)
    (sees : Talmud.Person → Prop)
    (work : sees Catalog.«man-siloe»)
    (one : ∃ i, member Catalog.judah i ∧ reject i)
    (others : ∃ j, member Catalog.judah j ∧ ¬ reject j) :
    sees Catalog.«man-siloe» ∧ ∃ i j, member Catalog.judah i ∧ member Catalog.judah j ∧ i ≠ j := by
  obtain ⟨i,a,b⟩ := one
  obtain ⟨j,c,d⟩ := others
  exact ⟨work,i,j,a,c,by grind⟩

/-! Jhn.10.22 Jhn.10.23 Jhn.10.24 Jhn.10.25 Jhn.10.26 | jesus jerusalem solomon judah | Whose name locates the conversation at the winter feast?
The feast of dedication places Jesus in Jerusalem. Solomon’s name belongs to the porch. The Jews surround Jesus, who appeals to the works as testimony and speaks of unbelief. An index of named people in the scene must distinguish the person commemorated by the place from the person questioned. -/
theorem porch (walks : Talmud.Person → Catalog.Entry → Prop)
    (porchNamedAfter : Talmud.Person)
    (questions : Talmud.Person → Talmud.Person → Prop)
    (answers : Talmud.Person → Prop)
    (scene : walks Catalog.jesus Catalog.jerusalem ∧ porchNamedAfter = Catalog.solomon)
    (conversation : questions Catalog.judah Catalog.jesus ∧ answers Catalog.jesus) :
    ∃ p, walks p Catalog.jerusalem ∧ questions Catalog.judah p ∧ answers p ∧ p ≠ porchNamedAfter := by
  exact ⟨_,scene.1,conversation.1,conversation.2,by rw [scene.2]; decide⟩

/-! Jhn.10.27 Jhn.10.28 Jhn.10.29 Jhn.10.30 |  | How far does the promise about the sheep extend beyond recognition of the voice?
Hearing, being known and following precede the gift of life and assurance against loss. The language of safety is applied to two hands before the statement of unity. On a reading with the same sheep in view, a taking from either hand contradicts the paired assurances. -/
theorem hands (sheep hears follows takenFromSon takenFromFather : Prop)
    (signs : sheep → hears ∧ follows)
    (one : sheep → ¬ takenFromSon)
    (other : sheep → ¬ takenFromFather) :
    sheep → hears ∧ follows ∧ ¬ (takenFromSon ∨ takenFromFather) := by
  grind

/-! Jhn.10.31 Jhn.10.32 Jhn.10.33 Jhn.10.34 Jhn.10.35 Jhn.10.36 Psa.81.6 | judah jesus | Which ground for stoning do the speakers deny before the appeal to the psalm?
Jesus asks for which good work the Jews would stone him. They deny that ground and allege blasphemy. He appeals to the application of the word gods to recipients of the word. The response challenges the inference from a title alone. The stated charge and the proposed charge are distinguishable before deciding its merits. -/
theorem charge (accuse : Talmud.Person → Talmud.Person → Prop)
    (quotes : Talmud.Person → Prop)
    (work titleGround : Prop)
    (reply : accuse Catalog.judah Catalog.jesus ∧ ¬ work ∧ titleGround)
    (psalm : quotes Catalog.jesus) :
    accuse Catalog.judah Catalog.jesus ∧ quotes Catalog.jesus ∧ ¬ (titleGround ↔ work) := by
  grind

/-! Jhn.10.37 Jhn.10.38 Jhn.10.39 |  | What alternative is offered to someone unconvinced by the speaker?
The first direction concerns the absence of the Father’s works. If the works are present, hearers reluctant to trust the speaker are urged to trust them with a view to knowledge. Under compliance with that direction, refusal of both kinds of trust excludes the presence of the works. The attempted seizure does not show compliance. -/
theorem works (works trustHim trustWorks : Prop)
    (compliance : works ∧ ¬ trustHim → trustWorks) : ¬ trustHim ∧ ¬ trustWorks → ¬ works := by
  grind

/-! Jhn.10.40 Jhn.10.41 Jhn.10.42 Jhn.1.28 | bethany-jordan jordan john jesus | How does returning beyond the Jordan bring John’s testimony back into view?
Jesus stays where John had earlier baptized. The opening identifies Bethany beyond the Jordan. Visitors contrast the absence of signs by John with the truth of what he said about Jesus. The shared location thus connects a witness with the one attested without assigning the signs to the witness. -/
theorem beyondJordan (baptized stays : Talmud.Person → Catalog.Entry → Prop)
    (beyond : Catalog.Entry → Catalog.Entry → Prop)
    (sign : Talmud.Person → Prop)
    (trueReport : Talmud.Person → Talmud.Person → Prop)
    (site : beyond Catalog.«bethany-jordan» Catalog.jordan)
    (earlier : baptized Catalog.john Catalog.«bethany-jordan»)
    (returning : stays Catalog.jesus Catalog.«bethany-jordan»)
    (visitors : ¬ sign Catalog.john ∧ trueReport Catalog.john Catalog.jesus) :
    ∃ site, beyond site Catalog.jordan ∧ baptized Catalog.john site ∧ stays Catalog.jesus site ∧ ¬ ∀ p, trueReport p Catalog.jesus → sign p := by
  exact ⟨_,site,earlier,returning,fun h => visitors.1 (h _ visitors.2)⟩

end Bible.JohnShepherd

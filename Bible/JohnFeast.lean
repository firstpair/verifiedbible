import Bible.Catalog

namespace Bible.JohnFeast

/-! Jhn.7.1 Jhn.7.2 Jhn.7.3 Jhn.7.4 Jhn.7.5 | jesus galilee judah judea | Does urging a more public display of the works establish belief by the speakers?
Jesus remains in Galilee under threat in Judea. As the feast of tabernacles approaches, his brothers recommend showing the works in Judea. The narrator immediately distinguishes that recommendation from belief. The recommendation therefore cannot serve as a sufficient test of belief. -/
theorem proposal (walks : Talmud.Person → Catalog.Entry → Prop)
    (danger : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (feast : Talmud.Person → Prop)
    (urge : Talmud.Person → Catalog.Entry → Prop)
    (believe : Talmud.Person → Prop)
    (setting : walks Catalog.jesus Catalog.galilee ∧ danger Catalog.judah Catalog.jesus Catalog.judea ∧ feast Catalog.judah)
    (advice : urge Catalog.jesus Catalog.judea)
    (narrator : ¬ believe Catalog.jesus) :
    walks Catalog.jesus Catalog.galilee ∧ danger Catalog.judah Catalog.jesus Catalog.judea ∧ feast Catalog.judah ∧ ¬ ∀ p, urge p Catalog.judea → believe p := by
  grind

/-! Jhn.7.6 Jhn.7.7 Jhn.7.8 Jhn.7.9 Jhn.7.10 | jesus galilee | What distinction in the narrative permits a later journey in secret?
The exchange distinguishes Jesus’ time from that of the brothers. He stays in Galilee when they go up. His subsequent journey takes place after theirs and without their publicity. On a reading of the first refusal as applying to their departure, the later action falls outside that occasion. -/
theorem twoTimes (stays : Talmud.Person → Catalog.Entry → Nat → Prop)
    (departs : Talmud.Person → Nat)
    (brothers : Nat)
    (waits : stays Catalog.jesus Catalog.galilee brothers)
    (afterwards : brothers < departs Catalog.jesus) :
    ∃ t, stays Catalog.jesus Catalog.galilee t ∧ t ≠ departs Catalog.jesus := by
  exact ⟨_,waits,by omega⟩

/-! Jhn.7.11 Jhn.7.12 Jhn.7.13 Jhn.7.14 Jhn.7.15 Jhn.7.16 | judah jesus | How can the crowd be discussing Jesus when no one speaks openly of him?
The search at the feast elicits different opinions in private. Fear of the Jews explains the lack of public speech. Around the middle of the feast Jesus himself teaches in the temple. The question about his learning receives an answer about the source of his teaching. The initial silence has a limited audience and time. -/
theorem publicity (seek fear teaches : Talmud.Person → Prop)
    (privateTalk publicTalk : Prop)
    (scene : seek Catalog.judah ∧ fear Catalog.judah)
    (reports : privateTalk ∧ ¬ publicTalk)
    (later : teaches Catalog.jesus) :
    seek Catalog.judah ∧ fear Catalog.judah ∧ teaches Catalog.jesus ∧ ¬ (privateTalk → publicTalk) := by
  grind

/-! Jhn.7.16 Jhn.7.17 Jhn.7.18 | jesus | What would disqualify a claim to speak entirely on one’s own authority?
Jesus relates doing the sender’s will to recognition of the doctrine. The speaker who speaks from himself seeks his own glory. Denial of that aim rules out the first description. The positive assessment of one who seeks the sender’s glory can be retained without equating recognition and authorship. -/
theorem source (answers : Talmud.Person → Prop)
    (doesWill recognizes ownSource ownGlory seeksSender trueWord : Prop)
    (answer : answers Catalog.jesus)
    (test : doesWill → recognizes)
    (self : ownSource → ownGlory)
    (other : seeksSender → trueWord) :
    answers Catalog.jesus ∧ (doesWill ∧ ¬ ownGlory ∧ seeksSender → recognizes ∧ ¬ ownSource ∧ trueWord) := by
  grind

/-! Jhn.7.19 Jhn.7.20 Jhn.7.21 Jhn.7.22 | jesus moses | Does giving a law settle who first practised its rite?
The challenge about receiving and keeping the law leads to a dispute about the intent to kill. Jesus then speaks of one work that caused wonder. In the example Moses gives circumcision, while the parenthesis places its origin among the fathers. Transmission and origination are separate predicates here. -/
theorem transmission (mentions : Talmud.Person → Talmud.Person → Prop)
    (gave began : Talmud.Person → Prop)
    (illustration : mentions Catalog.jesus Catalog.moses)
    (law : gave Catalog.moses)
    (parenthesis : ¬ began Catalog.moses) :
    mentions Catalog.jesus Catalog.moses ∧ ¬ ∀ p, gave p → began p := by
  grind

/-! Jhn.7.21 Jhn.7.22 Jhn.7.23 Jhn.7.24 Jhn.5.8 Jhn.5.9 | moses jesus | Which premise is needed to move from Sabbath circumcision to the case of healing?
Circumcision is performed on the Sabbath so that the law of Moses will be kept. Jesus asks about anger at making a whole person sound on the Sabbath. The comparison needs a judgment that the permission extends from that part to the whole. Rejection of the conclusion while granting the example pinpoints the disputed premise. -/
theorem wholeMan (law heals : Talmud.Person → Prop)
    (partAllowed wholeAllowed : Prop)
    (basis : law Catalog.moses ∧ heals Catalog.jesus)
    (practice : partAllowed) :
    law Catalog.moses ∧ heals Catalog.jesus ∧ (¬ wholeAllowed ↔ ¬ (partAllowed → wholeAllowed)) := by
  grind

/-! Jhn.7.25 Jhn.7.26 Jhn.7.27 Jhn.7.28 Jhn.7.29 Jhn.7.30 | jerusalem jesus | Which two kinds of knowledge enter the argument at Jerusalem?
Some residents wonder why the authorities permit public speech. They appeal to knowing where Jesus comes from. His reply grants a form of knowledge while denying that they know the one who sent him. The attempted seizure fails. The two knowledge claims can stand together once their objects are distinguished. -/
theorem known (knows knowsSender seizes : Catalog.Entry → Talmud.Person → Prop)
    (reply : knows Catalog.jerusalem Catalog.jesus ∧ ¬ knowsSender Catalog.jerusalem Catalog.jesus)
    (hour : ¬ seizes Catalog.jerusalem Catalog.jesus) :
    ∃ city p, knows city p ∧ ¬ knowsSender city p ∧ ¬ seizes city p := by
  exact ⟨_,_,reply.1,reply.2,hour⟩

/-! Jhn.7.30 Jhn.7.31 Jhn.7.32 Jhn.7.33 Jhn.7.34 Jhn.7.35 Jhn.7.36 | pharisee jesus judah gentile | Does the question about the dispersion give the announced destination?
Some believe on account of the signs. The Pharisees hear the talk and officers are sent. Jesus speaks of returning to his sender after a little time. The Jews ask if he will teach among the dispersed Gentiles. That proposed itinerary belongs to their question. The question can be evaluated against the announcement only by adding a premise that connects the announced return with that route. -/
theorem destination (sends : Catalog.Entry → Talmud.Person → Prop)
    (asks : Talmud.Person → Catalog.Entry → Prop)
    (returns : Talmud.Person → Prop)
    (officers : sends Catalog.pharisee Catalog.jesus)
    (words : returns Catalog.jesus)
    (question : asks Catalog.judah Catalog.gentile) :
    sends Catalog.pharisee Catalog.jesus ∧ returns Catalog.jesus ∧ asks Catalog.judah Catalog.gentile ∧ (∀ route : Talmud.Person → Catalog.Entry → Prop, (returns Catalog.jesus → route Catalog.jesus Catalog.gentile) ↔ route Catalog.jesus Catalog.gentile) := by
  exact ⟨officers,words,question,fun _ => ⟨fun h => h words,fun h _ => h⟩⟩

/-! Jhn.7.37 Jhn.7.38 Jhn.7.39 | jesus | Does the invitation to drink date the reception of the Spirit to the same day?
On the great day Jesus invites the thirsty. The narrator explains the rivers of living water in terms of the Spirit whom believers were to receive. He gives the reason for the delay as the glorification still to come. If glorification is required first, reception cannot be placed at the invitation. -/
theorem lastDay (cries glory : Talmud.Person → Nat)
    (receives : Nat)
    (stillFuture : cries Catalog.jesus < glory Catalog.jesus)
    (condition : glory Catalog.jesus ≤ receives) :
    cries Catalog.jesus ≠ receives ∧ cries Catalog.jesus < receives := by
  omega

/-! Jhn.7.40 Jhn.7.41 Jhn.7.42 Jhn.7.43 Jhn.7.44 Mat.2.1 | jesus galilee david bethlehem | Does an association with Galilee exclude the birthplace invoked in the dispute?
Hearers of the words about water differ about the prophet and the Christ. An objection invokes the seed of David and Bethlehem. Matthew supplies Bethlehem as the birthplace. That can coexist with an association with Galilee. This comparison tests the geographical objection and leaves the separate question of descent explicit. -/
theorem origin (associated born : Talmud.Person → Catalog.Entry → Prop)
    (criterion : Talmud.Person → Catalog.Entry → Prop)
    (heard : associated Catalog.jesus Catalog.galilee)
    (appeal : criterion Catalog.david Catalog.bethlehem)
    (birth : born Catalog.jesus Catalog.bethlehem) :
    criterion Catalog.david Catalog.bethlehem ∧ ¬ ∀ p, associated p Catalog.galilee → ¬ born p Catalog.bethlehem := by
  grind

/-! Jhn.7.45 Jhn.7.46 Jhn.7.47 Jhn.7.48 Jhn.7.49 | pharisee | What do the officers give as their reason for coming back empty-handed?
The officers appeal to the manner of the speaker. The Pharisees challenge their judgment by referring to rulers, Pharisees and the crowd. The officers’ report establishes that speech impressed them. It does not record the verdict of every ruler. -/
theorem officers (returnsTo challenges : Catalog.Entry → Prop)
    (impressed brought : Prop)
    (report : returnsTo Catalog.pharisee ∧ impressed)
    (question : challenges Catalog.pharisee ∧ ¬ brought) :
    returnsTo Catalog.pharisee ∧ challenges Catalog.pharisee ∧ ¬ (impressed → brought) := by
  grind

/-! Jhn.7.50 Jhn.7.51 Jhn.7.52 Jhn.7.53 | nicodemus galilee | What does Nicodemus ask to have established before judgment?
Nicodemus asks about hearing the person first and finding out what he does. His opponents answer with a question about Galilee and a claim about prophets, then all go home. A geographical assertion cannot by itself supply either required inquiry. Under his proposed rule, lack of either blocks a verdict. -/
theorem hearing (asks : Talmud.Person → Prop)
    (repliesAbout : Catalog.Entry → Prop)
    (heard actsKnown verdict : Prop)
    (question : asks Catalog.nicodemus ∧ (verdict → heard ∧ actsKnown))
    (answer : repliesAbout Catalog.galilee) :
    asks Catalog.nicodemus ∧ repliesAbout Catalog.galilee ∧ (¬ heard ∨ ¬ actsKnown → ¬ verdict) := by
  grind

end Bible.JohnFeast

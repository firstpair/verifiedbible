import Bible.Catalog

namespace Bible.JohnSiloe

/-! Jhn.9.1 Jhn.9.2 Jhn.9.3 Jhn.9.4 Jhn.9.5 | jesus man-siloe parents-siloe | Which assumption in the disciples’ question does the answer reject?
They ask whether the man’s blindness from birth was due to his sin or that of his parents. Jesus rejects both proposed explanations and turns to the manifestation of works and the time for doing them. This defeats the assumption that the two causes exhaust the possibilities. It makes no general claim about the conduct of the family. -/
theorem alternatives (saw : Talmud.Person → Talmud.Person → Prop)
    (blindBirth selfCause : Talmud.Person → Prop)
    (familyCause : Catalog.Entry → Talmud.Person → Prop)
    (setting : saw Catalog.jesus Catalog.«man-siloe» ∧ blindBirth Catalog.«man-siloe»)
    (answer : ¬ selfCause Catalog.«man-siloe» ∧ ¬ familyCause Catalog.«parents-siloe» Catalog.«man-siloe») :
    saw Catalog.jesus Catalog.«man-siloe» ∧ ¬ ∀ p, blindBirth p → selfCause p ∨ familyCause Catalog.«parents-siloe» p := by
  grind

/-! Jhn.9.6 Jhn.9.7 Jhn.9.11 Jhn.5.2 Jhn.5.7 Jhn.5.8 Jhn.5.9 | jesus man-siloe shelah-h7975a man-bethesda bethesda | Which of the two commands actually sends a man to wash?
Jesus puts clay on the eyes and sends the man to the pool of Siloe. The man’s account repeats the direction, washing and result. The other man describes difficulty reaching the water at Bethesda and is told to carry his bed. Keeping separate keys for the pools keeps those instructions attached to the right men. -/
theorem twoPools (sends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (washes waits : Talmud.Person → Catalog.Entry → Prop)
    (sees walks : Talmud.Person → Prop)
    (word : sends Catalog.jesus Catalog.«man-siloe» Catalog.«shelah-h7975a»)
    (report : washes Catalog.«man-siloe» Catalog.«shelah-h7975a» ∧ sees Catalog.«man-siloe»)
    (other : waits Catalog.«man-bethesda» Catalog.bethesda ∧ walks Catalog.«man-bethesda») :
    ∃ p q a b, sends Catalog.jesus p a ∧ washes p a ∧ sees p ∧ waits q b ∧ walks q ∧ p ≠ q ∧ a ≠ b := by
  exact ⟨_,_,_,_,word,report.1,report.2,other.1,other.2,by decide,by decide⟩

/-! Jhn.9.8 Jhn.9.9 Jhn.9.10 Jhn.9.11 Jhn.9.12 | man-siloe jesus shelah-h7975a | What can the man tell neighbours who disagree about his identity?
He identifies himself, names Jesus and recalls the instruction to wash at Siloe. Asked where the healer is, he says he does not know. Knowing a name and the place of a completed act need not include knowing the present location of the other participant. -/
theorem neighbours (names locates : Talmud.Person → Talmud.Person → Prop)
    (recalls : Talmud.Person → Catalog.Entry → Prop)
    (report : names Catalog.«man-siloe» Catalog.jesus ∧ recalls Catalog.«man-siloe» Catalog.«shelah-h7975a»)
    (limit : ¬ locates Catalog.«man-siloe» Catalog.jesus) :
    ¬ ∀ witness healer, names witness healer ∧ recalls witness Catalog.«shelah-h7975a» → locates witness healer := by
  exact fun rule => limit (rule _ _ report)

/-! Jhn.9.13 Jhn.9.14 Jhn.9.15 Jhn.9.16 Jhn.9.17 | pharisee man-siloe jesus | How do the same events produce opposing judgments among the Pharisees?
Jesus made clay on the Sabbath. The man recounts the application, the washing and his sight. One argument proceeds from a judgment about Sabbath observance. Another questions whether a sinner can do such a sign. If these tests are made to yield opposite judgments of the same person, they cannot both be retained unchanged. The man calls him a prophet. -/
theorem division (question : Catalog.Entry → Talmud.Person → Prop)
    (callsProphet : Talmud.Person → Talmud.Person → Prop)
    (fromGod : Talmud.Person → Prop)
    (breach sign : Prop)
    (hearing : question Catalog.pharisee Catalog.«man-siloe»)
    (answer : callsProphet Catalog.«man-siloe» Catalog.jesus)
    (first : breach → ¬ fromGod Catalog.jesus)
    (second : sign → fromGod Catalog.jesus) :
    question Catalog.pharisee Catalog.«man-siloe» ∧ callsProphet Catalog.«man-siloe» Catalog.jesus ∧ ¬ (breach ∧ sign) := by
  grind

/-! Jhn.9.18 Jhn.9.19 Jhn.9.20 Jhn.9.21 Jhn.9.22 Jhn.9.23 | parents-siloe man-siloe judah jesus | Which parts of the story do the parents agree to certify?
The parents tell the Jews that this is their son and that he was born blind. They decline to say how or by whom his eyes were opened and refer the question to their adult son. The narrator adds the risk of expulsion for confessing Jesus. The distinction concerns what they attest, without inferring their private knowledge from fear. -/
theorem parents (vouch birth explain refer : Catalog.Entry → Talmud.Person → Prop)
    (fear : Catalog.Entry → Talmud.Person → Prop)
    (penalty : Talmud.Person → Talmud.Person → Prop)
    (answer : vouch Catalog.«parents-siloe» Catalog.«man-siloe» ∧ birth Catalog.«parents-siloe» Catalog.«man-siloe»)
    (limit : ¬ explain Catalog.«parents-siloe» Catalog.«man-siloe» ∧ refer Catalog.«parents-siloe» Catalog.«man-siloe»)
    (reason : fear Catalog.«parents-siloe» Catalog.judah ∧ penalty Catalog.judah Catalog.jesus) :
    penalty Catalog.judah Catalog.jesus ∧ ∃ f p, fear f Catalog.judah ∧ vouch f p ∧ birth f p ∧ refer f p ∧ ¬ explain f p := by
  exact ⟨reason.2,_,_,reason.1,answer.1,answer.2,limit.2,limit.1⟩

/-! Jhn.9.24 Jhn.9.25 Jhn.9.26 Jhn.9.27 | man-siloe | What is the single contrast the witness maintains under renewed questioning?
The second summons invites agreement with a judgment about the healer. The man declines to settle it. His own testimony distinguishes former blindness from present sight. He says that he has already described how this happened. Denial of sight at the earlier time and affirmation now rule out a constant condition across those times. -/
theorem oneThing (sees : Talmud.Person → Nat → Prop)
    (before now : Nat)
    (earlier : ¬ sees Catalog.«man-siloe» before)
    (later : sees Catalog.«man-siloe» now) :
    before ≠ now ∧ ¬ ∀ t u, sees Catalog.«man-siloe» t ↔ sees Catalog.«man-siloe» u := by
  grind

/-! Jhn.9.28 Jhn.9.29 Jhn.9.30 Jhn.9.31 Jhn.9.32 Jhn.9.33 Jhn.9.34 | moses jesus man-siloe | How does the witness respond to the contrast between Moses and the unknown origin of the healer?
The questioners appeal to God’s speech to Moses. The witness reasons from the opening of eyes blind from birth and his claim that the healer could do nothing unless he were of God. His conclusion follows by exclusion of that inability. The record of expulsion gives the response to the witness separately. -/
theorem argument (acknowledge expelled : Talmud.Person → Prop)
    (healed : Talmud.Person → Talmud.Person → Prop)
    (ofGod : Talmud.Person → Prop)
    (appeal : acknowledge Catalog.moses)
    (work : healed Catalog.jesus Catalog.«man-siloe»)
    (premise : ¬ ofGod Catalog.jesus → ¬ healed Catalog.jesus Catalog.«man-siloe»)
    (outcome : expelled Catalog.«man-siloe») :
    acknowledge Catalog.moses ∧ ofGod Catalog.jesus ∧ expelled Catalog.«man-siloe» := by
  grind

/-! Jhn.9.35 Jhn.9.36 Jhn.9.37 Jhn.9.38 | jesus man-siloe | When does the man identify the person in whom he is asked to believe?
Jesus finds him after expulsion. The man asks who the Son of God is. The reply identifies him with the one seen and speaking. The confession follows. Substituting the speaker for the one asked about specifies the object of the confession. -/
theorem recognizes (finds speaksTo believes : Talmud.Person → Talmud.Person → Prop)
    (askedAbout : Talmud.Person)
    (meeting : finds Catalog.jesus Catalog.«man-siloe» ∧ speaksTo Catalog.jesus Catalog.«man-siloe»)
    (identity : askedAbout = Catalog.jesus)
    (reply : believes Catalog.«man-siloe» askedAbout) :
    ∃ p, finds p Catalog.«man-siloe» ∧ speaksTo p Catalog.«man-siloe» ∧ believes Catalog.«man-siloe» p := by
  exact ⟨_,meeting.1,meeting.2,identity ▸ reply⟩

/-! Jhn.9.39 Jhn.9.40 Jhn.9.41 | pharisee jesus | What distinguishes the closing use of sight from the healed man’s report?
Jesus speaks of reversal and the Pharisees ask if they too are blind. The answer links their claim to see with remaining sin. Under the stated counterfactual that blindness would exclude guilt, the assertion of continuing guilt rules out blindness in that sense. No deduction about physical eyesight is needed. -/
theorem claim (asks : Catalog.Entry → Talmud.Person → Prop)
    (blind claimsSight guilt : Prop)
    (question : asks Catalog.pharisee Catalog.jesus)
    (condition : blind → ¬ guilt)
    (reply : claimsSight ∧ guilt) :
    asks Catalog.pharisee Catalog.jesus ∧ claimsSight ∧ ¬ blind := by
  grind

end Bible.JohnSiloe

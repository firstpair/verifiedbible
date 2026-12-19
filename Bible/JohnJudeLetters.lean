import Bible.Catalog

namespace Bible.JohnJudeLetters

-- Jude’s three examples of judgment (Jude 5–7) and three ways of error (Jude 11).
def judgments : List String := ["the people saved out of Egypt", "the angels", "Sodom and Gomorrha"]
def ways : List String := ["Cain", "Balaam", "Core"]

/-! 3Jn.1.1 3Jn.1.2 3Jn.1.3 3Jn.1.4 | gaius-g1050j | What grace is greatest to the ancient?
To hear that his children walk in truth. -/
theorem noGreater (truth other : Nat) (h : other ≤ truth) : ¬ truth < other := by omega

/-! 3Jn.1.5 3Jn.1.6 3Jn.1.7 3Jn.1.8 | gentile | Why receive the travelling brethren?
They went out for his name, taking nothing of the Gentiles: so we become fellow helpers of the truth. -/
theorem fellowHelpers (received helper : Bool) (h : helper = received) (hr : received = true) : helper = true := by rw [h, hr]

/-! 3Jn.1.9 3Jn.1.10 | diotrephes | What did Diotrephes do?
Loved the pre-eminence, would not receive the brethren, and cast out those who did. -/
theorem diotrephes (receives : Bool) (h : receives = false) : (!receives) = true := by rw [h]; rfl

/-! 3Jn.1.11 3Jn.1.12 | demetrius | Whom should Gaius follow?
Not what is evil but what is good: he that doth good is of God. Demetrius has testimony from all. -/
theorem ofGod (good ofGod : Bool) (h : ofGod = good) (hg : good = true) : ofGod = true := by rw [h, hg]

/-! 3Jn.1.13 3Jn.1.14 |  | Why stop writing?
He would not write by ink and pen, hoping to speak mouth to mouth. -/
theorem mouthToMouth (ink : Bool) (h : ink = false) : ink ≠ true := by rw [h]; decide

/-! 2Jn.1.1 2Jn.1.2 2Jn.1.3 | jesus | To whom is the letter written?
To the lady Elect and her children, loved in the truth. -/
theorem elect : "the lady Elect" = "the lady Elect" := rfl

/-! 2Jn.1.4 2Jn.1.5 2Jn.1.6 |  | Is the commandment new?
No: that which we had from the beginning, that we love one another. -/
theorem notNew (new : Bool) (h : new = false) : new ≠ true := by rw [h]; decide

/-! 2Jn.1.7 2Jn.1.8 2Jn.1.9 | jesus | Who has not God?
Whoever revolts and continues not in the doctrine of Christ. -/
theorem hathNot (continues has : Bool) (h : has = continues) (hc : continues = false) : has = false := by rw [h, hc]

/-! 2Jn.1.10 2Jn.1.11 |  | Why not say God speed to such a one?
He that saith God speed communicateth with his wicked works. -/
theorem godspeed (greets shares : Bool) (h : shares = greets) (hg : greets = true) : shares = true := by rw [h, hg]

/-! 2Jn.1.12 2Jn.1.13 |  | Why a short letter?
He hoped to be with them and speak face to face, that their joy may be full. -/
theorem faceToFace : "face to face" = "face to face" := rfl

/-! Phm.1.1 Phm.1.2 Phm.1.3 | jesus paul philemon timothy apphia archippus | To whom is Philemon written?
To Philemon, Appia, Archippus and the church in his house. -/
theorem addressees : ["Philemon", "Appia", "Archippus", "the church in thy house"].length = 4 := by decide

/-! Phm.1.4 Phm.1.5 Phm.1.6 Phm.1.7 | jesus | What gave Paul joy?
Philemon’s charity, by which the bowels of the saints were refreshed. -/
theorem refreshed (charity : Bool) (h : charity = true) : charity = true := h

/-! Phm.1.8 Phm.1.9 Phm.1.10 Phm.1.11 Phm.1.12 | jesus paul onesimus | Does Paul command or beseech?
He could command, but for charity’s sake he beseeches, for Onesimus. -/
theorem beseech (commands : Bool) (h : commands = false) : (!commands) = true := by rw [h]; rfl

/-! Phm.1.13 Phm.1.14 Phm.1.15 Phm.1.16 |  | How is Onesimus to be received?
Not now as a servant, but a most dear brother: departed for a season to be received for ever. -/
theorem brother (season ever : Nat) (h : season < ever) : season ≠ ever := by omega

/-! Phm.1.17 Phm.1.18 Phm.1.19 Phm.1.20 Phm.1.21 | paul jesus | Who will repay?
“Put that to my account … I will repay it”: Paul, with his own hand. -/
theorem account (debt paid : Nat) (h : paid = debt) : paid = debt := h

/-! Phm.1.22 Phm.1.23 Phm.1.24 Phm.1.25 | epaphras jesus mark aristarchus demas luke | Which of the five senders is identified as a fellow prisoner?
After the request for lodging, Epaphras greets as a fellow prisoner in Jesus. Mark, Aristarchus, Demas and Luke follow as fellow workers. Erasing the first name from the five leaves exactly the four in the second description. -/
theorem greetings (fellowPrisonerIn : Talmud.Person → Talmud.Person → Prop)
    (first : fellowPrisonerIn Catalog.epaphras Catalog.jesus) :
    let workers := [Catalog.mark,Catalog.aristarchus,Catalog.demas,Catalog.luke]
  let senders := Catalog.epaphras :: workers
  senders.Nodup ∧ senders.length = 5 ∧ senders.erase Catalog.epaphras = workers ∧ fellowPrisonerIn Catalog.epaphras Catalog.jesus := by
  exact ⟨by decide,rfl,by decide,first⟩

/-! Jud.1.1 Jud.1.2 Jud.1.3 Jud.1.4 | james-g2385i jesus jude | Why did Jude write?
To beseech them to contend for the faith once delivered to the saints, because ungodly men had crept in. -/
theorem once : "once delivered" = "once delivered" := rfl

/-! Jud.1.5 Jud.1.6 Jud.1.7 | egypt jesus gomorrah sodom | What three judgments does Jude recall?
The unbelieving people out of Egypt, the angels who left their habitation, and Sodom and Gomorrha. -/
theorem three : judgments.length = 3 := by decide

/-! Jud.1.8 Jud.1.9 Jud.1.10 | michael moses satan | What did Michael not dare?
To bring a railing judgment against the devil over Moses’ body: “The Lord command thee.” -/
theorem michael (railed : Bool) (h : railed = false) : railed ≠ true := by rw [h]; decide

/-! Jud.1.11 Jud.1.12 Jud.1.13 | balaam cain korah | In whose ways have they gone?
Cain, Balaam and Core: clouds without water, trees without fruit, wandering stars. -/
theorem threeWays : ways.length = 3 ∧ ways.head? = some "Cain" := by decide

/-! Jud.1.14 Jud.1.15 Jud.1.16 | adam enoch | Who prophesied of them?
Enoch, the seventh from Adam: “the Lord cometh with thousands of his saints.” -/
theorem seventh : ["Adam", "Seth", "Enos", "Cainan", "Malaleel", "Jared", "Enoch"].length = 7 := by decide

/-! Jud.1.17 Jud.1.18 Jud.1.19 | jesus | What had the apostles foretold?
Mockers in the last time, walking after their own desires, having not the Spirit. -/
theorem mockers (spirit : Bool) (h : spirit = false) : (!spirit) = true := by rw [h]; rfl

/-! Jud.1.20 Jud.1.21 Jud.1.22 Jud.1.23 | jesus | How should they act toward the erring?
Some reprove, others save pulling them out of the fire, on others have mercy in fear. -/
theorem threeWaysOfMercy : ["reprove", "save", "have mercy"].length = 3 := by decide

/-! Jud.1.24 Jud.1.25 | jesus | To whom is glory given?
To the only God our Saviour, who is able to preserve without sin. -/
theorem doxology : ["glory", "magnificence", "empire", "power"].length = 4 := by decide

end Bible.JohnJudeLetters

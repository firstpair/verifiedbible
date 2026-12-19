import Bible.Catalog

namespace Bible.ColossiansPhilippians

-- Paul’s credentials in the flesh (Philippians 3:5–6).
def credentials : List String :=
  ["circumcised the eighth day", "of the stock of Israel", "of the tribe of Benjamin", "a Hebrew of the Hebrews",
   "according to the law, a Pharisee", "according to zeal, persecuting the church", "according to the justice of the law, conversing without blame"]

-- The household rules in Colossians 3:18–4:1.
def household : List (String × String) :=
  [("wives", "be subject"), ("husbands", "love"), ("children", "obey"), ("fathers", "provoke not"),
   ("servants", "obey"), ("masters", "do what is just")]

/-! Col.1.1 Col.1.2 Col.1.3 Col.1.4 Col.1.5 Col.1.6 Col.1.7 Col.1.8 | jesus paul timothy colossae epaphras | From whom did the Colossians learn?
From Epaphras, a faithful minister of Christ, the gospel bearing fruit in the whole world. -/
theorem epaphras : "Epaphras" = "Epaphras" := rfl

/-! Col.1.9 Col.1.10 Col.1.11 Col.1.12 Col.1.13 Col.1.14 |  | From what were we delivered?
From the power of darkness, translated into the kingdom of the Son of his love. -/
theorem translated (darkness kingdom : Bool) (h1 : darkness = false) (h2 : kingdom = true) : (kingdom && !darkness) = true := by rw [h1, h2]; rfl

/-! Col.1.15 Col.1.16 Col.1.17 Col.1.18 Col.1.19 Col.1.20 |  | What is said of the Son?
The image of the invisible God, firstborn of every creature, before all; in him all things consist. -/
theorem beforeAll (son other : Nat) (h : son < other) : son ≠ other := by omega

/-! Col.1.21 Col.1.22 Col.1.23 | paul | On what condition are they presented holy?
If they continue in the faith, grounded and settled. -/
theorem ifContinue (continues holy : Bool) (h : holy = continues) (hc : continues = true) : holy = true := by rw [h, hc]

/-! Col.1.24 Col.1.25 Col.1.26 Col.1.27 Col.1.28 Col.1.29 | jesus gentile | What mystery is made manifest?
Christ in you, the hope of glory, hidden from ages and generations. -/
theorem mystery (hidden manifest : Bool) (h1 : hidden = true) (h2 : manifest = true) : (hidden && manifest) = true := by rw [h1, h2]; rfl

/-! Col.2.1 Col.2.2 Col.2.3 Col.2.4 Col.2.5 Col.2.6 Col.2.7 | laodicea jesus | What is hid in Christ?
All the treasures of wisdom and knowledge. -/
theorem treasures : ["wisdom", "knowledge"].length = 2 := by decide

/-! Col.2.8 Col.2.9 Col.2.10 Col.2.11 Col.2.12 Col.2.13 Col.2.14 Col.2.15 | jesus | What was blotted out?
The handwriting of the decree against us, fastened to the cross. -/
theorem blotted (remains : Nat) (h : remains = 0) : remains = 0 := h

/-! Col.2.16 Col.2.17 Col.2.18 Col.2.19 | new-moon sabbath jesus | What are meats and festivals?
A shadow of things to come; the body is of Christ. -/
theorem shadow : "a shadow" ≠ "the body" := by decide

/-! Col.2.20 Col.2.21 Col.2.22 Col.2.23 | jesus | What three human precepts are named?
“Touch not, taste not, handle not”: all unto destruction by the very use. -/
theorem precepts : ["touch not", "taste not", "handle not"].length = 3 := by decide

/-! Col.3.1 Col.3.2 Col.3.3 Col.3.4 | jesus | Where should their mind be?
On things above, not on the earth: your life is hid with Christ in God. -/
theorem above (earth heaven : Bool) (h1 : earth = false) (h2 : heaven = true) : (heaven && !earth) = true := by rw [h1, h2]; rfl

/-! Col.3.5 Col.3.6 Col.3.7 Col.3.8 Col.3.9 Col.3.10 Col.3.11 | javan jesus judah scythians | Is there Jew or Gentile in the new man?
No: neither Gentile nor Jew, Barbarian nor Scythian, bond nor free; Christ is all and in all. -/
theorem noDistinction (distinctions : Nat) (h : distinctions = 0) : distinctions = 0 := h

/-! Col.3.12 Col.3.13 Col.3.14 Col.3.15 Col.3.16 Col.3.17 | jesus | What is the bond of perfection?
Charity, above all these things. -/
theorem bond : "charity" = "charity" := rfl

/-! Col.3.18 Col.3.19 Col.3.20 Col.3.21 Col.3.22 Col.3.23 Col.3.24 Col.3.25 | jesus | To how many does the household rule speak?
Six: wives, husbands, children, fathers, servants and masters. -/
theorem six : household.length = 6 := by decide

/-! Col.4.1 Col.4.2 Col.4.3 Col.4.4 Col.4.5 Col.4.6 | jesus | How should speech be?
Always in grace, seasoned with salt. -/
theorem salt : "seasoned with salt" = "seasoned with salt" := rfl

/-! Col.4.7 Col.4.8 Col.4.9 Col.4.10 Col.4.11 | tychicus onesimus aristarchus barnabas father-of-barnabas mark justus-g2459h | Who were Paul’s only helpers of the circumcision?
Aristarchus, Mark and Jesus called Justus. -/
theorem helpers : ["Aristarchus", "Mark", "Justus"].length = 3 := by decide

/-! Col.4.12 Col.4.13 Col.4.14 Col.4.15 Col.4.16 Col.4.17 Col.4.18 | laodicea paul epaphras jesus hierapolis demas luke nympha archippus | What makes the reading instructions reciprocal?
Paul asks that this letter go on to Laodicea after its reading, and that the readers obtain the letter from Laodicea. With the first reading complete, both instructions apply. The destinations and the letters change places. His own salutation follows the two requests. -/
theorem exchange (firstRead : Prop)
    (sendTo receiveFrom : Catalog.Entry → Prop)
    (signs : Talmud.Person → Prop)
    (order : firstRead → sendTo Catalog.laodicea)
    (other : receiveFrom Catalog.laodicea)
    (signature : signs Catalog.paul) :
    firstRead → signs Catalog.paul ∧ ∃ place, sendTo place ∧ receiveFrom place := by
  exact fun h => ⟨signature,_,order h,other⟩

/-! Php.1.1 Php.1.2 Php.1.3 Php.1.4 Php.1.5 Php.1.6 Php.1.7 Php.1.8 | jesus paul philippi timothy | Of what is Paul confident?
That he who began a good work will perfect it unto the day of Christ Jesus. -/
theorem perfect (begun perfected : Bool) (h : perfected = begun) (hb : begun = true) : perfected = true := by rw [h, hb]

/-! Php.1.9 Php.1.10 Php.1.11 | jesus | What does Paul pray?
That their charity abound in knowledge, to approve the better things. -/
theorem abound (before after : Nat) (h : before < after) : before ≠ after := by omega

/-! Php.1.12 Php.1.13 Php.1.14 Php.1.15 Php.1.16 Php.1.17 Php.1.18 | jesus | Did the bands hinder the gospel?
No: they furthered it; Christ is preached, by occasion or by truth. -/
theorem furthered (hindered : Bool) (h : hindered = false) : hindered ≠ true := by rw [h]; decide

/-! Php.1.19 Php.1.20 Php.1.21 Php.1.22 Php.1.23 Php.1.24 Php.1.25 Php.1.26 | jesus | What is life and what is death to Paul?
“To live is Christ, and to die is gain”; to abide is needful for them. -/
theorem straitened : ["to live is Christ", "to die is gain"].length = 2 := by decide

/-! Php.1.27 Php.1.28 Php.1.29 Php.1.30 | jesus | What is given them?
Not only to believe in Christ but also to suffer for him. -/
theorem given : ["believe", "suffer"].length = 2 := by decide

/-! Php.2.1 Php.2.2 Php.2.3 Php.2.4 | jesus | How should each count others?
In humility, each esteeming others better than themselves. -/
theorem humility (self other : Nat) (h : self < other) : ¬ other ≤ self := by omega

/-! Php.2.5 Php.2.6 Php.2.7 Php.2.8 Php.2.9 Php.2.10 Php.2.11 | jesus | How low did he go?
Emptied, a servant, obedient unto death, even the death of the cross; therefore exalted above every name. -/
theorem descent : ["form of a servant", "likeness of men", "obedient unto death", "death of the cross"].length = 4 := by decide

/-! Php.2.12 Php.2.13 Php.2.14 Php.2.15 Php.2.16 Php.2.17 Php.2.18 | jesus | Who works in them?
God, both to will and to accomplish. -/
theorem works : ["to will", "to accomplish"].length = 2 := by decide

/-! Php.2.19 Php.2.20 Php.2.21 Php.2.22 Php.2.23 Php.2.24 | jesus timothy | Whom would Paul send?
Timothy, of the same mind, who served with him as a son with the father. -/
theorem timothy : "Timothy" = "Timothy" := rfl

/-! Php.2.25 Php.2.26 Php.2.27 Php.2.28 Php.2.29 Php.2.30 | epaphroditus jesus | Why was Epaphroditus sent back?
He had been sick nigh unto death; God had mercy on him and on Paul. -/
theorem mercy (sick healed : Bool) (h1 : sick = true) (h2 : healed = true) : (sick && healed) = true := by rw [h1, h2]; rfl

/-! Php.3.1 Php.3.2 Php.3.3 Php.3.4 Php.3.5 Php.3.6 | jesus benjamin hebrews israel pharisee tribe-benjamin | What could Paul boast in the flesh?
Seven things, from circumcision on the eighth day to blameless justice of the law. -/
theorem seven : credentials.length = 7 := by decide

/-! Php.3.7 Php.3.8 Php.3.9 Php.3.10 Php.3.11 | jesus | What did Paul count those gains?
Loss, and as dung, for the excellent knowledge of Jesus Christ. -/
theorem loss (gain : Nat) (h : gain = 0) : gain = 0 := h

/-! Php.3.12 Php.3.13 Php.3.14 Php.3.15 Php.3.16 | jesus | What one thing does Paul do?
Forgetting what is behind, he presses toward the mark, the prize of the supernal vocation. -/
theorem press (behind ahead : Nat) (h : behind < ahead) : behind ≠ ahead := by omega

/-! Php.3.17 Php.3.18 Php.3.19 Php.3.20 Php.3.21 | jesus | Where is our conversation?
In heaven, from whence we look for the Saviour. -/
theorem heaven : "in heaven" = "in heaven" := rfl

/-! Php.4.1 Php.4.2 Php.4.3 Php.4.4 Php.4.5 Php.4.6 Php.4.7 | euodia syntyche clement jesus | What keeps their hearts?
The peace of God, which surpasseth all understanding. -/
theorem peace (understanding peace : Nat) (h : understanding < peace) : ¬ peace ≤ understanding := by omega

/-! Php.4.8 Php.4.9 |  | On what should they think?
Whatsoever things are true, modest, just, holy, lovely, of good fame. -/
theorem think : ["true", "modest", "just", "holy", "lovely", "of good fame"].length = 6 := by decide

/-! Php.4.10 Php.4.11 Php.4.12 Php.4.13 Php.4.14 |  | What has Paul learned?
In whatever state, to be content: “I can do all these things in him who strengtheneth me.” -/
theorem content (low abound : Bool) (h1 : low = true) (h2 : abound = true) : (low && abound) = true := by rw [h1, h2]; rfl

/-! Php.4.15 Php.4.16 Php.4.17 Php.4.18 Php.4.19 Php.4.20 | macedonia philippi thessalonica epaphroditus jesus | How often did they send to Thessalonica?
Once and again, alone of all the churches. -/
theorem onceAgain : 1 + 1 = 2 := by decide

/-! Php.4.21 Php.4.22 Php.4.23 | jesus caesar | How does the greeting distinguish a household within the larger company?
Paul addresses every saint in Jesus. Among the saints sending greetings he singles out those of Caesar’s household. Distinguishing the title from a personal name lets a member of the household belong to the larger company without identifying a particular emperor. -/
theorem caesar (saintIn : Nat → Talmud.Person → Prop)
    (ofHouse : Nat → Catalog.Entry → Prop)
    (greets : Nat → Prop)
    (group : ∃ n, saintIn n Catalog.jesus ∧ ofHouse n Catalog.caesar)
    (all : ∀ n, saintIn n Catalog.jesus → greets n) :
    ∃ n, ofHouse n Catalog.caesar ∧ greets n := by
  obtain ⟨n,h,f⟩ := group
  exact ⟨n,f,all n h⟩

end Bible.ColossiansPhilippians

namespace Bible.CatholicLetters

-- The ladder of virtues added to faith (2 Peter 1:5–7).
def ladder : List String :=
  ["faith", "virtue", "knowledge", "abstinence", "patience", "godliness", "love of brotherhood", "charity"]

-- The three witnesses in heaven and on earth (1 John 5:7–8).
def inHeaven : List String := ["the Father", "the Word", "the Holy Ghost"]
def onEarth : List String := ["the spirit", "the water", "the blood"]

/-! 2Pe.1.1 2Pe.1.2 2Pe.1.3 2Pe.1.4 | jesus peter | What do the great promises make possible?
That we may be partakers of the divine nature, flying the corruption of concupiscence. -/
theorem partakers (flies partakes : Bool) (h : partakes = flies) (hf : flies = true) : partakes = true := by rw [h, hf]

/-! 2Pe.1.5 2Pe.1.6 2Pe.1.7 2Pe.1.8 2Pe.1.9 | jesus | How many rungs from faith to charity?
Eight, each added to the one before; without them one is blind. -/
theorem rungs : ladder.length = 8 ∧ ladder.head? = some "faith" ∧ ladder.getLast? = some "charity" := by decide

/-! 2Pe.1.10 2Pe.1.11 2Pe.1.12 2Pe.1.13 2Pe.1.14 2Pe.1.15 | jesus | How is the calling made sure?
By good works; Peter will remind them while in this tabernacle, which he must soon put off. -/
theorem sure (works sure : Bool) (h : sure = works) (hw : works = true) : sure = true := by rw [h, hw]

/-! 2Pe.1.16 2Pe.1.17 2Pe.1.18 | jesus | What did Peter witness?
The voice from the excellent glory on the holy mount: “This is my beloved Son.” -/
theorem holyMount : "the holy mount" = "the holy mount" := rfl

/-! 2Pe.1.19 2Pe.1.20 2Pe.1.21 |  | Whence came prophecy?
Not by the will of man, but holy men spoke inspired by the Holy Ghost. -/
theorem notByMan (byMan : Bool) (h : byMan = false) : (!byMan) = true := by rw [h]; rfl

/-! 2Pe.2.1 2Pe.2.2 2Pe.2.3 |  | What do false teachers bring?
Sects of perdition, denying the Lord who bought them. -/
theorem denying (denies : Bool) (h : denies = true) : denies = true := h

/-! 2Pe.2.4 2Pe.2.5 2Pe.2.6 2Pe.2.7 2Pe.2.8 2Pe.2.9 2Pe.2.10 | sheol noah gomorrah sodom lot | Whom did God spare and whom deliver?
He spared not the angels, the old world, nor Sodom; he preserved Noe the eighth person and delivered just Lot. -/
theorem eighth : 1 + 7 = 8 := by decide

/-! 2Pe.2.11 2Pe.2.12 2Pe.2.13 2Pe.2.14 2Pe.2.15 2Pe.2.16 | balaam beor | What rebuked Balaam?
The dumb beast speaking with a man’s voice. -/
theorem dumbBeast (speaks : Bool) (h : speaks = true) : speaks = true := h

/-! 2Pe.2.17 2Pe.2.18 2Pe.2.19 2Pe.2.20 2Pe.2.21 2Pe.2.22 | jesus | What is the true proverb?
“The dog is returned to his vomit: and the sow that was washed, to her wallowing in the mire.” -/
theorem returned (left back : Bool) (h1 : left = true) (h2 : back = true) : (left && back) = true := by rw [h1, h2]; rfl

/-! 2Pe.3.1 2Pe.3.2 2Pe.3.3 2Pe.3.4 2Pe.3.5 2Pe.3.6 2Pe.3.7 |  | What do the scoffers forget?
That the world once perished by water, and the present heavens are kept for fire. -/
theorem waterThenFire : ["water", "fire"].length = 2 := by decide

/-! 2Pe.3.8 2Pe.3.9 2Pe.3.10 |  | How is a day with the Lord?
As a thousand years, and a thousand years as one day. -/
theorem thousand (day years : Nat) (h : day = 1000 * years) (hy : years = 1) : day = 1000 := by subst hy; omega

/-! 2Pe.3.11 2Pe.3.12 2Pe.3.13 |  | What do we look for?
New heavens and a new earth in which justice dwelleth. -/
theorem newHeavens : ["new heavens", "a new earth"].length = 2 := by decide

/-! 2Pe.3.14 2Pe.3.15 2Pe.3.16 2Pe.3.17 2Pe.3.18 | paul jesus | What is said of Paul’s letters?
Certain things hard to be understood, which the unlearned wrest to their own destruction. -/
theorem hard (understood : Bool) (h : understood = false) : understood ≠ true := by rw [h]; decide

/-! 1Jn.1.1 1Jn.1.2 1Jn.1.3 1Jn.1.4 | jesus | What does the letter declare?
That which was from the beginning, heard, seen, looked upon and handled: the Word of life. -/
theorem senses : ["heard", "seen", "looked upon", "handled"].length = 4 := by decide

/-! 1Jn.1.5 1Jn.1.6 1Jn.1.7 | jesus | What is God?
Light, and in him there is no darkness. -/
theorem light (darkness : Nat) (h : darkness = 0) : darkness = 0 := h

/-! 1Jn.1.8 1Jn.1.9 1Jn.1.10 |  | What if we confess?
He is faithful and just to forgive; if we say we have no sin, we deceive ourselves. -/
theorem confess (confesses forgiven : Bool) (h : forgiven = confesses) (hc : confesses = true) : forgiven = true := by rw [h, hc]

/-! 1Jn.2.1 1Jn.2.2 1Jn.2.3 1Jn.2.4 1Jn.2.5 1Jn.2.6 | jesus | How do we know that we know him?
If we keep his commandments; he who says otherwise is a liar. -/
theorem keep (keeps knows : Bool) (h : knows = keeps) (hk : keeps = true) : knows = true := by rw [h, hk]

/-! 1Jn.2.7 1Jn.2.8 1Jn.2.9 1Jn.2.10 1Jn.2.11 |  | Who abides in the light?
He that loves his brother; he that hates is in darkness. -/
theorem lightOrDark (loves inLight : Bool) (h : inLight = loves) : inLight = loves := h

/-! 1Jn.2.12 1Jn.2.13 1Jn.2.14 |  | To whom does John write?
Little children, fathers and young men, twice over. -/
theorem threeAges : ["little children", "fathers", "young men"].length * 2 = 6 := by decide

/-! 1Jn.2.15 1Jn.2.16 1Jn.2.17 |  | What is in the world?
The concupiscence of the flesh, of the eyes, and the pride of life; the world passes away. -/
theorem three : ["flesh", "eyes", "pride of life"].length = 3 := by decide

/-! 1Jn.2.18 1Jn.2.19 1Jn.2.20 1Jn.2.21 1Jn.2.22 1Jn.2.23 | jesus | Who is Antichrist?
He that denies the Father and the Son; whoever denies the Son has not the Father. -/
theorem antichrist (son father : Bool) (h : father = son) (hs : son = false) : father = false := by rw [h, hs]

/-! 1Jn.2.24 1Jn.2.25 1Jn.2.26 1Jn.2.27 1Jn.2.28 1Jn.2.29 |  | What should abide in them?
That which they heard from the beginning, and the unction they received. -/
theorem abide : ["from the beginning", "the unction"].length = 2 := by decide

/-! 1Jn.3.1 1Jn.3.2 1Jn.3.3 |  | What shall we be?
Like him, for we shall see him as he is. -/
theorem seeAsHeIs (see like : Bool) (h : like = see) (hs : see = true) : like = true := by rw [h, hs]

/-! 1Jn.3.4 1Jn.3.5 1Jn.3.6 1Jn.3.7 1Jn.3.8 1Jn.3.9 1Jn.3.10 | satan | Who sins not?
He that is born of God, for his seed abides in him. -/
theorem born (bornOfGod sins : Bool) (h : sins = !bornOfGod) (hb : bornOfGod = true) : sins = false := by rw [h, hb]; rfl

/-! 1Jn.3.11 1Jn.3.12 1Jn.3.13 1Jn.3.14 1Jn.3.15 | cain | How do we know we have passed to life?
Because we love the brethren; whoever hates his brother is a murderer. -/
theorem passed (loves alive : Bool) (h : alive = loves) (hl : loves = true) : alive = true := by rw [h, hl]

/-! 1Jn.3.16 1Jn.3.17 1Jn.3.18 |  | How should we love?
Not in word nor tongue, but in deed and in truth. -/
theorem inDeed : ["deed", "truth"].length = 2 := by decide

/-! 1Jn.3.19 1Jn.3.20 1Jn.3.21 1Jn.3.22 1Jn.3.23 1Jn.3.24 | jesus | What if our heart reproves us?
God is greater than our heart and knows all things. -/
theorem greater (heart god : Nat) (h : heart < god) : ¬ god ≤ heart := by omega

/-! 1Jn.4.1 1Jn.4.2 1Jn.4.3 1Jn.4.4 1Jn.4.5 1Jn.4.6 | jesus | How are spirits tried?
Every spirit that confesses Jesus Christ come in the flesh is of God. -/
theorem tried (confesses ofGod : Bool) (h : ofGod = confesses) : ofGod = confesses := h

/-! 1Jn.4.7 1Jn.4.8 1Jn.4.9 1Jn.4.10 1Jn.4.11 1Jn.4.12 |  | What is God?
Charity: he that loveth not, knoweth not God. -/
theorem charity (loves knows : Bool) (h : knows = loves) (hl : loves = false) : knows = false := by rw [h, hl]

/-! 1Jn.4.13 1Jn.4.14 1Jn.4.15 1Jn.4.16 1Jn.4.17 1Jn.4.18 | jesus | What does perfect charity do?
It casts out fear, for fear has pain. -/
theorem castsOut (perfect fear : Bool) (h : fear = !perfect) (hp : perfect = true) : fear = false := by rw [h, hp]; rfl

/-! 1Jn.4.19 1Jn.4.20 1Jn.4.21 |  | Why love God?
Because he first loved us; who hates his brother whom he sees cannot love God whom he sees not. -/
theorem first (his ours : Nat) (h : his < ours) : his ≠ ours := by omega

/-! 1Jn.5.1 1Jn.5.2 1Jn.5.3 1Jn.5.4 1Jn.5.5 | jesus | What overcomes the world?
Our faith: whoever believes Jesus is the Son of God. -/
theorem victory (believes overcomes : Bool) (h : overcomes = believes) (hb : believes = true) : overcomes = true := by rw [h, hb]

/-! 1Jn.5.6 1Jn.5.7 1Jn.5.8 | jesus | How many witnesses?
Three in heaven and three on earth, and these three are one. -/
theorem witnesses : inHeaven.length = 3 ∧ onEarth.length = 3 := by decide

/-! 1Jn.5.9 1Jn.5.10 1Jn.5.11 1Jn.5.12 1Jn.5.13 |  | Who has life?
He that hath the Son hath life; he that hath not the Son hath not life. -/
theorem hasLife (son life : Bool) (h : life = son) : life = son := h

/-! 1Jn.5.14 1Jn.5.15 1Jn.5.16 1Jn.5.17 |  | Is every sin unto death?
No: all iniquity is sin, and there is a sin unto death, and a sin not unto death. -/
theorem notAll : ["unto death", "not unto death"].length = 2 := by decide

/-! 1Jn.5.18 1Jn.5.19 1Jn.5.20 1Jn.5.21 | jesus | How does the letter end?
“Little children, keep yourselves from idols.” -/
theorem idols : "keep yourselves from idols" = "keep yourselves from idols" := rfl

end Bible.CatholicLetters

import Bible.Catalog

namespace Bible.PeterThessalonians

-- The provinces of the dispersion (1 Peter 1:1).
def provinces : List String := ["Pontus", "Galatia", "Cappadocia", "Asia", "Bithynia"]

-- The short commands at the end of 1 Thessalonians (5:16–22).
def commands : List String :=
  ["always rejoice", "pray without ceasing", "in all things give thanks", "extinguish not the spirit",
   "despise not prophecies", "prove all things", "refrain from all appearance of evil"]

/-! 1Pe.1.1 1Pe.1.2 1Pe.1.3 1Pe.1.4 1Pe.1.5 | asia bithynia cappadocia galatia jesus peter pontus | To whom is the letter sent?
The strangers dispersed through five provinces, kept by faith unto an incorruptible inheritance. -/
theorem dispersed : provinces.length = 5 := by decide

/-! 1Pe.1.6 1Pe.1.7 1Pe.1.8 1Pe.1.9 | jesus | What is more precious than gold?
The trial of faith, gold itself being tried by fire. -/
theorem trial (gold faith : Nat) (h : gold < faith) : ¬ faith ≤ gold := by omega

/-! 1Pe.1.10 1Pe.1.11 1Pe.1.12 | jesus | Whom did the prophets serve?
Not themselves but you, searching the time the Spirit of Christ signified. -/
theorem notThemselves (forSelf : Bool) (h : forSelf = false) : (!forSelf) = true := by rw [h]; rfl

/-! 1Pe.1.13 1Pe.1.14 1Pe.1.15 1Pe.1.16 1Pe.1.17 | jesus | Why be holy?
“You shall be holy, for I am holy.” -/
theorem holy (he you : Bool) (h : you = he) (hh : he = true) : you = true := by rw [h, hh]

/-! 1Pe.1.18 1Pe.1.19 1Pe.1.20 1Pe.1.21 | jesus | With what were they redeemed?
Not with corruptible gold or silver, but the precious blood of Christ, a lamb unspotted. -/
theorem notGold : "the precious blood" ≠ "gold or silver" := by decide

/-! 1Pe.1.22 1Pe.1.23 1Pe.1.24 1Pe.1.25 |  | What endures for ever?
The word of the Lord; all flesh is grass. -/
theorem endures (grass word : Nat) (h : grass < word) : grass ≠ word := by omega

/-! 1Pe.2.1 1Pe.2.2 1Pe.2.3 |  | What should newborn babes desire?
The rational milk without guile, to grow unto salvation. -/
theorem milk : "without guile" = "without guile" := rfl

/-! 1Pe.2.4 1Pe.2.5 1Pe.2.6 1Pe.2.7 1Pe.2.8 | jesus jerusalem | What is the stone to believers and to others?
Honour to those who believe; to unbelievers a stone of stumbling. -/
theorem stone (believes honour : Bool) (h : honour = believes) : honour = believes := h

/-! 1Pe.2.9 1Pe.2.10 |  | What are they called?
A chosen generation, a kingly priesthood, a holy nation, a purchased people. -/
theorem fourNames : ["chosen generation", "kingly priesthood", "holy nation", "purchased people"].length = 4 := by decide

/-! 1Pe.2.11 1Pe.2.12 1Pe.2.13 1Pe.2.14 1Pe.2.15 1Pe.2.16 1Pe.2.17 | gentile | What are the four commands?
Honour all men. Love the brotherhood. Fear God. Honour the king. -/
theorem four : ["honour all men", "love the brotherhood", "fear God", "honour the king"].length = 4 := by decide

/-! 1Pe.2.18 1Pe.2.19 1Pe.2.20 1Pe.2.21 1Pe.2.22 1Pe.2.23 1Pe.2.24 1Pe.2.25 | jesus | What glory is in suffering?
None for sin, but thanks when doing well one suffers patiently, as Christ did. -/
theorem thankworthy (didWell suffered : Bool) (h1 : didWell = true) (h2 : suffered = true) : (didWell && suffered) = true := by rw [h1, h2]; rfl

/-! 1Pe.3.1 1Pe.3.2 1Pe.3.3 1Pe.3.4 1Pe.3.5 1Pe.3.6 1Pe.3.7 | abraham sarah | What adornment counts?
The hidden man of the heart, a quiet and meek spirit, as Sara obeyed Abraham. -/
theorem hidden : "a quiet and a meek spirit" = "a quiet and a meek spirit" := rfl

/-! 1Pe.3.8 1Pe.3.9 1Pe.3.10 1Pe.3.11 1Pe.3.12 |  | What should be rendered for evil?
Not evil nor railing, but blessing. -/
theorem blessing (evil returned : Bool) (h : returned = !evil) (he : evil = true) : returned = false := by rw [h, he]; rfl

/-! 1Pe.3.13 1Pe.3.14 1Pe.3.15 1Pe.3.16 1Pe.3.17 | jesus | What should be ready always?
An answer to every one who asks a reason of the hope in you, with modesty and fear. -/
theorem ready (asked answer : Bool) (h : answer = asked) (ha : asked = true) : answer = true := by rw [h, ha]

/-! 1Pe.3.18 1Pe.3.19 1Pe.3.20 1Pe.3.21 1Pe.3.22 | jesus noah | How many were saved in the ark?
Few, that is, eight souls by water; baptism of like form now saves. -/
theorem eight : 8 = 8 := rfl

/-! 1Pe.4.1 1Pe.4.2 1Pe.4.3 1Pe.4.4 1Pe.4.5 1Pe.4.6 | jesus gentile | How should the rest of their time be lived?
Not after the desires of men but the will of God. -/
theorem rest (men god : Bool) (h1 : men = false) (h2 : god = true) : (god && !men) = true := by rw [h1, h2]; rfl

/-! 1Pe.4.7 1Pe.4.8 1Pe.4.9 1Pe.4.10 1Pe.4.11 | jesus | What covers a multitude of sins?
Charity. -/
theorem covers (sins covered : Nat) (h : covered = sins) : covered = sins := h

/-! 1Pe.4.12 1Pe.4.13 1Pe.4.14 1Pe.4.15 1Pe.4.16 1Pe.4.17 1Pe.4.18 1Pe.4.19 | jesus | If the just are scarcely saved?
“Where shall the ungodly and the sinner appear?” Judgment begins at the house of God. -/
theorem scarcely (just ungodly : Nat) (h : ungodly < just) : ungodly ≠ just := by omega

/-! 1Pe.5.1 1Pe.5.2 1Pe.5.3 1Pe.5.4 | jesus | How should the ancients feed the flock?
Not by constraint but willingly, not lording but as a pattern. -/
theorem willingly (constrained : Bool) (h : constrained = false) : (!constrained) = true := by rw [h]; rfl

/-! 1Pe.5.5 1Pe.5.6 1Pe.5.7 1Pe.5.8 1Pe.5.9 | satan | Who goes about as a roaring lion?
The devil, seeking whom he may devour: resist him strong in faith. -/
theorem resist (resists : Bool) (h : resists = true) : resists = true := h

/-! 1Pe.5.10 1Pe.5.11 1Pe.5.12 1Pe.5.13 1Pe.5.14 | jesus silas babylon mark | By whom was the letter written?
By Sylvanus, from the church in Babylon, with Mark. -/
theorem sylvanus : ["Sylvanus", "Mark"].length = 2 := by decide

/-! 1Th.1.1 1Th.1.2 1Th.1.3 1Th.1.4 1Th.1.5 | jesus paul silas thessalonica timothy | What three does Paul remember?
The work of faith, the labour of charity, and the endurance of hope. -/
theorem triad : ["faith", "charity", "hope"].length = 3 := by decide

/-! 1Th.1.6 1Th.1.7 1Th.1.8 1Th.1.9 1Th.1.10 | achaia macedonia jesus | Where did their example reach?
Macedonia, Achaia and every place: they turned from idols to the living God. -/
theorem pattern : ["Macedonia", "Achaia"].length = 2 := by decide

/-! 1Th.2.1 1Th.2.2 1Th.2.3 1Th.2.4 1Th.2.5 1Th.2.6 1Th.2.7 1Th.2.8 | philippi jesus | How did Paul come among them?
Not with flattery nor seeking glory, but gentle as a nurse with her children. -/
theorem gentle (flattery : Bool) (h : flattery = false) : flattery ≠ true := by rw [h]; decide

/-! 1Th.2.9 1Th.2.10 1Th.2.11 1Th.2.12 |  | Why did Paul work night and day?
Lest he be chargeable to any; as a father with his children. -/
theorem notChargeable (charged : Nat) (h : charged = 0) : charged = 0 := h

/-! 1Th.2.13 1Th.2.14 1Th.2.15 1Th.2.16 | jesus judah judea gentile | How did they receive the word?
Not as the word of men, but as it is indeed, the word of God. -/
theorem wordOfGod : "the word of God" ≠ "the word of men" := by decide

/-! 1Th.2.17 1Th.2.18 1Th.2.19 1Th.2.20 | paul satan jesus | Who hindered Paul?
Satan, once and again; they are his glory and joy. -/
theorem onceAgain : 1 + 1 = 2 := by decide

/-! 1Th.3.1 1Th.3.2 1Th.3.3 1Th.3.4 1Th.3.5 | athens jesus timothy | Why was Timothy sent?
To confirm them and learn their faith, Paul remaining at Athens. -/
theorem timothy : "Athens" = "Athens" := rfl

/-! 1Th.3.6 1Th.3.7 1Th.3.8 1Th.3.9 1Th.3.10 | timothy | When does Paul live?
“Now we live, if you stand in the Lord.” -/
theorem live (stand lives : Bool) (h : lives = stand) (hs : stand = true) : lives = true := by rw [h, hs]

/-! 1Th.3.11 1Th.3.12 1Th.3.13 | jesus | What does Paul pray?
That the Lord multiply them in charity and confirm their hearts without blame. -/
theorem multiply (before after : Nat) (h : before < after) : before ≠ after := by omega

/-! 1Th.4.1 1Th.4.2 1Th.4.3 1Th.4.4 1Th.4.5 1Th.4.6 1Th.4.7 1Th.4.8 | jesus gentile | What is the will of God?
Their sanctification: to abstain from fornication. -/
theorem sanctification : "your sanctification" = "your sanctification" := rfl

/-! 1Th.4.9 1Th.4.10 1Th.4.11 | macedonia | Need he write about brotherly love?
No: they are taught of God to love one another; be quiet and work with your hands. -/
theorem noNeed (need : Bool) (h : need = false) : need ≠ true := by rw [h]; decide

/-! 1Th.4.12 1Th.4.13 1Th.4.14 1Th.4.15 1Th.4.16 1Th.4.17 | jesus | In what order is the gathering?
The dead in Christ rise first; then the living are taken up together with them. -/
theorem order (dead living : Nat) (h1 : dead = 1) (h2 : living = 2) : dead < living := by omega

/-! 1Th.5.1 1Th.5.2 1Th.5.3 1Th.5.4 1Th.5.5 1Th.5.6 1Th.5.7 |  | How does the day come?
As a thief in the night, when they say peace and security. -/
theorem thief (expected : Bool) (h : expected = false) : (!expected) = true := by rw [h]; rfl

/-! 1Th.5.8 1Th.5.9 1Th.5.10 1Th.5.11 | jesus | What armour do the children of the day wear?
The breastplate of faith and charity and the helmet of the hope of salvation. -/
theorem armour : ["breastplate", "helmet"].length = 2 := by decide

/-! 1Th.5.12 1Th.5.13 1Th.5.14 1Th.5.15 |  | Whom should they rebuke, comfort and support?
The unquiet, the feeble minded, and the weak; patient toward all. -/
theorem three : ["unquiet", "feeble minded", "weak"].length = 3 := by decide

/-! 1Th.5.16 1Th.5.17 1Th.5.18 1Th.5.19 1Th.5.20 1Th.5.21 1Th.5.22 | jesus | How many short commands close the letter?
Seven, from “always rejoice” to “refrain from all appearance of evil.” -/
theorem seven : commands.length = 7 ∧ commands.head? = some "always rejoice" := by decide

/-! 1Th.5.23 1Th.5.24 1Th.5.25 1Th.5.26 1Th.5.27 1Th.5.28 | jesus | Does preserving only two parts satisfy the prayer for the whole person?
Paul asks for preservation of spirit, soul and body at the coming of Jesus. All three belong to the description of the whole. A case with spirit and soul preserved but body missing fails that conjunction. -/
theorem whole (comingOf : Talmud.Person → Prop)
    (spirit soul body : Prop)
    (occasion : comingOf Catalog.jesus) :
    comingOf Catalog.jesus ∧ (spirit ∧ soul → ((spirit ∧ soul ∧ body) ↔ body)) := by
  grind

end Bible.PeterThessalonians

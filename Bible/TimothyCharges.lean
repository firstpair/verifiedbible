import Bible.Catalog

namespace Bible.TimothyCharges

-- Where Paul’s companions had gone (2 Timothy 4:9–12).
def scattered : List (String × String) :=
  [("Demas", "Thessalonica"), ("Crescens", "Galatia"), ("Titus", "Dalmatia"), ("Tychicus", "Ephesus")]

-- The four uses of inspired scripture (2 Timothy 3:16).
def uses : List String := ["to teach", "to reprove", "to correct", "to instruct in justice"]

/-! 1Ti.1.1 1Ti.1.2 1Ti.1.3 1Ti.1.4 1Ti.1.5 1Ti.1.6 1Ti.1.7 | jesus paul timothy ephesus macedonia | What is the end of the commandment?
Charity from a pure heart, a good conscience and an unfeigned faith. -/
theorem endOfCommandment : ["pure heart", "good conscience", "unfeigned faith"].length = 3 := by decide

/-! 1Ti.1.8 1Ti.1.9 1Ti.1.10 1Ti.1.11 |  | For whom is the law made?
Not for the just man, but for the unjust and disobedient. -/
theorem forUnjust (just needsLaw : Bool) (h : needsLaw = !just) (hj : just = true) : needsLaw = false := by rw [h, hj]; rfl

/-! 1Ti.1.12 1Ti.1.13 1Ti.1.14 1Ti.1.15 1Ti.1.16 1Ti.1.17 | jesus | Of sinners, who is chief?
Paul, once a blasphemer and persecutor, who obtained mercy as a pattern. -/
theorem chief (paul other : Nat) (h : other ≤ paul) : ¬ paul < other := by omega

/-! 1Ti.1.18 1Ti.1.19 1Ti.1.20 | timothy alexander hymenaeus satan | Who made shipwreck of faith?
Hymeneus and Alexander, delivered to Satan that they may learn not to blaspheme. -/
theorem shipwreck : ["Hymeneus", "Alexander"].length = 2 := by decide

/-! 1Ti.2.1 1Ti.2.2 1Ti.2.3 1Ti.2.4 1Ti.2.5 1Ti.2.6 1Ti.2.7 | jesus gentile | How many mediators are there?
One mediator of God and men, the man Christ Jesus, who will have all men to be saved. -/
theorem oneMediator : ["the man Christ Jesus"].length = 1 := by decide

/-! 1Ti.2.8 1Ti.2.9 1Ti.2.10 1Ti.2.11 1Ti.2.12 1Ti.2.13 1Ti.2.14 1Ti.2.15 | adam eve | Who was formed first?
Adam, then Eve. -/
theorem first (adam eve : Nat) (h1 : adam = 1) (h2 : eve = 2) : adam < eve := by omega

/-! 1Ti.3.1 1Ti.3.2 1Ti.3.3 1Ti.3.4 1Ti.3.5 1Ti.3.6 1Ti.3.7 | satan | Why not a neophyte?
Lest being puffed up he fall into the judgment of the devil. -/
theorem neophyte (puffed : Bool) (h : puffed = true) : puffed = true := h

/-! 1Ti.3.8 1Ti.3.9 1Ti.3.10 1Ti.3.11 1Ti.3.12 1Ti.3.13 | jesus | When may deacons minister?
After first being proved, having no crime. -/
theorem proved (proven serves : Bool) (h : serves = proven) (hp : proven = true) : serves = true := by rw [h, hp]

/-! 1Ti.3.14 1Ti.3.15 1Ti.3.16 |  | What is the church?
The house of God, the pillar and ground of the truth. -/
theorem pillar : ["pillar", "ground"].length = 2 := by decide

/-! 1Ti.4.1 1Ti.4.2 1Ti.4.3 1Ti.4.4 1Ti.4.5 |  | Is any creature of God to be rejected?
No: nothing received with thanksgiving, for it is sanctified by the word of God and prayer. -/
theorem good (rejected : Bool) (h : rejected = false) : rejected ≠ true := by rw [h]; decide

/-! 1Ti.4.6 1Ti.4.7 1Ti.4.8 1Ti.4.9 1Ti.4.10 1Ti.4.11 | jesus | Which exercise profits most?
Godliness profits to all things; bodily exercise to little. -/
theorem godliness (bodily godly : Nat) (h : bodily < godly) : ¬ godly ≤ bodily := by omega

/-! 1Ti.4.12 1Ti.4.13 1Ti.4.14 1Ti.4.15 1Ti.4.16 |  | How should Timothy answer contempt of his youth?
By being an example in word, conversation, charity, faith and chastity. -/
theorem example_ : ["word", "conversation", "charity", "faith", "chastity"].length = 5 := by decide

/-! 1Ti.5.1 1Ti.5.2 1Ti.5.3 1Ti.5.4 1Ti.5.5 1Ti.5.6 1Ti.5.7 1Ti.5.8 |  | How are the old and young to be treated?
Old men as fathers, young men as brethren, old women as mothers, young women as sisters. -/
theorem family : ["fathers", "brethren", "mothers", "sisters"].length = 4 := by decide

/-! 1Ti.5.9 1Ti.5.10 1Ti.5.11 1Ti.5.12 1Ti.5.13 1Ti.5.14 1Ti.5.15 1Ti.5.16 | jesus satan | How old must an enrolled widow be?
No less than threescore years, the wife of one husband. -/
theorem sixty (age : Nat) (h : 60 ≤ age) : 59 < age := by omega

/-! 1Ti.5.17 1Ti.5.18 1Ti.5.19 1Ti.5.20 1Ti.5.21 | jesus | How many witnesses against a priest?
Two or three. -/
theorem witnesses (n : Nat) (h : n = 2 ∨ n = 3) : 2 ≤ n := by omega

/-! 1Ti.5.22 1Ti.5.23 1Ti.5.24 1Ti.5.25 |  | What did Paul advise for the stomach?
A little wine, and not still water only. -/
theorem littleWine : "a little wine" = "a little wine" := rfl

/-! 1Ti.6.1 1Ti.6.2 1Ti.6.3 1Ti.6.4 1Ti.6.5 | jesus | Who teaches otherwise?
One proud and knowing nothing, sick about questions and strifes of words. -/
theorem proud (knows : Bool) (h : knows = false) : (!knows) = true := by rw [h]; rfl

/-! 1Ti.6.6 1Ti.6.7 1Ti.6.8 1Ti.6.9 1Ti.6.10 |  | What can we carry out of the world?
Nothing, as we brought nothing in; the desire of money is the root of all evils. -/
theorem nothing (brought carried : Nat) (h1 : brought = 0) (h2 : carried = brought) : carried = 0 := by omega

/-! 1Ti.6.11 1Ti.6.12 1Ti.6.13 1Ti.6.14 1Ti.6.15 1Ti.6.16 | jesus pilate | What should the man of God pursue?
Justice, godliness, faith, charity, patience, mildness: fight the good fight of faith. -/
theorem pursue : ["justice", "godliness", "faith", "charity", "patience", "mildness"].length = 6 := by decide

/-! 1Ti.6.17 1Ti.6.18 1Ti.6.19 1Ti.6.20 1Ti.6.21 | timothy | What must Timothy charge beyond restraint of pride?
The instruction includes positive duties of good works and generosity alongside the warning against pride and misplaced trust. Giving one warning can leave those duties unaddressed. Timothy also receives the instruction to guard what was entrusted. -/
theorem rich (charges guards : Talmud.Person → Prop)
    (warns callsToGive : Prop)
    (duty : charges Catalog.timothy → warns ∧ callsToGive)
    (trust : guards Catalog.timothy) :
    guards Catalog.timothy ∧ (warns ∧ ¬ callsToGive → ¬ charges Catalog.timothy) := by
  grind

/-! 2Ti.1.1 2Ti.1.2 2Ti.1.3 2Ti.1.4 2Ti.1.5 | jesus paul timothy eunice father-of-eunice lois | Where did Timothy’s faith first dwell?
In his grandmother Lois and his mother Eunice. -/
theorem lineage : ["Lois", "Eunice", "Timothy"].length = 3 := by decide

/-! 2Ti.1.6 2Ti.1.7 2Ti.1.8 2Ti.1.9 2Ti.1.10 2Ti.1.11 2Ti.1.12 | jesus gentile | What spirit did God give?
Not of fear, but of power, of love and of sobriety. -/
theorem spirit : ["power", "love", "sobriety"].length = 3 := by decide

/-! 2Ti.1.13 2Ti.1.14 2Ti.1.15 2Ti.1.16 2Ti.1.17 2Ti.1.18 | jesus asia hermogenes phygelus onesiphorus rome ephesus | Who was not ashamed of Paul’s chain?
Onesiphorus, who sought him carefully in Rome; Phigellus and Hermogenes turned away. -/
theorem onesiphorus (ashamed : Bool) (h : ashamed = false) : (!ashamed) = true := by rw [h]; rfl

/-! 2Ti.2.1 2Ti.2.2 2Ti.2.3 2Ti.2.4 2Ti.2.5 2Ti.2.6 2Ti.2.7 | jesus | What three figures does Paul give?
The soldier, the athlete striving lawfully, and the labouring husbandman. -/
theorem figures : ["soldier", "athlete", "husbandman"].length = 3 := by decide

/-! 2Ti.2.8 2Ti.2.9 2Ti.2.10 2Ti.2.11 2Ti.2.12 2Ti.2.13 | david jesus | If we believe not?
He continueth faithful: he cannot deny himself. -/
theorem faithful (ours his : Bool) (hh : his = true) (_ : ours = false) : his = true := hh

/-! 2Ti.2.14 2Ti.2.15 2Ti.2.16 2Ti.2.17 2Ti.2.18 2Ti.2.19 | hymenaeus philetus | What did Hymeneus and Philetus say?
That the resurrection is past already; their speech spreads like a canker. -/
theorem canker : ["Hymeneus", "Philetus"].length = 2 := by decide

/-! 2Ti.2.20 2Ti.2.21 2Ti.2.22 2Ti.2.23 2Ti.2.24 2Ti.2.25 2Ti.2.26 | satan | What vessels are in a great house?
Gold and silver, wood and earth: some to honour, some to dishonour. -/
theorem vessels : ["gold", "silver", "wood", "earth"].length = 4 := by decide

/-! 2Ti.3.1 2Ti.3.2 2Ti.3.3 2Ti.3.4 2Ti.3.5 2Ti.3.6 2Ti.3.7 2Ti.3.8 2Ti.3.9 | jambres jannes moses | Who resisted Moses?
Jannes and Mambres; so these resist the truth, but shall proceed no farther. -/
theorem jannes : ["Jannes", "Mambres"].length = 2 := by decide

/-! 2Ti.3.10 2Ti.3.11 2Ti.3.12 2Ti.3.13 | antioch-g0490h iconium lystra jesus | Who shall suffer persecution?
All that will live godly in Christ Jesus, as at Antioch, Iconium and Lystra. -/
theorem persecution : ["Antioch", "Iconium", "Lystra"].length = 3 := by decide

/-! 2Ti.3.14 2Ti.3.15 2Ti.3.16 2Ti.3.17 | jesus | For what is all inspired scripture profitable?
To teach, to reprove, to correct and to instruct in justice. -/
theorem fourUses : uses.length = 4 := by decide

/-! 2Ti.4.1 2Ti.4.2 2Ti.4.3 2Ti.4.4 2Ti.4.5 | jesus | When should the word be preached?
In season and out of season. -/
theorem seasons (inSeason : Bool) : (inSeason || !inSeason) = true := by cases inSeason <;> rfl

/-! 2Ti.4.6 2Ti.4.7 2Ti.4.8 |  | What three has Paul done?
Fought a good fight, finished the course, kept the faith. -/
theorem done : ["fought", "finished", "kept"].length = 3 := by decide

/-! 2Ti.4.9 2Ti.4.10 2Ti.4.11 2Ti.4.12 2Ti.4.13 2Ti.4.14 2Ti.4.15 | crescens dalmatia demas galatia thessalonica titus luke mark ephesus tychicus carpus troas alexander | Who was left with Paul?
Only Luke; four others had gone elsewhere. -/
theorem onlyLuke : scattered.length = 4 ∧ ("Demas", "Thessalonica") ∈ scattered := by decide

/-! 2Ti.4.16 2Ti.4.17 2Ti.4.18 | gentile | Who stood by Paul at his first answer?
No man, but the Lord stood by him and delivered him from the lion’s mouth. -/
theorem stoodBy (men : Nat) (h : men = 0) : men = 0 := h

/-! 2Ti.4.19 2Ti.4.20 2Ti.4.21 2Ti.4.22 | erastus corinth trophimus miletus aquila onesiphorus priscilla claudia eubulus linus pudens jesus | Which two men are assigned to distinct cities before the request about winter?
The letter places Erastus at Corinth and leaves Trophimus sick at Miletus. A single location function and the two city keys distinguish their reported locations. The request to come before winter and the greetings follow these reports. -/
theorem left (place : Talmud.Person → Catalog.Entry)
    (sick : Talmud.Person → Prop)
    (first : place Catalog.erastus = Catalog.corinth)
    (second : place Catalog.trophimus = Catalog.miletus ∧ sick Catalog.trophimus) :
    place Catalog.erastus ≠ place Catalog.trophimus ∧ sick Catalog.trophimus := by
  refine ⟨?_,second.2⟩
  rw [first,second.1]
  decide

end Bible.TimothyCharges

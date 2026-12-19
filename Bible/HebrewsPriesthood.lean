import Bible.Catalog
import Bible.HebrewsRest
import Bible.HebrewsHope
import Bible.HebrewsWitnesses

namespace Bible.HebrewsPriesthood

/-! Heb.2.9 Heb.2.10 Heb.2.11 Heb.2.12 Heb.2.13 Heb.2.14 Heb.2.15 Heb.2.16 Heb.2.17 Heb.2.18 | jesus abraham | Why does the description of Jesus move from death to helping those who are tried?
The text describes Jesus as sharing flesh and blood and taking hold of the seed of Abraham. Likeness to his brothers is linked to the priestly purpose. Experience of suffering is given as the reason he can help in trial. These are two applications to the same person. -/
theorem solidarity (takesSeed : Talmud.Person → Talmud.Person → Prop)
    (shares likeOthers priestlyAim suffered helps : Talmud.Person → Prop)
    (lineage : takesSeed Catalog.jesus Catalog.abraham)
    (report : shares Catalog.jesus ∧ suffered Catalog.jesus)
    (solidarity : ∀ p, shares p → likeOthers p)
    (purpose : ∀ p, likeOthers p → priestlyAim p)
    (experience : ∀ p, suffered p → helps p) :
    takesSeed Catalog.jesus Catalog.abraham ∧ priestlyAim Catalog.jesus ∧ helps Catalog.jesus := by
  exact ⟨lineage,HebrewsRest.likeness _ _ _ _ _ (solidarity _) (purpose _) (experience _) report⟩

/-! Heb.3.1 Heb.3.2 Heb.3.3 Heb.3.4 Heb.3.5 Heb.3.6 Heb.3.12 Heb.3.13 Heb.3.14 | moses jesus | Does being described as faithful give Moses and Jesus identical roles or honour?
The account commends Moses as a servant in the house and Christ as Son over the house. The honour comparison provides a counterexample to assigning the same honour to every faithful member. Holding confidence firm is presented separately as a condition on sharing. -/
theorem oneHouse (faithful : Talmud.Person → Prop)
    (honour : Talmud.Person → Nat)
    (servant : faithful Catalog.moses)
    (son : faithful Catalog.jesus)
    (rank : honour Catalog.moses < honour Catalog.jesus)
    (firm : Prop)
    (shareIn : Talmud.Person → Prop)
    (condition : firm → shareIn Catalog.jesus) :
    (¬∀ p q, faithful p → faithful q → honour p = honour q) ∧ (¬shareIn Catalog.jesus → ¬firm) := by
  obtain ⟨p,q,a,b,d⟩ := HebrewsWitnesses.house honour faithful son servant rank
  exact ⟨fun all => d (all p q a b),fun no h => no (condition h)⟩

/-! Heb.3.15 Heb.3.16 Heb.3.17 Heb.3.18 Heb.3.19 | egypt moses | Does the English text say that everyone who left Egypt provoked the Lord?
The Douay line reads some who heard and then explicitly excepts others from the company led by Moses. Thus neither universal provocation nor universal innocence fits that reading. This argument is specific to the wording used here. -/
theorem someNotAll (leftWith : Nat → Catalog.Entry → Talmud.Person → Prop)
    (provoked : Nat → Prop)
    (someOf : ∃ p, leftWith p Catalog.egypt Catalog.moses ∧ provoked p)
    (exceptions : ¬∀ p, leftWith p Catalog.egypt Catalog.moses → provoked p) :
    ∃ p q, leftWith p Catalog.egypt Catalog.moses ∧ leftWith q Catalog.egypt Catalog.moses ∧ provoked p ∧ ¬provoked q ∧ p ≠ q := by
  obtain ⟨p,l,h⟩ := someOf
  have witness : ∃ q, leftWith q Catalog.egypt Catalog.moses ∧ ¬provoked q := by
    apply Classical.byContradiction
    exact fun no => exceptions (fun q g => Classical.byContradiction (fun bad => no ⟨q,g,bad⟩))
  obtain ⟨q,g,no⟩ := witness
  exact ⟨p,q,l,g,h,no,fun e => no (e ▸ h)⟩

/-! Heb.4.6 Heb.4.7 Heb.4.8 Heb.4.9 Heb.4.10 Heb.4.14 Heb.4.15 Heb.4.16 Psa.94.7 Psa.94.8 | joshua david jesus | Why is the rest associated with Joshua distinguished from the appeal concerning Jesus the high priest?
The Douay uses Jesus in verse 8 for Joshua. A later invitation in David is evidence that the earlier entry did not exhaust the promised rest. Verse 14 explicitly names Jesus the Son of God. The directory keeps the two people distinct despite the English spelling. -/
theorem twoBearers (gaveFinalRest laterDay priest : Talmud.Person → Prop)
    (remains : Prop)
    (test : gaveFinalRest Catalog.joshua → ¬laterDay Catalog.david)
    (psalm : laterDay Catalog.david)
    (interpretation : laterDay Catalog.david → remains)
    (office : priest Catalog.jesus) :
    Catalog.joshua ≠ Catalog.jesus ∧ priest Catalog.jesus ∧ ¬gaveFinalRest Catalog.joshua ∧ remains := by
  exact ⟨by decide,office,HebrewsRest.laterDay _ _ _ test psalm interpretation⟩

/-! Heb.5.4 Heb.5.5 Heb.5.6 Heb.5.7 Heb.5.8 Heb.5.9 Heb.5.10 Heb.6.1 Heb.6.2 Heb.6.3 Heb.6.20 Psa.109.4 | aaron jesus melchizedek | Who supplies the comparison for calling and who gives the name of the order?
Aaron illustrates being called to the honour. The quotation gives the order of Melchisedech, repeated of Jesus at the end of the chapter on hope. The description differentiates the role of the example from the name of the order. -/
theorem namedOrder (called : Talmud.Person → Prop)
    (inOrder : Talmud.Person → Talmud.Person → Prop)
    (exampleOf : called Catalog.aaron)
    (christ : called Catalog.jesus ∧ inOrder Catalog.jesus Catalog.melchizedek) :
    ∃ a b, a ≠ b ∧ called a ∧ called Catalog.jesus ∧ inOrder Catalog.jesus b := by
  exact ⟨Catalog.aaron,Catalog.melchizedek,by decide,exampleOf,christ⟩

/-! Heb.6.13 Heb.6.14 Heb.6.15 Heb.6.16 Heb.6.17 Heb.6.18 Heb.6.19 Heb.6.20 Gen.22.16 Gen.22.17 Gen.22.18 | abraham jesus | How does the oath to Abraham lead into the image of an anchor?
The writer describes an oath sworn by the speaker himself for lack of a greater witness. The promise to Abraham supplies the case. Its assurance supports the readers’ hope compared to an anchor, with Jesus as forerunner. The comparison is maritime imagery within the argument. -/
theorem oathAndAnchor (speaker : Nat)
    (greater : Nat → Nat → Prop)
    (swearsBy : Nat → Prop)
    (assured : Talmud.Person → Prop)
    (choice : swearsBy speaker ∨ ∃ p, greater p speaker ∧ swearsBy p)
    (noneGreater : ∀ p, ¬greater p speaker)
    (confirm : swearsBy speaker → assured Catalog.abraham)
    (anchor : Prop)
    (forerunner : Talmud.Person → Prop)
    (image : assured Catalog.abraham → anchor)
    (entry : forerunner Catalog.jesus) :
    swearsBy speaker ∧ assured Catalog.abraham ∧ anchor ∧ forerunner Catalog.jesus := by
  obtain ⟨self,h⟩ := HebrewsRest.witness speaker greater swearsBy _ choice noneGreater confirm
  exact ⟨self,h,image h,entry⟩

/-! Heb.7.1 Heb.7.2 Heb.7.3 Heb.7.4 Heb.7.5 Heb.7.6 Heb.7.7 Heb.7.8 Heb.7.9 Heb.7.10 Gen.14.18 Gen.14.19 Gen.14.20 | jerusalem melchizedek abraham levi | What is the direction of the blessing and what is the direction of the tithe?
Melchisedech, king of Salem, blesses Abraham. Abraham gives him a tenth. The argument treats Levi as represented through his ancestor. The directory associates Salem with Jerusalem. That editorial place link is independent of the rank rule about blessing. -/
theorem salem (blesses pays represented : Talmud.Person → Talmud.Person → Prop)
    (salem : Catalog.Entry → Talmud.Person → Prop)
    (index : salem Catalog.jerusalem Catalog.melchizedek)
    (rank : Talmud.Person → Nat)
    (order : ∀ p q, blesses p q → rank q < rank p)
    (given : blesses Catalog.melchizedek Catalog.abraham)
    (tenth : pays Catalog.abraham Catalog.melchizedek)
    (via : ∀ p, pays Catalog.abraham p → represented Catalog.levi p) :
    salem Catalog.jerusalem Catalog.melchizedek ∧ ¬blesses Catalog.abraham Catalog.melchizedek ∧
    (∃ p, pays Catalog.abraham p ∧ represented Catalog.levi p) := by
  exact ⟨index,HebrewsWitnesses.blessing blesses rank order given,HebrewsWitnesses.tithe pays represented via tenth⟩

/-! Heb.7.11 Heb.7.12 Heb.7.13 Heb.7.14 Heb.7.15 Heb.7.16 Heb.7.17 Heb.7.18 Heb.7.19 | aaron levi melchizedek moses judah | How does the argument from the need for another priest challenge a claim of perfection?
The first order is connected to Levi and Aaron. The text raises the need for another in the order of Melchisedech. Reading the question as a conditional, that need defeats the claim of perfection through the earlier order. The statement about Moses concerns the absence of a priestly rule for Juda. -/
theorem twoOrders (lineOf : Talmud.Person → Talmud.Person → Prop)
    (old : lineOf Catalog.aaron Catalog.levi)
    (perfectionThrough needsOrder : Talmud.Person → Prop)
    (question : perfectionThrough Catalog.levi → ¬needsOrder Catalog.melchizedek)
    (newOrder : needsOrder Catalog.melchizedek)
    (spokeOfPriests : Talmud.Person → Talmud.Person → Prop)
    (silence : ¬spokeOfPriests Catalog.moses Catalog.judah)
    (lawChanged : Prop)
    (transfer : Catalog.levi ≠ Catalog.judah → lawChanged) :
    lineOf Catalog.aaron Catalog.levi ∧ ¬perfectionThrough Catalog.levi ∧ ¬spokeOfPriests Catalog.moses Catalog.judah ∧ lawChanged := by
  exact ⟨old,fun h => question h newOrder,silence,HebrewsWitnesses.tribe lawChanged transfer⟩

/-! Heb.7.17 Heb.7.18 Heb.7.19 Heb.7.20 Heb.7.21 Heb.7.22 Psa.109.4 | jesus melchizedek | Does the oath belong to every priestly appointment in the comparison?
The letter quotes the oath from the psalm, with the order named in verse 17 and the promise of permanence repeated at verse 21. The appointment associated with Jesus is distinguished from the earlier appointments without an oath. Thus neither uniform rule fits the described examples. -/
theorem oathAndSurety (byOath surety : Talmud.Person → Prop)
    (order : Talmud.Person → Talmud.Person → Prop)
    (citation : order Catalog.jesus Catalog.melchizedek)
    (newer : byOath Catalog.jesus)
    (earlier : ∃ p, ¬byOath p)
    (pledge : byOath Catalog.jesus → surety Catalog.jesus) :
    order Catalog.jesus Catalog.melchizedek ∧ surety Catalog.jesus ∧ (¬∀ p, byOath p) ∧ ¬∀ p, ¬byOath p := by
  obtain ⟨p,h⟩ := earlier
  exact ⟨citation,pledge newer,(HebrewsRest.appointments byOath _ p newer h).2⟩

/-! Heb.8.1 Heb.8.2 Heb.8.3 Heb.8.4 Heb.8.5 Exo.25.40 | moses holy-place | What is Moses told to follow, and how is the minister of the holies distinguished?
The earthly construction follows the pattern shown to Moses. Hebrews contrasts the resulting copy with a tabernacle pitched by the Lord. Given the contrast about who erected them, those two constructions cannot be identical even if the first is a faithful copy. -/
theorem pattern (shown : Talmud.Person → Nat → Prop)
    (copy original : Nat)
    (pitchedByMan : Nat → Prop)
    (ministerOf : Catalog.Entry → Prop)
    (model : shown Catalog.moses original)
    (earthly : pitchedByMan copy)
    (trueTent : ¬pitchedByMan original)
    (office : ministerOf Catalog.«holy-place») :
    ministerOf Catalog.«holy-place» ∧ ∃ t, shown Catalog.moses t ∧ copy ≠ t := by
  exact ⟨office,original,model,fun eq => trueTent (eq ▸ earthly)⟩

/-! Heb.8.6 Heb.8.7 Heb.8.8 Heb.8.9 Heb.8.10 Heb.8.11 Heb.8.12 Heb.8.13 Jer.31.31 Jer.31.32 Jer.31.33 Jer.31.34 | israel judah egypt | Which two houses are addressed by the new covenant quotation?
The citation from Jeremias names Israel and Juda and looks back to the departure from Egypt. The new promise of mercy is set against the need for a second covenant. The two names in the announcement refer to houses, represented by their respective ancestral entries. -/
theorem twoHouses (house : Talmud.Person → Prop)
    (named : ∀ p ∈ [Catalog.israel,Catalog.judah], house p)
    (departure : Catalog.Entry → Prop)
    (past : departure Catalog.egypt)
    (faultless sought mercy : Prop)
    (test : faultless → ¬sought)
    (announcement : sought ∧ mercy) :
    (∃ p q, p ≠ q ∧ house p ∧ house q) ∧ departure Catalog.egypt ∧ ¬faultless ∧ mercy := by
  exact ⟨⟨Catalog.israel,Catalog.judah,by decide,named _ (by decide),named _ (by decide)⟩,past,HebrewsHope.second _ _ _ test announcement⟩

/-! Heb.9.1 Heb.9.2 Heb.9.3 Heb.9.4 Heb.9.5 Heb.9.6 Heb.9.7 Heb.9.8 Exo.26.33 Exo.26.34 | holy-place most-holy-place | Does service in the first room itself give access beyond the second veil?
The first room is called holy and the room beyond the second veil the holy of holies. The contrast between ordinary priestly service in the first and restricted entry into the second supplies a witness to different access. The two sanctuary keys are distinct. -/
theorem secondVeil (enters : Nat → Catalog.Entry → Prop)
    (ordinary : ∃ p, enters p Catalog.«holy-place» ∧ ¬enters p Catalog.«most-holy-place») :
    Catalog.«holy-place» ≠ Catalog.«most-holy-place» ∧ ¬∀ p, enters p Catalog.«holy-place» → enters p Catalog.«most-holy-place» := by
  exact ⟨by decide,HebrewsWitnesses.veil (fun p => enters p Catalog.«holy-place») (fun p => enters p Catalog.«most-holy-place») ordinary⟩

/-! Heb.9.3 Heb.9.4 Heb.9.5 Exo.25.17 Exo.25.18 Exo.25.19 Exo.25.20 Exo.25.21 Exo.25.22 Num.17.8 Ezr.2.59 Neh.7.61 | aaron cherubim cherub | Which items are listed within the ark, and which figures are above it?
A pot containing manna, Aaron’s rod and the tables of the testament are placed inside in this account. The cherubim overshadow the propitiatory from above. Taking these relative locations literally rules out counting the cherubim as a fourth item inside. Cherub in the return lists is a place name. -/
theorem overTheArk (rodOf : Talmud.Person → String)
    (owner : rodOf Catalog.aaron = "rod")
    (inside : List String)
    (inventory : inside = ["pot",rodOf Catalog.aaron,"tables"])
    (over : Catalog.Entry → Prop)
    (figures : over Catalog.cherubim) :
    inside.length = 3 ∧ (inside.eraseDups).length = 3 ∧ "cherubim" ∉ inside ∧ over Catalog.cherubim ∧ Catalog.cherubim ≠ Catalog.cherub := by
  rw [inventory,owner]
  exact ⟨rfl,HebrewsWitnesses.ark.1,HebrewsWitnesses.ark.2,figures,by decide⟩

/-! Heb.9.11 Heb.9.12 Heb.9.13 Heb.9.14 Heb.9.15 Heb.9.24 Heb.9.25 Heb.9.26 Heb.9.27 Heb.9.28 Heb.10.10 | jesus holy-place | Can the one entry and offering of Jesus be read as a new offering every year?
The argument contrasts annual entry with a single offering. Under a schedule requiring at least one fresh offering per year, any two-year interval would already exceed one. The destination is distinguished from the sanctuary made by hands, whose service supplies the comparison. -/
theorem onceForAll (offerings : Talmud.Person → Nat)
    (once : offerings Catalog.jesus = 1)
    (annualEntry : Catalog.Entry → Prop)
    (comparison : annualEntry Catalog.«holy-place»)
    (enteredHeaven : Talmud.Person → Prop)
    (destination : enteredHeaven Catalog.jesus) :
    annualEntry Catalog.«holy-place» ∧ enteredHeaven Catalog.jesus ∧
    (∀ years, 2 ≤ years → ¬years ≤ offerings Catalog.jesus) := by
  refine ⟨comparison,destination,?_⟩
  intro years span
  omega

/-! Heb.9.18 Heb.9.19 Heb.9.20 Heb.9.21 Heb.9.22 Exo.24.6 Exo.24.7 Exo.24.8 | moses | What does Hebrews bring together in its account of the first covenant?
The account names Moses as the one who speaks and sprinkles. It names both book and people in the sprinkling. Exodus reports the reading and the people’s sprinkling. The wider list used here comes from Hebrews. The qualification about almost all things is kept separate from the rule concerning remission. -/
theorem sprinkled (sprinkled : Talmud.Person → String → Prop)
    (report : ∀ x ∈ ["book","people"], sprinkled Catalog.moses x)
    (remission shedding : Prop)
    (rule : remission → shedding) :
    sprinkled Catalog.moses "book" ∧ sprinkled Catalog.moses "people" ∧ (¬shedding → ¬remission) := by
  exact ⟨report _ (by decide),report _ (by decide),fun no r => no (rule r)⟩

/-! Heb.10.19 Heb.10.20 Heb.10.21 Heb.10.22 Heb.10.23 Heb.10.24 Heb.10.25 Heb.10.28 Heb.10.29 Deu.17.6 | jesus holy-place moses | What lower bound on testimony enters the argument after the invitation to draw near?
The invitation describes access to the holies through Jesus. The warning cites the law of Moses with two or three witnesses. Both alternatives exclude one, without deciding a case by the count alone. The warning is an argument by comparison, independent of the arithmetic. -/
theorem witnesses (entryBy : Talmud.Person → Catalog.Entry → Prop)
    (access : entryBy Catalog.jesus Catalog.«holy-place»)
    (witnessesUnder : Talmud.Person → Nat)
    (number : witnessesUnder Catalog.moses = 2 ∨ witnessesUnder Catalog.moses = 3) :
    entryBy Catalog.jesus Catalog.«holy-place» ∧ 1 < witnessesUnder Catalog.moses ∧ witnessesUnder Catalog.moses ≤ 3 := by
  exact ⟨access,by omega,by omega⟩

end Bible.HebrewsPriesthood

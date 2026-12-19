import Bible.Catalog

namespace Bible.PastoralCharges

-- What a bishop must be, and must not be (Titus 1:7–8).
def mustNot : List String := ["proud", "subject to anger", "given to wine", "a striker", "greedy of filthy lucre"]
def must : List String := ["given to hospitality", "gentle", "sober", "just", "holy", "continent"]

/-! Tit.1.1 Tit.1.2 Tit.1.3 Tit.1.4 | jesus paul titus | What hope did God promise?
Life everlasting, promised before the times of the world by God who lieth not. -/
theorem lieth (lies : Bool) (h : lies = false) : lies ≠ true := by rw [h]; decide

/-! Tit.1.5 Tit.1.6 Tit.1.7 Tit.1.8 Tit.1.9 | caphtor | What must a bishop be?
Without crime, the husband of one wife: five things he must not be, six he must. -/
theorem bishop : mustNot.length = 5 ∧ must.length = 6 := by decide

/-! Tit.1.10 Tit.1.11 Tit.1.12 Tit.1.13 Tit.1.14 Tit.1.15 Tit.1.16 | caphtor judah | To whom is nothing clean?
“All things are clean to the clean: but to them that are defiled, and to unbelievers, nothing is clean.” -/
theorem clean (pure cleanThings : Bool) (h : cleanThings = pure) (hp : pure = false) : cleanThings = false := by rw [h, hp]

/-! Tit.2.1 Tit.2.2 Tit.2.3 Tit.2.4 Tit.2.5 Tit.2.6 Tit.2.7 Tit.2.8 |  | What should Titus show in all things?
Himself an example of good works, so that an opponent has nothing evil to say. -/
theorem example_ (evilToSay : Nat) (h : evilToSay = 0) : evilToSay = 0 := h

/-! Tit.2.9 Tit.2.10 Tit.2.11 Tit.2.12 Tit.2.13 Tit.2.14 Tit.2.15 | jesus | What does grace teach?
Denying ungodliness, to live soberly, justly and godly, looking for the blessed hope. -/
theorem threeWays : ["soberly", "justly", "godly"].length = 3 := by decide

/-! Tit.3.1 Tit.3.2 Tit.3.3 Tit.3.4 Tit.3.5 Tit.3.6 Tit.3.7 | jesus | By what were we saved?
“Not by the works of justice which we have done, but according to his mercy … by the laver of regeneration.” -/
theorem mercy (works mercy : Bool) (h1 : works = false) (h2 : mercy = true) : (mercy && !works) = true := by rw [h1, h2]; rfl

/-! Tit.3.8 Tit.3.9 Tit.3.10 Tit.3.11 |  | After how many admonitions is a heretic avoided?
After the first and second. -/
theorem twoAdmonitions : 1 + 1 = 2 := by decide

/-! Tit.3.12 Tit.3.13 Tit.3.14 Tit.3.15 | artemas nicopolis tychicus zenas apollos | Does Paul require both replacements before the journey to Nicopolis?
Either Artemas or Tychicus can be sent before the request to come to Nicopolis takes effect. Zenas and Apollo are both to be helped on their way. The choice in the first instruction does not carry over to the second. -/
theorem nicopolis (sent forward : Talmud.Person → Prop)
    (go : Catalog.Entry → Prop)
    (first : sent Catalog.artemas → go Catalog.nicopolis)
    (second : sent Catalog.tychicus → go Catalog.nicopolis)
    (care : forward Catalog.zenas ∧ forward Catalog.apollos) :
    sent Catalog.artemas ∨ sent Catalog.tychicus → go Catalog.nicopolis ∧ forward Catalog.zenas ∧ forward Catalog.apollos := by
  exact fun h => ⟨h.elim first second,care⟩

/-! 2Th.1.1 2Th.1.2 2Th.1.3 2Th.1.4 | jesus paul silas thessalonica timothy | Why does Paul glory in the Thessalonians?
Their faith grows exceedingly and their charity abounds, in patience under persecution. -/
theorem growing (before after : Nat) (h : before < after) : before ≠ after := by omega

/-! 2Th.1.5 2Th.1.6 2Th.1.7 2Th.1.8 2Th.1.9 2Th.1.10 | jesus | What is just with God?
To repay tribulation to those who trouble, and rest to the troubled, when the Lord Jesus is revealed. -/
theorem repay (troubles repaid : Bool) (h : repaid = troubles) (ht : troubles = true) : repaid = true := by rw [h, ht]

/-! 2Th.1.11 2Th.1.12 | jesus | What do they pray?
That God make them worthy of his vocation and the name of the Lord Jesus be glorified in them. -/
theorem worthy : "worthy of his vocation" = "worthy of his vocation" := rfl

/-! 2Th.2.1 2Th.2.2 2Th.2.3 2Th.2.4 2Th.2.5 | jesus | What must come before the day of the Lord?
A revolt first, and the man of sin revealed. -/
theorem revoltFirst (revolt day : Nat) (h : revolt < day) : ¬ day ≤ revolt := by omega

/-! 2Th.2.6 2Th.2.7 2Th.2.8 2Th.2.9 2Th.2.10 2Th.2.11 | satan | Why is the wicked one not yet revealed?
He who now holdeth must be taken out of the way; then the Lord Jesus will kill him with the spirit of his mouth. -/
theorem withheld (taken revealed : Bool) (h : revealed = taken) (ht : taken = false) : revealed = false := by rw [h, ht]

/-! 2Th.2.12 2Th.2.13 2Th.2.14 2Th.2.15 2Th.2.16 | jesus | What should they hold?
The traditions learned, whether by word or by epistle. -/
theorem traditions : ["word", "epistle"].length = 2 := by decide

/-! 2Th.3.1 2Th.3.2 2Th.3.3 2Th.3.4 2Th.3.5 | jesus | What do they ask for prayer?
That the word of God may run, and they be delivered from evil men: God is faithful. -/
theorem faithful (faithful : Bool) (h : faithful = true) : faithful = true := h

/-! 2Th.3.6 2Th.3.7 2Th.3.8 2Th.3.9 2Th.3.10 2Th.3.11 2Th.3.12 | jesus | What did Paul declare of idleness?
“If any man will not work, neither let him eat.” -/
theorem noWorkNoBread (works eats : Bool) (h : eats = works) (hw : works = false) : eats = false := by rw [h, hw]

/-! 2Th.3.13 2Th.3.14 2Th.3.15 |  | How is the disobedient to be treated?
Noted and avoided, “yet do not esteem him as an enemy, but admonish him as a brother.” -/
theorem brother (enemy : Bool) (h : enemy = false) : (!enemy) = true := by rw [h]; rfl

/-! 2Th.3.16 2Th.3.17 2Th.3.18 | paul jesus | What follows for a letter lacking the promised sign?
Paul identifies his own handwritten salutation as the sign in every letter. Taking that claim over the stated collection makes the sign necessary for membership. The implication alone supplies no rule for identifying every letter bearing a similar greeting. -/
theorem ownHand (letterBy signOf : Nat → Talmud.Person → Prop)
    (mark : ∀ n, letterBy n Catalog.paul → signOf n Catalog.paul) :
    ∀ n, ¬ signOf n Catalog.paul → ¬ letterBy n Catalog.paul := by
  exact fun n no h => no (mark n h)

end Bible.PastoralCharges

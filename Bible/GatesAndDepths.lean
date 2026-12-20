import Bible.Catalog
import VerifiedTalmud.ProudManNotAcceptedAtHome

namespace Bible.GatesAndDepths

def hebrew (k : Catalog.Entry) := if k = Catalog.sheol then "שאול" else ""

/-! Isa.5.14 Isa.7.11 Isa.14.9 Isa.14.11 Isa.14.13 Isa.14.15 Isa.57.9 Amo.9.2 | sheol | How does the invitation to ask for a sign compare with the language of descent?
Isaias ranges from the depth below to the height above. The taunt contrasts the wish to ascend with descent into the pit. Amos denies escape at either extreme. A single ordered scale on which the pit is below the earth and the height above distinguishes the endpoints without measuring either depth. -/
theorem height (position : Catalog.Entry → Int)
    (earth high : Int)
    (low : position Catalog.sheol < earth)
    (up : earth < high) : 2 ≤ high - position Catalog.sheol ∧ position Catalog.sheol ≠ high := by
  omega

/-! Isa.28.15 Isa.28.18 | sheol | Can both claims about the overflowing scourge hold for the same people on the same occasion?
The speakers expect their covenant to shield them. The answer annuls the agreement and predicts trampling when the scourge passes. If protection excludes trampling, the predicted event rules out treating that covenant as effective. -/
theorem flood (protects : Catalog.Entry → Prop)
    (passes trampled : Prop)
    (hope : protects Catalog.sheol → passes → ¬ trampled)
    (reply : passes → trampled) : passes → ¬ protects Catalog.sheol := by
  exact fun event shield => hope shield event (reply event)

/-! Isa.38.10 Isa.38.17 Isa.38.18 Bar.2.17 | sheol hezekiah | What can be inferred from the survival of a voice that still gives praise?
Ezechias speaks of the gates, then of deliverance, then of the impossibility of praise among the dead. Baruch also contrasts the dead with living speakers. Under that stated limitation a person who is still praising is outside the class it describes. -/
theorem praise (inDepths : Talmud.Person → Catalog.Entry → Prop)
    (praises : Talmud.Person → Prop)
    (limit : ∀ p, inDepths p Catalog.sheol → ¬ praises p) :
    praises Catalog.hezekiah → ¬ inDepths Catalog.hezekiah Catalog.sheol := by
  exact fun h inside => limit _ inside h

/-! Isa.38.17 Isa.51.14 Ezk.28.8 | sheol | Why does the heading also take the reader to the heart of the sea?
In the Hebrew of the lament the first word is לשחת and the last two locate the death in the heart of the seas. Isaias uses the same prefixed word in the line about release and a different prefix in the thanksgiving. These are pit forms in the index. The exact word שאול is absent in the maritime line. -/
theorem lexicon :
    let grateful := ["חשקת","נפשי","משחת","בלי"]
    let release := ["ולא","ימות","לשחת","ולא","יחסר","לחמו"]
    let sea := ["לשחת","יורדוך","ומתה","ממותי","חלל","בלב","ימים"]
    sea.head? = release[2]? ∧ sea.head? ≠ grateful[2]? ∧
      ("לשחת" : String).toList.tail = "משחת".toList.tail ∧
      sea.drop 5 = ["בלב","ימים"] ∧ hebrew Catalog.sheol ∉ sea := by
  decide

/-! Ezk.31.15 Ezk.31.16 Ezk.31.17 Ezk.32.21 Ezk.32.27 | sheol | What changes between the account of the restrained rivers and the lament for the warriors?
In the three successive verses of chapter 31 the descent has a final directional letter. The two later windows have the shorter form. The middle passage also uses a separate word for pit. The comparison leaves both terms visible. -/
theorem rivers :
    let lines := [["רדתו","שאולה","האבלתי"],["אתו","שאולה","את","יורדי","בור"],
      ["ירדו","שאולה","אל"],["מתוך","שאול","את"],["ירדו","שאול","בכלי"]]
    lines.map (fun l => l[1]?) = List.replicate 3 (some (hebrew Catalog.sheol ++ "ה")) ++
      List.replicate 2 (some (hebrew Catalog.sheol)) ∧ lines.flatten.count "בור" = 1 := by
  decide

/-! Bar.3.11 Bar.3.19 Hos.13.14 Dan.3.88 | sheol | Does the appearance of successors say that the people who went down are the ones who came back?
Baruch speaks of others rising in the place of those cut off. Osee speaks of deliverance and the three singers of being saved. Distinguishing the earlier occupants from their successors prevents reading replacement alone as a report of the earlier group’s return. -/
theorem replacement (descend appear : Talmud.Person → Catalog.Entry → Prop)
    (p q : Talmud.Person)
    (down : descend p Catalog.sheol)
    (newcomer : appear q Catalog.sheol)
    (different : p ≠ q) :
    ∃ later : Talmud.Person → Prop, descend p Catalog.sheol ∧ appear q Catalog.sheol ∧ later q ∧ ¬ later p := by
  exact ⟨fun x => x = q,down,newcomer,rfl,different⟩

/-! Isa.5.14 Hab.2.5 | sheol | How does the discussion use the picture of pride with an appetite like the grave?
The two prophetic images give an open mouth or unbounded desire. The discussion of Habacuc singles out the proud man’s lack of acceptance at home. In the imported reading both lack of haughtiness and acceptance by strangers are required for acceptance at home. The following clause compares his appetite with Sheol. -/
theorem appetite (proud welcomed : Bool) :
    let clause := ["גבר","יהיר","ולא","ינוה","אשר","הרחיב","כשאול","נפשו"]
    (clause.take 4 = (Talmud.ProudManNotAcceptedAtHome.paragraph7.drop 15).take 4 ∧
      clause[6]? = some ("כ" ++ hebrew Catalog.sheol) ∧
      Talmud.ProudManNotAcceptedAtHome.accepted proud welcomed = true) ↔
      proud = false ∧ welcomed = true := by
  dsimp only
  rw [and_iff_right (by decide),and_iff_right (by decide)]
  obtain ⟨no,yes⟩ := (Talmud.ProudManNotAcceptedAtHome.textualCase welcomed).2
  cases proud
  · rw [yes]
    simp
  · rw [no]
    simp

end Bible.GatesAndDepths

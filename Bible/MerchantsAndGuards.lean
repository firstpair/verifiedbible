import Bible.Catalog

namespace Bible.MerchantsAndGuards

def word (k : Catalog.Entry) := if k = Catalog.sabbath then "השבת" else ""

/-! 2Ki.11.5 2Ki.11.6 2Ki.11.7 2Ki.11.9 1Ch.9.25 | sabbath | Where do the arriving and departing guards appear in the two numberings?
The instruction to those entering begins in Hebrew verse 5 and comes in Douay verse 6. The men leaving are mentioned in verse 7. The account of compliance puts both groups together. The rotating service by villagers in Chronicles provides a separate example of regular attendance. -/
theorem relief :
    let command := ["השלשית","מכם","באי","השבת","ושמרי","משמרת","בית","המלך"]
    let leaving := ["בכם","כל","יצאי","השבת","ושמרו"]
    let done := ["אנשיו","באי","השבת","עם","יצאי","השבת","ויבאו"]
    (done.drop 1).take 2 = (command.drop 2).take 2 ∧
      (done.drop 4).take 2 = (leaving.drop 2).take 2 ∧
      done.count (word Catalog.sabbath) = 2 ∧ command[2]? ≠ leaving[2]? := by
  decide

/-! 2Ki.11.6 2Ki.11.7 2Ki.11.9 | sabbath | What size of entering force can be split evenly among the three posts?
The directions distinguish the king’s house, the gate of Sur and the gate behind the runners. An equal division of the incoming watch requires its size to be a multiple of three. The outgoing watch is described separately. No total is supplied. -/
theorem thirds (incoming : Catalog.Entry → Nat) :
    (∃ a b c : Nat, a = b ∧ b = c ∧ incoming Catalog.sabbath = a + b + c) ↔
      ∃ n, incoming Catalog.sabbath = 3*n := by
  constructor
  · rintro ⟨a,b,c,_,_,_⟩
    exact ⟨a,by omega⟩
  · rintro ⟨n,_⟩
    exact ⟨n,n,n,rfl,rfl,by omega⟩

/-! 2Ki.16.18 Neh.13.19 | musach-temple sabbath jerusalem | Does the sabbath reference at the temple identify a city gate?
The notice under Achaz refers to the Musach and the king’s entry. Nehemiah speaks of the gates of Jerusalem being shut. A common day of use can relate to the temple structure and the city without identifying the two places. -/
theorem musach (usedAt : Catalog.Entry → Catalog.Entry → Prop)
    (temple : usedAt Catalog.«musach-temple» Catalog.sabbath)
    (gates : usedAt Catalog.jerusalem Catalog.sabbath) :
    ¬ ∀ x y, usedAt x Catalog.sabbath → usedAt y Catalog.sabbath → x = y := by
  exact fun same => (by decide : Catalog.«musach-temple» ≠ Catalog.jerusalem) (same _ _ temple gates)

/-! Neh.9.14 Neh.10.31 Neh.10.33 Neh.13.15 Neh.13.16 Neh.13.17 Neh.13.18 Amo.8.5 | sabbath | Does the refusal to buy on the sabbath depend on whether the offered goods are fish or grain?
The covenant covers goods and provisions. The report of the presses and the Tyrians’ fish then occasions a rebuke. Amos describes traders waiting to open the grain. In a model of the covenant an offer of either food on that day is incompatible with an authorized purchase. -/
theorem fish (goods : String → Prop)
    (allowed : Catalog.Entry → String → Prop)
    (rule : ∀ x, goods x → ¬ allowed Catalog.sabbath x)
    (fish : goods "fish")
    (grain : goods "grain") :
    ¬ (allowed Catalog.sabbath "fish" ∨ allowed Catalog.sabbath "grain") := by
  exact fun sale => sale.elim (rule _ fish) (rule _ grain)

/-! Neh.13.15 Neh.13.16 Neh.13.19 Neh.13.20 Neh.13.21 Neh.13.22 | tyre sabbath | Could the Tyrian merchants still wait outside after the gates were shut?
Nehemiah first closes the gates until the sabbath passes. Sellers spend the night outside once or twice. After a further warning they stop coming. The two stages distinguish preventing entry from preventing a wait outside. -/
theorem wall (enter wait : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (early late : Nat)
    (closed : ¬ enter Catalog.tyre Catalog.sabbath early)
    (outside : wait Catalog.tyre Catalog.sabbath early)
    (stopped : ¬ wait Catalog.tyre Catalog.sabbath late) :
    early ≠ late ∧ ¬ (∀ t, wait Catalog.tyre Catalog.sabbath t → enter Catalog.tyre Catalog.sabbath t) := by
  exact ⟨fun h => stopped (h ▸ outside),fun h => closed (h _ outside)⟩

/-! Jer.17.21 Jer.17.22 Jer.17.24 Jer.17.27 Neh.13.19 | sabbath | Would closing the city gates alone prove observance of the rule about loads?
Jeremias distinguishes carrying through the city gates from carrying out of a house. A closed gate can prevent the first while the second is still possible within the city. The warning of fire is therefore addressed to a broader duty than controlling entry. -/
theorem loads :
    ∃ throughGate fromHouse : Catalog.Entry → Prop, ¬ throughGate Catalog.sabbath ∧ fromHouse Catalog.sabbath ∧
      ¬ (¬ throughGate Catalog.sabbath ∧ ¬ fromHouse Catalog.sabbath) := by
  exact ⟨fun _ => False,fun _ => True,id,True.intro,fun h => h.2 True.intro⟩

/-! Psa.37.1 Psa.91.1 | sabbath | Are the two Douay sabbath headings both explicit in Hebrew?
Psalm 37 gives a remembrance of the sabbath. The corresponding Hebrew heading in Psalm 38 ends at “for remembrance”. Psalm 91 is aligned with Hebrew 92, where the final words do specify the day. This comparison uses both complete Hebrew headings. -/
theorem headings :
    let remembrance := ["מזמור","לדוד","להזכיר"]
    let song := ["מזמור","שיר","ליום","השבת"]
    remembrance.head? = song.head? ∧ word Catalog.sabbath ∉ remembrance ∧
      song.drop 2 = ["ליום",word Catalog.sabbath] := by
  decide

end Bible.MerchantsAndGuards

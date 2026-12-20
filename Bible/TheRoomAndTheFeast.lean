import Bible.Catalog

namespace Bible.TheRoomAndTheFeast

def name (k : Catalog.Entry) := if k = Catalog.passover then "πασχα" else if k = Catalog.«the-lamb» then "αμνος"
    else if k = Catalog.«preparation-festival» then "παρασκευη" else ""

/-! Jhn.1.29 Jhn.1.36 | the-lamb | Does John’s second announcement repeat the whole of the first?
The first identifies Jesus coming toward John and continues with taking away the sin of the world. As Jesus walks by, the next announcement ends at the shared designation. In both, the five words from “behold” have the same order. -/
theorem lamb :
    let first := ["ιδε","ο","αμνος","του","θεου","ο","αιρων","την","αμαρτιαν","του","κοσμου"]
    let second := ["ιδε","ο","αμνος","του","θεου"]
    first.take second.length = second ∧ second[2]? = some (name Catalog.«the-lamb») ∧
      first.drop second.length = ["ο","αιρων","την","αμαρτιαν","του","κοσμου"] := by
  decide

/-! Mat.26.2 Mrk.14.1 Luk.22.1 Luk.22.7 | passover azymes | Can the two days in Matthew and Mark be added together to get a four-day interval?
Matthew gives two days to the pasch. Mark speaks of the pasch and the Azymes together. Luke identifies the approaching feast by both descriptions. With one starting point and the two reports of the same interval there is no second two-day gap. -/
theorem twoDays (announcement : Nat)
    (begins : Catalog.Entry → Nat)
    (matthew : begins Catalog.passover = announcement + 2)
    (mark : begins Catalog.azymes = announcement + 2) :
    begins Catalog.passover = begins Catalog.azymes ∧ begins Catalog.passover ≠ announcement + 4 := by
  omega

/-! Mat.26.17 Mat.26.18 Mat.26.19 Mrk.14.12 Mrk.14.13 Mrk.14.14 Mrk.14.15 Mrk.14.16 Luk.22.7 Luk.22.8 Luk.22.9 Luk.22.10 Luk.22.11 Luk.22.12 Luk.22.13 | passover peter john-g2491h | What locates the room in the accounts of preparing the pasch?
All three accounts end with preparation. In Mark a pair of disciples is sent, and Luke names Peter and John. They follow a man carrying water, ask the householder and are shown a furnished room. If the room is in the house entered by the carrier, that establishes which house contains the meal. No name for the carrier is needed. -/
theorem pitcher (whereHeld : Catalog.Entry → Nat)
    (houseOf : Nat → Nat)
    (room carrierEnters : Nat)
    (ready : whereHeld Catalog.passover = room)
    (shown : houseOf room = carrierEnters) :
    [Catalog.peter,Catalog.«john-g2491h»].length = 2 ∧ Catalog.peter ≠ Catalog.«john-g2491h» ∧
      houseOf (whereHeld Catalog.passover) = carrierEnters := by
  exact ⟨rfl,by decide,by rw [ready,shown]⟩

/-! Luk.22.8 Luk.22.13 Luk.22.14 Luk.22.15 Luk.22.16 | passover | What limits the next eating of the pasch in Luke’s account?
After sending the disciples and sitting down Jesus speaks of the desired meal before suffering. His next statement excludes further eating until fulfillment. Any later meal before the fulfillment time would contradict that exclusion, even if the preparations had been repeated. -/
theorem desire (eats : Catalog.Entry → Nat → Prop)
    (speech fulfillment : Nat)
    (untilThen : ∀ t, speech < t → t < fulfillment → ¬ eats Catalog.passover t) :
    ∀ t, speech < t → eats Catalog.passover t → fulfillment ≤ t := by
  intro t later meal
  exact Nat.le_of_not_lt (fun tooSoon => untilThen t later tooSoon meal)

/-! Jhn.2.13 Jhn.2.23 Jhn.6.1 Jhn.6.4 Jhn.11.55 Jhn.13.1 | passover | Do all three announcements that the feast was near contain the same sequence of words?
The first precedes the journey to Jerusalem and the signs there. The second follows the crossing of the sea. The third mentions people coming for purification. All three name the pasch after the word for near, with a change of order in the first. The opening of the supper uses “before”. -/
theorem near :
    let temple := ["και","εγγυς","ην","το","πασχα","των","ιουδαιων"]
    let sea := ["ην","δε","εγγυς","το","πασχα","η","εορτη","των","ιουδαιων"]
    let purify := ["ην","δε","εγγυς","το","πασχα","των","ιουδαιων"]
    let supper := ["προ","δε","της","εορτης","του","πασχα"]
    [temple,sea,purify].map (fun l => (l.drop 3).take 2) =
        List.replicate 3 ["το",name Catalog.passover] ∧
      temple.take 3 ≠ sea.take 3 ∧ sea.take 3 = purify.take 3 ∧
      "εγγυς" ∉ supper ∧ supper.getLast? = some (name Catalog.passover) := by
  decide

/-! Luk.2.41 Jhn.2.13 Jhn.2.23 Jhn.11.55 Jhn.12.1 Jhn.13.1 | passover bethany | How much chronology can be recovered from the notices of travel to the feast?
An annual pilgrimage, a journey at the approach of the feast and a statement that an event occurs before it have different precision. John gives six days for the arrival at Bethany. A date five days before also satisfies “before” but cannot be that arrival. The comparison uses a single instance of the feast. -/
theorem sixDays (date : Catalog.Entry → Nat)
    (arrival : date Catalog.passover = date Catalog.bethany + 6) :
    date Catalog.bethany < date Catalog.passover ∧
      ∃ t, t < date Catalog.passover ∧ t ≠ date Catalog.bethany ∧ date Catalog.passover - t = 5 := by
  exact ⟨by omega,date Catalog.bethany + 1,by omega,by omega,by omega⟩

/-! Jhn.18.28 Jhn.18.39 Jhn.18.40 Jhn.19.14 | passover jesus barabbas | Can the proposed release and the requested release both be granted under the one-prisoner custom?
The avoidance of the hall concerns the intention to eat the pasch. Pilate then mentions the custom of releasing one at the feast. He proposes Jesus, and the crowd asks for Barabbas. Granting both would exceed that one place. -/
theorem hall (release : Catalog.Entry → Talmud.Person → Prop)
    (one : ∀ p q, release Catalog.passover p → release Catalog.passover q → p = q) :
    ¬ (release Catalog.passover Catalog.jesus ∧ release Catalog.passover Catalog.barabbas) := by
  exact fun h => (by decide : Catalog.jesus ≠ Catalog.barabbas) (one _ _ h.1 h.2)

/-! Act.12.3 Act.12.4 Act.20.6 | azymes philippi troas | How does Luke distinguish an arrest during the Azymes from a voyage after them?
Peter is taken during the days of unleavened bread and a later public appearance is intended. The sailing from Philippi follows those days in a different year. With departure strictly later than the end, five days to Troas and seven there put the end of the stay at least thirteen days after the feast in elapsed-day arithmetic. -/
theorem sailing (finish : Catalog.Entry → Nat)
    (arrival : Catalog.Entry → Nat)
    (leave : Catalog.Entry → Nat)
    (after : finish Catalog.azymes < leave Catalog.philippi)
    (crossing : arrival Catalog.troas = leave Catalog.philippi + 5)
    (stay : leave Catalog.troas = arrival Catalog.troas + 7) :
    finish Catalog.azymes + 13 ≤ leave Catalog.troas ∧ leave Catalog.troas - leave Catalog.philippi = 12 := by
  omega

/-! Jhn.19.14 Jhn.19.31 Jhn.19.42 Mrk.15.42 Luk.23.54 Luk.23.56 Mat.27.62 | sabbath preparation-festival | Which day follows the Parasceve under Mark’s explanation?
Mark calls it the day before the sabbath. Luke describes the sabbath approaching and the subsequent rest. In John the nearness of the tomb and the request to avoid leaving bodies on the cross both concern preparation. Under the same day numbering the visit in Matthew belongs to the following day. -/
theorem preparation (day : Catalog.Entry → Nat)
    (visit : Nat)
    (mark : day Catalog.sabbath = day Catalog.«preparation-festival» + 1)
    (matthew : visit = day Catalog.«preparation-festival» + 1) :
    visit = day Catalog.sabbath ∧ day Catalog.«preparation-festival» < visit := by
  omega

/-! Jhn.19.14 Mrk.15.42 Luk.23.54 | preparation-festival passover | Which three different phrases specify the time of preparation?
In the Greek edition John relates preparation to the pasch, Mark explains it by the day before the sabbath, and Luke places it beside the approach of the sabbath. The opening term is shared but the continuations differ. -/
theorem descriptions :
    let john := ["παρασκευη","του","πασχα"]
    let mark := ["παρασκευη","ο","εστιν","προσαββατον"]
    let luke := ["παρασκευη","και","σαββατον","επεφωσκεν"]
    [john,mark,luke].filterMap List.head? = List.replicate 3 (name Catalog.«preparation-festival») ∧
      john.getLast? = some (name Catalog.passover) ∧ [john.tail,mark.tail,luke.tail].Nodup := by
  decide

def bread (k : Catalog.Entry) := if k = Catalog.azymes then ["των","αζυμων"] else []

/-! Mat.26.17 Mrk.14.12 Act.12.3 Act.12.4 Act.20.6 | azymes passover | How are the days of unleavened bread named around the two preparations and two events in Acts?
Matthew and Mark use the same Greek pair in the question about preparation. At Peter’s arrest the days are in progress and the intended appearance comes after the pasch. At Paul’s sailing the days are already past. Both time expressions in Acts use the same two words for unleavened bread. -/
theorem genitives :
    let matthew := ["τη","δε","πρωτη","των","αζυμων"]
    let mark := ["και","τη","πρωτη","ημερα","των","αζυμων"]
    let arrest := ["ησαν","δε","ημεραι","των","αζυμων"]
    let plan := ["βουλομενος","μετα","το","πασχα","αναγαγειν"]
    let sailing := ["εξεπλευσαμεν","μετα","τας","ημερας","των","αζυμων"]
    [matthew.drop 3,mark.drop 4,arrest.drop 3,sailing.drop 4] = List.replicate 4 (bread Catalog.azymes) ∧
      plan[3]? = some (name Catalog.passover) ∧ sailing[1]? = plan[1]? ∧ "μετα" ∉ arrest := by
  decide

end Bible.TheRoomAndTheFeast

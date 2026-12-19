import Bible.Catalog

namespace Bible.LukeVisits

/-! Luk.1.1 Luk.1.2 Luk.1.3 Luk.1.4 | theophilus | What distinguishes the proposed account for Theophilus from the earlier instruction he received?
The opening distinguishes eyewitnesses and ministers of the word, the accounts already undertaken and the author’s own investigation. Theophilus has already received instruction. An orderly account offered to him for assurance can depend on prior testimony even where the recipient is hearing the material again. -/
theorem order (instructed addressed : Talmud.Person → Nat)
    (delivered inquiry : Nat)
    (tradition : delivered ≤ inquiry)
    (writing : inquiry < addressed Catalog.theophilus)
    (earlier : instructed Catalog.theophilus < addressed Catalog.theophilus) :
    delivered < addressed Catalog.theophilus ∧ max inquiry (instructed Catalog.theophilus) < addressed Catalog.theophilus := by
  omega

/-! Luk.1.5 Luk.1.6 Luk.1.7 | herod-g2264g judea zechariah elizabeth abijah-h0029l aaron | Which family and service descriptions belong to which member of the household?
Herod’s reign in Judea dates the account. Zachary serves in the course of Abia while Elizabeth is described as a daughter of Aaron. Both walk blamelessly, both are advanced in years and they have no son. The two lines of identification can be kept without supplying a name for Elizabeth’s immediate father. -/
theorem household (reigns : Talmud.Person → Catalog.Entry → Prop)
    (course line married : Talmud.Person → Talmud.Person → Prop)
    (just hasSon : Talmud.Person → Prop)
    (time : reigns Catalog.«herod-g2264g» Catalog.judea)
    (pair : married Catalog.zechariah Catalog.elizabeth)
    (priest : course Catalog.zechariah Catalog.«abijah-h0029l»)
    (descent : line Catalog.elizabeth Catalog.aaron)
    (report : just Catalog.zechariah ∧ just Catalog.elizabeth ∧ ¬ hasSon Catalog.elizabeth) :
    reigns Catalog.«herod-g2264g» Catalog.judea ∧ ∃ a b, married a b ∧ course a Catalog.«abijah-h0029l» ∧ line b Catalog.aaron ∧ just a ∧ just b ∧ ¬ hasSon b := by
  exact ⟨time,_,_,pair,priest,descent,report⟩

/-! Luk.1.8 Luk.1.9 Luk.1.10 Luk.1.11 Luk.1.12 Luk.1.19 Luk.1.20 Luk.1.21 Luk.1.22 | zechariah gabriel | Who sees the messenger and who has to infer what occurred inside?
The lot sends Zachary in to burn incense while the people pray outside. Gabriel stands beside the altar. The people wait, then see signs from a man who cannot speak and infer a vision. Their route to the conclusion passes through the delay and the signs. His encounter precedes both their inference and any spoken account by him. -/
theorem incense (meets : Talmud.Person → Catalog.Entry → Nat)
    (exits : Talmud.Person → Nat)
    (infer speech : Nat)
    (inside : meets Catalog.zechariah Catalog.gabriel < exits Catalog.zechariah)
    (signs : exits Catalog.zechariah ≤ infer)
    (silent : infer < speech) :
    meets Catalog.zechariah Catalog.gabriel < infer ∧ exits Catalog.zechariah < speech := by
  grind

/-! Luk.1.13 Luk.1.14 Luk.1.15 Luk.1.16 Luk.1.17 | zechariah john elizabeth israel elijah | What connects the promised child with Elias without making the two names interchangeable?
The announcement to Zachary names Elizabeth’s son John. The promise concerns his manner of life, joy at his birth and his mission to turn many in Israel. Going before in the spirit and power of Elias gives the mission a precedent. A shared manner of acting need not identify the two men. -/
theorem task (told mother turns like : Talmud.Person → Talmud.Person → Prop)
    (name : told Catalog.zechariah Catalog.john)
    (family : mother Catalog.elizabeth Catalog.john)
    (mission : turns Catalog.john Catalog.israel)
    (power : like Catalog.john Catalog.elijah) :
    ∃ p, told Catalog.zechariah p ∧ mother Catalog.elizabeth p ∧ turns p Catalog.israel ∧ like p Catalog.elijah ∧ p ≠ Catalog.elijah := by
  exact ⟨_,name,family,mission,power,by decide⟩

/-! Luk.1.18 Luk.1.19 Luk.1.20 Luk.1.21 Luk.1.22 Luk.1.23 Luk.1.24 Luk.1.57 Luk.1.63 Luk.1.64 | gabriel zechariah elizabeth john | When does the loss of speech end relative to the promise of a child?
The question about age receives Gabriel’s sign of silence. The priest finishes his service and returns home before Elizabeth conceives. The birth and the writing of the name intervene before speech is restored. The sign therefore outlasts the days of service and extends past the birth. -/
theorem interval (answers : Catalog.Entry → Talmud.Person → Nat)
    (home writes speaks : Talmud.Person → Nat)
    (conceives birth : Talmud.Person → Nat)
    (sign : answers Catalog.gabriel Catalog.zechariah < home Catalog.zechariah)
    (wait : home Catalog.zechariah < conceives Catalog.elizabeth)
    (son : conceives Catalog.elizabeth < birth Catalog.john)
    (name : birth Catalog.john < writes Catalog.zechariah ∧ writes Catalog.zechariah ≤ speaks Catalog.zechariah) :
    answers Catalog.gabriel Catalog.zechariah < home Catalog.zechariah ∧ home Catalog.zechariah < birth Catalog.john ∧ birth Catalog.john < speaks Catalog.zechariah := by
  grind

/-! Luk.1.23 Luk.1.24 Luk.1.25 Luk.1.26 Luk.1.27 Luk.1.36 | elizabeth gabriel mary nazareth galilee | Whose sixth month fixes the timing of the message in Nazareth?
Elizabeth withdraws for five months after conceiving. Gabriel is sent to Mary in Nazareth of Galilee. The reply to Mary identifies the sixth month as Elizabeth’s. Numbering months from one puts the visit immediately after the five completed months without requiring a date on a civil calendar. -/
theorem months (toTown : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (inRegion : Catalog.Entry → Catalog.Entry)
    (completed current : Talmud.Person → Nat)
    (five : completed Catalog.elizabeth = 5)
    (six : current Catalog.elizabeth = 6)
    (mission : toTown Catalog.gabriel Catalog.mary = Catalog.nazareth)
    (setting : inRegion Catalog.nazareth = Catalog.galilee) :
    current Catalog.elizabeth = completed Catalog.elizabeth + 1 ∧ inRegion (toTown Catalog.gabriel Catalog.mary) = Catalog.galilee := by
  rw [six,five,mission,setting]
  decide

/-! Luk.1.26 Luk.1.27 Luk.1.28 Luk.1.29 Luk.1.30 Luk.1.31 Luk.1.32 Luk.1.33 | mary joseph-g2501g david jesus israel | How do the promised throne and the house over which the child will reign differ?
Mary is espoused to Joseph of David’s house. The child she is to name Jesus is promised the throne of David and a reign over the house of Jacob. In this directory Jacob the patriarch is Israel. The distinction between throne and subjects remains even when they occur in one verse. -/
theorem throne (betrothed line throne reigns : Talmud.Person → Talmud.Person → Prop)
    (pair : betrothed Catalog.mary Catalog.«joseph-g2501g»)
    (family : line Catalog.«joseph-g2501g» Catalog.david)
    (promise : throne Catalog.jesus Catalog.david ∧ reigns Catalog.jesus Catalog.israel) :
    (∃ p, betrothed Catalog.mary p ∧ line p Catalog.david) ∧ ∃ p, throne p Catalog.david ∧ reigns p Catalog.israel ∧ Catalog.david ≠ Catalog.israel := by
  exact ⟨⟨_,pair,family⟩,_,promise.1,promise.2,by decide⟩

/-! Luk.1.28 Luk.1.29 Luk.1.30 Luk.1.34 Luk.1.35 Luk.1.36 Luk.1.37 Luk.1.38 | elizabeth mary | Is Mary’s question incompatible with accepting the message?
Troubled by the greeting, Mary asks how the announcement is to be fulfilled. The explanation appeals to the Spirit, the child expected by Elizabeth and what is possible with God. Her reply of assent follows the question. This sequence refutes a rule that asking how excludes later assent. -/
theorem reply (asks agrees : Talmud.Person → Nat)
    (sign : Talmud.Person → Prop)
    (relative : sign Catalog.elizabeth)
    (reply : asks Catalog.mary < agrees Catalog.mary) :
    sign Catalog.elizabeth ∧ ¬ (∀ p, agrees p ≤ asks p) := by
  exact ⟨relative,fun h => Nat.not_le_of_gt reply (h _)⟩

/-! Luk.1.39 Luk.1.40 Luk.1.41 Luk.1.42 Luk.1.43 Luk.1.44 Luk.1.45 | zechariah judea mary elizabeth | Where is the cause of the leap located in Elizabeth’s account?
Mary reaches a city of Juda and enters Zachary’s house. Elizabeth hears Mary’s greeting. Both the narration of the leap and Elizabeth’s own account tie it to that sound. The blessing pronounced on the visitor follows the encounter. The index does not supply a town name beyond the description in Luke. -/
theorem salutation (arrives : Talmud.Person → Catalog.Entry → Nat)
    (districtOfHouse : Talmud.Person → Catalog.Entry)
    (hears blesses : Talmud.Person → Talmud.Person → Nat)
    (leap : Nat)
    (place : districtOfHouse Catalog.zechariah = Catalog.judea)
    (entry : arrives Catalog.mary (districtOfHouse Catalog.zechariah) ≤ hears Catalog.elizabeth Catalog.mary)
    (sound : hears Catalog.elizabeth Catalog.mary = leap)
    (word : leap ≤ blesses Catalog.elizabeth Catalog.mary) :
    arrives Catalog.mary Catalog.judea ≤ leap ∧ hears Catalog.elizabeth Catalog.mary ≤ blesses Catalog.elizabeth Catalog.mary := by
  grind

/-! Luk.1.45 Luk.1.46 Luk.1.47 Luk.1.48 Luk.1.49 Luk.1.50 | elizabeth mary | How does Mary’s song widen the blessing already uttered by Elizabeth?
Elizabeth has called the believer blessed. Mary speaks of generations yet to call her blessed and of mercy from generation to generation. Given the future claim, a generation after the present speaker can share the description without having witnessed the visit. -/
theorem blessing (says : Talmud.Person → Talmud.Person → Prop)
    (generation : Nat → Talmud.Person → Prop)
    (now : Nat)
    (first : says Catalog.elizabeth Catalog.mary)
    (song : ∀ t, now < t → generation t Catalog.mary) :
    says Catalog.elizabeth Catalog.mary ∧ ∃ t, now < t ∧ generation t Catalog.mary := by
  exact ⟨first,now+1,by omega,song _ (by omega)⟩

/-! Luk.1.51 Luk.1.52 Luk.1.53 Luk.1.54 Luk.1.55 | israel abraham | Which ranks are reversed before the song recalls Abraham?
The proud are scattered, the mighty put down, the humble exalted and the hungry filled while the rich go away empty. In the song’s paired images, comparing the two positions before and after supplies a reversal. The naming of Israel and the promise to Abraham close the passage. -/
theorem reversal (promiseForFrom : Talmud.Person → Talmud.Person → Prop)
    (high low afterHigh afterLow : Nat)
    (mercy : promiseForFrom Catalog.israel Catalog.abraham)
    (before : low < high)
    (afterwards : afterHigh < afterLow) :
    promiseForFrom Catalog.israel Catalog.abraham ∧ ¬ (low < high → afterLow ≤ afterHigh) := by
  grind

/-! Luk.1.36 Luk.1.56 Luk.1.57 Luk.1.58 | mary elizabeth | Does a stay of about three months determine whether Mary witnessed the birth?
Elizabeth is in her sixth month when mentioned. Mary stays about three months, then Luke narrates her return and Elizabeth’s delivery. The approximate durations alone cannot determine the order of departure and delivery. For this limited arithmetic test use an illustrative 89–91 day window and a birth on day 90. The narrative order is a separate observation. -/
theorem stay (visits : Talmud.Person → Talmud.Person → Prop)
    (stay : visits Catalog.mary Catalog.elizabeth) :
    visits Catalog.mary Catalog.elizabeth ∧ ∃ a b : Nat, 89 ≤ a ∧ a < 90 ∧ 90 < b ∧ b ≤ 91 := by
  exact ⟨stay,89,91,by decide,by decide,by decide,by decide⟩

/-! Luk.1.13 Luk.1.59 Luk.1.60 Luk.1.61 Luk.1.62 Luk.1.63 Luk.1.64 | elizabeth john zechariah | Do the parents agree with the proposed family name at circumcision?
The neighbours propose Zachary after the father. Elizabeth says John. Zachary writes the same name on a tablet. Both parents’ choices agree with the announcement before the birth. They agree with each other even though the father cannot yet speak. -/
theorem tablet (chooses : Talmud.Person → Talmud.Person)
    (said : chooses Catalog.elizabeth = Catalog.john)
    (written : chooses Catalog.zechariah = Catalog.john) :
    chooses Catalog.elizabeth = chooses Catalog.zechariah ∧ chooses Catalog.zechariah ≠ Catalog.zechariah := by
  rw [said,written]
  decide

/-! Luk.1.63 Luk.1.64 Luk.1.65 Luk.1.66 Luk.1.67 Luk.1.68 Luk.1.69 | john judea zechariah israel david | Does the question about the child’s future precede the naming?
The tablet and release of Zachary’s speech precede the spread of reports through the hill country of Judea. Hearers ask what the child will be. The father then blesses the God of Israel and describes salvation in the house of David. The news and the prophecy have different subjects. -/
theorem news (named heard asks : Talmud.Person → Nat)
    (region : Catalog.Entry → Nat)
    (blessesGodOf speaksOfHouse : Talmud.Person → Talmud.Person → Prop)
    (tablet : named Catalog.john < heard Catalog.john)
    (spread : heard Catalog.john ≤ region Catalog.judea ∧ region Catalog.judea ≤ asks Catalog.john)
    (song : blessesGodOf Catalog.zechariah Catalog.israel ∧ speaksOfHouse Catalog.zechariah Catalog.david) :
    named Catalog.john < asks Catalog.john ∧ blessesGodOf Catalog.zechariah Catalog.israel ∧ speaksOfHouse Catalog.zechariah Catalog.david := by
  grind

/-! Luk.1.69 Luk.1.70 Luk.1.71 Luk.1.72 Luk.1.73 Luk.1.74 Luk.1.75 | zechariah david abraham | What is the purpose of deliverance in the father’s account of the oath?
After recalling David’s house and the prophets, Zachary invokes the oath to Abraham. The stated end of deliverance from enemies is service without fear in holiness and justice. Distinguish the ability to serve from the exercise of that ability on a particular day. -/
theorem oath (invokes : Talmud.Person → Talmud.Person → Prop)
    (delivered free canServe : Prop)
    (prophecy : invokes Catalog.zechariah Catalog.david ∧ invokes Catalog.zechariah Catalog.abraham)
    (rescue : delivered → free)
    (purpose : free → canServe) :
    invokes Catalog.zechariah Catalog.david ∧ invokes Catalog.zechariah Catalog.abraham ∧ (¬ canServe → ¬ delivered) := by
  grind

/-! Luk.1.76 Luk.1.77 Luk.1.78 Luk.1.79 Luk.1.80 | john israel | What interval separates preparation of the way from the child’s public appearance?
The address to the child assigns him a future work of preparation and instruction in forgiveness. The closing report first describes growth and life in the desert up to the manifestation to Israel. Distinguishing the prediction from its fulfilment allows a period of preparation in the interval. -/
theorem child (names grows : Talmud.Person → Nat)
    (appears : Talmud.Person → Talmud.Person → Nat)
    (call : names Catalog.john < grows Catalog.john)
    (desert : grows Catalog.john < appears Catalog.john Catalog.israel) :
    ∃ t, names Catalog.john < t ∧ t < appears Catalog.john Catalog.israel := by
  exact ⟨_,call,desert⟩

end Bible.LukeVisits

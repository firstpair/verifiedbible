import Bible.Catalog

namespace Bible.ApocalypseHarvest

/-! Rev.14.1 Rev.14.2 Rev.14.3 | the-lamb jerusalem elders-throne | Whom does the report place on Sion and before whom is the song sung?
The Lamb stands on mount Sion with a numbered company. The song, likened in sound to many waters, is heard before the elders. Keeping place and audience apart avoids including the elders among the singers simply because they are present. -/
theorem sion (standsWith : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (before : Nat → Catalog.Entry → Prop)
    (company : Nat)
    (mount : standsWith Catalog.«the-lamb» Catalog.jerusalem company)
    (number : company = 144000)
    (song : before company Catalog.«elders-throne») :
    standsWith Catalog.«the-lamb» Catalog.jerusalem 144000 ∧ before 144000 Catalog.«elders-throne» ∧ Catalog.jerusalem ≠ Catalog.«elders-throne» := by
  subst company
  exact ⟨mount,song,by decide⟩

/-! Rev.14.3 Rev.14.4 Rev.14.5 | the-lamb | Does following the Lamb suffice to show that a person can sing the new song?
The song is restricted to those purchased from the earth. The company follows the Lamb and is described as free of lies. From these statements a singer belongs among the followers. The reverse would need a premise that every follower belongs to the singing company. -/
theorem song (canSing bought noLie : Nat → Prop)
    (follows : Nat → Catalog.Entry → Prop)
    (only : ∀ x, canSing x → bought x)
    (report : ∀ x, bought x → follows x Catalog.«the-lamb» ∧ noLie x) :
    ∀ x, canSing x → follows x Catalog.«the-lamb» ∧ noLie x := by
  exact fun x h => report x (only x h)

/-! Rev.14.6 Rev.14.7 Rev.14.8 Rev.10.6 | babylon | What two water terms are included in the first proclamation before the fall of Babylon is announced?
The first angel calls for worship of the creator of heaven, earth, sea and springs. The next angel names Babylon. The earlier oath expressly includes the sea. Springs are what the call adds to that list. This checks the wording of the first announcement independently of the fate of the city. -/
theorem worship :
    let named := ["heaven","earth","sea","springs"]
  "sea" ∈ named ∧ "springs" ∈ named ∧ "springs" ∉ ["heaven","earth","sea"] ∧ (named.filter (fun t => t == "sea" || t == "springs")) = ["sea","springs"] := by
  decide

/-! Rev.14.8 Rev.18.2 | babylon | Do two utterances of fallen require two cities or two falls?
The proclamation repeats its predicate about Babylon. The later announcement also names Babylon. Reading the repetition as a conjunction over the same subject reduces it to a single proposition. The repetition alone gives no count of distinct events. -/
theorem repetition (fallen : Catalog.Entry → Prop) :
    fallen Catalog.babylon ∧ fallen Catalog.babylon ↔ fallen Catalog.babylon := by
  exact ⟨And.left,fun h => ⟨h,h⟩⟩

/-! Rev.14.9 Rev.14.10 Rev.14.11 Rev.14.12 Rev.14.13 | jesus | Can one person simultaneously have both descriptions of rest under the same reading of the term?
The warning denies rest to the group it describes. The next blessing promises rest from labours to those dying in the Lord. If the time and the rest meant in the two statements are the same, the two classes cannot overlap. This premise about meaning is needed. -/
theorem rest (warned diedInLord rest : Nat → Prop)
    (faith : Nat → Talmud.Person → Prop)
    (warning : ∀ p, warned p → ¬ rest p)
    (promise : ∀ p, diedInLord p → rest p) :
    ¬ ∃ p, faith p Catalog.jesus ∧ diedInLord p ∧ warned p := by
  rintro ⟨p,_,d,w⟩
  exact warning p w (promise p d)

/-! Rev.14.14 Rev.14.15 Rev.14.16 Rev.14.17 Rev.14.18 Rev.14.19 |  | How do the commands to use the two sickles differ?
A messenger from the temple calls to the figure on the cloud about the ripe harvest. A messenger from the altar calls to an angel with another sickle about the grapes. The commands resemble each other but do not assign the same crop to both reapers. -/
theorem sickles :
    let instructions := [("temple","cloud","harvest"),("altar","angel","grapes")]
  (instructions.map Prod.fst).Nodup ∧ (instructions.map (fun p => (p.2.1,p.2.2))) = [("cloud","harvest"),("angel","grapes")] := by
  decide

/-! Rev.14.19 Rev.14.20 Rev.21.16 |  | How does the distance from the press compare with the measured length of the city?
Use the common printed unit of furlongs. The passage gives 1,600 for the reach of the flow and 12,000 for the city measure. Fifteen of the first length equal twice the second. This compares lengths without trying to derive a volume from the mention of bridles. -/
theorem furlongs (flow measure : Nat)
    (press : flow = 1600)
    (city : measure = 12000) :
    15 * flow = 2 * measure ∧ 7 * flow < measure ∧ measure < 8 * flow := by
  omega

/-! Rev.15.1 Rev.15.2 Rev.4.6 |  | What distinguishes the appearance of the sea beneath the victors from the earlier comparison with crystal?
The first scene describes a glassy sea like crystal. The later one has glass mingled with fire and places the victors there with harps. Comparing the two sets of descriptions isolates glass as common to both and fire as specific to the later list. -/
theorem glass :
    let first := ["glass","crystal"]
  let later := ["glass","fire"]
  later.filter first.contains = ["glass"] ∧ later.filter (fun x => !first.contains x) = ["fire"] := by
  decide

/-! Rev.15.2 Rev.15.3 Rev.15.4 Exo.15.1 | moses the-lamb | What connects the two named canticles to the victors at the sea of glass?
Exodus names Moses among the singers after the crossing. The later song is associated both with Moses and with the Lamb. The distinction between a person named in the earlier account and the group singing here allows a single company to be linked to both descriptions. -/
theorem moses (singer : Talmud.Person → Prop)
    (victorious : Nat → Prop)
    (ofPerson : Nat → Talmud.Person → Prop)
    (ofTitle : Nat → Catalog.Entry → Prop)
    (crossing : singer Catalog.moses)
    (here : ∃ p, victorious p ∧ ofPerson p Catalog.moses ∧ ofTitle p Catalog.«the-lamb») :
    ∃ p, victorious p ∧ ofTitle p Catalog.«the-lamb» ∧ ∃ q, singer q ∧ ofPerson p q := by
  obtain ⟨p,v,m,l⟩ := here
  exact ⟨p,v,l,Catalog.moses,crossing,m⟩

/-! Rev.15.5 Rev.15.6 Rev.15.7 Rev.15.8 |  | Does opening the temple imply an immediate ability to enter?
The angels come out and receive the vials. The temple fills with smoke and entry is impossible until their work is finished. Even with the temple open, six completed plagues do not meet the condition of all seven. -/
theorem access (opened enter : Prop)
    (done : Nat)
    (stillOpen : opened)
    (limit : enter → 7 ≤ done)
    (progress : done = 6) : opened ∧ ¬ enter := by
  exact ⟨stillOpen,fun h => by have := limit h; omega⟩

end Bible.ApocalypseHarvest

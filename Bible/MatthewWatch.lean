import Bible.Catalog

namespace Bible.MatthewWatch

/-! Mat.24.1 Mat.24.2 Mat.24.3 Mat.24.4 Mat.24.5 | jesus olives-mount | What becomes of the request for a date at the Mount of Olives?
Jesus leaves the temple and predicts the destruction of its stones. On Olivet the disciples ask when and what sign to expect. The first response warns of people coming in his name. The existence of such a claimant supplies no reliable date if even one claim misleads. -/
theorem questions (asked : Talmud.Person → Catalog.Entry → Prop)
    (claims : Nat → Talmud.Person → Prop)
    (reliable : Nat → Prop)
    (question : asked Catalog.jesus Catalog.«olives-mount»)
    (warning : ∃ i, claims i Catalog.jesus ∧ ¬ reliable i) :
    asked Catalog.jesus Catalog.«olives-mount» ∧ ¬ ∀ i, claims i Catalog.jesus → reliable i := by
  grind

/-! Mat.24.6 Mat.24.7 Mat.24.8 |  | What prevents the report of a war from being a sufficient marker of the end?
The warning includes wars, rumours of wars, conflicts between kingdoms, pestilences, famines and earthquakes. They belong to the beginnings of sorrows. A report at a time when the end has still to come defeats an inference to its present arrival. -/
theorem beginnings (reports beginnings : Nat → Prop)
    (finish t : Nat)
    (news : reports t ∧ beginnings t)
    (later : t < finish) : beginnings t ∧ ¬ ∀ d, reports d → finish ≤ d := by
  exact ⟨news.2,fun rule => Nat.not_le_of_lt later (rule _ news.1)⟩

/-! Mat.24.9 Mat.24.10 Mat.24.11 Mat.24.12 Mat.24.13 Mat.24.14 |  | How do the personal and worldwide conditions differ?
Affliction, betrayal, false prophecy and cooling love confront the hearers. Perseverance is followed by a promise about the person. Worldwide testimony is mentioned in the ordering of events. Earlier testimony and an individual’s endurance can both follow from the stated assumptions without making that person the whole audience. -/
theorem endurance (perseveres saved : Nat → Prop)
    (witness finish : Nat)
    (promise : ∀ p, perseveres p → saved p)
    (sequence : witness < finish) : ∀ p, perseveres p → saved p ∧ ¬ finish ≤ witness := by
  grind

/-! Mat.24.15 Mat.24.16 Mat.24.17 Mat.24.18 Mat.24.19 Mat.24.20 | daniel judea | What do the instructions for the rooftop and the field have in common?
The sign is identified by reference to Daniel. Those in Judea are told to flee to the mountains. Neither coming down for goods nor returning for a coat fits the instruction. Concern for mothers and the prayer about winter and sabbath indicate the difficulty of departure. -/
theorem leave (sign : Talmud.Person → Prop)
    (flight : Catalog.Entry → Prop)
    (goods coat : Prop)
    (seen : sign Catalog.daniel)
    (leave : sign Catalog.daniel → flight Catalog.judea)
    (roof : flight Catalog.judea → ¬ goods)
    (field : flight Catalog.judea → ¬ coat) : flight Catalog.judea ∧ ¬ (goods ∨ coat) := by
  grind

/-! Mat.24.21 Mat.24.22 |  | Does the conditional about the duration of distress by itself guarantee survival?
In the description of unparalleled distress the unshortened case would leave no survivor. The passage also announces shortening for the elect. The conditional makes shortening necessary for survival. To turn that into a guarantee of survival would require the converse. -/
theorem shortening (shortened survives : Prop)
    (loss : ¬ shortened → ¬ survives) :
    (survives → shortened) ∧ ∃ s r : Prop, (¬ s → ¬ r) ∧ s ∧ ¬ r := by
  exact ⟨fun h => Classical.byContradiction (fun n => loss n h),True,False,fun _ => id,trivial,id⟩

/-! Mat.24.23 Mat.24.24 Mat.24.25 Mat.24.26 Mat.24.27 Mat.24.28 | jesus | How does the lightning comparison test claims of a hidden location?
The warning against false Christs and prophets extends to signs, desert reports and secret chambers. The coming is compared with lightning visible across the sky. A claim requiring the event to be visible only inside a private place cannot meet that comparison. -/
theorem lightning (claims : Talmud.Person → Prop)
    (visible secret : Prop)
    (reported : claims Catalog.jesus)
    (lightning : visible)
    (limited : secret → ¬ visible) : claims Catalog.jesus ∧ ¬ secret := by
  grind

/-! Mat.24.29 Mat.24.30 Mat.24.31 |  | Where does gathering from the four winds stand in the sequence?
After the distress the sun and moon are darkened, stars fall and the heavens are shaken. Then comes the sign, and the angels are sent with the trumpet to gather the elect. The four directions share a place after the sign regardless of their order relative to one another. -/
theorem trumpet (distress dark sign send : Nat)
    (gather : Fin 4 → Nat)
    (sequence : distress < dark ∧ dark < sign ∧ sign ≤ send)
    (angels : ∀ i, send ≤ gather i) : ∀ i, dark < gather i ∧ distress < gather i := by
  grind

/-! Mat.24.32 Mat.24.33 Mat.24.34 Mat.24.35 Mat.24.36 |  | Can nearness be recognized without knowing an exact day?
The tender branch and leaves signal approaching summer. The comparison speaks of nearness, a generation and words that will endure, then reserves knowledge of the day and hour to the Father. Even a narrow interval of possible days permits two different dates. -/
theorem fig (today : Nat) : ∃ a b, today < a ∧ a < b ∧ b ≤ today + 2 := by
  exact ⟨today + 1,today + 2,by omega,by omega,by omega⟩

/-! Mat.24.37 Mat.24.38 Mat.24.39 | noah | What separates Noah’s entry from the moment of public recognition?
Eating, drinking and marriages continue before the flood. Noah enters the ark and the others remain unaware until the waters come. Under that timing, entry can precede general awareness without requiring any estimate of the interval. The comparison concerns lack of foreknowledge. -/
theorem ark (enters : Talmud.Person → Nat)
    (flood aware : Nat)
    (before : enters Catalog.noah < flood)
    (untilFlood : flood ≤ aware) : enters Catalog.noah < aware ∧ ¬ aware < flood := by
  omega

/-! Mat.24.40 Mat.24.41 Mat.24.42 Mat.24.43 Mat.24.44 |  | Do the activities in the field and at the mill predict the outcome for either pair?
One is taken and one left at each site. Assigning outcomes from occupation alone cannot reproduce even one divided pair. The following warning about the unknown hour and the example of the householder concern readiness without advance notice. -/
theorem pairs :
    let workers := [("field",true),("field",false),("mill",true),("mill",false)]
  (workers.filter Prod.snd).map Prod.fst = ["field","mill"] ∧
  (workers.filter (fun p => !p.2)).map Prod.fst = ["field","mill"] ∧
  ¬ ∃ fate : String → Bool, ∀ pair ∈ workers, fate pair.1 = pair.2 := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨f,h⟩
  have a := h ("field",true) (by decide)
  have b := h ("field",false) (by decide)
  exact Bool.noConfusion (a.symm.trans b)

/-! Mat.24.45 Mat.24.46 Mat.24.47 Mat.24.48 Mat.24.49 Mat.24.50 Mat.24.51 |  | What does the returning master observe in the two cases?
The faithful steward gives food in season and receives greater responsibility. The other supposes the master will delay, mistreats the servants and meets an unexpected judgement. If these outcomes are exclusive, the favourable and adverse descriptions cannot be applied together to the same case. -/
theorem servants (faithful abusive promoted separated : Prop)
    (first : faithful → promoted)
    (second : abusive → separated)
    (exclusive : ¬ (promoted ∧ separated)) : ¬ (faithful ∧ abusive) := by
  grind

/-! Mat.25.1 Mat.25.2 Mat.25.3 Mat.25.4 Mat.25.5 Mat.25.6 Mat.25.7 |  | How many of those who sleep are prepared when the midnight cry comes?
Ten go out with lamps. Five take oil in their vessels and five do not. All sleep during the delay and all rise at the cry. Sleeping therefore distinguishes neither group. The prepared sleepers are exactly half of all the sleepers. -/
theorem sleep (wise foolish sleepers withOil : Nat)
    (split : wise + foolish = 10 ∧ wise = foolish)
    (allSleep : sleepers = wise + foolish)
    (extraOil : withOil = wise) : withOil = 5 ∧ sleepers = 2 * withOil ∧ withOil < sleepers := by
  omega

/-! Mat.25.8 Mat.25.9 Mat.25.10 Mat.25.11 Mat.25.12 Mat.25.13 |  | Why is the timing of the purchase decisive in the story about the lamps?
The unprepared group requests oil, is directed to buy and leaves. The bridegroom comes while they are away. The prepared group enters, the door closes and only later do the others return. Even a successful purchase after the call cannot alter this missed entry under that order. -/
theorem midnight (leave arrival enter close returnTime : Nat)
    (whileAway : leave < arrival ∧ arrival < returnTime)
    (wedding : arrival ≤ enter ∧ enter < close)
    (later : close < returnTime) :
    leave < enter ∧ ¬ returnTime ≤ enter ∧ ¬ returnTime ≤ close := by
  omega

/-! Mat.25.14 Mat.25.15 Mat.25.16 Mat.25.17 Mat.25.18 Mat.25.19 |  | How much is held when the three servants come to give an account?
The initial distribution is five, two and one. Trading adds five and two while hiding the third share adds nothing. The sum held at the reckoning is fifteen, of which seven are gains. The two larger holdings have doubled, and the smallest has stayed fixed. -/
theorem talents :
    let given := [5,2,1]
  let gains := [5,2,0]
  let held := given.zipWith (· + ·) gains
  given.sum = 8 ∧ gains.sum = 7 ∧ held = [10,4,1] ∧ held.sum = 15 ∧
  held.take 2 = (given.take 2).map (2 * ·) ∧ held.getLast? = given.getLast? := by
  decide

/-! Mat.25.20 Mat.25.21 Mat.25.22 Mat.25.23 |  | Do the two commendations require equal absolute gains?
The first servant presents five more and the second two more. The master addresses both as good and faithful and invites each into his joy. Equal commendation is compatible with unequal gains even when both exactly match the original share. -/
theorem praise (praise : Nat → String)
    (first : praise 5 = "good and faithful")
    (second : praise 2 = "good and faithful") : ¬ ∀ x y, praise x = praise y → x = y := by
  intro rule
  exact (by decide : (5 : Nat) ≠ 2) (rule 5 2 (first.trans second.symm))

/-! Mat.25.24 Mat.25.25 Mat.25.26 Mat.25.27 Mat.25.28 Mat.25.29 Mat.25.30 |  | Does transferring the hidden talent add another gain to the total?
The third servant returns only what he buried. The master mentions interest he could have received, then transfers the one talent to the holder of ten. The resulting eleven, four and zero still total fifteen. Hypothetical interest does not enter the reckoning. -/
theorem transfer :
    let before := [10,4,1]
  let after := [10+1,4,0]
  after.sum = before.sum ∧ after.head? = some 11 ∧ after.getLast? = some 0 ∧ before.sum = 15 := by
  decide

/-! Mat.25.31 Mat.25.32 Mat.25.33 Mat.25.34 Mat.25.41 Mat.25.46 |  | Which side corresponds to each outcome at the separation of the nations?
The king separates the assembled nations like sheep and goats. The right receives the invitation and life, the left departure and punishment. In the two-row correspondence each animal image, side and outcome occurs exactly once. -/
theorem sides :
    let groups := [("sheep","right","life"),("goats","left","punishment")]
  (groups.map Prod.fst).Nodup ∧ (groups.map (fun g => g.2.1)).Nodup ∧
  (groups.map (fun g => g.2.2)).Nodup ∧ (groups.find? (fun g => g.2.1 == "right")).map Prod.fst = some "sheep" := by
  decide

/-! Mat.25.35 Mat.25.36 Mat.25.37 Mat.25.38 Mat.25.39 Mat.25.40 Mat.25.42 Mat.25.43 Mat.25.44 Mat.25.45 |  | Where does thirst occur in the two descriptions and the two questions?
Both lists begin with hunger and thirst. They continue with the stranger, nakedness, sickness and prison. The just spread their question over three verses and the others put theirs in one. The second need remains thirst in each case. The answer in each scene identifies the least with the king as recipient. -/
theorem thirst :
    let needs := ["hunger","thirst","stranger","nakedness","sickness","prison"]
  let verses := [[35,35,35,36,36,36],[37,37,38,38,39,39],[42,42,43,43,43,43],[44,44,44,44,44,44]]
  let accounts := verses.map (needs.zip ·)
  accounts.map List.length = [6,6,6,6] ∧ accounts.map (fun a => a[1]?) =
   [some ("thirst",35),some ("thirst",37),some ("thirst",42),some ("thirst",44)] ∧
  verses.map (fun vs => vs.eraseDups.length) = [2,3,2,1] := by
  decide

/-! Mat.25.40 Mat.25.45 Mat.25.46 |  | How do the two answers connect service to the least and service to the king?
For the same opportunity, giving to one of the least is counted as giving to the king. The negative answer counts the corresponding omission as an omission toward him. Together the two clauses yield equivalence at the level of that act. The different final outcomes are reported separately. -/
theorem recipient (least king : Prop)
    (positive : least → king)
    (negative : ¬ least → ¬ king) : least ↔ king := by
  grind

end Bible.MatthewWatch

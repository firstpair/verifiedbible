import Bible.Catalog

/-! Keep Judith’s report to Holofernes, her instructions on her
return and the subsequent narrative as separate readings. -/
namespace Bible.Variants.JudithReturn
open Catalog

-- ru.Jdt.11.9 | Achior survives in Bethulia to repeat what he said to Holofernes.
theorem witness (Statement : Type)
    (before : Talmud.Person → Talmud.Person → Statement)
    (repeated : Talmud.Person → Catalog.Entry → Statement)
    (heard : Talmud.Person → Statement → Prop)
    (report : repeated «achior-judith» bethulia = before «achior-judith» holofernes)
    (listener : heard «judith-douay» (repeated «achior-judith» bethulia)) :
    heard «judith-douay» (before «achior-judith» holofernes) := by
  rwa [report] at listener

-- ru.Jdt.11.19 | The proposed route passes through Judah on the way to Jerusalem.
theorem proposal (territory : Talmud.Person → Catalog.Entry)
    (proposes : Talmud.Person → Talmud.Person → List Catalog.Entry → Prop)
    (speech : proposes «judith-douay» holofernes [territory judah,jerusalem]) :
    ∃ route, proposes «judith-douay» holofernes route ∧ route.getLast? = some jerusalem :=
  ⟨_,speech,rfl⟩

-- ru.Jdt.12.6 | Judith sends a request to Holofernes for permission to go out to pray.
theorem leave (asks : Talmud.Person → Talmud.Person → Prop → Prop)
    (mayLeaveToPray : Talmud.Person → Prop)
    (request : asks «judith-douay» holofernes (mayLeaveToPray «judith-douay»)) :
    ∃ p q, p ≠ q ∧ asks p q (mayLeaveToPray p) :=
  ⟨«judith-douay»,holofernes,by decide,request⟩

-- ru.Jdt.12.7 | Holofernes orders the guards to allow Judith out. She goes to the spring by night.
theorem spring (permits : Talmud.Person → Talmud.Person → Prop)
    (campDays : Talmud.Person → Nat)
    (washesAtNight : Talmud.Person → Catalog.Entry → Prop)
    (order : permits holofernes «judith-douay»)
    (stay : campDays «judith-douay» = 3)
    (valley : washesAtNight «judith-douay» bethulia) :
    ∃ p, permits holofernes p ∧ campDays p < 4 ∧ washesAtNight p bethulia :=
  ⟨«judith-douay»,order,by rw [stay]; decide,valley⟩

-- ru.Jdt.12.13 | The invitation comes through the servant of Holofernes and refers to the Assyrian king’s household.
theorem invitation (sends : Talmud.Person → Talmud.Person → Prop)
    (invites : Talmud.Person → Talmud.Person → Prop)
    (king : Catalog.Entry → Talmud.Person) (court : Talmud.Person → Prop)
    (mission : sends holofernes «vagao-judith»)
    (message : invites «vagao-judith» «judith-douay»)
    (reign : king assyria = «nabuchodonosor-judith») (reference : court «nabuchodonosor-judith») :
    ∃ p, sends holofernes p ∧ invites p «judith-douay» ∧ court (king assyria) :=
  ⟨«vagao-judith»,mission,message,by rwa [reign]⟩

-- ru.Jdt.13.7 | Judith asks the God of Israel for strength on that day.
theorem request (praysFor : Talmud.Person → Talmud.Person → Nat → Prop)
    (today : Nat) (prayer : praysFor «judith-douay» israel today) :
    ∃ day, day < today+1 ∧ praysFor «judith-douay» israel day :=
  ⟨today,Nat.lt_succ_self _,prayer⟩

-- ru.Jdt.13.10 | Both women take the route through the ravine to the gates of Bethulia.
theorem returnTrip (maid : Talmud.Person)
    (throughRavine : Talmud.Person → Prop)
    (atGate : Talmud.Person → Catalog.Entry → Prop)
    (different : maid ≠ «judith-douay»)
    (route : ∀ p ∈ [«judith-douay»,maid], throughRavine p ∧ atGate p bethulia) :
    ∃ p q, p ≠ q ∧ throughRavine p ∧ throughRavine q ∧ atGate p bethulia ∧ atGate q bethulia := by
  have a := route «judith-douay» (by simp)
  have b := route maid (by simp)
  exact ⟨maid,«judith-douay»,different,b.1,a.1,b.2,a.2⟩

-- ru.Jdt.14.2 | The instruction is to feign a descent against the Assyrian guard while staying on the height.
theorem feint (appears descends : Catalog.Entry → Prop)
    (orders : appears assyria ∧ ¬ descends assyria) :
    ¬ (∀ army, appears army → descends army) :=
  fun universal => orders.2 (universal assyria orders.1)

-- ru.Jdt.14.3 | The plan predicts flight when the Assyrian officers fail to find Holofernes.
theorem alarm (finds : Catalog.Entry → Talmud.Person → Prop)
    (fears flees : Catalog.Entry → Prop)
    (missing : ¬ finds assyria holofernes → fears assyria)
    (flight : fears assyria → flees assyria) :
    ¬ finds assyria holofernes → flees assyria :=
  fun absent => flight (missing absent)

-- ru.Jdt.14.4 | The call to pursue reaches the inhabitants throughout Israel.
theorem pursuit (livesIn : Talmud.Person → Talmud.Person → Prop)
    (called : Talmud.Person → Prop) (order : ∀ p, livesIn p israel → called p) :
    ¬ ∃ p, livesIn p israel ∧ ¬ called p := by
  rintro ⟨p,h,no⟩
  exact no (order p h)

-- ru.Jdt.14.5 ru.Jdt.14.6 | Achior of Ammon is summoned from the house of Ozias.
theorem summons (origin : Talmud.Person → Catalog.Entry)
    (fromHouse : Talmud.Person → Talmud.Person)
    (called : Talmud.Person → Prop)
    (people : origin «achior-judith» = ammon)
    (house : fromHouse «achior-judith» = «ozias-bethulia»)
    (order : called «achior-judith») :
    ∃ p, origin p = ammon ∧ called p ∧ fromHouse p = «ozias-bethulia» ∧
      fromHouse p ≠ p := by
  exact ⟨«achior-judith»,people,order,house,by rw [house]; decide⟩

-- ru.Jdt.14.7 | Achior’s blessing extends to every settlement of Judah.
theorem blessing (Town : Type) (belongs : Town → Talmud.Person → Prop)
    (blessed : Talmud.Person → Town → Prop)
    (speech : ∀ t, belongs t judah → blessed «judith-douay» t) :
    ¬ ∃ t, belongs t judah ∧ ¬ blessed «judith-douay» t := by
  rintro ⟨t,h,no⟩
  exact no (speech t h)

-- ru.Jdt.15.5 | Reinforcements come from Jerusalem, Gilead and Galilee. The pursuit passes Damascus.
theorem pursuitLimit (cameFrom beyond : Catalog.Entry → Prop)
    (fromCity : cameFrom jerusalem)
    (fromRegions : cameFrom gilead ∧ cameFrom galilee) (endPoint : beyond damascus) :
    beyond damascus ∧ ∀ place ∈ [jerusalem,gilead,galilee], place ≠ damascus ∧ cameFrom place := by
  refine ⟨endPoint,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide,fromCity⟩
  · exact ⟨by decide,fromRegions.1⟩
  · exact ⟨by decide,fromRegions.2⟩

-- ru.Jdt.15.14 | Judith leads the song that Israel takes up.
theorem response (Song : Type) (begins answers : Talmud.Person → Song → Prop)
    (song : Song) (lead : begins «judith-douay» song) (chorus : answers israel song) :
    ∃ s, begins «judith-douay» s ∧ answers israel s :=
  ⟨song,lead,chorus⟩

-- ru.Jdt.16.23 ru.Jdt.16.24 | Judith is buried in her husband’s cave, and Israel mourns for a week.
theorem endOfLife (Cave : Type) (tomb : Talmud.Person → Cave)
    (age mourns : Talmud.Person → Nat)
    (years : age «judith-douay» = 105)
    (burial : tomb «judith-douay» = tomb «manasses-judith»)
    (days : mourns israel = 7) :
    (∃ c, tomb «judith-douay» = c ∧ tomb «manasses-judith» = c) ∧
      100 < age «judith-douay» ∧ mourns israel = 7 :=
  ⟨⟨_,burial,rfl⟩,by omega,days⟩

end Bible.Variants.JudithReturn

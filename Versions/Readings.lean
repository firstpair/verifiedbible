import Register.Index
import Versions.Missing

/-!
Readings of the Synodal passages which have no separate Douay
counterpart in the concordance. Premises describe the narrative, the
speaker's instruction or the report. Conclusions follow from those
premises. A report or a threat need not imply its fulfilment.
-/
namespace Bible.Versions.Readings
open Catalog

-- ru Gen.49.32 | The cave and the field have the same sellers.
theorem purchase (seller : String → Talmud.Person)
    (field : seller "field" = heth) (cave : seller "cave" = heth) :
    seller "field" = seller "cave" ∧ ∀ x ∈ ["field","cave"], seller x = heth := by
  refine ⟨field.trans cave.symm, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact field
  · exact cave

-- ru Jos.24.34 | The priest who follows Eleazar is his son.
theorem succession (successor father : Talmud.Person → Talmud.Person)
    (carriesArk : Talmud.Person → Prop)
    (ark : carriesArk israel) (priest : successor eleazar = phinehas)
    (kin : father phinehas = eleazar) :
    carriesArk israel ∧ father (successor eleazar) = eleazar ∧
      successor (father phinehas) = phinehas := by
  rw [priest, kin]
  exact ⟨ark, rfl, priest⟩

-- ru Jos.24.35 | Two members who go to different towns need not share a destination.
theorem homeward (member : Talmud.Person → Talmud.Person → Prop)
    (home destination : Talmud.Person → Catalog.Entry)
    (returning : ∀ p, member p israel → destination p = home p)
    {a b : Talmud.Person} (ha : member a israel) (hb : member b israel) :
    destination a = destination b ↔ home a = home b := by
  rw [returning a ha, returning b hb]

-- ru Jos.24.36 | The king of Moab rules Israel for eighteen years.
theorem eighteen (king : Catalog.Entry → Talmud.Person)
    (serves : Talmud.Person → Catalog.Entry → Prop)
    (years : Talmud.Person → Talmud.Person → Nat)
    (worship : serves israel «ashtaroth-h6252g»)
    (moabite : king moab = «eglon-h5700h»)
    (duration : years «eglon-h5700h» israel = 18) :
    (∃ people, serves people «ashtaroth-h6252g» ∧ years (king moab) people = 18) ∧
      17 < years (king moab) israel := by
  rw [moabite]
  exact ⟨⟨israel, worship, duration⟩, by rw [duration]; decide⟩

-- ru Tob.4.1 | The remembered deposit is at Rages in Media.
theorem deposit (keeps : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (silver : keeps «gabelus-tob» «tobias-elder» «rages-media»)
    (city : region «rages-media» = media) :
    ∃ place, region place = media ∧ keeps «gabelus-tob» «tobias-elder» place :=
  ⟨«rages-media», city, silver⟩

-- ru Tob.4.6 | The counsel about honest conduct applies to each undertaking.
theorem honest (truthful succeeds : String → Prop)
    (promise : ∀ act, truthful act → succeeds act) (acts : List String) :
    (∀ act ∈ acts, truthful act) → ∀ act ∈ acts, succeeds act :=
  fun all act mem => promise act (all act mem)

-- ru Tob.5.8 | Permission to go comes with a condition on delay.
theorem depart (go delay : Prop) (instruction : go ∧ ¬ delay) :
    (go ∨ delay) ∧ ¬ (go → delay) :=
  ⟨Or.inl instruction.1, fun wait => instruction.2 (wait instruction.1)⟩

-- ru Tob.12.4 | The elder assents to the proposed share.
theorem assent (proposed due total : Nat)
    (half : proposed + proposed = total) (assent : due = proposed) :
    total - due = proposed ∧ due ≤ total := by
  omega

-- ru Tob.14.15 | News of Nineveh reaches the traveller before his death.
theorem news (hears rejoices : Catalog.Entry → Nat) (death : Nat)
    (report : hears nineveh ≤ rejoices nineveh)
    (alive : rejoices nineveh < death) :
    ∃ city, hears city < death ∧ rejoices city < death :=
  ⟨nineveh, Nat.lt_of_le_of_lt report alive, alive⟩

-- ru Jdt.1.14 | Occupation of the fortifications does not preserve the streets.
theorem ecbatanaFalls (occupied intact : Catalog.Entry → Prop)
    (forts : occupied ecbatana) (streets : ¬ intact ecbatana) :
    ¬ ∀ city, occupied city → intact city :=
  fun h => streets (h _ forts)

-- ru Jdt.1.15 | Capture and death fall on one day.
theorem sameDay (captured wounded died : Talmud.Person → Nat)
    (first : captured «arphaxad-judith» ≤ wounded «arphaxad-judith»)
    (last : wounded «arphaxad-judith» ≤ died «arphaxad-judith»)
    (day : died «arphaxad-judith» = captured «arphaxad-judith») :
    wounded «arphaxad-judith» = captured «arphaxad-judith» := by
  omega

-- ru Jdt.1.16 | A hundred and twenty days of rest at Nineveh.
theorem feast (days : Catalog.Entry → Nat) (rest : days nineveh = 120) :
    days nineveh / 7 = 17 ∧ days nineveh % 7 = 1 := by
  rw [rest]
  decide

-- ru Jdt.2.7 | The demand names both earth and water.
theorem earthAndWater (prepared : String → Prop)
    (demand : ∀ item ∈ ["earth","water"], prepared item) :
    prepared "water" ∧ ¬ (prepared "earth" ∧ ¬ prepared "water") := by
  have water := demand "water" (by decide)
  exact ⟨water, fun h => h.2 water⟩

-- ru Jdt.2.8 | The predicted blockage leaves too little room for the river.
theorem overflow (capacity flow blocked : Nat)
    (fits : flow ≤ capacity) (obstruction : capacity - flow < blocked)
    (blocked_le : blocked ≤ capacity) :
    capacity - blocked < flow ∧ 0 < blocked := by
  omega

-- ru Jdt.2.9 | Scattering all the captives rules out an exception.
theorem scattered (captive sentAway : Talmud.Person → Prop)
    (threat : ∀ p, captive p → sentAway p) :
    ¬ ∃ p, captive p ∧ ¬ sentAway p := by
  rintro ⟨p,h,h'⟩
  exact h' (threat p h)

-- ru Jdt.2.12 | The speaker commits himself to every undertaking he announces.
theorem pledge (said pledged : String → Prop)
    (oath : ∀ x, said x → pledged x) {x : String} (without : ¬ pledged x) :
    ¬ said x := fun h => without (oath x h)

-- ru Jdt.2.13 | Completion after the deadline cannot satisfy both orders.
theorem noDelay (commands : List String) (done : String → Nat) (limit : Nat)
    (prompt : ∀ x ∈ commands, done x ≤ limit) :
    ¬ ∃ x ∈ commands, limit < done x := by
  rintro ⟨x,h,late⟩
  exact Nat.not_lt.mpr (prompt x h) late

-- ru Jdt.4.3 | The returning community consecrates vessels, altar and house.
theorem restored (returned : Talmud.Person → Prop)
    (cleansed : Talmud.Person → String → Prop)
    (home : returned judah)
    (holy : ∀ x ∈ ["vessels","altar","house"], cleansed judah x) :
    ∃ p, returned p ∧ cleansed p "altar" ∧ cleansed p "house" ∧ cleansed p "vessels" :=
  ⟨judah, home, holy _ (by decide), holy _ (by decide), holy _ (by decide)⟩

-- ru Jdt.6.5 | The threat to Achior lasts until revenge on the people from Egypt.
theorem achiorBanned (serves : Talmud.Person → Catalog.Entry)
    (meeting : Talmud.Person → Nat) (revenge : Catalog.Entry → Nat)
    (hire : serves «achior-judith» = ammon)
    (ban : revenge egypt ≤ meeting «achior-judith») :
    ∃ man, serves man = ammon ∧ ¬ meeting man < revenge egypt :=
  ⟨«achior-judith», hire, Nat.not_lt.mpr ban⟩


-- ru Jdt.7.6 | The mounted force appears before the Israelites at Bethulia.
theorem mounted (muster : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (day : Nat) (next : muster holofernes israel bethulia = day + 1) :
    day < muster holofernes israel bethulia ∧
      ¬ ∃ d, day < d ∧ d < muster holofernes israel bethulia := by
  rw [next]
  omega

-- ru Jdt.7.9 | The petition asks for a hearing to avoid losses.
theorem hearing (heard avoidsLoss : Prop)
    (purpose : heard → avoidsLoss) (loss : ¬ avoidsLoss) :
    ¬ heard := fun h => loss (purpose h)

-- ru Jdt.7.14 | In the proposed siege the families fall before a sword reaches them.
theorem beforeSword (falls struck : String → Nat)
    (calculation : ∀ group ∈ ["people","wives","children"], falls group < struck group) :
    ¬ ∀ group, struck group ≤ falls group := by
  intro simultaneous
  exact (Nat.not_le.mpr (calculation "children" (by decide))) (simultaneous _)

-- ru Jdt.7.15 | Resistance and the absence of a peaceful welcome are separate grounds.
theorem retaliation (revolted welcomed retaliates : Prop)
    (threat : revolted ∧ ¬ welcomed → retaliates) (rebellion : revolted) :
    ¬ retaliates → ¬ ¬ welcomed :=
  fun peace refused => peace (threat ⟨rebellion, refused⟩)

-- ru Jdt.7.18 | Two forces occupy the heights while the rest cover the plain.
theorem deployment
    (descendants : Talmud.Person → Catalog.Entry)
    (heights : Catalog.Entry → Catalog.Entry → Prop)
    (plain : Catalog.Entry → Prop)
    (edomites : heights (descendants esau) dothan)
    (allies : heights ammon dothan)
    (main : plain assyria) :
    (∃ place, heights (descendants esau) place ∧ heights ammon place) ∧ plain assyria :=
  ⟨⟨dothan, edomites, allies⟩, main⟩

-- ru Jdt.7.19 | The encircled people cry out without an escape route.
theorem noExit (cries : Talmud.Person → Prop) (exit : Talmud.Person → String → Prop)
    (appeal : cries israel) (closed : ∀ gate, ¬ exit israel gate) :
    ¬ ∀ p, cries p → ∃ gate, exit p gate := by
  intro h
  obtain ⟨g, route⟩ := h israel appeal
  exact closed g route

-- ru Jdt.7.22 | Thirst brings people down both in the streets and at the gates.
theorem exhausted (falls : String → String → Prop)
    (street : falls "thirst" "street") (gate : falls "thirst" "gate") :
    ∃ a b, a ≠ b ∧ falls "thirst" a ∧ falls "thirst" b :=
  ⟨"street","gate", by decide, street, gate⟩

-- ru Jdt.7.32 | Dismissal divides the town between the guard and the homes.
theorem sentHome (post : String → String)
    (watch : post "guard" = "walls") (women : post "women" = "homes")
    (children : post "children" = "homes") :
    post "women" = post "children" ∧ post "guard" ≠ post "children" := by
  rw [watch, women, children]
  decide

-- ru Jdt.8.14 | Judith argues from the inability to read another human heart.
theorem limits (knowsHeart knowsDivineMind : Prop)
    (stronger : knowsDivineMind → knowsHeart) (hiddenHeart : ¬ knowsHeart) :
    ¬ knowsDivineMind ∧ ¬ knowsHeart :=
  ⟨fun claim => hiddenHeart (stronger claim), hiddenHeart⟩

-- ru Jdt.8.21 | On Judith’s warning, the fall of the town puts all Judah at stake.
theorem fall (captured : Prop) (falls plundered : Talmud.Person → Prop)
    (warning : captured → falls judah ∧ plundered judah) :
    ¬ plundered judah ∨ ¬ falls judah → ¬ captured := by
  intro safe h
  exact safe.elim (fun a => a (warning h).2) (fun a => a (warning h).1)

-- ru Jdt.8.22 | The warning associates captivity with loss of land and reproach.
theorem reproach (captivity desolation disgrace : Prop)
    (inheritance : captivity → desolation) (shame : captivity → disgrace) :
    captivity → desolation ∧ disgrace := fun h => ⟨inheritance h, shame h⟩

-- ru Jdt.8.23 | Servitude cannot count as the honour the speaker seeks.
theorem servitude (enslaved honoured disgraced : Prop)
    (reckoned : enslaved → disgraced) (incompatible : disgraced → ¬ honoured) :
    honoured → ¬ enslaved := fun h s => incompatible (reckoned s) h

-- ru Jdt.8.29 | The elder says Judith’s reputation predates the present counsel.
theorem reputation (known : Talmud.Person → Nat → Prop)
    (first now : Nat) (earlier : first < now)
    (wisdom : known «judith-douay» first) :
    ¬ ∀ d, known «judith-douay» d → now ≤ d :=
  fun h => (Nat.not_le.mpr earlier) (h _ wisdom)

-- ru Jdt.8.30 | The oath taken under pressure still binds the elders.
theorem binding (thirst pressure oath mayBreak : Prop)
    (distress : thirst → pressure) (sworn : pressure → oath)
    (kept : oath → ¬ mayBreak) :
    thirst → oath ∧ ¬ mayBreak := by
  intro h
  have bound := sworn (distress h)
  exact ⟨bound, kept bound⟩

-- ru Jdt.9.3 | In the prayer both masters and servants are struck.
theorem stations (struck : String → Prop)
    (masters : struck "masters") (servants : struck "servants") :
    struck "masters" ∧ ¬ ∀ x, struck x → x = "masters" :=
  ⟨masters, fun only => (by decide : "servants" ≠ "masters") (only _ servants)⟩

-- ru Jdt.10.9 | An order to open the gate answers Judith’s request.
theorem gate (asks : Talmud.Person → String → Prop) (ordered : String → Prop)
    (request : asks «judith-douay» "open the gate")
    (answer : ordered "open the gate") :
    ∃ instruction, asks «judith-douay» instruction ∧ ordered instruction :=
  ⟨"open the gate", request, answer⟩

-- ru Jdt.10.20 | The attendants bring Judith into their commander’s tent.
theorem tent (commander : String → Talmud.Person)
    (escort : String → Talmud.Person → Talmud.Person → Prop)
    (service : commander "attendants" = holofernes)
    (entry : escort "attendants" «judith-douay» holofernes) :
    ∃ company, escort company «judith-douay» (commander company) := by
  exact ⟨"attendants", by rw [service]; exact entry⟩

-- ru Jdt.10.22 | The lamps precede the commander after the announcement.
theorem lamps (report lamps entrance : Nat)
    (alert : report ≤ lamps) (ahead : lamps < entrance) :
    report < entrance ∧ ¬ entrance ≤ lamps :=
  ⟨Nat.lt_of_le_of_lt alert ahead, Nat.not_le.mpr ahead⟩

-- ru Jdt.11.4 | The promised treatment of Judith is compared with the king’s servants.
theorem promise (treatedAs : Talmud.Person → Talmud.Person → Prop)
    (safe : Talmud.Person → Prop)
    (assurance : treatedAs «judith-douay» «nabuchodonosor-judith»)
    (rule : ∀ p, treatedAs p «nabuchodonosor-judith» → safe p) :
    ∃ p, treatedAs p «nabuchodonosor-judith» ∧ safe p :=
  ⟨«judith-douay», assurance, rule _ assurance⟩

-- ru Jdt.11.14 | A request to Jerusalem does not establish that leave has been granted.
theorem permission :
    ∃ requested granted : Catalog.Entry → Prop,
      requested jerusalem ∧ ¬ granted jerusalem ∧ ∀ city, granted city → requested city :=
  ⟨(· = jerusalem), fun _ => False, rfl, id, fun _ h => h.elim⟩

-- ru Jdt.14.8 | The account includes events on either boundary day.
theorem report (departure today : Nat) (order : departure ≤ today)
    (told : Talmud.Person → Nat → Prop)
    (account : ∀ d, departure ≤ d → d ≤ today → told «judith-douay» d) :
    told «judith-douay» departure ∧ told «judith-douay» today :=
  ⟨account _ (Nat.le_refl _) order, account _ order (Nat.le_refl _)⟩

-- ru Jdt.14.9 | The city hears the joyful response after the account ends.
theorem acclamation (finished shouted heard : Nat)
    (response : finished ≤ shouted) (sound : shouted ≤ heard) :
    ¬ heard < finished := Nat.not_lt.mpr (Nat.le_trans response sound)

-- ru Psa.151.1 | The shepherd and the challenger in the heading are distinct.
theorem shepherd (tendsFlock : Talmud.Person → Prop)
    (opponent : Talmud.Person → Talmud.Person) (youth : tendsFlock david)
    (contest : opponent david = goliath) :
    ∃ p, tendsFlock p ∧ opponent p ≠ p :=
  ⟨david, youth, by rw [contest]; decide⟩

-- ru Psa.151.2 | Making an instrument and tuning the psaltery share one musician.
theorem musician (makes tunes : Talmud.Person → String → Prop)
    (hands : makes david "instrument") (fingers : tunes david "psaltery") :
    ∃ p, makes p "instrument" ∧ tunes p "psaltery" :=
  ⟨david, hands, fingers⟩

-- ru Psa.151.3 | The singer says he was heard without a human intermediary.
theorem heard (heardDirectly : Talmud.Person → Prop)
    (mediator : Talmud.Person → Talmud.Person → Prop)
    (heard : heardDirectly david) (alone : ¬ ∃ p, mediator p david) :
    ¬ ∀ singer, heardDirectly singer → ∃ p, mediator p singer :=
  fun h => alone (h _ heard)

-- ru Psa.151.4 | The messenger takes the singer from the flock for anointing.
theorem called (taken anointed : Talmud.Person → Nat) (messenger : Nat)
    (sent : messenger ≤ taken david) (oil : taken david ≤ anointed david) :
    ¬ anointed david < messenger :=
  Nat.not_lt.mpr (Nat.le_trans sent oil)

-- ru Psa.151.5 | The brothers’ impressive stature does not guarantee selection.
theorem brothers (impressive chosen : Talmud.Person → Prop)
    (brother : Talmud.Person) (stature : impressive brother) (passed : ¬ chosen brother) :
    ¬ ∀ person, impressive person → chosen person :=
  fun rule => passed (rule _ stature)

-- ru Psa.151.6 | The foreigner curses the one who comes to meet him.
theorem challenge (faces curses : Talmud.Person → Talmud.Person → Prop)
    (encounter : faces david goliath) (insult : curses goliath david) :
    ∃ a b, a ≠ b ∧ faces a b ∧ curses b a :=
  ⟨david, goliath, by decide, encounter, insult⟩

-- ru Psa.151.7 | David takes his opponent’s sword and removes Israel’s reproach.
theorem sword (blade : Talmud.Person → String)
    (weapon : String) (removes : Talmud.Person → Talmud.Person → Prop)
    (taken : weapon = blade goliath) (rescue : removes david israel) :
    ∃ opponent, opponent ≠ david ∧ blade opponent = weapon ∧ removes david israel :=
  ⟨goliath, by decide, taken.symm, rescue⟩

-- ru Pro.13.14 | The crooked son and the prudent servant cannot be the same example.
theorem twoExamples (good : Talmud.Person → Prop)
    (son servant : Talmud.Person)
    (crooked : ¬ good son) (prudent : good servant) :
    son ≠ servant := by
  rintro rfl
  exact crooked prudent

-- ru Sir.3.19 | High rank alone need not disclose a secret.
theorem humility (humble taught : Talmud.Person → Prop)
    (revealed : ∀ person, humble person → taught person) :
    (∀ p, ¬ taught p → ¬ humble p) ∧
      ∃ high low learns : Bool → Prop,
        (∀ p, low p → learns p) ∧ (∃ p, low p) ∧ ¬ ∀ p, high p → learns p := by
  refine ⟨fun p h hp => h (revealed p hp),
    (· = true), (· = false), (· = false), fun _ h => h, ⟨false, rfl⟩, ?_⟩
  intro all
  exact Bool.noConfusion (all true rfl)

-- ru Bar.6.1 | Jeremiah’s letter addresses captives being led to Babylon.
theorem letter (sender : String → Talmud.Person) (destination : String → Catalog.Entry)
    (message : String) (prophet : sender message = jeremiah)
    (exile : destination message = babylon) :
    ∃ text, sender text = jeremiah ∧ destination text = babylon :=
  ⟨message, prophet, exile⟩

end Bible.Versions.Readings

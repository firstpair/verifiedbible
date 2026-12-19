import Bible.Catalog

namespace Bible.JeremiahCall

/-! Jer.1.1 Jer.1.2 Jer.1.3 | jeremiah hilkiah-h2518m anathoth benjamin judah amon josiah jehoiakim zedekiah jerusalem | Which of the two genealogies dates the words of the priest of Anathoth?
Jeremias belongs to a priestly household in Benjamin. The title also gives Amon, Josias and Joakim, with the last year of Sedecias and the captivity of Jerusalem as the endpoint. Changing the terminal date leaves both the attribution and the beginning in Josias’s thirteenth year intact. -/
theorem title (lastYear month : Nat) :
    let speaker := (Catalog.jeremiah, Catalog.«hilkiah-h2518m», Catalog.anathoth, Catalog.benjamin)
  let reigns := (Catalog.judah, Catalog.amon, Catalog.josiah, 13, Catalog.jehoiakim)
  let header := fun y m : Nat => (speaker, reigns, Catalog.zedekiah, y, Catalog.jerusalem, m)
  (header lastYear month).1 = (header 11 5).1 ∧ (header lastYear month).2.1 = (header 11 5).2.1 := by
  exact ⟨rfl,rfl⟩

/-! Jer.1.4 Jer.1.5 Jer.1.6 Jer.1.7 Jer.1.8 |  | Does the call require the speaker to have been able to speak at his appointment?
The speaker objects that he is a child. The commission precedes birth, and the obligation concerns what he is later sent to say. Under those two temporal bounds competence acquired after birth cannot be a condition already satisfied when appointed. -/
theorem youth (appointed born speaks : Nat)
    (before : appointed < born)
    (development : born ≤ speaks) : ¬ speaks ≤ appointed := by
  omega

/-! Jer.1.7 Jer.1.8 Jer.1.9 Jer.1.10 |  | What limits the scope of the promise about the words in the prophet’s mouth?
He must speak all he is commanded, with verbs of pulling down and building up among the charges. Universal obedience supplies both parts without making every possible utterance a command. -/
theorem mouth (commanded spoken : Nat → Prop)
    (pull build : Nat)
    (obeys : ∀ n, commanded n → spoken n)
    (pair : commanded pull ∧ commanded build) : spoken pull ∧ spoken build := by
  grind

/-! Jer.1.11 Jer.1.12 Jer.1.13 Jer.1.14 | jeremiah | What would be lost by recording only the repeated question about what Jeremias sees?
First the watching rod, then the boiling vessel from the north. The replies belong to different occasions even though the same prophet is questioned. A transcript keyed by speaker alone cannot be a single-valued record of both visions. -/
theorem signs (saw : Talmud.Person → Nat → Prop)
    (rod pot : Nat)
    (distinct : rod ≠ pot)
    (first : saw Catalog.jeremiah rod)
    (second : saw Catalog.jeremiah pot) : ¬ (∀ p x y, saw p x → saw p y → x = y) := by
  grind

/-! Jer.1.13 Jer.1.14 Jer.1.15 Jer.1.16 | judah jerusalem | Does the threat end at the gates of Jerusalem?
The second vision leads to a summons of northern kingdoms. Their seats face the gates, the walls and the cities of Juda in the judgment on the work of human hands. Another city of Juda suffices to disprove confinement to Jerusalem. -/
theorem north (townOf : Talmud.Person → Catalog.Entry → Prop)
    (faces : Catalog.Entry → Prop)
    (allCities : ∀ c, townOf Catalog.judah c → faces c) :
     (∃ c, townOf Catalog.judah c ∧ c ≠ Catalog.jerusalem) → ¬ (∀ c, faces c → c = Catalog.jerusalem) := by
  grind

/-! Jer.1.17 Jer.1.18 Jer.1.19 | judah jeremiah | What distinguishes the promise of deliverance from a promise of quiet?
The charge to speak anticipates opposition from the kings of Juda down to the people. The fortified city, iron pillar and walls describe a resistance that can be tested without being overcome. -/
theorem pillar (fight prevail : Talmud.Person → Talmud.Person → Prop)
    (opposition : fight Catalog.judah Catalog.jeremiah)
    (defence : ¬ prevail Catalog.judah Catalog.jeremiah) : ∃ x y, fight x y ∧ ¬ prevail x y := by
  grind

/-! Jer.2.1 Jer.2.2 Jer.2.3 Jer.2.4 | jerusalem israel | How does the address to Jerusalem widen to the families of Jacob?
The recollection of the journey through unsown land precedes the designation of Israel as first fruits. The warning places liability on whoever devours that portion, even when the announcement is made to just one city. -/
theorem firstFruits (hears : Catalog.Entry → Prop)
    (devours : Talmud.Person → Nat → Prop)
    (guilty : Nat → Prop)
    (city : hears Catalog.jerusalem)
    (sanction : ∀ x, devours Catalog.israel x → guilty x) :
    hears Catalog.jerusalem ∧ ∀ x, ¬ guilty x → ¬ devours Catalog.israel x := by
  grind

/-! Jer.2.5 Jer.2.6 Jer.2.7 Jer.2.8 Jer.2.9 | egypt | Can the journey from Egypt and possession of the law guarantee fidelity?
The fathers pass through drought to a fruitful land and then defile it. Among those called to account even the handlers of the law fail to know the giver. The two failures refute two distinct sufficient conditions. -/
theorem inheritance (fromLand : Catalog.Entry → Prop)
    (faithful handles knows : Prop)
    (journey : fromLand Catalog.egypt)
    (defiled : ¬ faithful)
    (priests : handles ∧ ¬ knows) :
    ¬ (fromLand Catalog.egypt → faithful) ∧ ¬ (handles → knows) := by
  grind

/-! Jer.2.10 Jer.2.11 Jer.2.12 Jer.2.13 | cyprus kedar | How could the search in the islands of Cethim and in Cedar falsify a generalization about the exchange?
Observers are sent west and east to ask whether other nations make such an exchange. One negative report suffices to defeat a claim of uniform exchange. Even two negative reports concern only the surveyed cases. -/
theorem comparison (exchange : String → Prop)
    (reports : ¬ exchange Catalog.cyprus.slug ∨ ¬ exchange Catalog.kedar.slug) :
    ¬ (∀ key, exchange key) := by
  grind

/-! Jer.2.12 Jer.2.13 |  | Why can digging another broken cistern fail to replace the fountain?
The two wrongs are leaving the living source and hewing receptacles that hold no water. If each addition drains by the amount supplied, a succession of additions never increases the retained stock. -/
theorem leak (stock poured : Nat → Nat)
    (leak : ∀ n, stock (n+1) + poured n = stock n + poured n) : ∀ n, stock n = stock 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.add_right_cancel (leak n)).trans ih

/-! Jer.2.14 Jer.2.15 Jer.2.16 Jer.2.17 | memphis israel tahpanhes | Can the raids prove that Israel was born a slave?
The question about birth precedes the ruined towns and attack from Memphis and Taphnes. A model with an alternative cause, forsaking the guide, allows the raids and defeats the inference to birth status. -/
theorem prey :
    ∃ attacks : Catalog.Entry → Talmud.Person → Prop, ∃ leftGuide bornSlave : Talmud.Person → Prop, attacks Catalog.memphis Catalog.israel ∧ attacks Catalog.tahpanhes Catalog.israel ∧ leftGuide Catalog.israel ∧ ¬ bornSlave Catalog.israel := by
  exact ⟨fun _ _ => True,fun _ => True,fun _ => False,trivial,trivial,trivial,id⟩

/-! Jer.2.18 Jer.2.19 Jer.2.36 Jer.2.37 | egypt assyria nile euphrates | Which two routes fail the test of a dependable refuge?
The Douay questions speak of troubled water and the river. The directory supplies Nile and Euphrates as geographic readings. Disappointment with both Egypt and Assyria rules out a successful choice within that pair of itineraries. -/
theorem twoRoads (prosper : Catalog.Entry → Prop)
    (disgrace : ¬ prosper Catalog.egypt ∧ ¬ prosper Catalog.assyria) :
    ∀ r ∈ [(Catalog.egypt,Catalog.nile),(Catalog.assyria,Catalog.euphrates)], ¬ prosper r.1 := by
  simp [disgrace.1,disgrace.2]

/-! Jer.2.20 Jer.2.21 Jer.2.22 Jer.2.23 |  | Does an increased quantity of washing establish the claim to be clean?
The chosen vine has changed, and the denial of pollution is tested against the way taken after Baalim. A stain remaining visible at every quantity of washing rules out even a threshold after which all traces disappear. -/
theorem nitre (visible : Nat → Prop)
    (marked : ∀ n, visible n) : ¬ ∃ threshold, ∀ n, threshold ≤ n → ¬ visible n := by
  exact fun ⟨n,h⟩ => h n (Nat.le_refl n) (marked n)

/-! Jer.2.24 Jer.2.25 |  | Which obstacle does the answer about strangers leave in force?
The wild ass pursues its desire. The warning concerns both the bare foot and the thirsty throat, while the reply announces a settled pursuit. If even one exposure persists along that course, the pair of precautions cannot both be met. -/
theorem thirst (pursues bare thirsty : Prop)
    (course : pursues → bare ∨ thirsty) : pursues → ¬ (¬ bare ∧ ¬ thirsty) := by
  grind

/-! Jer.2.26 Jer.2.27 Jer.2.28 Jer.2.29 Jer.2.30 | judah israel | Can matching the number of cities with the number of gods secure rescue for a single city?
The shame of Israel reaches rulers, priests and prophets. Juda has as many gods as cities and is challenged to summon them to deliver. Even a one-to-one pairing can coexist with an empty rescue relation. -/
theorem cities (cities : Talmud.Person → Nat) :
    ∃ saves : Fin (cities Catalog.judah) → Talmud.Person → Prop, ¬ ∃ i, saves i Catalog.israel := by
  exact ⟨fun _ _ => False,fun ⟨_,h⟩ => h⟩

/-! Jer.2.31 Jer.2.32 | israel | What does the comparison with a bride require one to separate?
The question to Israel compares habitual forgetfulness of a benefactor with unlikely forgetfulness of an ornament. If the former occurs on arbitrarily late days, daily attention to the latter supplies no bound on those lapses. -/
theorem ornament (forgets : Talmud.Person → Nat → Prop)
    (keeps : Nat → Prop)
    (adornment : ∀ n, keeps n)
    (lapses : ∀ d, ∃ n, d ≤ n ∧ forgets Catalog.israel n) :
    ∀ d, ∃ n, d ≤ n ∧ keeps n ∧ forgets Catalog.israel n := by
  intro d
  obtain ⟨n,le,h⟩ := lapses d
  exact ⟨n,le,adornment n,h⟩

/-! Jer.2.33 Jer.2.34 Jer.2.35 |  | How is the declaration of innocence itself brought to trial?
The public evidence of innocent blood conflicts with the speaker’s claim. The closing line makes the denial a ground for judgment. Denial and judgment can therefore coincide even when the claim is false. -/
theorem skirts (blood innocent denies tried : Prop)
    (test : blood → ¬ innocent)
    (plea : denies → tried) : blood ∧ denies → tried ∧ ¬ innocent := by
  grind

/-! Jer.3.1 Jer.3.2 Jer.3.3 Jer.3.4 Jer.3.5 | arabia | Do the withheld showers by themselves produce a change of conduct?
After the question of return the roadside image evokes a desert ambush. The directory follows the geographic reading Arabia where the Douay describes a robber. The absence of late rain and of shame can stand together despite an appeal to the Father. -/
theorem roads (image : Catalog.Entry → Prop)
    (lateRain blush calls : Prop)
    (scene : image Catalog.arabia ∧ ¬ lateRain)
    (charge : ¬ blush ∧ calls) : image Catalog.arabia ∧ ¬ ((¬ lateRain ∧ calls) → blush) := by
  grind

/-! Jer.3.6 Jer.3.7 Jer.3.8 Jer.3.9 Jer.3.10 Jer.3.11 | josiah israel judah | How can the comparison favour rebellious Israel without acquitting it?
The account set in Josias’s reign says that Juda saw the dismissal of her sister yet returned only in pretence. Comparative justification does not require the preferred sister to be innocent. -/
theorem sisters (sees better : Talmud.Person → Talmud.Person → Prop)
    (chargedDuring : Talmud.Person → Talmud.Person → Prop)
    (reign : chargedDuring Catalog.josiah Catalog.israel)
    (witness : sees Catalog.judah Catalog.israel)
    (comparison : better Catalog.israel Catalog.judah) :
    ∃ x y, sees y x ∧ better x y ∧ chargedDuring Catalog.josiah x := by
  grind

/-! Jer.3.12 Jer.3.13 Jer.3.14 Jer.3.15 | israel jerusalem | What would a headcount by city and kindred risk counting twice?
Israel hears the northern call to acknowledge wrong and return to Sion, with one from a city and two from a kindred. If the city’s representative is one of the pair, listing both descriptions gives three positions and two distinct people. -/
theorem returnees (brought : Talmud.Person → Catalog.Entry → Nat → Prop)
    (x y : Nat)
    (apart : x ≠ y)
    (chosen : brought Catalog.israel Catalog.jerusalem x ∧ brought Catalog.israel Catalog.jerusalem y) :
    [x,x,y].length = 3 ∧ (∀ z ∈ [x,x,y], brought Catalog.israel Catalog.jerusalem z) ∧ x ≠ y ∧ ∀ z, z ∈ [x,x,y] ↔ z = x ∨ z = y := by
  simp [apart, chosen.1, chosen.2]

/-! Jer.3.16 Jer.3.17 Jer.3.18 | judah israel jerusalem | Is remembering the ark a prerequisite of the future gathering?
At the time Jerusalem is called the throne, mention of the ark has ceased. The joint return from the north provides a witness against requiring remembrance of the ark for every reunion. -/
theorem throne (unite : Talmud.Person → Talmud.Person → Nat → Prop)
    (throne : Catalog.Entry → Nat → Prop)
    (remember : Nat → Prop)
    (t : Nat)
    (future : unite Catalog.judah Catalog.israel t ∧ throne Catalog.jerusalem t ∧ ¬ remember t) :
    ¬ ∀ n, throne Catalog.jerusalem n → unite Catalog.judah Catalog.israel n → remember n := by
  grind

/-! Jer.3.19 Jer.3.20 Jer.3.21 Jer.3.22 | israel gentile | What difference does the negative in the promise of following make?
The inheritance among the nations, the address to the Father and continued following are prospective. Israel’s earlier betrayal and the summons to be healed admit an earlier interruption. Requiring a single date for betrayal and unbroken following would erase this distinction. -/
theorem father (gift : Catalog.Entry → Nat)
    (ceases : Talmud.Person → Nat → Prop)
    (thenDay : Nat)
    (betrayal : ceases Catalog.israel thenDay)
    (promise : ∀ n, gift Catalog.gentile ≤ n → ¬ ceases Catalog.israel n) :
    thenDay < gift Catalog.gentile := by
  grind

/-! Jer.3.22 Jer.3.23 Jer.3.24 Jer.3.25 | israel | Which claims can the confession hold together?
The speakers answer the invitation, disown the hills as a source of rescue, affirm the salvation of Israel and acknowledge disobedience across generations. Present confession and remembered loss do not exclude hope. -/
theorem hills (trustsHills hopes confesses : Talmud.Person → Prop)
    (answer : ¬ trustsHills Catalog.israel ∧ hopes Catalog.israel)
    (shame : confesses Catalog.israel) : ¬ ∀ x, confesses x → (hopes x → trustsHills x) := by
  grind

/-! Jer.4.1 Jer.4.2 Jer.4.3 Jer.4.4 | israel jerusalem gentile | Which condition for stability accompanies the demand to break up fallow ground?
The address to Israel connects removal of stumbling blocks with stability. Juda and Jerusalem receive the figure of clearing ground and the demand for a change of heart. The praise among the nations can be recorded without treating it as proof that the clearing has occurred. -/
theorem soil (clears stable : Talmud.Person → Prop)
    (praises warned : Catalog.Entry → Prop)
    (pledge : clears Catalog.israel → stable Catalog.israel)
    (calls : warned Catalog.jerusalem ∧ praises Catalog.gentile) :
    ¬ stable Catalog.israel → warned Catalog.jerusalem ∧ praises Catalog.gentile ∧ ¬ clears Catalog.israel := by
  grind

/-! Jer.4.3 Jer.4.4 Jer.4.5 Jer.4.6 Jer.4.7 Jer.4.8 | judah jerusalem gentile | How do the standard and trumpet bear on delay?
The men of Juda and Jerusalem are to sound the alarm and gather at once in fortified towns. The robber of nations is already on the move. If mustering has to finish by arrival, waiting longer than the remaining interval defeats the order. -/
theorem alarm (cry : Talmud.Person → Nat)
    (gather : Catalog.Entry → Nat)
    (raid : Catalog.Entry → Nat)
    (delay : Nat)
    (time : cry Catalog.judah + delay ≤ gather Catalog.jerusalem)
    (urgent : delay > raid Catalog.gentile - cry Catalog.judah) :
    raid Catalog.gentile < gather Catalog.jerusalem := by
  omega

/-! Jer.4.9 Jer.4.10 Jer.4.11 Jer.4.12 Jer.4.13 | jerusalem | Why does the wind fail as a reassuring image of winnowing?
Once the announced peace of Jerusalem is tested by the sword, the wind is expressly excluded from the work of cleansing. The chariot tempest supplies a destructive instance of a wind reaching the city. -/
theorem wind (wind cleans storm : Catalog.Entry → Prop)
    (warning : wind Catalog.jerusalem ∧ ¬ cleans Catalog.jerusalem)
    (chariots : storm Catalog.jerusalem) : ¬ ∀ x, wind x ∧ storm x → cleans x := by
  grind

/-! Jer.4.14 Jer.4.15 Jer.4.16 Jer.4.17 Jer.4.18 | dan judah ephraim-mount jerusalem | Which places are sources of the alarm and which are threatened?
The command to wash the heart is addressed to Jerusalem. A voice at Dan and a warning from Mount Ephraim precede the cry against the towns of Juda. If news from either point reaches the city, receiving both warnings needs no identity of their sources. -/
theorem relay (sends : Catalog.Entry → Talmud.Person → Prop)
    (heard : Catalog.Entry → Catalog.Entry → Prop)
    (reports : sends Catalog.dan Catalog.judah ∧ sends Catalog.«ephraim-mount» Catalog.judah)
    (relay : ∀ s, sends s Catalog.judah → heard Catalog.jerusalem s) :
    heard Catalog.jerusalem Catalog.dan ∧ heard Catalog.jerusalem Catalog.«ephraim-mount» := by
  grind

/-! Jer.4.19 Jer.4.20 Jer.4.21 Jer.4.22 |  | How can the trumpet sound among people who are called foolish?
The speaker cannot keep silent for the alarm. The diagnosis distinguishes skill in doing evil from knowledge of how to do good. Even exact recognition of an alarm need not bridge that gap. -/
theorem skill (hears expert knows : Prop)
    (trumpet : hears)
    (diagnosis : expert ∧ ¬ knows) : ¬ (hears ∧ expert → knows) := by
  grind

/-! Jer.4.23 Jer.4.24 Jer.4.25 Jer.4.26 Jer.4.27 Jer.4.28 |  | Is the disappearance of every observed inhabitant equivalent to utter destruction?
Four looks take in darkened heavens, shaking hills, vanished birds and abandoned cities. The reservation about complete destruction allows an unseen survivor. A two-point model distinguishes the observed scene from the whole domain. -/
theorem empty : ∃ seen alive : Bool → Prop, (∃ x, seen x) ∧ (∀ x, seen x → ¬ alive x) ∧ ∃ x, alive x := by
  refine ⟨fun x => x = true,fun x => x = false,⟨true,rfl⟩,?_,⟨false,rfl⟩⟩
  grind

/-! Jer.4.29 Jer.4.30 Jer.4.31 | jerusalem | What remains dangerous after the city has put on scarlet and gold?
After the flight from the archers the daughter of Sion adorns herself in vain. If the former lovers seek her life, an increase in adornment alone offers no reason to expect safety. -/
theorem scarlet (pursued : Catalog.Entry → Prop)
    (safe : Catalog.Entry → Nat → Prop)
    (danger : pursued Catalog.jerusalem)
    (vain : ∀ x n, pursued x → ¬ safe x n) : ¬ ∃ n, safe Catalog.jerusalem n := by
  grind

/-! Jer.5.1 Jer.5.2 Jer.5.3 | jerusalem | Would two different people each meeting half the test secure the city’s pardon?
The street search in Jerusalem asks for one person who both executes judgment and seeks faith. A division of the two properties between different people leaves the promise true even when there is no pardon. -/
theorem oneWitness (mercy : Catalog.Entry → Prop)
    (withheld : ¬ mercy Catalog.jerusalem) :
    ∃ just faithful : Bool → Prop, (∃ x, just x) ∧ (∃ x, faithful x) ∧ ((∃ x, just x ∧ faithful x) → mercy Catalog.jerusalem) ∧ ¬ mercy Catalog.jerusalem := by
  refine ⟨fun x => x = true,fun x => x = false,⟨true,rfl⟩,⟨false,rfl⟩,?_,withheld⟩
  grind

/-! Jer.5.4 Jer.5.5 Jer.5.6 Jer.5.7 Jer.5.8 Jer.5.9 |  | What happens to the explanation that the poor have broken the yoke through ignorance?
The speaker tests it among the great, who know the way and have also broken the bonds. The ensuing charge against the people includes betrayal even after being fed. One knowledgeable offender defeats the universal explanation. -/
theorem rank (knows broke : Nat → Prop)
    (great : Nat)
    (test : knows great ∧ broke great) : ¬ ∀ i, broke i → ¬ knows i := by
  grind

/-! Jer.5.10 Jer.5.11 Jer.5.12 Jer.5.13 Jer.5.14 | israel judah | Can dismissing the prophets as wind count as evidence against the warning?
The houses of Israel and Juda deny the threatened calamity. The reply compares a word to fire and the people to wood. In the stated reversal the denial itself occasions the word that was dismissed. -/
theorem denial (denies burns : Talmud.Person → Prop)
    (charge : denies Catalog.israel ∧ denies Catalog.judah)
    (reply : ∀ x, denies x → burns x) :
    burns Catalog.israel ∧ burns Catalog.judah ∧ ¬ (∀ x, denies x → ¬ burns x) := by
  grind

/-! Jer.5.15 Jer.5.16 Jer.5.17 Jer.5.18 Jer.5.19 | israel | What survives the consumption of crops and the destruction of strong cities?
The distant people speaks an unfamiliar language. Despite the catalogue of losses, Israel’s coming service in a foreign land requires survivors. This gives a numerical lower bound independent of how many cities fell. -/
theorem foreign (left serving : Talmud.Person → Nat)
    (abroad : 0 < serving Catalog.israel)
    (partOf : serving Catalog.israel ≤ left Catalog.israel) : 1 ≤ left Catalog.israel := by
  omega

/-! Jer.5.20 Jer.5.21 Jer.5.22 Jer.5.23 | israel judah | Can the waves move vigorously and still obey the limit that the people defy?
The message addressed to Jacob and Juda contrasts a revolting heart with surging waves at the sand. A change of level between any two observations is compatible with staying on the permitted side of the boundary. -/
theorem breakers (rebels : Talmud.Person → Prop)
    (height : Nat → Nat)
    (limit a b : Nat)
    (shore : ∀ n, height n ≤ limit)
    (surge : height a < height b)
    (people : rebels Catalog.israel ∧ rebels Catalog.judah) :
    height a < limit ∧ rebels Catalog.israel ∧ rebels Catalog.judah ∧ ¬ ∃ t, limit < height t := by
  grind

/-! Jer.5.24 Jer.5.25 |  | Which interval includes both the early and late rain of a single harvest?
The speech the people omit would acknowledge rain in season and preservation of the yearly harvest. When the later rain precedes harvest the interval from the first rain splits into two parts without losing a day to truncated subtraction. -/
theorem harvest (early late harvest : Nat)
    (season : early ≤ late)
    (preserved : late ≤ harvest) : harvest - early = late - early + (harvest - late) := by
  omega

/-! Jer.5.26 Jer.5.27 Jer.5.28 Jer.5.29 Jer.5.30 Jer.5.31 |  | What check on prosperity do the net and the neglected cause supply?
Full houses follow deceit as a full net follows trapping. The failure to judge for the poor and the welcome given false prophecy prevent using prosperity and approval together as a test for justice. -/
theorem nets (prosper praised judgePoor just : Prop)
    (wealth : prosper ∧ praised)
    (failure : ¬ judgePoor)
    (obligation : just → judgePoor) : ¬ (prosper ∧ praised → just) := by
  grind

end Bible.JeremiahCall

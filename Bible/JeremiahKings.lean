import Bible.Catalog

namespace Bible.JeremiahKings

/-! Jer.21.1 Jer.21.2 Jer.21.3 Jer.20.1 | zedekiah jeremiah pashhur-h6583j malchiah zephaniah maaseiah pashhur-h6583i immer | Is the envoy named Phassur the officer who put Jeremias in the stocks?
The delegation from Sedecias to Jeremias pairs Phassur son of Melchias with Sophonias son of Maasias. The earlier official was the son of Emmur. Comparing the indexed pairs prevents a join on the shared spelling alone. -/
theorem delegation :
    let embassy := (Catalog.zedekiah, Catalog.jeremiah, [(Catalog.«pashhur-h6583j»,Catalog.malchiah),(Catalog.zephaniah,Catalog.maaseiah)])
  embassy.2.2.length = 2 ∧ (Catalog.«pashhur-h6583i»,Catalog.immer) ∉ embassy.2.2 ∧ Catalog.«pashhur-h6583j».slug ≠ Catalog.«pashhur-h6583i».slug := by
  decide

/-! Jer.21.2 Jer.21.3 Jer.21.4 Jer.21.5 Jer.21.6 Jer.21.7 | jeremiah israel chaldea judah zedekiah nebuchadnezzar babylon | Which outcome reverses the hope expressed in the king’s inquiry?
Jeremias is asked to seek the withdrawal of Nabuchodonosor. The answer in the name of Israel’s God puts the besieging Chaldeans inside the city and delivers Sedecias of Juda to Babylon’s king. Withdrawal excluding entry is incompatible with this answer. -/
theorem besieger (speaks : Talmud.Person → Talmud.Person → Prop)
    (enters departs : Catalog.Entry → Prop)
    (delivers : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (reply : speaks Catalog.jeremiah Catalog.israel)
    (reversal : enters Catalog.chaldea ∧ delivers Catalog.judah Catalog.zedekiah Catalog.nebuchadnezzar Catalog.babylon)
    (meaning : departs Catalog.chaldea → ¬ enters Catalog.chaldea) :
    speaks Catalog.jeremiah Catalog.israel ∧ ¬ departs Catalog.chaldea ∧ delivers Catalog.judah Catalog.zedekiah Catalog.nebuchadnezzar Catalog.babylon := by
  grind

/-! Jer.21.8 Jer.21.9 Jer.21.10 | chaldea babylon | Can taking the way of life still leave the city to burn?
Remaining leads to death while going out to the Chaldeans preserves the person’s life. Delivery of the city to Babylon has a different subject. Even universal departure can thus be compatible with the city’s destruction. -/
theorem ways (stays lives : Nat → Prop)
    (leaves : Nat → Catalog.Entry → Prop)
    (burnsBy : Catalog.Entry → Prop)
    (death : ∀ x, stays x → ¬ lives x)
    (life : ∀ x, leaves x Catalog.chaldea → lives x)
    (city : burnsBy Catalog.babylon) :
    burnsBy Catalog.babylon ∧ ∀ x, leaves x Catalog.chaldea → lives x ∧ ¬ stays x := by
  grind

/-! Jer.21.11 Jer.21.12 Jer.21.13 Jer.21.14 Jer.22.1 Jer.22.2 Jer.22.3 Jer.22.4 Jer.22.5 | judah david | What bears on the survival of the royal house besides the strength of its position?
The house of David in Juda must judge and rescue the oppressed. The next charge contrasts continued royal entry with a desolated house. A house spared desolation must have heard, and on effective obedience the throne remains in use. -/
theorem morning (obeys desolate : Talmud.Person → Prop)
    (enters : Talmud.Person → Talmud.Person → Prop)
    (oath : ¬ obeys Catalog.judah → desolate Catalog.judah)
    (promise : obeys Catalog.judah → enters Catalog.david Catalog.judah) :
    ¬ desolate Catalog.judah → obeys Catalog.judah ∧ enters Catalog.david Catalog.judah := by
  grind

/-! Jer.22.6 Jer.22.7 Jer.22.8 Jer.22.9 | judah gilead lebanon | Do the two forest comparisons protect the house from destruction?
Galaad and the heights of Libanus describe the house of the king of Juda. The cedars are nevertheless threatened with the axe. The explanation given to travellers refers to a forsaken covenant. The objects of comparison need not be the place destroyed. -/
theorem cedars (likeLand : Talmud.Person → Catalog.Entry → Prop)
    (ruin : Talmud.Person → Prop)
    (trees : likeLand Catalog.judah Catalog.gilead ∧ likeLand Catalog.judah Catalog.lebanon)
    (verdict : ruin Catalog.judah) :
    ¬ (∀ h, likeLand h Catalog.gilead ∧ likeLand h Catalog.lebanon → ¬ ruin h) := by
  grind

/-! Jer.22.10 Jer.22.11 Jer.22.12 Jer.22.24 Jer.22.25 Jer.22.26 Jer.22.27 | shallum-h7967j jehoiachin josiah judah jehoiakim | Why keep Sellum and Jechonias distinct when neither is to come back?
The direction of tears turns to the exile. Sellum is Josias’s son and successor in Juda. Jechonias is Joakim’s son. The shared prediction cannot serve as a unique identifier for the two father and son pairs. -/
theorem twoKings (returns : Talmud.Person → Prop)
    (first : ¬ returns Catalog.«shallum-h7967j»)
    (second : ¬ returns Catalog.jehoiachin) :
    let kings := [(Catalog.«shallum-h7967j»,Catalog.josiah,Catalog.judah),(Catalog.jehoiachin,Catalog.jehoiakim,Catalog.judah)]
  (∀ k ∈ kings, ¬ returns k.1) ∧ kings[0]? ≠ kings[1]? := by
  refine ⟨?_,by decide⟩
  simp [first,second]

/-! Jer.22.13 Jer.22.14 Jer.22.15 Jer.22.16 Jer.22.17 |  | What does adding another unpaid room do to the builder’s account?
The builder boasts of a spacious house lined with cedar. His father is praised for judging the poor. If a neighbour’s wage is owed for each room, increasing the count without paying increases the debt whenever the rate is positive. -/
theorem wages (rooms rate paid : Nat)
    (positive : 0 < rate)
    (balance : paid ≤ rooms * rate) :
    (rooms+1)*rate - paid = rooms*rate - paid + rate ∧ rooms*rate - paid < (rooms+1)*rate - paid := by
  rw [Nat.succ_mul]
  omega

/-! Jer.22.18 Jer.22.19 | jehoiakim josiah judah jerusalem | Does a king’s descent establish a royal funeral?
Joakim son of Josias reigns in Juda. The sentence denies the usual lament and places the body outside the gates of Jerusalem. His descent thus fails to ensure even burial within the city. -/
theorem burial (line : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (inside : Talmud.Person → Catalog.Entry → Prop)
    (title : line Catalog.jehoiakim Catalog.josiah Catalog.judah)
    (outside : ¬ inside Catalog.jehoiakim Catalog.jerusalem) :
    ¬ ∀ k, line k Catalog.josiah Catalog.judah → inside k Catalog.jerusalem := by
  grind

/-! Jer.22.20 Jer.22.21 Jer.22.22 Jer.22.23 | lebanon bashan nebo-mount | Can the list of places of crying be reconstructed from the first two English names alone?
Libanus and Basan are explicit. Where the English addresses passers-by, the alternate geographic reading is indexed under the mountain region of Abarim. Projecting either three-part itinerary to its first two entries erases this difference. -/
theorem lookouts (other : Catalog.Entry) :
    let route := fun third => [Catalog.lebanon,Catalog.bashan,third]
  (route Catalog.«nebo-mount»).take 2 = (route other).take 2 ∧ ((route Catalog.«nebo-mount»).drop 2 = (route other).drop 2 ↔ Catalog.«nebo-mount» = other) := by
  simp

/-! Jer.22.24 Jer.22.25 Jer.22.26 Jer.22.27 | jehoiachin jehoiakim judah nebuchadnezzar babylon chaldea | Would even the position of a signet secure Jechonias against removal?
The son of Joakim is addressed as king of Juda. Even the imagined ring can be removed. Delivery to Nabuchodonosor, Babylon’s king, and the Chaldeans follows. The conditional therefore excludes universal protection for a ring bearer in that position. -/
theorem signet (title : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (ring : Talmud.Person → Prop)
    (handed : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (king : title Catalog.jehoiachin Catalog.jehoiakim Catalog.judah)
    (sentence : ring Catalog.jehoiachin → handed Catalog.jehoiachin Catalog.nebuchadnezzar Catalog.babylon Catalog.chaldea) :
    ring Catalog.jehoiachin → ∃ k, title k Catalog.jehoiakim Catalog.judah ∧ ring k ∧ handed k Catalog.nebuchadnezzar Catalog.babylon Catalog.chaldea := by
  grind

/-! Jer.22.28 Jer.22.29 Jer.22.30 | jehoiachin david judah | Does the final dynastic restriction alone prove a genealogical absence of children?
The broken vessel question mentions Jechonias and his seed. The last sentence denies success on David’s throne ruling in Juda. A child without such a reign is consistent with that specific restriction. -/
theorem barren :
    ∃ child : Talmud.Person → Nat → Prop, ∃ reigns : Nat → Talmud.Person → Talmud.Person → Prop, (∃ c, child Catalog.jehoiachin c) ∧ ¬ (∃ c, child Catalog.jehoiachin c ∧ reigns c Catalog.david Catalog.judah) := by
  exact ⟨fun _ c => c = 0,fun _ _ _ => False,⟨0,rfl⟩,fun ⟨_,_,h⟩ => h⟩

/-! Jer.23.1 Jer.23.2 Jer.23.3 Jer.23.4 | israel | What does the promise that none be missing count from?
After the charge to Israel’s shepherds, the remnant is gathered and entrusted to others. Multiplication and preservation concern the gathered flock. If it grows by a given increase with no further loss, its new size is bounded below by the gathered number. -/
theorem flock (remnant : Talmud.Person → Nat)
    (increase lost finalCount : Nat)
    (account : finalCount + lost = remnant Catalog.israel + increase)
    (kept : lost = 0) :
    remnant Catalog.israel ≤ finalCount ∧ finalCount - remnant Catalog.israel = increase := by
  omega

/-! Jer.23.5 Jer.23.6 Jer.23.7 Jer.23.8 Jer.16.14 Jer.16.15 | david judah israel egypt | How does the second version of the return oath extend the first?
A just branch of David rules, Juda is saved and Israel secure. The oath again shifts from the departure out of Egypt to a gathering from many lands. A promise covering all the lands of dispersion includes any two named origins without requiring that one be Egypt. -/
theorem branch (branch saved secure : Talmud.Person → Prop)
    (fromLand : Talmud.Person → Catalog.Entry → Prop)
    (returns : Catalog.Entry → Prop)
    (reign : branch Catalog.david ∧ saved Catalog.judah ∧ secure Catalog.israel)
    (exodus : fromLand Catalog.israel Catalog.egypt)
    (gather : ∀ c, fromLand Catalog.israel c → returns c) :
    branch Catalog.david ∧ saved Catalog.judah ∧ secure Catalog.israel ∧ returns Catalog.egypt ∧ ∀ a b, fromLand Catalog.israel a ∧ fromLand Catalog.israel b → returns a ∧ returns b := by
  grind

/-! Jer.23.9 Jer.23.10 Jer.23.11 Jer.23.12 |  | Which two offices are included when the land dries up?
Grief, the dried pastures and the slippery way lead to a joint charge against priest and prophet. A policy testing only one office can overlook a second offender even when the test itself is accurate. -/
theorem slippery (priest prophet guilty : Nat → Prop)
    (a b : Nat)
    (first : priest a ∧ guilty a)
    (second : prophet b ∧ ¬ priest b ∧ guilty b) : a ≠ b ∧ ¬ ∀ x, guilty x → priest x := by
  grind

/-! Jer.23.13 Jer.23.14 Jer.23.15 | samaria israel jerusalem sodom gomorrah | What separates the two charges against the prophets of Samaria and Jerusalem?
Samaria leads Israel astray. In Jerusalem wrongdoers are strengthened and corruption spreads, followed by bitter drink. Sodom and Gomorrha supply comparisons. A directed record distinguishes a city of origin from a comparison target. -/
theorem gall (misleads : Catalog.Entry → Talmud.Person → Prop)
    (likeCity : Catalog.Entry → Catalog.Entry → Prop)
    (source : Catalog.Entry → Prop)
    (north : misleads Catalog.samaria Catalog.israel)
    (south : source Catalog.jerusalem ∧ likeCity Catalog.jerusalem Catalog.sodom ∧ likeCity Catalog.jerusalem Catalog.gomorrah) :
    misleads Catalog.samaria Catalog.israel ∧ ∃ c, source c ∧ likeCity c Catalog.sodom ∧ likeCity c Catalog.gomorrah := by
  grind

/-! Jer.23.16 Jer.23.17 Jer.23.18 Jer.23.19 Jer.23.20 Jer.30.23 Jer.30.24 |  | Why does an interval of calm fail to establish that the storm has finished its work?
The word of peace is challenged with a whirlwind. Both accounts say the wrath will not turn back before the purpose is accomplished. Under that bound, any time preceding completion is too early to mark the end, whatever the local conditions. -/
theorem whirlwind (finish retreat calm : Nat)
    (untilDone : finish ≤ retreat)
    (early : calm < finish) : calm < retreat ∧ calm ≠ retreat := by
  omega

/-! Jer.23.21 Jer.23.22 Jer.23.23 Jer.23.24 |  | Which disjunction follows when the hearers do not turn?
Prophets run without being sent. The conditional joins standing in counsel with making the words known. Failure to turn defeats the conjunction. It need not single out which premise failed, even where the speakers cannot hide. -/
theorem commission (counsel announced turn : Prop)
    (condition : counsel ∧ announced → turn) : ¬ turn → ¬ counsel ∨ ¬ announced := by
  grind

/-! Jer.23.25 Jer.23.26 Jer.23.27 Jer.23.28 Jer.23.29 |  | Does telling a dream accurately turn it into a commissioned word?
The text distinguishes dream from word as straw from grain and likens the word to fire and a hammer. A rule to report each as it is received permits an honest account of a dream that is still only a dream. -/
theorem dream :
    ∃ dreamed received told : Prop, (dreamed → told) ∧ (received → told) ∧ dreamed ∧ told ∧ ¬ received := by
  exact ⟨True,False,True,id,False.elim,trivial,trivial,id⟩

/-! Jer.23.30 Jer.23.31 Jer.23.32 |  | Can two prophets speaking identical words certify each other’s commission?
The complaint includes stealing a neighbour’s words as well as reporting idle dreams. Copying preserves the text without establishing a sending. If only one was sent, the commission cannot be a function of the words alone. -/
theorem borrowed (words : Nat → String)
    (sent : Nat → Prop)
    (a b : Nat)
    (copy : words a = words b)
    (source : sent a)
    (other : ¬ sent b) : ¬ ∃ f : String → Prop, ∀ p, sent p ↔ f (words p) := by
  grind

/-! Jer.23.33 Jer.23.34 Jer.23.35 Jer.23.36 Jer.23.37 Jer.23.38 Jer.23.39 Jer.23.40 |  | What survives the prohibition of the formula about a burden?
Neighbours may still ask what has been answered or spoken. Reusing the forbidden formula after warning brings a sentence on the speaker and household. A question can be permitted while that particular wording is excluded. -/
theorem formula (asks uses warned expelled : Prop)
    (sanction : warned ∧ uses → expelled) : warned ∧ asks ∧ ¬ expelled → asks ∧ ¬ uses := by
  grind

/-! Jer.24.1 Jer.24.2 Jer.24.3 | jehoiachin jehoiakim judah nebuchadnezzar jerusalem babylon jeremiah | How does the heading of the fig vision locate both baskets in time?
Nabuchodonosor has taken Jechonias son of Joakim from Juda and craftsmen from Jerusalem to Babylon before the vision. The quality of the figs differs, but the time at which Jeremias sees the two baskets has the same lower bound. -/
theorem baskets (takes : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (sees : Talmud.Person → Nat)
    (sonOf reigns : Talmud.Person → Talmud.Person → Prop)
    (title : sonOf Catalog.jehoiachin Catalog.jehoiakim ∧ reigns Catalog.jehoiachin Catalog.judah)
    (afterward : takes Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.babylon < sees Catalog.jeremiah) :
    sonOf Catalog.jehoiachin Catalog.jehoiakim ∧ reigns Catalog.jehoiachin Catalog.judah ∧ ¬ sees Catalog.jeremiah ≤ takes Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.babylon := by
  grind

/-! Jer.24.4 Jer.24.5 Jer.24.6 Jer.24.7 | israel judah chaldea | Is removal to Chaldea necessarily final in the interpretation of the good figs?
The God of Israel promises to watch over the exiles of Juda, bring them back and plant them. Anyone among these deportees is a witness against treating the removal as irreversible. -/
theorem goodFigs (deported restored : Talmud.Person → Catalog.Entry → Nat → Prop)
    (promised : Talmud.Person → Prop)
    (word : promised Catalog.israel)
    (returning : ∀ i, deported Catalog.judah Catalog.chaldea i → restored Catalog.judah Catalog.chaldea i) :
     (∃ i, deported Catalog.judah Catalog.chaldea i) → promised Catalog.israel ∧ ∃ i, deported Catalog.judah Catalog.chaldea i ∧ restored Catalog.judah Catalog.chaldea i := by
  grind

/-! Jer.24.8 Jer.24.9 Jer.24.10 | zedekiah judah jerusalem egypt | Can the two baskets be sorted simply by whether people are abroad?
The adverse side includes Sedecias of Juda and the remnant of Jerusalem but also those dwelling in Egypt. The last group supplies the counterexample to a rule classifying everyone abroad with the good figs. -/
theorem badFigs (kingBad : Talmud.Person → Talmud.Person → Prop)
    (dwells : Catalog.Entry → Nat → Prop)
    (bad : Nat → Prop)
    (court : kingBad Catalog.zedekiah Catalog.judah)
    (list : ∀ x, dwells Catalog.jerusalem x ∨ dwells Catalog.egypt x → bad x) :
     (∃ x, dwells Catalog.egypt x) → kingBad Catalog.zedekiah Catalog.judah ∧ ¬ ∀ x, dwells Catalog.egypt x → ¬ bad x := by
  grind

/-! Jer.25.1 Jer.25.2 Jer.25.3 | jeremiah judah jerusalem nebuchadnezzar babylon amon josiah jehoiakim | What offset follows from the same year being the fourth and the first?
Jeremias dates the message to Juda and Jerusalem by Joakim and Nabuchodonosor of Babylon. Counting from year one, the two starts differ by three years. The separate count since year thirteen of Josias son of Amon measures the ministry. -/
theorem synchronism (starts : Talmud.Person → Nat)
    (addresses : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (line : Talmud.Person → Talmud.Person → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (heading : addresses Catalog.jeremiah Catalog.judah Catalog.jerusalem ∧ rules Catalog.nebuchadnezzar Catalog.babylon)
    (family : line Catalog.amon Catalog.josiah ∧ line Catalog.josiah Catalog.jehoiakim)
    (sync : starts Catalog.jehoiakim + 3 = starts Catalog.nebuchadnezzar)
    (ministry : starts Catalog.josiah + 12 + 22 = starts Catalog.nebuchadnezzar) :
    addresses Catalog.jeremiah Catalog.judah Catalog.jerusalem ∧ rules Catalog.nebuchadnezzar Catalog.babylon ∧ line Catalog.amon Catalog.josiah ∧ line Catalog.josiah Catalog.jehoiakim ∧ starts Catalog.jehoiakim = starts Catalog.josiah + 31 := by
  grind

/-! Jer.25.4 Jer.25.5 Jer.25.6 Jer.25.7 Jer.25.8 Jer.25.9 Jer.25.10 | nebuchadnezzar babylon | Which premise links the loss of mill and lamp to the rejected messages?
The prophets repeatedly call for a change of ways. Failure to hear brings a summons of the north and of Nabuchodonosor of Babylon. When that summons entails both losses, either continuing sound or light would contradict the whole chain. -/
theorem warning (hears mill light : Prop)
    (sent : Talmud.Person → Catalog.Entry → Prop)
    (summons : ¬ hears → sent Catalog.nebuchadnezzar Catalog.babylon)
    (loss : sent Catalog.nebuchadnezzar Catalog.babylon → ¬ mill ∧ ¬ light) :
    mill ∨ light → hears := by
  grind

/-! Jer.25.11 Jer.25.12 Jer.25.13 Jer.25.14 | jeremiah chaldea babylon | What is the earliest point for requital if service lasts seventy years?
Desolation and service to Babylon have a stated duration. After the period the king and land of the Chaldeans face judgment in the written words of Jeremias. No day within the first sixty-nine completed years reaches that threshold. -/
theorem seventy (start finish penalty : Catalog.Entry → Nat)
    (written : Talmud.Person → Catalog.Entry → Prop)
    (book : written Catalog.jeremiah Catalog.chaldea)
    (term : finish Catalog.babylon = start Catalog.babylon + 70)
    (afterward : finish Catalog.babylon ≤ penalty Catalog.chaldea) :
    written Catalog.jeremiah Catalog.chaldea ∧ ∀ k, k < 70 → start Catalog.babylon + k < penalty Catalog.chaldea := by
  grind

/-! Jer.25.15 Jer.25.16 Jer.25.17 Jer.25.18 Jer.25.19 | israel jerusalem judah pharaoh-h6547n egypt | Who receives the cup before the list reaches the coast?
In the commission of the God of Israel the cup is presented to all named recipients. Among the first are Jerusalem, the towns of Juda, Pharaoh and Egypt. The person of the monarch and the place ruled have distinct entries even within a single presentation. -/
theorem cup (sent served : Talmud.Person → String → Prop)
    (mission : ∀ s, sent Catalog.israel s → served Catalog.israel s)
    (first : ∀ s ∈ [Catalog.jerusalem.slug,Catalog.judah.slug,Catalog.«pharaoh-h6547n».slug,Catalog.egypt.slug], sent Catalog.israel s) :
    served Catalog.israel Catalog.jerusalem.slug ∧ served Catalog.israel Catalog.«pharaoh-h6547n».slug ∧ served Catalog.israel Catalog.egypt.slug := by
  exact ⟨mission _ (first _ (by simp)),mission _ (first _ (by simp)),mission _ (first _ (by simp))⟩

/-! Jer.25.20 Jer.25.21 Jer.25.22 | uz philistia ashkelon gaza ekron ashdod edom moab ammon tyre sidon | What intervenes between the Philistine list and the kings of Tyre and Sidon?
After Ausitis, Philistia and the four city names ending with the remnant of Azotus come Edom, Moab and Ammon. The next pair precedes the unnamed island kings beyond the sea. The list counts named stops without manufacturing an island name. -/
theorem coast :
    let names := [Catalog.uz,Catalog.philistia,Catalog.ashkelon,Catalog.gaza,Catalog.ekron,Catalog.ashdod,Catalog.edom,Catalog.moab,Catalog.ammon,Catalog.tyre,Catalog.sidon]
  (names.drop 6).take 3 = [Catalog.edom,Catalog.moab,Catalog.ammon] ∧ names.drop 9 = [Catalog.tyre,Catalog.sidon] ∧ names[5]? = some Catalog.ashdod := by
  exact ⟨rfl,rfl,rfl⟩

/-! Jer.25.22 Jer.25.23 Jer.25.24 Jer.25.25 Jer.25.26 | dedan tema buz-h0938i arabia zimri-h2174b elam media babylon | How does the closing direction order the cup for the king of Sesac?
After the islands the text ranges through Dedan, Thema, Buz, Arabia, Zambri, Elam and the Medes to the north. The closing direction puts Sesac, indexed with Babylon, after those recipients. Any sublist inherits this upper bound on its positions. -/
theorem last (time : Catalog.Entry → Nat)
    (last : ∀ r ∈ [Catalog.dedan,Catalog.tema,Catalog.«buz-h0938i»,Catalog.arabia,Catalog.«zimri-h2174b»,Catalog.elam,Catalog.media], time r < time Catalog.babylon) :
    time Catalog.dedan < time Catalog.babylon ∧ time Catalog.media < time Catalog.babylon ∧ time Catalog.elam < time Catalog.babylon := by
  exact ⟨last _ (by simp),last _ (by simp),last _ (by simp)⟩

/-! Jer.25.27 Jer.25.28 Jer.25.29 | israel | Does declining the cup withdraw the order to drink?
Israel’s God commands the messenger to answer refusal with renewed insistence. Judgment begins with the city bearing the name. A rule under which refusal itself grants exemption is inconsistent with even one refusal under this order. -/
theorem refusal (refuses mustDrink : Talmud.Person → Nat → Prop)
    (answer : ∀ n, refuses Catalog.israel n → mustDrink Catalog.israel n) :
     (∃ n, refuses Catalog.israel n) → ¬ ∀ n, refuses Catalog.israel n → ¬ mustDrink Catalog.israel n := by
  grind

/-! Jer.25.30 Jer.25.31 Jer.25.32 Jer.25.33 |  | How does a nation-to-nation storm reach the end of a chain?
The roar is heard to the ends of the earth. In a linear model of the passage of evil from nation to nation, a first point and propagation to each successor suffice for every finite distance. No bound on the number of nations is needed. -/
theorem tempest (reached : Nat → Prop)
    (start : reached 0)
    (spread : ∀ i, reached i → reached (i+1)) : ∀ n, reached n := by
  exact Nat.rec start spread

/-! Jer.25.34 Jer.25.35 Jer.25.36 Jer.25.37 Jer.25.38 |  | What becomes of a shepherd’s route of escape when the peaceful fields are laid waste?
The shepherds and leaders cry out. If every escape path requires at least one usable pasture and all the pastures are devastated, no path satisfies the condition. This does not depend on how many paths were considered. -/
theorem pastures (escape intact : Nat → Prop)
    (needs : ∀ p, escape p → ∃ x, intact x)
    (waste : ∀ x, ¬ intact x) : ¬ ∃ p, escape p := by
  grind

end Bible.JeremiahKings

import Bible.Catalog

namespace Bible.PsalmsKingdom

/-! Psa.60.1 Psa.60.2 Psa.60.3 Psa.60.4 Psa.60.5 Psa.60.6 | david | Does the cry from the ends of the earth have to await arrival at the tower?
In the prayer for David the speaker calls from afar and recalls being led, sheltered and heard. The tower and wings describe a refuge. His report of hearing gives a case in which distance did not exclude an answer. -/
theorem distance (criesFrom heard : Talmud.Person → Nat → Prop)
    (remote : Nat → Prop)
    (voice : ∃ t, criesFrom Catalog.david t ∧ remote t ∧ heard Catalog.david t) :
    ¬ ∀ t, remote t → criesFrom Catalog.david t → ¬ heard Catalog.david t := by
  grind

/-! Psa.60.6 Psa.60.7 Psa.60.8 Psa.60.9 |  | How does lengthening the king’s days affect a daily vow?
Years are asked for the king across generations. The singer promises the payment of vows day by day. If the schedule extends across the added span, every day beyond the old limit and within the new one is covered. -/
theorem addedDays (old extra : Nat)
    (paid : Nat → Prop)
    (extension : 0 < extra)
    (daily : ∀ d, d < old + extra → paid d) : ∃ d, old ≤ d ∧ d < old + extra ∧ paid d := by
  exact ⟨old, Nat.le_refl _, by omega, daily _ (by omega)⟩

/-! Psa.61.1 Psa.61.2 Psa.61.3 Psa.61.4 Psa.61.5 Psa.61.6 Psa.61.7 | david jeduthun | What stands between the two affirmations of security?
In David’s song for Idithun a tottering wall and a hostile rush accompany a blessing by mouth and a curse in the heart. The repeated appeal to wait on a protector surrounds a case where spoken blessing cannot certify goodwill. -/
theorem doubleSpeech (songFor : Talmud.Person → Talmud.Person → Prop)
    (blesses curses : Nat → Prop)
    (heading : songFor Catalog.david Catalog.jeduthun)
    (duplicity : ∃ p, blesses p ∧ curses p) :
    songFor Catalog.david Catalog.jeduthun ∧ ¬ ∀ p, blesses p → ¬ curses p := by
  grind

/-! Psa.61.6 Psa.61.7 Psa.61.8 Psa.61.9 Psa.61.10 Psa.61.11 |  | Does the warning about riches depend on their scarcity?
The singer turns from his own hope to the congregation. Human weight is questioned in the balance. Even when riches increase, listeners are told to keep their hearts from them. The warning therefore reaches a case of genuine increase. -/
theorem abundance (wealth : Nat → Nat)
    (attached : Nat → Prop)
    (first last : Nat)
    (increase : wealth first < wealth last)
    (guard : ∀ a b, wealth a < wealth b → ¬ attached b) :
    ∃ t, wealth first < wealth t ∧ ¬ attached t := by
  exact ⟨_,increase,guard _ _ increase⟩

/-! Psa.61.11 Psa.61.12 Psa.61.13 |  | How many matters does the singer hear in one utterance?
The singer distinguishes the count of utterances from the two matters heard, power and mercy. The judgment according to works belongs to the explanation. The count of matters exceeds the count of utterances by one. -/
theorem onceTwice (utterances matters : Nat)
    (onceOnly : utterances = 1)
    (pair : matters = 2) : matters = utterances + 1 ∧ utterances < matters := by
  omega

/-! Psa.62.1 Psa.62.2 Psa.62.3 Psa.62.4 | david edom judah | Which desert does the heading name in each reading?
The Douay title places David in the desert of Edom. The Hebrew parallel names the wilderness of Judah. The dry land and the search at dawn belong to the prayer. Both headings support the search motif without identifying their regional labels. -/
theorem desert (douay : Talmud.Person → Catalog.Entry → Prop)
    (hebrewRegion : Talmud.Person → Talmud.Person → Prop)
    (english : douay Catalog.david Catalog.edom)
    (parallel : hebrewRegion Catalog.david Catalog.judah) :
    ∃ p, douay p Catalog.edom ∧ hebrewRegion p Catalog.judah ∧ Catalog.edom.slug ≠ Catalog.judah.slug := by
  exact ⟨_,english,parallel,by decide⟩

/-! Psa.62.4 Psa.62.5 Psa.62.6 Psa.62.7 Psa.62.8 Psa.62.9 |  | What carries remembrance across the night?
Praise is promised throughout life and the speaker seeks satisfaction. Remembering on the bed leads to meditation in the morning. The image of shelter under wings gives a reason for rejoicing then. The two acts of remembrance are related across distinct times. -/
theorem bedAndDawn (bed dawn : Nat)
    (remembers meditates : Nat → Prop)
    (night : bed < dawn)
    (practice : remembers bed → meditates dawn) :
    remembers bed → ∃ t, bed < t ∧ meditates t := by
  exact fun h => ⟨_,night,practice h⟩

/-! Psa.62.8 Psa.62.9 Psa.62.10 Psa.62.11 Psa.62.12 |  | Which voices are still active in the close of the desert prayer?
The speaker clings to the supporting hand. Those seeking his life face the sword. The king rejoices and those who swear by God are praised, while wicked speakers are silenced. The silence applies to a class of speech, leaving a voice for praise. -/
theorem voices (wicked speaks : Nat → Prop)
    (king : Nat)
    (joy : speaks king)
    (silence : ∀ p, wicked p → ¬ speaks p) : ¬ wicked king ∧ ¬ (∀ p, ¬ speaks p) := by
  grind

/-! Psa.63.1 Psa.63.2 Psa.63.3 Psa.63.4 Psa.63.5 Psa.63.6 | david | What is hidden in the attack with a sharpened tongue?
David’s prayer asks for protection from a company plotting in secret. The tongue and bitter speech supply the figures of sword and bow. In the question about being seen, the plotters treat their own concealment as security. Protection of their target need not wait for a warning from them. -/
theorem concealedBow (aimedAt guarded warned : Talmud.Person → Prop)
    (attack : aimedAt Catalog.david)
    (surprise : ¬ warned Catalog.david)
    (defence : guarded Catalog.david) : ¬ ∀ p, aimedAt p → guarded p → warned p := by
  grind

/-! Psa.63.6 Psa.63.7 Psa.63.8 Psa.63.9 Psa.63.10 Psa.63.11 |  | How does the ending answer the question about being seen?
The search for hidden devices gives way to the weakening of the attackers’ own tongues. Observers are troubled and report what they understand. One such observer defeats the prediction that no one will see. -/
theorem observers (sees tells understands : Nat → Prop)
    (witness : ∃ p, sees p)
    (report : ∀ p, sees p → tells p ∧ understands p) :
    ∃ p, sees p ∧ tells p ∧ understands p := by
  grind

/-! Psa.64.1 Psa.64.2 Psa.64.3 Psa.64.4 Psa.64.5 | david jeremiah ezekiel jerusalem | How many names are in the heading before the vow at Jerusalem?
The title combines a psalm of David with a canticle of Jeremias and Ezechiel for the departing captives. The opening vow locates worship in Sion. Three name associations in the heading do not require the three men to have departed together. -/
theorem captives (psalm canticle : Talmud.Person → Prop)
    (vow : Catalog.Entry → Prop)
    (heading : psalm Catalog.david ∧ canticle Catalog.jeremiah ∧ canticle Catalog.ezekiel)
    (city : vow Catalog.jerusalem) :
    ∃ p a b, (psalm p ∧ canticle a ∧ canticle b) ∧ [p,a,b].Nodup ∧ vow Catalog.jerusalem := by
  exact ⟨_,_,_,heading,by decide,city⟩

/-! Psa.64.3 Psa.64.4 Psa.64.5 Psa.64.6 Psa.64.7 Psa.64.8 Psa.64.9 |  | Are the worshippers at the temple the outer limit of the hope expressed?
The chosen worshipper dwells in the courts. The next lines name those far away at sea, then mountains, waves and those at the uttermost borders. A distant seafarer is thus within the appeal even when absent from the court. -/
theorem farSea (atSea inCourt included : Nat → Prop)
    (far : ∃ p, atSea p ∧ ¬ inCourt p)
    (hope : ∀ p, atSea p → included p) : ¬ ∀ p, included p → inCourt p := by
  grind

/-! Psa.64.8 Psa.64.9 Psa.64.10 Psa.64.11 Psa.64.12 Psa.64.13 Psa.64.14 |  | What follows the visit to the earth with water?
The waves and the far boundaries give way to watered ground. Streams, showers and multiplied fruits lead into the abundant year, flocks and grain in the valleys. The image of a singing valley comes after the provision of water for it. -/
theorem harvest (visit showers growth song : Nat)
    (fields : visit ≤ showers)
    (crop : showers < growth)
    (valley : growth ≤ song) : visit < song ∧ showers < song := by
  omega

/-! Psa.65.1 Psa.65.2 Psa.65.3 Psa.65.4 Psa.65.5 Psa.65.6 Psa.65.7 Psa.65.8 |  | Which movement supplies an example for the call to see the works?
The earth is called to praise. Sea turned to dry land and passage on foot through the river give concrete instances before the appeal to the nations. Passage on foot through the river does not require identifying that river with the sea. -/
theorem footCrossing (dry crossedOnFoot : Nat → Prop)
    (sea river : Nat)
    (change : dry sea)
    (passage : crossedOnFoot river) : ∃ a b, dry a ∧ crossedOnFoot b := by
  exact ⟨_,_,change,passage⟩

/-! Psa.65.8 Psa.65.9 Psa.65.10 Psa.65.11 Psa.65.12 |  | What does the destination add to the trial by fire and water?
Feet sustained and silver tried by fire frame the report of the net, burdens and subjection. Both fire and water are traversed before refreshment. The end of the later trial must still precede that relief, whichever of the two came first. -/
theorem through (fire water relief : Nat)
    (firstTest : fire < relief)
    (secondTest : water < relief) : max fire water < relief := by
  omega

/-! Psa.65.12 Psa.65.13 Psa.65.14 Psa.65.15 Psa.65.16 Psa.65.17 |  | How does the singer connect what was spoken in trouble with the offering in the house?
A vow first uttered under affliction is to be paid with offerings. The invitation to hear then makes the answer public. At least one promised act is traceable to both the time of trouble and the intended payment. -/
theorem vows (promised paid : Nat → Prop)
    (trouble : ∃ v, promised v)
    (house : ∀ v, promised v → paid v) : ∃ v, promised v ∧ paid v := by
  grind

/-! Psa.65.16 Psa.65.17 Psa.65.18 Psa.65.19 Psa.65.20 |  | What inference is possible from the report of a hearing?
The speaker tells those who fear God that regarding iniquity in the heart would exclude a hearing. He then affirms that the prayer was heard. Together these claims exclude the stated inward condition, without asserting that every ungranted request proves guilt. -/
theorem heart (harbours heard : Prop)
    (test : harbours → ¬ heard)
    (answer : heard) : ¬ harbours := by
  exact fun h => test h answer

/-! Psa.66.1 Psa.66.2 Psa.66.3 Psa.66.4 Psa.66.5 Psa.66.6 Psa.66.7 Psa.66.8 | david | Who is to know the way after the petition for blessing?
The hymn for David asks mercy for a particular company so that salvation may be known among all nations. The call to praise returns around the account of just rule. The earth’s fruit is followed by a wish reaching to its ends. No nation is omitted in the intended response. -/
theorem earth (asksForPraise : Talmud.Person → Nat → Prop)
    (known praised : Nat → Prop)
    (call : ∀ n, asksForPraise Catalog.david n)
    (purpose : ∀ n, known n)
    (response : ∀ n, known n → asksForPraise Catalog.david n → praised n) :
    ¬ ∃ n, ¬ praised n := by
  grind

/-! Psa.67.1 Psa.67.2 Psa.67.3 Psa.67.4 Psa.67.5 Psa.67.6 Psa.67.7 | david | Does the scattering at the start include all who are present?
David’s canticle contrasts enemies disappearing like smoke and wax with the just rejoicing before God. A father to orphans and judge for widows brings the bound out. Someone present to celebrate provides a witness against reading the scattering as universal. -/
theorem arise (callsToSing : Talmud.Person → Nat → Prop)
    (present scattered : Nat → Prop)
    (company : ∃ p, callsToSing Catalog.david p ∧ present p)
    (feast : ∀ p, callsToSing Catalog.david p → ¬ scattered p) :
    ¬ ∀ p, present p → scattered p := by
  grind

/-! Psa.67.7 Psa.67.8 Psa.67.9 Psa.67.10 Psa.67.11 | israel sinai | Which change follows the march through the desert?
The song recalls the earth shaken before the God of Israel at Sina. Free rain strengthens a weakened inheritance and provision reaches the poor. Weakness before the gift and restoration after it can be assigned to one inheritance. -/
theorem rain (marchOfHouse : Talmud.Person → Catalog.Entry → Prop)
    (weak restored : Talmud.Person → Nat → Prop)
    (beforeRain afterRain : Nat)
    (route : marchOfHouse Catalog.israel Catalog.sinai)
    (time : beforeRain < afterRain)
    (need : weak Catalog.israel beforeRain)
    (gift : restored Catalog.israel afterRain) :
    ∃ house a b, marchOfHouse house Catalog.sinai ∧ a < b ∧ weak house a ∧ restored house b := by
  exact ⟨_,_,_,route,time,need,gift⟩

/-! Psa.67.12 Psa.67.13 Psa.67.14 Psa.67.15 Psa.67.16 Psa.67.17 Psa.67.18 | zalmon-mount bashan sinai | How many mountain headings appear between the messengers and the chariot?
The division of spoil and the wings of the dove precede snow in Selmon. The directory files Selmon under Mount Zalmon, the Hebrew mountain phrase under Bashan and the chariot line under Sinai. Distinct index headings do not assert a modern location for Selmon. -/
theorem mountains (snow highland chariot : Catalog.Entry → Prop)
    (white : snow Catalog.«zalmon-mount»)
    (mount : highland Catalog.bashan)
    (host : chariot Catalog.sinai) :
    ∃ a b c, snow a ∧ highland b ∧ chariot c ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,white,mount,host,by decide⟩

/-! Psa.67.18 Psa.67.19 Psa.67.20 Psa.67.21 Psa.67.22 Psa.67.23 Psa.67.24 | bashan | What direction does the Douay line give to the movement involving Basan and the sea?
A chariot and ascent precede praise for daily rescue. The song then turns to enemies, from Basan into the depth of the sea. The mountain region is the starting point of that image. The preceding ascent need not describe its route. -/
theorem descent (fromRegion : Catalog.Entry → Nat → Prop)
    (intoDepth : Nat → Prop)
    (turn : ∃ p, fromRegion Catalog.bashan p ∧ intoDepth p) :
    ¬ ∀ p, fromRegion Catalog.bashan p → ¬ intoDepth p := by
  grind

/-! Psa.67.25 Psa.67.26 Psa.67.27 Psa.67.28 Psa.67.29 | benjamin israel judah zebulun naphtali | Which ancestral names occur together in the procession?
Singers and players accompany the princes. The blessing from the fountains of Israel is followed by Benjamin, Juda, Zabulon and Nephthali. The four name headings for groups in the procession are distinct from the heading of the whole house. -/
theorem procession (among : Talmud.Person → Talmud.Person → Prop)
    (companies : among Catalog.benjamin Catalog.israel ∧ among Catalog.judah Catalog.israel ∧ among Catalog.zebulun Catalog.israel ∧ among Catalog.naphtali Catalog.israel) :
    ∃ a b c d, (among a Catalog.israel ∧ among b Catalog.israel ∧ among c Catalog.israel ∧ among d Catalog.israel) ∧ [Catalog.israel,a,b,c,d].Nodup := by
  exact ⟨_,_,_,_,companies,by decide⟩

/-! Psa.67.29 Psa.67.30 Psa.67.31 Psa.67.32 Psa.67.33 | jerusalem egypt cush | Does the promise about ambassadors specify a single journey for both named countries?
Gifts are associated with the temple at Jerusalem. After the rebuke of those delighting in war, Egypt sends ambassadors and Ethiopia stretches out hands. The two gestures are attached to distinct lands. A shared itinerary is left unspecified. -/
theorem ambassadors (gifts envoys hands : Catalog.Entry → Prop)
    (temple : gifts Catalog.jerusalem)
    (mission : envoys Catalog.egypt)
    (reach : hands Catalog.cush) :
    gifts Catalog.jerusalem ∧ ∃ a b, envoys a ∧ hands b ∧ a ≠ b := by
  exact ⟨temple,_,_,mission,reach,by decide⟩

/-! Psa.67.33 Psa.67.34 Psa.67.35 Psa.67.36 | israel | What is given back to the people at the close?
Kingdoms are invited to sing of power above the clouds. They give glory for Israel and the last blessing speaks of strength given to the people. Giving glory for a house and giving strength to it can be expressed with distinct directions. -/
theorem power (praisesFor : Nat → Talmud.Person → Prop)
    (strengthened : Talmud.Person → Prop)
    (call : ∀ k, praisesFor k Catalog.israel)
    (gift : strengthened Catalog.israel) : ∃ p, strengthened p ∧ ∀ k, praisesFor k p := by
  exact ⟨_,gift,call⟩

/-! Psa.68.1 Psa.68.2 Psa.68.3 Psa.68.4 Psa.68.5 Psa.68.6 Psa.68.7 | david israel | Which two sorts of knowledge accompany the cry from deep water?
David’s prayer describes mire without footing and a torrent overwhelming the singer. He denies taking what he is forced to restore yet admits that his offences are known. He asks that others seeking the God of Israel escape shame. A particular denial is compatible with the wider confession. -/
theorem depths (took guilty : Talmud.Person → Prop)
    (praysForWorshippers : Talmud.Person → Talmud.Person → Prop)
    (loss : ¬ took Catalog.david)
    (confession : guilty Catalog.david)
    (appeal : praysForWorshippers Catalog.david Catalog.israel) :
    ∃ p, praysForWorshippers p Catalog.israel ∧ guilty p ∧ ¬ took p := by
  exact ⟨_,appeal,confession,loss⟩

/-! Psa.68.7 Psa.68.8 Psa.68.9 Psa.68.10 Psa.68.11 Psa.68.12 Psa.68.13 |  | Does a ritual of mourning prevent public mockery?
Zeal for the house is followed by estrangement from brothers. Fasting and haircloth become occasions for reproach, extending from the gate to drinking songs. The overlap rules out automatic protection from mockery by outward mourning. -/
theorem reproach (fasts wearsCloth mocked : Prop)
    (practice : fasts ∧ wearsCloth)
    (gate : mocked) : ¬ ((fasts ∧ wearsCloth) → ¬ mocked) := by
  grind

/-! Psa.68.2 Psa.68.3 Psa.68.14 Psa.68.15 Psa.68.16 Psa.68.17 Psa.68.18 Psa.68.19 |  | Why does the plea about the tempest follow the plea to be drawn from mire?
The opening names two dangers, lack of footing and overwhelming water. The later prayer asks both for release from mire and protection against being swallowed by the deep. Restoring footing would satisfy only part of the plea if the torrent still overwhelmed the speaker. -/
theorem mire (free drowned complete : Prop)
    (requests : complete ↔ free ∧ ¬ drowned) : free → (¬ complete ↔ drowned) := by
  grind

/-! Psa.68.19 Psa.68.20 Psa.68.21 Psa.68.22 Psa.68.23 |  | How can the singer receive food and drink yet find no comforter?
The speaker waits for consolation and finds none. Gall and vinegar are nevertheless given. The table becomes the subject of a further plea. A provision of something to consume is insufficient to establish consolation in this episode. -/
theorem table (food drink comfort : Prop)
    (gall : food)
    (vinegar : drink)
    (search : ¬ comfort) : ¬ (food ∧ drink → comfort) := by
  grind

/-! Psa.68.23 Psa.68.24 Psa.68.25 Psa.68.26 Psa.68.27 Psa.68.28 Psa.68.29 |  | What makes the last imprecation stronger than a request to leave the tents empty?
The requests pass from a snare and failing sight to an empty dwelling and then to exclusion from the book of the living. Even an empty tent can belong to someone still enrolled. A model separating absence from erasure explains the further request. -/
theorem book : ∃ occupied enrolled : Nat → Prop, (∀ tent, ¬ occupied tent) ∧ ∃ p, enrolled p := by
  exact ⟨fun _ => False,fun n => n = 0,fun _ => id,0,rfl⟩

/-! Psa.68.29 Psa.68.30 Psa.68.31 Psa.68.32 Psa.68.33 Psa.68.34 |  | Where does the song stand in relation to the young calf?
The poor and sorrowful singer credits salvation with lifting him. A song magnifying God is judged more pleasing than a calf with horns and hoofs. That strict preference rules out a valuation assigning equal weight to the two offerings. Other poor people are invited to rejoice. -/
theorem song (song calf : Nat)
    (preferred : song > calf) : song ≠ calf ∧ ¬ song ≤ calf := by
  omega

/-! Psa.68.33 Psa.68.34 Psa.68.35 Psa.68.36 Psa.68.37 | jerusalem judah | Does the invitation to the sea’s creatures define who will inherit the cities?
Praise reaches the heavens, earth and sea. The saving of Sion and rebuilding of the cities of Juda lead to possession by the servants’ descendants. A sea creature can be included in the summons without being counted as a descendant. -/
theorem seaPraise (praises descendant : Nat → Prop)
    (saves : Catalog.Entry → Prop)
    (rebuildsCitiesOf : Talmud.Person → Prop)
    (sea : ∃ p, praises p ∧ ¬ descendant p)
    (city : saves Catalog.jerusalem)
    (towns : rebuildsCitiesOf Catalog.judah) :
    saves Catalog.jerusalem ∧ rebuildsCitiesOf Catalog.judah ∧ ¬ ∀ p, praises p → descendant p := by
  grind

/-! Psa.39.14 Psa.39.15 Psa.39.16 Psa.39.17 Psa.39.18 Psa.69.1 Psa.69.2 Psa.69.3 Psa.69.4 Psa.69.5 Psa.69.6 | david | What does the short prayer retain from the earlier appeal for help?
The song for David repeats the contrast between those seeking the singer’s hurt and those seeking God. The poor man calls his helper to act without delay in both places. Naming a helper need not imply the end of need. -/
theorem haste (poor callsForHaste : Talmud.Person → Nat → Prop)
    (earlier : poor Catalog.david 39 ∧ callsForHaste Catalog.david 39)
    (later : poor Catalog.david 69 ∧ callsForHaste Catalog.david 69) :
    ∃ a b, a < b ∧ (poor Catalog.david a ∧ callsForHaste Catalog.david a) ∧ (poor Catalog.david b ∧ callsForHaste Catalog.david b) := by
  exact ⟨39,69,by decide,earlier,later⟩

/-! Psa.70.1 Psa.70.2 Psa.70.3 Psa.70.4 Psa.70.5 Psa.70.6 | david jonadab | Whose names frame the prayer recalling help from infancy?
A psalm for David is also associated with the sons of Jonadab and the former captives. The name of their ancestor and the name in the dedication are distinct. A first-person appeal to a refuge from youth does not settle which individual is speaking. -/
theorem youth (dedication sonsOf : Talmud.Person → Prop)
    (title : dedication Catalog.david)
    (company : sonsOf Catalog.jonadab) : ∃ a b, dedication a ∧ sonsOf b ∧ a ≠ b := by
  exact ⟨_,_,title,company,by decide⟩

/-! Psa.70.6 Psa.70.7 Psa.70.8 Psa.70.9 Psa.70.10 Psa.70.11 Psa.70.12 Psa.70.13 |  | What do the watchers infer from failing strength?
The prayer remembers a helper from birth and begs for help in old age. Enemies take the decline in strength as abandonment and urge pursuit. Help continuing through decline would defeat their inference even if bodily strength never returned. -/
theorem age (weak aided canPursue : Prop)
    (decline : weak)
    (argument : canPursue → ¬ aided) : aided → weak ∧ ¬ canPursue := by
  grind

/-! Psa.70.14 Psa.70.15 Psa.70.16 Psa.70.17 Psa.70.18 Psa.70.19 |  | Why is the request to be sustained through old age directed to the next generation?
The singer promises continuing praise and recalls instruction from youth. The request extends through grey hairs until strength has been declared to those coming after. Learning precedes the later act of teaching. -/
theorem greyHair (learnt grey declared last : Nat)
    (early : learnt < grey)
    (late : grey ≤ declared)
    (untilThen : declared ≤ last) : learnt < declared ∧ grey ≤ last := by
  omega

/-! Psa.70.19 Psa.70.20 Psa.70.21 Psa.70.22 Psa.70.23 Psa.70.24 | israel | What is added to the voice after the reversal of many troubles?
The singer recalls being brought back from the depths and comforted. He addresses the Holy One of Israel with strings, lips and tongue and connects the rejoicing with redemption. These modes of praise can be coordinated around one address. -/
theorem instruments (strings lips tongue : Talmud.Person → Prop)
    (harp : strings Catalog.israel)
    (voice : lips Catalog.israel ∧ tongue Catalog.israel) :
    ∃ house, lips house ∧ strings house ∧ tongue house := by
  exact ⟨_,voice.1,harp,voice.2⟩

/-! Psa.71.1 Psa.71.2 Psa.71.3 Psa.71.4 Psa.71.5 Psa.71.6 Psa.71.7 | solomon | What is the test of royal judgment in the psalm on Solomon?
Judgment and justice are requested for the king and his son. Saving the children of the poor and humbling the oppressor give the petition a test. The images of gentle showers, flourishing justice and enduring peace develop that concern. -/
theorem royalJustice (judges protects restrains : Talmud.Person → Prop)
    (rule : ∀ k, judges k → protects k ∧ restrains k) :
    ¬ protects Catalog.solomon ∨ ¬ restrains Catalog.solomon → ¬ judges Catalog.solomon := by
  grind

/-! Psa.71.6 Psa.71.7 Psa.71.8 Psa.71.9 Psa.71.10 Psa.71.11 | euphrates cush tarshish arabia sheba seba-h5434h | How does the geographic list illustrate the extent of the king’s rule?
The rain simile gives way to rule from sea to sea and from the river indexed as Euphrates. Ethiopians fall before him. Kings of Tharsis, islands, Arabians and Saba bring gifts. The two Hebrew headings Sheba and Seba are retained separately under the compressed English line. -/
theorem seaToSea (river bows gifts : Catalog.Entry → Prop)
    (limit : river Catalog.euphrates)
    (homage : bows Catalog.cush)
    (list : gifts Catalog.tarshish ∧ gifts Catalog.arabia ∧ gifts Catalog.sheba ∧ gifts Catalog.«seba-h5434h») :
    river Catalog.euphrates ∧ bows Catalog.cush ∧ ∃ a b c d, (gifts a ∧ gifts b ∧ gifts c ∧ gifts d) ∧ [a,b,c,d].Nodup := by
  exact ⟨limit,homage,_,_,_,_,list,by decide⟩

/-! Psa.71.10 Psa.71.11 Psa.71.12 Psa.71.13 Psa.71.14 Psa.71.15 | arabia sheba | Why is the presence of royal gifts insufficient to describe this reign?
Homage is followed by a reason concerning the needy without a helper. The king delivers them from the mighty and values their lives. Gold is associated with Arabia in English and Sheba in the parallel. Neither geographic label limits the class of the needy. -/
theorem poor (gold : Catalog.Entry → Prop)
    (needy helped delivered : Nat → Prop)
    (douay : gold Catalog.arabia)
    (parallel : gold Catalog.sheba)
    (justice : ∀ p, needy p → ¬ helped p → delivered p) :
    gold Catalog.arabia ∧ gold Catalog.sheba ∧ ∀ p, needy p → ¬ delivered p → helped p := by
  grind

/-! Psa.71.15 Psa.71.16 Psa.71.17 Psa.71.18 Psa.71.19 | lebanon israel | What grows beyond Libanus before the blessing of the God of Israel?
The singer moves from daily blessing to abundant mountain fruit and flourishing people. A name that endures is celebrated among the nations. The comparison of fruit with Libanus is one image within a blessing extending to the whole earth. -/
theorem fruit (height : Catalog.Entry → Nat)
    (fruit : Nat)
    (blessesGodOf : Talmud.Person → Prop)
    (harvest : height Catalog.lebanon < fruit)
    (endPraise : blessesGodOf Catalog.israel) :
    blessesGodOf Catalog.israel ∧ fruit ≠ height Catalog.lebanon := by
  exact ⟨endPraise,Ne.symm (Nat.ne_of_lt harvest)⟩

/-! Psa.71.1 Psa.71.18 Psa.71.19 Psa.71.20 | solomon israel david jesse | How are the three personal names distributed between the title and the closing notice?
The title concerns Solomon. After the blessing of the God of Israel the closing notice names the praises of David and identifies him as the son of Jesse. These three roles need not be collapsed into one attribution. -/
theorem closingNotice (subjectOfSong lastPraises blessesGodOf : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (title : subjectOfSong Catalog.solomon)
    (blessing : blessesGodOf Catalog.israel)
    (notice : lastPraises Catalog.david ∧ son Catalog.david Catalog.jesse) :
    blessesGodOf Catalog.israel ∧ ∃ s p f, subjectOfSong s ∧ (lastPraises p ∧ son p f) ∧ [s,p,f].Nodup := by
  exact ⟨blessing,_,_,_,title,notice,by decide⟩

/-! Psa.72.1 Psa.72.2 Psa.72.3 Psa.72.4 Psa.72.5 Psa.72.6 | asaph israel | What almost upsets the singer despite the opening affirmation?
Asaph’s psalm affirms goodness to the upright in Israel. The near slip follows observation of easy lives among the wicked. Affirming goodness toward one group gives no denial that another group may appear prosperous. -/
theorem envy (affirmsGoodTo : Talmud.Person → Talmud.Person → Prop)
    (seesEase nearlySlips : Talmud.Person → Prop)
    (start : affirmsGoodTo Catalog.asaph Catalog.israel)
    (observation : seesEase Catalog.asaph)
    (envy : seesEase Catalog.asaph → nearlySlips Catalog.asaph) :
    ∃ p, affirmsGoodTo p Catalog.israel ∧ nearlySlips p := by
  exact ⟨_,start,envy observation⟩

/-! Psa.72.5 Psa.72.6 Psa.72.7 Psa.72.8 Psa.72.9 Psa.72.10 Psa.72.11 Psa.72.12 Psa.72.13 Psa.72.14 |  | What observation lies behind the question about washing hands in vain?
Those questioning divine knowledge have riches while the one washing among the innocent suffers daily. The comparison gives an example of present wealth alongside wrongdoing and an example of affliction alongside innocence. A rule reading character from present comfort fails. -/
theorem comparison (rich wicked afflicted innocent : Nat → Prop)
    (one : ∃ x, rich x ∧ wicked x)
    (two : ∃ x, afflicted x ∧ innocent x) :
    ¬ (∀ x, rich x → ¬ wicked x) ∧ ¬ (∀ x, afflicted x → ¬ innocent x) := by
  grind

/-! Psa.72.13 Psa.72.14 Psa.72.15 Psa.72.16 Psa.72.17 Psa.72.18 Psa.72.19 Psa.72.20 |  | What information changes the assessment reached in the sanctuary?
The singer hesitates to speak a conclusion that would condemn the children. Reflection is laborious until he considers the end of the prosperous. A sudden fall after elevation is incompatible with projecting present prosperity through every later time. -/
theorem sanctuary (secure : Nat → Prop)
    (high ruin : Nat)
    (before : high < ruin)
    (appearance : secure high)
    (endState : ¬ secure ruin) : secure high ∧ ¬ ∀ t, high ≤ t → secure t := by
  grind

/-! Psa.72.20 Psa.72.21 Psa.72.22 Psa.72.23 Psa.72.24 Psa.72.25 Psa.72.26 Psa.72.27 Psa.72.28 | jerusalem | Does failing strength separate the singer from his portion?
Confidence in appearances gives way to acknowledgement of ignorance and of a hand that has held him. Flesh and heart fail while he still cleaves to God. This is the position from which he will tell the praises at the gates of Sion. -/
theorem portion (fails held near : Prop)
    (praisesAt : Catalog.Entry → Prop)
    (weakness : fails)
    (hand : held)
    (attachment : held → near)
    (vow : near → praisesAt Catalog.jerusalem) :
    praisesAt Catalog.jerusalem ∧ ¬ (fails → ¬ near) := by
  grind

/-! Psa.73.1 Psa.73.2 Psa.73.3 Psa.73.4 Psa.73.5 Psa.73.6 Psa.73.7 Psa.73.8 | asaph jerusalem | Which place does the prayer ask God to remember as the axes fall?
Asaph’s prayer speaks of a redeemed congregation on mount Sion. The attack is described from enemy emblems through the cutting of gates to fire in the sanctuary. The remembered dwelling and the damaged sanctuary share the city heading. -/
theorem sanctuaryGates (recalls : Talmud.Person → Catalog.Entry → Prop)
    (dwelling gates fire : Catalog.Entry → Prop)
    (plea : recalls Catalog.asaph Catalog.jerusalem)
    (earlier : dwelling Catalog.jerusalem)
    (ruin : gates Catalog.jerusalem ∧ fire Catalog.jerusalem) :
    ∃ p, recalls Catalog.asaph p ∧ dwelling p ∧ gates p ∧ fire p := by
  exact ⟨_,plea,earlier,ruin⟩

/-! Psa.73.8 Psa.73.9 Psa.73.10 Psa.73.11 Psa.73.12 Psa.73.13 Psa.73.14 | cush | Why recall a past victory at sea in a complaint about missing signs?
The community sees no signs and asks how long reproach will last. It recalls a king before ages who crushed dragons in the water. The food given to the Ethiopians in the Douay account is attached to that past deed. A present absence of signs leaves the recollection intact. -/
theorem dragon (foodFor : Catalog.Entry → Nat → Prop)
    (sign : Nat → Prop)
    (past now : Nat)
    (before : past < now)
    (sea : foodFor Catalog.cush past ∧ sign past)
    (loss : ¬ sign now) : ¬ sign now ∧ ∃ t, t < now ∧ foodFor Catalog.cush t ∧ sign t := by
  exact ⟨loss,_,before,sea⟩

/-! Psa.73.13 Psa.73.14 Psa.73.15 Psa.73.16 Psa.73.17 |  | Is furnishing water the only act attributed to the maker of boundaries?
The sea and the dragon give way to opened fountains, flowing torrents and dried rivers. The same voice assigns both day and night and both seasons to their maker. An account including the opening of waters must also accommodate the drying of a channel. -/
theorem fountains (opened dried : Nat → Prop)
    (fountain river : Nat)
    (flow : opened fountain)
    (dry : dried river) : ¬ ((∃ source, opened source) → ¬ ∃ stream, dried stream) := by
  exact fun h => h ⟨_,flow⟩ ⟨_,dry⟩

/-! Psa.73.17 Psa.73.18 Psa.73.19 Psa.73.20 Psa.73.21 Psa.73.22 Psa.73.23 |  | Which two sets of voices are to be remembered at the close?
A plea for the exposed poor invokes the covenant and looks to praise from the needy. Repeated enemy reproach is also brought before the judge. Hearing the complaint of the poor and attending to the voices of the adversaries serve the same request for judgment. -/
theorem cause (poor enemy heard : Nat → Prop)
    (attention : ∀ v, poor v ∨ enemy v → heard v) : ∀ v, ¬ heard v → ¬ poor v ∧ ¬ enemy v := by
  grind

end Bible.PsalmsKingdom

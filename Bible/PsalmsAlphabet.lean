import Bible.Catalog

namespace Bible.PsalmsAlphabet

/-! Psa.118.1 Psa.118.9 Psa.118.17 Psa.118.25 Psa.118.33 Psa.118.41 Psa.118.49 Psa.118.57 Psa.118.65 Psa.118.73 Psa.118.81 Psa.118.89 Psa.118.97 Psa.118.105 Psa.118.113 Psa.118.121 Psa.118.129 Psa.118.137 Psa.118.145 Psa.118.153 Psa.118.161 Psa.118.169 Psa.118.176 |  | Can a verse in the alphabetic psalm belong to two different eight-line sections?
The headings run from ALEPH at verse 1 to TAU at verse 169. Each section has eight verses. Numbering sections and offsets from zero, division with remainder assigns every one-based verse from 1 through 176 a unique position with section below 22 and offset below 8. -/
theorem division (verse : Nat)
    (valid : 1 ≤ verse ∧ verse ≤ 176) :
    ∃ stanza offset : Nat, stanza < 22 ∧ offset < 8 ∧ verse = 8 * stanza + offset + 1 ∧ ∀ s t : Nat, s < 22 → t < 8 → verse = 8 * s + t + 1 → s = stanza ∧ t = offset := by
  refine ⟨(verse-1)/8,(verse-1)%8,?_,?_,?_,?_⟩ <;> omega

/-! Psa.118.1 Psa.118.2 Psa.118.3 Psa.118.4 Psa.118.5 Psa.118.6 Psa.118.7 Psa.118.8 |  | Why does the opening blessing lead to a request about the speaker’s own way?
The first stanza calls those walking in the law blessed. The speaker asks to have his own ways directed and looks toward all the commands. Read together the rule and the request permit application of the blessing to the speaker if his way is directed. -/
theorem aleph (directed walks blessed : Prop)
    (petition : directed → walks)
    (opening : walks → blessed) : ¬ blessed → ¬ directed := by
  grind

/-! Psa.118.9 Psa.118.10 Psa.118.11 Psa.118.12 Psa.118.13 Psa.118.14 Psa.118.15 Psa.118.16 |  | Are the words hidden in the heart withheld from the lips?
The question about correcting a young person’s way leads to storing words in the heart. The singer also pronounces judgments aloud, delights in them and meditates on them. Inward keeping and outward declaration can concern the same words. -/
theorem beth (stored declared judgment : Nat → Prop)
    (within : ∃ w, judgment w ∧ stored w)
    (lips : ∀ w, judgment w → declared w) : ∃ w, stored w ∧ declared w := by
  grind

/-! Psa.118.17 Psa.118.18 Psa.118.19 Psa.118.20 Psa.118.21 Psa.118.22 Psa.118.23 Psa.118.24 |  | Whose counsel does the sojourner take while princes speak against him?
The speaker asks for opened eyes and commandments that are not hidden. Against the princes’ speech he sets the testimonies as his meditation and counsel. An adverse gathering and access to counsel can coexist. -/
theorem gimel (opposed meditates counsel : Prop)
    (princes : opposed)
    (servant : meditates)
    (testimonies : meditates → counsel) : opposed ∧ ¬ (opposed → ¬ counsel) := by
  grind

/-! Psa.118.25 Psa.118.26 Psa.118.27 Psa.118.28 Psa.118.29 Psa.118.30 Psa.118.31 Psa.118.32 |  | What motion links the pavement to the enlarged heart?
A soul first clings to the pavement. The singer asks for understanding and strength, chooses the way of truth and speaks of running when his heart is enlarged. The sequence allows a change of pace while the chosen direction stays fixed. -/
theorem daleth (low chooses enlarged runs : Nat)
    (plea : low < chooses)
    (path : chooses ≤ enlarged)
    (pace : enlarged ≤ runs) : low < runs ∧ chooses ≤ runs := by
  omega

/-! Psa.118.33 Psa.118.34 Psa.118.35 Psa.118.36 Psa.118.37 Psa.118.38 Psa.118.39 Psa.118.40 |  | What must be turned aside as well as directed?
The requests for law, understanding and guidance include a heart directed away from covetousness and eyes turned away from vanity. A response addressing only the eyes or only the heart leaves a part of the petition outstanding. -/
theorem he (heart eyes complete : Prop)
    (request : complete ↔ heart ∧ eyes) : ¬ complete ↔ ¬ heart ∨ ¬ eyes := by
  grind

/-! Psa.118.41 Psa.118.42 Psa.118.43 Psa.118.44 Psa.118.45 Psa.118.46 Psa.118.47 Psa.118.48 |  | How can a commitment to commandments accompany walking at large?
The singer asks to retain the word of truth to answer reproach. He says that seeking commandments allowed him room to walk and describes speaking before kings without shame. His witness rules out making that search incompatible with freedom of movement. -/
theorem vau (seeks walksFreely speaks ashamed : Prop)
    (path : seeks ∧ walksFreely)
    (kings : speaks ∧ ¬ ashamed) : ¬ (seeks → ¬ walksFreely) ∧ ¬ (speaks → ashamed) := by
  grind

/-! Psa.118.49 Psa.118.50 Psa.118.51 Psa.118.52 Psa.118.53 Psa.118.54 Psa.118.55 Psa.118.56 |  | Does consolation require an end to the singer’s distress about transgression?
Hope rests on a remembered promise and comfort on earlier judgments. The singer still grieves over those abandoning the law while singing on pilgrimage and remembering at night. The recollection supplies comfort even alongside sorrow. -/
theorem zain (remembers comfort grief : Prop)
    (night : remembers)
    (past : remembers → comfort)
    (forsaken : grief) : comfort ∧ ¬ (comfort → ¬ grief) := by
  grind

/-! Psa.118.57 Psa.118.58 Psa.118.59 Psa.118.60 Psa.118.61 Psa.118.62 Psa.118.63 Psa.118.64 |  | What does the midnight rising add to the account of turning the feet?
After review of his ways the singer turns toward the testimonies. Cords of the wicked surround him, yet he remembers the law and rises at midnight for praise. The change of direction in the account precedes the night watch. -/
theorem heth (review turn cords midnight : Nat)
    (choice : review < turn)
    (trial : turn ≤ cords)
    (watch : cords < midnight) : review < midnight ∧ turn < midnight := by
  omega

/-! Psa.118.65 Psa.118.66 Psa.118.67 Psa.118.68 Psa.118.69 Psa.118.70 Psa.118.71 Psa.118.72 |  | How does the singer evaluate the humiliation by its consequences?
Before it he offended. Afterwards he kept the word, sought instruction against the proud and prized the law above wealth. These reports support a change in his own conduct without making humiliation sufficient for learning in every person. -/
theorem teth (keeps : Nat → Prop)
    (before afterTime : Nat)
    (offended : ¬ keeps before)
    (changed : keeps afterTime) : before ≠ afterTime ∧ ¬ ∀ t, ¬ keeps t := by
  grind

/-! Psa.118.73 Psa.118.74 Psa.118.75 Psa.118.76 Psa.118.77 Psa.118.78 Psa.118.79 Psa.118.80 |  | Which observers are invited to return to the servant?
The maker is asked for understanding. Those fearing God see the speaker’s hope and rejoice. They and those who know the testimonies are asked to turn to him, while the proud face shame. A person in either invited group is enough to test the invitation. -/
theorem jod (fears knows invited : Nat → Prop)
    (call : ∀ p, fears p ∨ knows p → invited p) : ∀ p, ¬ invited p → ¬ fears p ∧ ¬ knows p := by
  grind

/-! Psa.118.81 Psa.118.82 Psa.118.83 Psa.118.84 Psa.118.85 Psa.118.86 Psa.118.87 Psa.118.88 |  | What survives the image of a bottle in frost?
Eyes fail with waiting and persecution almost brings the singer to an end. The frost simile in this edition is immediately paired with an assertion that the precepts have not been forgotten. Visible deterioration cannot stand as a test for loss of memory. -/
theorem caph (worn remembers threatened : Prop)
    (image : worn)
    (danger : threatened)
    (word : remembers) : threatened ∧ ¬ (worn → ¬ remembers) := by
  grind

/-! Psa.118.89 Psa.118.90 Psa.118.91 Psa.118.92 Psa.118.93 Psa.118.94 Psa.118.95 Psa.118.96 |  | What does the conditional about perishing allow the survivor to infer?
The enduring word and the continuing earth precede a claim that the singer would have perished without meditation on the law. The singer is alive and asking for help. Given that conditional, survival entails that meditation took place. -/
theorem lamed (meditated perished : Prop)
    (withoutLaw : ¬ meditated → perished)
    (life : ¬ perished) : meditated := by
  grind

/-! Psa.118.97 Psa.118.98 Psa.118.99 Psa.118.100 Psa.118.101 Psa.118.102 Psa.118.103 Psa.118.104 |  | Are the teachers and the elders ranked against one another?
The singer describes wisdom beyond his enemies, teachers and elders as he dwells on the law. Comparing each group to the singer gives an upper bound for all three without ordering the groups among themselves. -/
theorem mem (singer enemy teacher elder : Nat)
    (first : enemy < singer)
    (second : teacher < singer)
    (third : elder < singer) : max enemy (max teacher elder) < singer := by
  omega

/-! Psa.118.105 Psa.118.106 Psa.118.107 Psa.118.108 Psa.118.109 Psa.118.110 Psa.118.111 Psa.118.112 |  | What does the lamp accomplish when a snare is present?
The word lights the path, the speaker swears to keep judgments and asks to be revived. Sinners still set a snare, but he reports no departure from the precepts. A lighted path and an attempted trap can coincide without a deviation. -/
theorem nun (lit snare strayed : Prop)
    (lamp : lit)
    (danger : snare)
    (resolve : ¬ strayed) : lit ∧ ¬ (snare → strayed) := by
  grind

/-! Psa.118.113 Psa.118.114 Psa.118.115 Psa.118.116 Psa.118.117 Psa.118.118 Psa.118.119 Psa.118.120 |  | Which consequences are joined to the plea for help?
The singer rejects wrongdoing and looks to a protector. The requested support is linked to life, safety and continuing meditation. The same help that answers fear also makes the promised response possible. -/
theorem samech (help lives saved meditates : Prop)
    (support : help → lives)
    (rescue : help → saved)
    (practice : help → meditates) : ¬ lives ∨ ¬ saved ∨ ¬ meditates → ¬ help := by
  grind

/-! Psa.118.121 Psa.118.122 Psa.118.123 Psa.118.124 Psa.118.125 Psa.118.126 Psa.118.127 Psa.118.128 |  | Does the claim to have done justice replace the request for understanding?
The servant says he acted justly and asks for protection against slander. His next requests include mercy and understanding of the testimonies. His preference for the law above gold accompanies continuing need for instruction. -/
theorem ain (actedJustly asksTeaching valuesLaw : Prop)
    (conduct : actedJustly)
    (request : asksTeaching)
    (preference : valuesLaw) : valuesLaw ∧ ¬ (actedJustly → ¬ asksTeaching) := by
  grind

/-! Psa.118.129 Psa.118.130 Psa.118.131 Psa.118.132 Psa.118.133 Psa.118.134 Psa.118.135 Psa.118.136 |  | Why can the eyes that receive light also pour out springs of water?
The opening of words gives light even to little ones. The speaker asks for guidance and a shining face. At the close the springs from his eyes are associated with neglect of the law. Seeing the value of a commandment and grieving at its neglect can coexist. -/
theorem phe (seesValue neglected weeps : Prop)
    (light : seesValue)
    (breach : neglected)
    (springs : seesValue → neglected → weeps) : weeps ∧ ¬ (seesValue → ¬ weeps) := by
  grind

/-! Psa.118.137 Psa.118.138 Psa.118.139 Psa.118.140 Psa.118.141 Psa.118.142 Psa.118.143 Psa.118.144 |  | What separates the despised young speaker from the enemies?
The singer praises justice and a refined word. His enemies forget, but he remembers despite youth, contempt and anguish. Identifying him with a forgetful enemy would assign him both attitudes to the word. -/
theorem sade (forgets enemy : Nat → Prop)
    (me : Nat)
    (charge : ∀ p, enemy p → forgets p)
    (memory : ¬ forgets me) : ¬ enemy me := by
  grind

/-! Psa.118.145 Psa.118.146 Psa.118.147 Psa.118.148 Psa.118.149 Psa.118.150 Psa.118.151 Psa.118.152 |  | How early does the whole-hearted cry occur?
The cry and the eyes wake before the morning for hope and meditation. The enemies approach wrongdoing and remain far from the law. The text locates both the cry and the watch before dawn without ordering them against each other. -/
theorem coph (cry watch dawn : Nat)
    (voice : cry < dawn)
    (eyes : watch < dawn) : max cry watch < dawn := by
  omega

/-! Psa.118.153 Psa.118.154 Psa.118.155 Psa.118.156 Psa.118.157 Psa.118.158 Psa.118.159 Psa.118.160 |  | Does the number of persecutors settle whether the singer has abandoned the testimonies?
The prayer for rescue invokes many mercies against many persecutors. The singer still reports fidelity and grief over transgression. A plurality of attackers is compatible with no departure, regardless of a numerical comparison with the mercies. -/
theorem res (enemies mercies : Nat)
    (departs : Prop)
    (opposition : 1 < enemies)
    (help : 1 < mercies)
    (fidelity : ¬ departs) : 1 < min enemies mercies ∧ ¬ (1 < enemies → departs) := by
  constructor
  · omega
  · exact fun h => fidelity (h opposition)

/-! Psa.118.161 Psa.118.162 Psa.118.163 Psa.118.164 Psa.118.165 Psa.118.166 Psa.118.167 Psa.118.168 |  | What interval does the number seven measure in this stanza?
The speaker under pressure from princes rejoices in the word and reports seven praises a day. They are daily occasions. Over a run of full days maintained at that rate, the count grows by seven with each additional day. -/
theorem sinLetter (praises : Nat → Nat)
    (start : praises 0 = 0)
    (day : ∀ n, praises (n+1) = praises n + 7) : ∀ days, praises days = 7 * days := by
  intro days
  induction days with
  | zero => exact start
  | succ n ih => rw [day,ih,Nat.mul_succ]

/-! Psa.118.169 Psa.118.170 Psa.118.171 Psa.118.172 Psa.118.173 Psa.118.174 Psa.118.175 Psa.118.176 |  | How can the last verse ask for a lost sheep to be sought after so many declarations of fidelity?
The final stanza asks for hearing, teaching, deliverance and life for praise. Its last words combine having gone astray with remembering the commandments. The image of loss does not erase the singer’s memory of what was taught. -/
theorem tau (strayed remembers seeksHelp : Prop)
    (sheep : strayed)
    (reason : remembers)
    (call : seeksHelp) : seeksHelp ∧ ¬ (strayed → ¬ remembers) := by
  grind

/-! Psa.119.1 Psa.119.2 Psa.119.3 Psa.119.4 |  | What reply is sought for speech that wounds?
A cry has already been heard. A new petition asks for rescue from the deceitful tongue. The reply names both sharp arrows and destructive coals. If both belong to the proposed answer, limiting the reply to arrows alone leaves something out. -/
theorem tongue (answer arrows coals : Prop)
    (image : answer → arrows ∧ coals) : answer → ¬ (arrows ∧ ¬ coals) := by
  grind

/-! Psa.119.4 Psa.119.5 Psa.119.6 Psa.119.7 | meshech kedar | Does the dwelling among those who hate peace make the speaker a partner in their hostility?
Meshech appears in the Hebrew parallel. In Douay the long sojourn is among the inhabitants of Cedar. The speaker describes himself as peaceable among opponents of peace. Sharing a place supplies no rule of shared intent. -/
theorem sojourner (sojourns : Nat → Catalog.Entry → Prop)
    (dwellsAmongHouse : Nat → Talmud.Person → Prop)
    (peaceful : Nat → Prop)
    (me : Nat)
    (parallel : sojourns me Catalog.meshech)
    (cedar : dwellsAmongHouse me Catalog.kedar)
    (voice : peaceful me) :
    ∃ p, sojourns p Catalog.meshech ∧ dwellsAmongHouse p Catalog.kedar ∧ peaceful p := by
  exact ⟨_,parallel,cedar,voice⟩

/-! Psa.120.1 Psa.120.2 Psa.120.3 Psa.120.4 Psa.120.5 Psa.120.6 Psa.120.7 Psa.120.8 | israel | Does the keeper’s watch leave a gap between going out and coming in?
Eyes rise to the mountains and help is attributed to the maker of heaven and earth. The keeper of Israel never sleeps. Day and night and the two directions of travel both fall within the scope of the watch. -/
theorem watch (keeperSleeps : Talmud.Person → Nat → Prop)
    (leaves returns : Nat)
    (awake : ∀ t, ¬ keeperSleeps Catalog.israel t)
    (journey : leaves ≤ returns) :
    leaves ≤ returns ∧ ¬ keeperSleeps Catalog.israel leaves ∧ ¬ keeperSleeps Catalog.israel returns ∧ ¬ ∃ t, leaves ≤ t ∧ t ≤ returns ∧ keeperSleeps Catalog.israel t := by
  grind

/-! Psa.121.1 Psa.121.2 Psa.121.3 Psa.121.4 Psa.121.5 | israel jerusalem david | Where do the tribes and the judgment seats meet?
Joy at the invitation leads to feet standing inside Jerusalem. The tribes of Israel ascend there to praise and the judgment seats of David’s house are there. The David heading is shared with the parallel. These two functions belong to one city. -/
theorem arrival (tribesGo seatsOfHouse : Talmud.Person → Catalog.Entry → Prop)
    (ascent : tribesGo Catalog.israel Catalog.jerusalem)
    (judgment : seatsOfHouse Catalog.david Catalog.jerusalem) :
    ∃ city a b, tribesGo a city ∧ seatsOfHouse b city ∧ a ≠ b := by
  exact ⟨_,_,_,ascent,judgment,by decide⟩

/-! Psa.121.5 Psa.121.6 Psa.121.7 Psa.121.8 Psa.121.9 | jerusalem | Are the welfare of the city and the welfare of neighbours competing requests?
The prayer asks peace for Jerusalem, abundance in its towers and good for the city for the sake of brethren and the house. If a neighbour loves the city, the petition for those who love her also includes that neighbour. -/
theorem peace (loves : Nat → Catalog.Entry → Prop)
    (prosper : Nat → Prop)
    (brother : Nat)
    (bond : loves brother Catalog.jerusalem)
    (wish : ∀ p, loves p Catalog.jerusalem → prosper p) :
    ∃ p, p = brother ∧ loves p Catalog.jerusalem ∧ prosper p := by
  exact ⟨_,rfl,bond,wish _ bond⟩

/-! Psa.122.1 Psa.122.2 Psa.122.3 Psa.122.4 |  | How long does the comparison with servants’ eyes hold?
Servants look toward the hands of their masters. The petitioners look to heaven amid contempt until mercy comes. For every earlier stage of the wait the comparison still applies. It does not set an upper bound on the length of the wait. -/
theorem eyes (looks : Nat → Prop)
    (mercy : Nat)
    (wait : ∀ t, t < mercy → looks t) : ∀ a b, a ≤ b → b < mercy → looks a ∧ looks b := by
  exact fun a b h k => ⟨wait a (Nat.lt_of_le_of_lt h k),wait b k⟩

/-! Psa.123.1 Psa.123.2 Psa.123.3 Psa.123.4 Psa.123.5 | david israel | What does the repeated word perhaps contribute to the flood comparison?
The song associated with David asks Israel to consider the absence of help. Swallowing by enemies and overwhelming water are pictured as possible outcomes. A possible loss under the hypothetical condition can coexist with actual escape. -/
theorem perhaps (callsHouse : Talmud.Person → Talmud.Person → Prop)
    (possibleLoss escaped : Talmud.Person → Prop)
    (heading : callsHouse Catalog.david Catalog.israel)
    (danger : possibleLoss Catalog.israel)
    (passage : escaped Catalog.israel) :
    ∃ p, callsHouse Catalog.david p ∧ possibleLoss p ∧ escaped p := by
  exact ⟨_,heading,danger,passage⟩

/-! Psa.123.4 Psa.123.5 Psa.123.6 Psa.123.7 Psa.123.8 |  | Which action makes the sparrow image one of escape?
The torrent and the teeth are followed by the snare of the fowlers. The snare breaks and the bird escapes. Failure of the trap, even if it once held the bird, supports a release from it. The closing appeal names the maker of heaven and earth. -/
theorem snare (caught broken escapes : Prop)
    (snare : caught)
    (breaks : broken)
    (release : caught → broken → escapes) : escapes ∧ ¬ (caught → ¬ escapes) := by
  grind

/-! Psa.124.1 Psa.124.2 Psa.124.3 Psa.124.4 Psa.124.5 | jerusalem israel | How do the two comparisons with Sion and its surrounding mountains differ?
Those who trust are compared to the firm mountain. Jerusalem is surrounded by mountains as the people are surrounded by protection. The fall of an unjust rod and the closing peace for Israel concern the people. The city and the house need distinct roles in the analogy. -/
theorem mountains (ring : Catalog.Entry → Prop)
    (sheltered peace : Talmud.Person → Prop)
    (hills : ring Catalog.jerusalem)
    (comparison : ring Catalog.jerusalem → sheltered Catalog.israel)
    (wish : peace Catalog.israel) : sheltered Catalog.israel ∧ peace Catalog.israel := by
  exact ⟨comparison hills,wish⟩

/-! Psa.125.1 Psa.125.2 Psa.125.3 Psa.125.4 | jerusalem negeb | Why does the southern stream appear after the account of a joyful return?
The first lines celebrate the return to Sion already experienced. A renewed plea likens restoration to a stream in the south, indexed as the Negeb. The source of the comparison is a different place heading from the city of return. -/
theorem southernStream (returnedTo : Catalog.Entry → Prop)
    (asksLikeStreamsOf : Catalog.Entry → Prop)
    (joy : returnedTo Catalog.jerusalem)
    (image : asksLikeStreamsOf Catalog.negeb) :
    ∃ a b, returnedTo a ∧ asksLikeStreamsOf b ∧ a ≠ b := by
  exact ⟨_,_,joy,image,by decide⟩

/-! Psa.125.4 Psa.125.5 Psa.125.6 Psa.125.7 |  | What persists through the change from weeping to joy?
The goers carry seed and weep. The returning reapers carry sheaves in joy. Giving the same person two stages preserves the identity of the worker without identifying the two loads or the two moods. -/
theorem sheaves (sows reaps : Nat → Nat → Prop)
    (early late : Nat)
    (worker : Nat)
    (outward : sows worker early)
    (inward : reaps worker late)
    (season : early < late) : ∃ p a b, a ≠ b ∧ sows p a ∧ reaps p b := by
  exact ⟨worker,_,_,Nat.ne_of_lt season,outward,inward⟩

/-! Psa.126.1 Psa.126.2 | solomon | Does the warning about the builder make labour unnecessary?
The song associated with Solomon says builders labour in vain unless the Lord builds, and applies a parallel condition to the watchman. These are necessary conditions. From fruitful work and an effective watch both required conditions can be inferred. -/
theorem building (lordBuildsFor lordWatchesFor labourUseful watchUseful : Talmud.Person → Prop)
    (house : ¬ lordBuildsFor Catalog.solomon → ¬ labourUseful Catalog.solomon)
    (city : ¬ lordWatchesFor Catalog.solomon → ¬ watchUseful Catalog.solomon) :
    labourUseful Catalog.solomon ∧ watchUseful Catalog.solomon → lordBuildsFor Catalog.solomon ∧ lordWatchesFor Catalog.solomon := by
  grind

/-! Psa.126.2 Psa.126.3 Psa.126.4 Psa.126.5 |  | What is gained by comparing children to arrows?
The singer moves from sleep as a gift to children as an inheritance. The image of a full supply is followed by confidence at the gate. The comparison treats children as a source of support. If two different children each supply help, the household has two sources of help in the confrontation. -/
theorem arrows (child helps : Nat → Prop)
    (family : ∃ a b, a ≠ b ∧ child a ∧ child b)
    (image : ∀ p, child p → helps p) : ∃ a b, a ≠ b ∧ helps a ∧ helps b := by
  obtain ⟨a,b,h,x,y⟩ := family
  exact ⟨a,b,h,image _ x,image _ y⟩

/-! Psa.127.1 Psa.127.2 Psa.127.3 Psa.127.4 Psa.127.5 Psa.127.6 | jerusalem israel | How far does the blessing around the table extend?
The one who fears and walks in the way eats the fruit of labour. The vine and household lead to a blessing out of Sion, children’s children and peace for Israel. The new generation lies two parent-child steps from the worker. -/
theorem household (child : Nat → Nat → Prop)
    (fromCity : Catalog.Entry → Nat → Prop)
    (peace : Talmud.Person → Prop)
    (worker : Nat)
    (blessing : fromCity Catalog.jerusalem worker)
    (family : ∃ c g, child c worker ∧ child g c)
    (ending : peace Catalog.israel) :
    ∃ p c g, fromCity Catalog.jerusalem p ∧ child c p ∧ child g c ∧ peace Catalog.israel := by
  grind

/-! Psa.128.1 Psa.128.2 Psa.128.3 Psa.128.4 Psa.128.5 | israel jerusalem | Does the number of attacks establish victory over the speaker?
Israel is asked to recall repeated opposition from youth and an injured back. The attacks have not prevailed. The prayer then concerns those who hate Sion. Many assaults and failure to prevail belong to a single testimony. -/
theorem often (attacks : Talmud.Person → Nat)
    (overcome : Talmud.Person → Prop)
    (hated : Catalog.Entry → Prop)
    (repeated : 1 < attacks Catalog.israel)
    (survival : ¬ overcome Catalog.israel)
    (city : hated Catalog.jerusalem) :
    hated Catalog.jerusalem ∧ ¬ ∀ p, 1 < attacks p → overcome p := by
  grind

/-! Psa.128.5 Psa.128.6 Psa.128.7 Psa.128.8 |  | Why can no handful be gathered from the grass on the roof?
The comparison with those who hate Sion turns on grass withering before it is plucked. The mower and binder have no sheaf and the passer-by utters no harvest blessing. If a viable handful requires cutting before withering, the stated order excludes it. -/
theorem roofGrass (wither cut : Nat)
    (handful : Prop)
    (grass : wither < cut)
    (need : handful → cut ≤ wither) : ¬ handful := by
  grind

end Bible.PsalmsAlphabet

import Bible.Catalog
import Bible.IsaiahIslands

namespace Bible.IsaiahGlory

/-! Isa.61.1 Isa.61.2 Isa.61.3 | jerusalem | How do the three exchanges specify comfort for the mourners in Sion?
The anointed speaker proclaims release and a time of comfort. The crown, oil and garment are assigned to different losses. The three gifts do not repeat a single pair of labels. -/
theorem exchange (comforts : Catalog.Entry → Prop)
    (word : comforts Catalog.jerusalem) :
    let changes := [("ashes","crown"),("mourning","oil of joy"),("spirit of grief","garment of praise")]
  comforts Catalog.jerusalem ∧ (changes.map Prod.fst).Nodup ∧ (changes.map Prod.snd).Nodup ∧ changes.length = 3 := by
  exact ⟨word,by decide⟩

/-! Isa.61.4 Isa.61.5 Isa.61.6 Isa.61.7 | gentile | Does a double share mean adding two shares to the original?
Rebuilding the old wastes, work by strangers and the wealth of the Gentiles precede the promise of double in the land. Taking a single portion as the unit, doubling gives one additional unit. A total of three exceeds it whenever the portion is positive. -/
theorem portion (wealthOf : Catalog.Entry → Prop)
    (goods : wealthOf Catalog.gentile)
    (portion : Nat)
    (positive : 0 < portion) :
    wealthOf Catalog.gentile ∧ 2 * portion - portion = portion ∧ 2 * portion < 3 * portion := by
  exact ⟨goods,by omega⟩

/-! Isa.61.8 Isa.61.9 Isa.61.10 Isa.61.11 | gentile | How does recognition of the descendants fit the image of a sprouting garden?
The covenant and judgment are followed by the recognition of a blessed seed among the Gentiles. The singer then compares the public appearance of justice and praise with growth from seed. An observer who recognizes that seed defeats the claim that its blessing stays hidden from everyone. -/
theorem seed (among : Nat → Catalog.Entry → Prop)
    (seesBlessing : Nat → Prop)
    (publicSign : ∃ p, among p Catalog.gentile ∧ seesBlessing p) :
    ¬ ∀ p, among p Catalog.gentile → ¬ seesBlessing p := by
  grind

/-! Isa.62.1 Isa.62.2 Isa.62.3 Isa.62.4 Isa.62.5 | jerusalem gentile | Which new designation belongs to the city and which to its land?
The Gentiles see the glory of Jerusalem and a new name is announced. The city once called Forsaken receives a name of delight. The land once called Desolate is called inhabited. Using separate fields preserves both changes for the same city. -/
theorem names (seenBy : Catalog.Entry → Catalog.Entry → Prop)
    (light : seenBy Catalog.jerusalem Catalog.gentile) :
    let former := (Catalog.jerusalem,"Forsaken","Desolate")
  let later := (Catalog.jerusalem,"My pleasure in her","inhabited")
  seenBy Catalog.jerusalem Catalog.gentile ∧ former.1 = later.1 ∧ former.2.1 ≠ later.2.1 ∧ former.2.2 ≠ later.2.2 := by
  exact ⟨light,by decide⟩

/-! Isa.62.6 Isa.62.7 | jerusalem | What does the instruction to give no silence require before Jerusalem is established?
Watchmen are set by day and by night. The appeal continues until the city is made a praise. Dividing each earlier day into two watches leaves no unassigned night in that interval. -/
theorem watch (established : Catalog.Entry → Nat)
    (call : Nat → Bool → Prop)
    (watchers : ∀ d, d < established Catalog.jerusalem → call d false ∧ call d true) :
    ∀ d, d < established Catalog.jerusalem → ∀ watch, call d watch := by
  intro d h w
  cases w
  · exact (watchers d h).1
  · exact (watchers d h).2

/-! Isa.62.8 Isa.62.9 |  | Who receives the wine after the oath about the harvest?
The oath excludes foreigners drinking the wine for which others laboured. The gatherers themselves drink in the holy courts. If grower and drinker are recorded for one parcel, the pledge excludes a transfer to a stranger in that case. -/
theorem vintage (gathers drinks foreigner : Nat → Prop)
    (harvest : ∀ p, gathers p → drinks p)
    (oath : ∀ p, foreigner p → ¬ drinks p) : ∀ p, gathers p → ¬ foreigner p := by
  grind

/-! Isa.62.10 Isa.62.11 Isa.62.12 | jerusalem | Who receives the announcement after the road is cleared?
Preparation at the gates and a signal for the peoples precede the word to the daughter of Sion. The people are called redeemed. The city is called sought after. In the pairing of city titles the latter rules out the former designation Forsaken. -/
theorem sought (told sought forsaken : Catalog.Entry → Prop)
    (message : told Catalog.jerusalem)
    (name : sought Catalog.jerusalem ∧ ¬ forsaken Catalog.jerusalem) :
    ¬ (∀ c, told c → sought c → forsaken c) := by
  grind

/-! Isa.63.1 Isa.63.2 Isa.63.3 Isa.63.4 Isa.63.5 Isa.63.6 | edom bozrah gentile | Who accompanies the figure coming from Edom with garments from Bosra?
The question about dyed clothing is answered by the image of the winepress trodden alone. The speaker says that none of the nations helped and his own arm saved. Any proposed helper drawn from those nations would contradict that answer. -/
theorem winepress (comesFrom : Catalog.Entry → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (helps : Nat → Prop)
    (origin : comesFrom Catalog.edom ∧ comesFrom Catalog.bozrah)
    (alone : ∀ p, among p Catalog.gentile → ¬ helps p) :
    comesFrom Catalog.edom ∧ comesFrom Catalog.bozrah ∧ ¬ ∃ p, among p Catalog.gentile ∧ helps p := by
  grind

/-! Isa.63.7 Isa.63.8 Isa.63.9 Isa.63.10 | israel | Does being carried in former days rule out a later revolt?
The speaker recalls mercy to the house of Israel and the angel’s rescue. The people subsequently grieve the spirit and encounter opposition. Their former rescue therefore cannot imply that they never rebel. -/
theorem carried (saved rebelled : Talmud.Person → Nat → Prop)
    (early late : Nat)
    (story : saved Catalog.israel early ∧ rebelled Catalog.israel late)
    (order : early < late) : ¬ (∀ h t, saved h t → ∀ u, t < u → ¬ rebelled h u) := by
  grind

/-! Isa.63.11 Isa.63.12 Isa.63.13 Isa.63.14 | moses | How does the recollection of Moses connect the divided waters with safe passage?
The questions recall the leading of Moses and the division of the waters. The travellers go through the deep like a horse that does not stumble. The comparison concerns safe movement. It need not supply a horse as the means of crossing. -/
theorem deep (leads divides : Talmud.Person → Prop)
    (goThrough stumble : Prop)
    (memory : leads Catalog.moses ∧ divides Catalog.moses)
    (way : goThrough ∧ ¬ stumble) :
    leads Catalog.moses ∧ divides Catalog.moses ∧ ∃ onHorse : Prop, goThrough ∧ ¬ stumble ∧ ¬ onHorse := by
  exact ⟨memory.1,memory.2,False,way.1,way.2,id⟩

/-! Isa.63.15 Isa.63.16 Isa.63.17 Isa.63.18 Isa.63.19 | abraham israel | Whose recognition does the prayer rely on when it calls for a return?
The appeal asks for compassion over a violated sanctuary and calls the Lord father. It says that Abraham and Israel do not know the speakers. The invocation can therefore be made without the ancestors’ recognition. -/
theorem father (knows : Talmud.Person → Prop)
    (invoke : Prop)
    (prayer : invoke)
    (line : ¬ knows Catalog.abraham ∧ ¬ knows Catalog.israel) :
    ¬ (invoke → knows Catalog.abraham ∨ knows Catalog.israel) := by
  grind

/-! Isa.64.1 Isa.64.2 Isa.64.3 Isa.64.4 |  | Is the opening request the only occasion on which the mountains melt in the passage?
The plea pictures mountains melting and waters burning at a descent. A past descent with melting mountains is then recalled. Recalling the precedent need not settle when the requested descent will take place. -/
theorem mountains (past request : Nat)
    (descends melts : Nat → Prop)
    (memory : descends past ∧ melts past)
    (before : past < request) : ∃ t, t < request ∧ descends t ∧ melts t := by
  exact ⟨_,before,memory⟩

/-! Isa.64.5 Isa.64.6 Isa.64.7 Isa.64.8 Isa.64.9 |  | What relation is still claimed after the people confess their impurity?
The confession speaks of withering leaves, neglected prayer and iniquity. The appeal to the potter nevertheless calls everyone the work of his hands. Being fashioned by the same maker therefore cannot be restricted to people who claim purity. -/
theorem clay (among impure formed : Nat → Prop)
    (confession : ∃ p, among p ∧ impure p)
    (potter : ∀ p, among p → formed p) : ¬ (∀ p, formed p → ¬ impure p) := by
  grind

/-! Isa.64.10 Isa.64.11 Isa.64.12 | jerusalem | Do the parallel names of the city require two destroyed sanctuaries?
Sion and Jerusalem appear in the lament over the city of the sanctuary. A single house formerly used for praise is reported burned. Under the shared city key both descriptions can refer to one site. -/
theorem desolate (sion city : Catalog.Entry)
    (first : sion = Catalog.jerusalem)
    (second : city = Catalog.jerusalem)
    (burned : Catalog.Entry → Prop)
    (house : burned city) : sion = city ∧ burned sion := by
  grind

/-! Isa.65.1 Isa.65.2 Isa.65.3 Isa.65.4 Isa.65.5 |  | Do outstretched hands guarantee that the hearer responds?
Those who had not asked are said to find, while another people meets an all-day invitation with defiance. The ensuing charge names gardens, graves and claims of superior purity. Long opportunity alone fails as a sufficient condition for obedience. -/
theorem hands (invited responds : Nat → Prop)
    (day : ∃ p, invited p ∧ ¬ responds p) : ¬ (∀ p, invited p → responds p) := by
  grind

/-! Isa.65.6 Isa.65.7 Isa.65.8 |  | How can judgment on the recorded wrongs spare part of the cluster?
The comparison asks that a cluster containing a blessing be spared. Preserving even one grain on that ground already excludes destroying the whole. It need not acquit every member of wrongdoing. -/
theorem cluster (inCluster blessing destroyed : Nat → Prop)
    (grain : ∃ p, inCluster p ∧ blessing p)
    (spare : ∀ p, blessing p → ¬ destroyed p) : ¬ (∀ p, inCluster p → destroyed p) := by
  grind

/-! Isa.65.9 Isa.65.10 | israel judah sharon achor-valley | Which two uses of land accompany the promise of an inheritance?
A seed comes from Jacob and a possessor from Juda. The plains, indexed as Saron, provide folds and the valley of Achor a resting place for herds. A single promise to those seeking the Lord includes two distinct locations. -/
theorem folds (seed possessor : Talmud.Person → Prop)
    (folds rest : Catalog.Entry → Prop)
    (heirs : seed Catalog.israel ∧ possessor Catalog.judah)
    (pasture : folds Catalog.sharon ∧ rest Catalog.«achor-valley») :
    seed Catalog.israel ∧ possessor Catalog.judah ∧ ∃ a b, a ≠ b ∧ folds a ∧ rest b := by
  exact ⟨heirs.1,heirs.2,_,_,by decide,pasture⟩

/-! Isa.65.11 Isa.65.12 Isa.65.13 Isa.65.14 |  | Whose thirst contrasts with the servants’ drink?
Those who forsake the mountain and set a table for fortune are charged with failing to answer. Hunger and thirst are contrasted with food, drink and rejoicing for the servants. If drinking here means having one’s thirst supplied, the two groups cannot overlap in that condition. -/
theorem thirst (serves refuses satisfied : Nat → Prop)
    (drink : ∀ p, serves p → satisfied p)
    (thirst : ∀ p, refuses p → ¬ satisfied p) : ¬ ∃ p, serves p ∧ refuses p := by
  grind

/-! Isa.65.15 Isa.65.16 Isa.65.17 Isa.65.18 Isa.65.19 | jerusalem | What is replaced when the former troubles pass from memory?
A name left for a curse and a different name for the servants precede the new heavens and earth. Jerusalem is made a place of joy where crying is no longer heard. Reusing the abandoned name as the promised other name would defeat that qualification. -/
theorem newName (old fresh : String)
    (different : fresh ≠ old)
    (joy crying : Catalog.Entry → Prop)
    (city : joy Catalog.jerusalem ∧ ¬ crying Catalog.jerusalem) :
    joy Catalog.jerusalem ∧ ¬ crying Catalog.jerusalem ∧ (old,Catalog.jerusalem) ≠ (fresh,Catalog.jerusalem) := by
  exact ⟨city.1,city.2,fun h => different (congrArg Prod.fst h.symm)⟩

/-! Isa.65.20 |  | Does the shared age assign the same judgment to child and sinner?
A hundred years is assigned to the child dying and to the sinner under a curse. Equality of the two ages does not by itself imply an identical verdict. A model with two subjects of one age can assign a predicate to only one. -/
theorem hundred :
    ∃ years : Bool → Nat, ∃ cursed : Bool → Prop, years true = 100 ∧ years false = 100 ∧ cursed true ∧ ¬ cursed false := by
  exact ⟨fun _ => 100,fun b => b = true,rfl,rfl,rfl,by decide⟩

/-! Isa.65.21 Isa.65.22 Isa.65.23 |  | Which displacement is excluded in the promise about building and planting?
The builders occupy their houses and the planters eat the fruit. For each of these two kinds of work, the text denies the case where another takes the result in place of the worker. This preserves the connection between labour and its benefit. -/
theorem labour (labours benefits : Nat → Bool → Prop)
    (house : ∀ p, labours p false → benefits p false)
    (vine : ∀ p, labours p true → benefits p true) :
    ∀ p task, labours p task → benefits p task := by
  intro p task
  cases task
  · exact house p
  · exact vine p

/-! Isa.65.24 |  | How early does the hearing precede the end of the call?
The promise gives hearing before the call and during speech. Comparing only the times of hearing and calling, the first hearing must precede the end even for a very short call. -/
theorem answer (hearing call finish : Nat)
    (before : hearing < call)
    (duration : call ≤ finish) : hearing < finish ∧ ¬ finish ≤ hearing := by
  omega

/-! Isa.65.25 Isa.11.6 Isa.11.7 Isa.11.8 Isa.11.9 |  | How do the two mountain scenes agree about the wolf and lamb?
The first describes the pair dwelling together and the second feeding together. Both exclude injury throughout the holy mountain. If the pair is there in each account, the common exclusion applies in both scenes even though the named activity changes. -/
theorem wolfAndLamb (present harms : Bool → Nat → Prop)
    (wolf lamb : Nat)
    (pair : ∀ scene, present scene wolf ∧ present scene lamb)
    (peace : ∀ scene p, present scene p → ¬ harms scene p) :
    ∀ scene, ¬ harms scene wolf ∧ ¬ harms scene lamb := by
  exact fun s => ⟨peace s _ (pair s).1,peace s _ (pair s).2⟩

/-! Isa.66.1 Isa.66.2 Isa.66.3 Isa.66.4 |  | What fails if sacrifice by itself is treated as sufficient for a response to the call?
The questions about building a house lead to the humble hearer. Ritual acts appear beside condemned acts, and the charge is that no one answered when called. A worshipper who sacrifices but does not answer supplies the counterexample. -/
theorem house (offers answers : Nat → Prop)
    (exampleOfRefusal : ∃ p, offers p ∧ ¬ answers p) : ¬ (∀ p, offers p → answers p) := by
  grind

/-! Isa.66.5 Isa.66.6 |  | Whose predicted joy conflicts with the outcome for those who exclude their brothers?
The hearers who tremble are put out by their brothers. The latter are to be confounded as the voice of recompense sounds from the temple. If joy and that shame exclude one another at this time, the two outcomes cannot be assigned to one party. -/
theorem voices (joy ashamed : Nat → Prop)
    (hearer excluder : Nat)
    (promise : joy hearer)
    (answer : ashamed excluder)
    (apart : ∀ x, ashamed x → ¬ joy x) : hearer ≠ excluder := by
  grind

/-! Isa.66.7 Isa.66.8 Isa.66.9 | jerusalem | What order makes the question about the birth of a nation so striking?
The first image places the birth before labour. The next question compresses Sion’s bringing forth into a day. If both events fall within the day and birth comes first, the usual strict reverse order cannot also hold for those same two events. -/
theorem birthOrder (born : Catalog.Entry → Nat)
    (start labour finish : Nat)
    (day : start ≤ born Catalog.jerusalem ∧ labour < finish)
    (early : born Catalog.jerusalem < labour) :
    start < labour ∧ born Catalog.jerusalem < finish ∧ ¬ labour ≤ born Catalog.jerusalem := by
  omega

/-! Isa.66.10 Isa.66.11 Isa.66.12 Isa.66.13 Isa.66.14 | jerusalem gentile | How does the river of peace connect the nations to comfort in Jerusalem?
Mourners are called to rejoice with the city. Peace is pictured as a river and the glory of the Gentiles as a torrent. The location where comfort is promised is the same city receiving both. The two comparisons keep their different subjects. -/
theorem riverOfPeace (river comforts : Catalog.Entry → Prop)
    (torrent : Catalog.Entry → Catalog.Entry → Prop)
    (peace : river Catalog.jerusalem)
    (glory : torrent Catalog.gentile Catalog.jerusalem)
    (mother : comforts Catalog.jerusalem) :
    ∃ city, river city ∧ torrent Catalog.gentile city ∧ comforts city := by
  exact ⟨_,peace,glory,mother⟩

/-! Isa.66.14 Isa.66.15 Isa.66.16 Isa.66.17 Isa.66.18 |  | Why can those calling themselves clean still appear among the judged?
The contrast between servants and enemies is followed by the whirlwind and judgment by fire. Those purifying themselves in the gardens are included in the charge. A claim of purity is insufficient to exclude its maker from that judgment. -/
theorem gardens (claimsClean judged : Nat → Prop)
    (gardens : ∃ p, claimsClean p ∧ judged p) : ¬ (∀ p, claimsClean p → ¬ judged p) := by
  grind

/-! Isa.66.18 Isa.66.19 | gentile africa lydia-region italy greece tarshish libya lud tubal | Which destination key agrees across both lists sent to the Gentiles?
The English, Italian and Latin editions give sea, Africa, Lydia, Italy and Greece before the distant islands. The Hebrew and Russian lists use Tharsis, Pul, Lud, Tubal and Javan. Comparing the five directory slots gives exactly one equal key, Greece in the last slot. The Hebrew Lud has a person key with a Bible prefix. The positional comparison makes no claim of geographical identity for the other pairs. -/
theorem fiveSlots (sentTo : Catalog.Entry → Prop)
    (mission : sentTo Catalog.gentile) :
    let west := ["",Catalog.africa.slug,Catalog.«lydia-region».slug,Catalog.italy.slug,Catalog.greece.slug]
  let east := [Catalog.tarshish.slug,Catalog.libya.slug,(Catalog.lud.slug.drop 6).toString,Catalog.tubal.slug,Catalog.greece.slug]
  sentTo Catalog.gentile ∧ IsaiahIslands.readings IsaiahIslands.en = west ∧ IsaiahIslands.readings IsaiahIslands.it = west ∧ IsaiahIslands.readings IsaiahIslands.la = west ∧ IsaiahIslands.readings IsaiahIslands.he = east ∧ IsaiahIslands.readings IsaiahIslands.ru = east ∧ ((west.zip east).filter (fun p => p.1 == p.2)) = [(Catalog.greece.slug,Catalog.greece.slug)] := by
  exact ⟨mission,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! Isa.66.19 Isa.66.20 Isa.66.21 | gentile jerusalem israel levi | Which way does the movement run after the envoys depart for the distant islands?
The saved go out to the nations and the brethren are brought to Jerusalem. The children of Israel carrying an offering provide the comparison for the return. The ensuing selection for service mentions Levites. No particular mode of transport determines who is selected. -/
theorem returning (sent arrivals : Catalog.Entry → Prop)
    (offeringBy serviceOf : Talmud.Person → Prop)
    (outward : sent Catalog.gentile)
    (home : arrivals Catalog.jerusalem)
    (comparison : offeringBy Catalog.israel)
    (levites : serviceOf Catalog.levi) :
    offeringBy Catalog.israel ∧ serviceOf Catalog.levi ∧ ∃ a b, a ≠ b ∧ sent a ∧ arrivals b := by
  exact ⟨comparison,levites,_,_,by decide,outward,home⟩

/-! Isa.66.22 Isa.66.23 Isa.66.24 |  | What continues through the recurring months and sabbaths at the close?
The new heavens and earth provide the comparison for the endurance of the name and seed. Worship recurs month by month and sabbath by sabbath before the final sight of the transgressors. On either count a next observance rules out a last one. -/
theorem standing (worship : Bool → Nat → Prop)
    (next : ∀ calendar n, worship calendar (n+1)) :
    ∀ calendar, ¬ ∃ finalDay, ∀ n, finalDay < n → ¬ worship calendar n := by
  exact fun c ⟨d,h⟩ => h (d+1) (Nat.lt_succ_self d) (next c d)

end Bible.IsaiahGlory

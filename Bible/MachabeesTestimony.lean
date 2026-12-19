import Bible.Catalog

namespace Bible.MachabeesTestimony

/-! 2Ma.6.1 2Ma.6.2 2Ma.6.3 2Ma.6.4 2Ma.6.5 2Ma.6.6 | antioch judah jerusalem zeus gerizim-mount | How many sites are affected by the two renaming orders?
An agent from Antioch is sent to compel the Jews to leave their laws. Jerusalem and Gazarim are assigned different titles of Jupiter. The account then describes illicit uses of the temple and altar and the suppression of public observance. A shared divine name does not identify the two sites. -/
theorem twoTitles (sentAgainst : Catalog.Entry → Talmud.Person → Prop)
    (title : Catalog.Entry → Catalog.Entry → String)
    (order : sentAgainst Catalog.antioch Catalog.judah)
    (one : title Catalog.jerusalem Catalog.zeus = "Olympius")
    (two : title Catalog.«gerizim-mount» Catalog.zeus = "Hospitalis") :
    ∃ g, sentAgainst Catalog.antioch g ∧ title Catalog.jerusalem Catalog.zeus ≠ title Catalog.«gerizim-mount» Catalog.zeus := by
  refine ⟨_,order,?_⟩
  rw [one,two]
  decide

/-! 2Ma.6.6 2Ma.6.7 2Ma.6.8 2Ma.6.9 2Ma.6.10 2Ma.6.11 | ptolemeans judah philip-phrygian | Does the lack of open profession show that all observance ceased?
Compulsory participation in the king’s birthday and the feast of Bacchus is followed by a wider decree urged by the Ptolemeans. Two mothers suffer for circumcision. Philip discovers some observing the sabbath in caves. Their case distinguishes absence of public profession from absence of practice. -/
theorem privateObservance (urges : Catalog.Entry → Talmud.Person → Prop)
    (finds : Talmud.Person → Nat → Prop)
    (publicFaith keeps : Nat → Prop)
    (order : urges Catalog.ptolemeans Catalog.judah)
    (hidden : ∀ p, ¬ publicFaith p)
    (caves : ∃ p, finds Catalog.«philip-phrygian» p ∧ keeps p) :
    ∃ g p, urges g Catalog.judah ∧ finds Catalog.«philip-phrygian» p ∧ keeps p ∧ ¬ publicFaith p := by
  obtain ⟨p,f,k⟩ := caves
  exact ⟨_,p,order,f,k,hidden p⟩

/-! 2Ma.6.12 2Ma.6.13 2Ma.6.14 2Ma.6.15 2Ma.6.16 2Ma.6.17 |  | What inference about adversity does the narrator interrupt the story to reject?
The aside asks readers to understand early punishment as correction before sins reach their full measure. It explicitly joins chastisement to continuing mercy. Under that account, chastisement suffices for neither abandonment nor the withdrawal of mercy. -/
theorem interruption (chastised abandoned mercy : Prop)
    (actual : chastised)
    (assurance : mercy ∧ ¬ abandoned) : ¬ (chastised → abandoned) ∧ ¬ (chastised → ¬ mercy) := by
  grind

/-! 2Ma.6.18 2Ma.6.19 2Ma.6.20 2Ma.6.21 2Ma.6.22 2Ma.6.23 2Ma.6.24 2Ma.6.25 | eleazar-scribe | Why does changing the meat fail to answer Eleazar’s objection?
The ninety-year-old scribe refuses the forbidden food. Friends offer lawful meat under the appearance of compliance. He sees a danger of deceiving younger people. Even with lawful food, a rule excluding misleading appearances rules out the proposed display. -/
theorem appearances (age : Talmud.Person → Nat)
    (lawful display deceives acceptable : Talmud.Person → Prop)
    (years : age Catalog.«eleazar-scribe» = 90)
    (substitution : lawful Catalog.«eleazar-scribe»)
    (danger : display Catalog.«eleazar-scribe» → deceives Catalog.«eleazar-scribe»)
    (standard : acceptable Catalog.«eleazar-scribe» → ¬ deceives Catalog.«eleazar-scribe») :
    ∃ p, age p = 90 ∧ lawful p ∧ (display p → ¬ acceptable p) := by
  exact ⟨_,years,substitution,fun d a => standard a (danger d)⟩

/-! 2Ma.6.26 2Ma.6.27 2Ma.6.28 2Ma.6.29 2Ma.6.30 2Ma.6.31 |  | What difference does Eleazar draw between the present penalty and divine judgment?
He could evade the immediate punishment but denies escape from God whether alive or dead. He chooses what he hopes will be an example. His final contrast of bodily pain with willingness and the narrator’s closing tribute place both descriptions in the same person. -/
theorem twoJudgments (alive escapes pain willing : Prop)
    (inLife : alive → ¬ escapes)
    (inDeath : ¬ alive → ¬ escapes)
    (words : pain ∧ willing) : ¬ escapes ∧ ¬ (pain → ¬ willing) := by
  grind

/-! 2Ma.7.1 2Ma.7.2 2Ma.7.3 2Ma.7.4 2Ma.7.5 2Ma.7.6 | moses | How many of the family can join in the exhortation during the first ordeal?
Seven brothers and their mother are apprehended. The eldest answers for them and suffers first while the others and the mother encourage one another with words attributed to Moses. Removing the first speaker leaves six brothers and their mother. -/
theorem canticle (cites : Talmud.Person → Prop)
    (sons rest : Nat)
    (verse : cites Catalog.moses)
    (count : sons = 7)
    (apart : rest + 1 = sons) : ∃ p, cites p ∧ rest = 6 ∧ rest + 1 = 7 := by
  exact ⟨_,verse,by omega,by omega⟩

/-! 2Ma.7.7 2Ma.7.8 2Ma.7.9 2Ma.7.10 2Ma.7.11 2Ma.7.12 2Ma.7.13 2Ma.7.14 |  | Which hope is shared by the second, third and fourth brothers?
The second contrasts loss of present life with resurrection. The third expects the return of what he received from heaven. The fourth distinguishes the hope of being raised to life from the prospect he predicts for the king. These statements allow the same expectation of restoration among the brothers without extending it to their persecutor. -/
theorem restoration (second third fourth king : Nat)
    (expectsLife expectsRestoration : Nat → Prop)
    (answers : expectsLife second ∧ expectsRestoration third ∧ expectsLife fourth)
    (meaning : ∀ p, expectsLife p → expectsRestoration p)
    (contrastLife : ¬ expectsLife king) :
    expectsRestoration second ∧ expectsRestoration third ∧ expectsRestoration fourth ∧ fourth ≠ king := by
  grind

/-! 2Ma.7.15 2Ma.7.16 2Ma.7.17 2Ma.7.18 2Ma.7.19 |  | Does the sixth brother’s confession exempt the king from judgment?
The fifth admits the ruler’s present power while warning of judgment. The sixth attributes suffering to his people’s sins and still predicts punishment for one who fights against God. The confession and warning together defeat the inference that only one party can be accountable. -/
theorem sixth (presentPower ownFault kingLiable : Prop)
    (fifth : presentPower)
    (sixth : ownFault ∧ kingLiable) : ¬ (presentPower → ownFault → ¬ kingLiable) := by
  grind

/-! 2Ma.7.20 2Ma.7.21 2Ma.7.22 2Ma.7.23 |  | What distinction underlies the mother’s encouragement to her seven sons?
The mother speaks to each in her own language. She denies that she gave them breath or formed their limbs and grounds hope of restoration in the Creator. For any one of the seven, the denied source and the source credited with formation cannot be identical. -/
theorem creation (mother creator : Nat)
    (formed restores : Nat → Fin 7 → Prop)
    (denial : ∀ s, ¬ formed mother s)
    (source : ∀ s, formed creator s)
    (hope : ∀ s, formed creator s → restores creator s) :
    mother ≠ creator ∧ ∀ s, restores creator s := by
  exact ⟨fun e => denial 0 (e.symm ▸ source 0),fun s => hope s (source s)⟩

/-! 2Ma.7.24 2Ma.7.25 2Ma.7.26 2Ma.7.27 2Ma.7.28 2Ma.7.29 2Ma.7.30 | antiochus-illustrious moses | Did the mother’s agreement to counsel her youngest son oblige her to endorse the king’s offer?
Antiochus offers riches and friendship on abandonment of the ancestral laws. The mother agrees to speak, recalls bearing and nursing her son and urges trust in the Creator. The son openly chooses the law given through Moses. Actual counsel therefore coexists with rejection of the king’s command. -/
theorem counsel (offers obeys : Talmud.Person → Prop)
    (counsels : Prop)
    (promise : offers Catalog.«antiochus-illustrious»)
    (words : counsels)
    (decision : obeys Catalog.moses ∧ ¬ obeys Catalog.«antiochus-illustrious») :
    obeys Catalog.moses ∧ ¬ ∀ p, offers p → counsels → obeys p := by
  exact ⟨decision.1,fun h => decision.2 (h _ promise words)⟩

/-! 2Ma.7.31 2Ma.7.32 2Ma.7.33 2Ma.7.34 2Ma.7.35 2Ma.7.36 2Ma.7.37 2Ma.7.38 | hebrews | How does the youngest brother combine correction of the people with judgment of the oppressor?
The address names the injuries to the Hebrews and admits the people’s sins. The brother expects brief chastisement followed by reconciliation, contrasts his brothers’ short pain with life under the covenant and petitions for mercy. Ending the people’s punishment need not cancel judgment on the ruler. -/
theorem temporary (injured reconciled : Catalog.Entry → Prop)
    (liable : Prop)
    (harm : injured Catalog.hebrews)
    (hope : reconciled Catalog.hebrews)
    (warning : liable) : ∃ g, injured g ∧ reconciled g ∧ ¬ (reconciled g → ¬ liable) := by
  exact ⟨_,harm,hope,fun h => h hope warning⟩

/-! 2Ma.7.20 2Ma.7.39 2Ma.7.40 2Ma.7.41 2Ma.7.42 |  | How can the mother witness all seven deaths and herself be last?
The closing notice reports the youngest’s death after the king’s anger and places the mother’s death after the sons. Earlier the seven deaths fall within one day. Within the ordering of events, any witness before each son’s death must also precede hers. The day of her own death need not be calculated. -/
theorem order (death witness : Fin 7 → Nat)
    (mother : Nat)
    (sees : ∀ i, witness i ≤ death i)
    (last : ∀ i, death i < mother) : ∀ i, witness i < mother := by
  exact fun i => Nat.lt_of_le_of_lt (sees i) (last i)

/-! 2Ma.8.1 2Ma.8.2 2Ma.8.3 2Ma.8.4 2Ma.8.5 2Ma.8.6 2Ma.8.7 2Ma.8.8 2Ma.8.16 | machabeus judah philip-phrygian ptolemee-governor celesyria phoenicia | Are the two companies counted at the same stage?
Judas initially assembles six thousand from the Jewish community. Prayer and the account of his night operations precede Philip’s appeal to Ptolemee of Celesyria and Phenicia. The later exhortation addresses seven thousand. The difference is a thousand, without a claim about who joined or left. -/
theorem twoMusteringCounts (first later : Talmud.Person → Nat)
    (drawsFrom appealsTo : Talmud.Person → Talmud.Person → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (assembly : drawsFrom Catalog.machabeus Catalog.judah)
    (progress : first Catalog.machabeus = 6000 ∧ later Catalog.machabeus = 7000)
    (letter : appealsTo Catalog.«philip-phrygian» Catalog.«ptolemee-governor»)
    (region : rules Catalog.«ptolemee-governor» Catalog.celesyria ∧ rules Catalog.«ptolemee-governor» Catalog.phoenicia) :
    ∃ p g, drawsFrom p Catalog.judah ∧ appealsTo Catalog.«philip-phrygian» g ∧ (rules g Catalog.celesyria ∧ rules g Catalog.phoenicia) ∧ later p = first p + 1000 := by
  exact ⟨_,_,assembly,letter,region,by omega⟩

/-! 2Ma.8.9 2Ma.8.10 2Ma.8.11 2Ma.8.12 2Ma.8.34 2Ma.8.35 2Ma.8.36 | nicanor-ma patroclus gorgias romans judah machabeus | What would Nicanor’s price have required to meet his target?
Nicanor son of Patroclus, joined by Gorgias, invites coastal buyers at ninety Jewish captives per talent to cover two thousand talents for Rome. At the quoted rate that plan requires 180,000 captives. Judas warns his people and the ending reports Nicanor’s flight. This is a calculation of the proposed terms alone. -/
theorem proposedSale (son joinedBy warns : Talmud.Person → Talmud.Person → Prop)
    (tribute : Talmud.Person → Catalog.Entry → Nat)
    (rate : Talmud.Person → Talmud.Person → Nat)
    (kin : son Catalog.«nicanor-ma» Catalog.patroclus ∧ joinedBy Catalog.«nicanor-ma» Catalog.gorgias)
    (plan : tribute Catalog.«nicanor-ma» Catalog.romans = 2000 ∧ rate Catalog.«nicanor-ma» Catalog.judah = 90)
    (notice : warns Catalog.machabeus Catalog.judah) :
    ∃ p, (son p Catalog.patroclus ∧ joinedBy p Catalog.gorgias) ∧ warns Catalog.machabeus Catalog.judah ∧ tribute p Catalog.romans * rate p Catalog.judah = 180000 := by
  refine ⟨_,kin,notice,?_⟩
  rw [plan.1,plan.2]

/-! 2Ma.8.12 2Ma.8.13 2Ma.8.14 2Ma.8.15 2Ma.8.16 2Ma.8.17 2Ma.8.18 | machabeus nicanor-ma | How do the responses to the report of Nicanor differ?
Some flee. Others sell their remaining goods and appeal to the covenant and the divine name. Judas urges resistance and contrasts his opponents’ reliance on weapons with trust in God. If the people who stay to pray are outside the fleeing group, two responses require distinct witnesses. -/
theorem responses (warningAbout : Talmud.Person → Talmud.Person → Prop)
    (fled prayed : Nat → Prop)
    (news : warningAbout Catalog.machabeus Catalog.«nicanor-ma»)
    (one : ∃ p, fled p)
    (another : ∃ p, prayed p ∧ ¬ fled p) :
    ∃ a b, warningAbout Catalog.machabeus Catalog.«nicanor-ma» ∧ a ≠ b ∧ fled a ∧ prayed b := by
  grind

/-! 2Ma.8.18 2Ma.8.19 2Ma.8.20 2Ma.8.21 | sennacherib babylon galatia macedonia | Which of the remembered counts belongs to the battle in Babylonia?
The speech recalls 185,000 under Sennacherib. A separate account places six thousand opposite the Galatians in Babylonia with Macedonian companions unable to advance. The reported 120,000 there is twenty times the six thousand. The two loss figures differ by 65,000. -/
theorem figures (firstLoss : Talmud.Person → Nat)
    (scene : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (company otherLoss : Nat)
    (first : firstLoss Catalog.sennacherib = 185000)
    (second : scene Catalog.babylon Catalog.galatia Catalog.macedonia)
    (counts : company = 6000 ∧ otherLoss = 120000) :
    ∃ c, scene c Catalog.galatia Catalog.macedonia ∧ 20 * company = otherLoss ∧ firstLoss Catalog.sennacherib - otherLoss = 65000 := by
  exact ⟨_,second,by omega,by omega⟩

/-! 2Ma.8.16 2Ma.8.22 2Ma.8.23 2Ma.8.24 | machabeus simon-thasi joseph-division jonathan-apphus esdras-reader nicanor-ma | How many of the seven thousand are accounted for by the three named allocations?
Simon, Joseph and Jonathan each receive fifteen hundred men. Esdras reads and the leader takes the first band against Nicanor. Assuming disjoint assignments within the seven thousand leaves 2,500 outside the three stated shares. The calculation does not assign their whole remainder to one band. -/
theorem divisions (share total : Talmud.Person → Nat)
    (reads faces : Talmud.Person → Prop)
    (army : total Catalog.machabeus = 7000)
    (brothers : share Catalog.«simon-thasi» = 1500 ∧ share Catalog.«joseph-division» = 1500 ∧ share Catalog.«jonathan-apphus» = 1500)
    (action : reads Catalog.«esdras-reader» ∧ faces Catalog.«nicanor-ma») :
    ∃ p q, (reads p ∧ faces q) ∧ share Catalog.«simon-thasi» + share Catalog.«joseph-division» + share Catalog.«jonathan-apphus» + 2500 = total Catalog.machabeus := by
  exact ⟨_,_,action,by omega⟩

/-! 2Ma.8.24 2Ma.8.25 2Ma.8.26 2Ma.8.27 2Ma.8.28 2Ma.8.29 |  | What does the sabbath interrupt and what is deferred until afterward?
The rout and pursuit bring the buyers’ money into the victors’ hands. Time before the sabbath curtails pursuit. The spoils are gathered before observance and divided after it, with provision for those in need before common prayer. Acquisition and distribution occupy different sides of the observance. -/
theorem sabbath (gather rest divide prayer : Nat)
    (before : gather < rest)
    (afterRest : rest < divide)
    (thenPray : divide < prayer) : gather + 2 ≤ divide ∧ rest < prayer := by
  omega

/-! 2Ma.8.30 2Ma.8.31 2Ma.8.32 2Ma.8.33 | timotheus-gazara bacchides-timotheus philarches judah callisthenes jerusalem | What distribution rule is stated in the later account of spoils?
After fighting Timotheus and Bacchides, the force gives equal portions to four named groups. Arms are stored and the remainder goes to Jerusalem. The account associates Philarches with Timotheus and names Callisthenes at the celebration. Four equal allotments require four times one share before the remainder. -/
theorem division (withOfficer afflicts : Talmud.Person → Talmud.Person → Prop)
    (atFeast : Talmud.Person → Catalog.Entry → Prop)
    (opponents : Talmud.Person → Talmud.Person → Prop)
    (foes : opponents Catalog.«timotheus-gazara» Catalog.«bacchides-timotheus»)
    (reports : withOfficer Catalog.philarches Catalog.«timotheus-gazara» ∧ afflicts Catalog.philarches Catalog.judah ∧ atFeast Catalog.callisthenes Catalog.jerusalem)
    (a b c d total rest : Nat)
    (equal : a = b ∧ a = c ∧ a = d)
    (split : a + b + c + d + rest = total) :
    ∃ p, opponents p Catalog.«bacchides-timotheus» ∧ (withOfficer Catalog.philarches p ∧ afflicts Catalog.philarches Catalog.judah ∧ atFeast Catalog.callisthenes Catalog.jerusalem) ∧ 4 * a + rest = total := by
  exact ⟨_,foes,reports,by omega⟩

/-! 2Ma.8.34 2Ma.8.35 2Ma.8.36 | nicanor-ma judah jerusalem romans antioch | How does the last description of Nicanor reverse the first?
He brings a thousand merchants for the sale of the Jews to meet a levy for Rome from Jerusalem captives. He reaches Antioch alone and acknowledges protection of those he had discounted. Even one accompanying merchant on that return would contradict the reported solitude. -/
theorem alone (merchants companions : Talmud.Person → Nat)
    (plan : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (arrives : Talmud.Person → Catalog.Entry → Prop)
    (aim : plan Catalog.«nicanor-ma» Catalog.judah Catalog.jerusalem Catalog.romans)
    (count : merchants Catalog.«nicanor-ma» = 1000)
    (flight : arrives Catalog.«nicanor-ma» Catalog.antioch)
    (alone : companions Catalog.«nicanor-ma» = 0) :
    ∃ p, plan p Catalog.judah Catalog.jerusalem Catalog.romans ∧ arrives p Catalog.antioch ∧ companions p < merchants p ∧ ¬ 1 ≤ companions p := by
  exact ⟨_,aim,flight,by omega,by omega⟩

/-! 2Ma.9.1 2Ma.9.2 2Ma.9.3 2Ma.9.4 | antiochus-illustrious persia persepolis ecbatana nicanor-ma timotheus-gazara judah jerusalem | How do the site of defeat, location of news and threatened destination differ?
Antiochus retreats from Persepolis in Persia. Near Ecbatana he hears of Nicanor and Timotheus and turns his anger against the Jews of Jerusalem. Three distinct places enter the sequence. The threatened destination is still a plan. -/
theorem directions (leaves routedAt : Talmud.Person → Catalog.Entry → Prop)
    (hears : Catalog.Entry → Talmud.Person → Prop)
    (threatens : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (retreat : leaves Catalog.«antiochus-illustrious» Catalog.persia ∧ routedAt Catalog.«antiochus-illustrious» Catalog.persepolis)
    (report : hears Catalog.ecbatana Catalog.«nicanor-ma» ∧ hears Catalog.ecbatana Catalog.«timotheus-gazara»)
    (plan : threatens Catalog.«antiochus-illustrious» Catalog.judah Catalog.jerusalem) :
    ∃ k a b c, [a,b,c].Nodup ∧ (leaves k Catalog.persia ∧ routedAt k a) ∧ (hears b Catalog.«nicanor-ma» ∧ hears b Catalog.«timotheus-gazara») ∧ threatens k Catalog.judah c := by
  exact ⟨_,_,_,_,by decide,retreat,report,plan⟩

/-! 2Ma.9.4 2Ma.9.5 2Ma.9.6 2Ma.9.7 2Ma.9.8 2Ma.9.9 2Ma.9.10 2Ma.9.11 2Ma.9.12 | antiochus-illustrious judah israel | How does the narrator qualify the supposed command of the waves?
The account attributes the affliction to the God of Israel. After the threat against the Jews, the rush of the chariot ends in a fall. A man who thought he commanded the sea has to be carried and finally acknowledges the limits of a mortal. His self-estimate and that admission belong to different stages. -/
theorem waves (threatens afflictedByGodOf : Talmud.Person → Talmud.Person → Prop)
    (boast fall carried admits : Talmud.Person → Nat)
    (danger : threatens Catalog.«antiochus-illustrious» Catalog.judah)
    (account : afflictedByGodOf Catalog.«antiochus-illustrious» Catalog.israel)
    (pride : boast Catalog.«antiochus-illustrious» < fall Catalog.«antiochus-illustrious»)
    (need : fall Catalog.«antiochus-illustrious» < carried Catalog.«antiochus-illustrious»)
    (last : carried Catalog.«antiochus-illustrious» < admits Catalog.«antiochus-illustrious») :
    ∃ k, threatens k Catalog.judah ∧ afflictedByGodOf k Catalog.israel ∧ boast k + 3 ≤ admits k := by
  exact ⟨_,danger,account,by omega⟩

/-! 2Ma.9.13 2Ma.9.14 2Ma.9.15 2Ma.9.16 2Ma.9.17 2Ma.9.18 | judah athens | Which reversal in the promises can be stated without assuming they were fulfilled?
The promised freedom of the city and gifts for the temple accompany a change from denying burial to promising the Jews equal status with Athenians. The speaker even proposes to join them. The suffering continues despite these undertakings. A promise made during illness cannot establish that it ended the illness. -/
theorem reversals (threatened join : Talmud.Person → Prop)
    (equalStatus : Talmud.Person → Catalog.Entry → Prop)
    (relief : Prop)
    (earlier : threatened Catalog.judah)
    (later : equalStatus Catalog.judah Catalog.athens ∧ join Catalog.judah)
    (pain : ¬ relief) :
    ∃ h, threatened h ∧ ¬ (equalStatus h Catalog.athens → join h → relief) := by
  exact ⟨_,earlier,fun h => pain (h later.1 later.2)⟩

/-! 2Ma.9.18 2Ma.9.19 2Ma.9.20 2Ma.9.21 2Ma.9.22 | antiochus-illustrious judah persia | Whose judgment about recovery is expressed on each side of the salutation?
The narrator speaks of despair. The letter of Antiochus to the Jews describes illness on return from Persia and professions of hope. A single undifferentiated assessment cannot be both negative and positive. Recording the two voices retains their difference. -/
theorem standpoints (writes : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (reportedHope professedHope : Talmud.Person → Prop)
    (address : writes Catalog.«antiochus-illustrious» Catalog.judah)
    (origin : returns Catalog.«antiochus-illustrious» Catalog.persia)
    (narrator : ¬ reportedHope Catalog.«antiochus-illustrious»)
    (letter : professedHope Catalog.«antiochus-illustrious») :
    ∃ p, writes p Catalog.judah ∧ returns p Catalog.persia ∧ ¬ (reportedHope p ↔ professedHope p) := by
  exact ⟨_,address,origin,fun e => narrator (e.mpr letter)⟩

/-! 2Ma.9.19 2Ma.9.22 2Ma.9.23 2Ma.9.24 2Ma.9.25 2Ma.9.26 2Ma.9.27 | antiochus-illustrious antiochus-eupator judah | Is hope of recovery incompatible with making provision for succession?
Recalling his father’s precaution and the ambitions of neighbours, the writer names his son Antiochus, asks continued loyalty and expresses confidence in him. His own stated hope of survival accompanies the appointment. The letter supplies an exception to the proposed incompatibility. -/
theorem succession (appoints appeals : Talmud.Person → Talmud.Person → Prop)
    (hopes : Talmud.Person → Prop)
    (voice : hopes Catalog.«antiochus-illustrious»)
    (decision : appoints Catalog.«antiochus-illustrious» Catalog.«antiochus-eupator»)
    (request : appeals Catalog.«antiochus-illustrious» Catalog.judah) :
    ∃ a b, a ≠ b ∧ appeals a Catalog.judah ∧ appoints a b ∧ hopes a := by
  exact ⟨_,_,by decide,request,decision,voice⟩

/-! 2Ma.9.28 2Ma.9.29 2Ma.1.13 2Ma.1.14 2Ma.1.15 2Ma.1.16 | antiochus-illustrious philip-companion ptolemee-egypt egypt antiochus-letter nanea | How are the reports of a king’s death kept available for comparison?
In the narrative the king dies among the mountains. Philip his companion takes the body and goes to Ptolemee Philometor in Egypt. The opening letter puts a death in Nanea’s temple. Separate account keys preserve those attributions without deciding whether the authors intend the same historical ruler. -/
theorem twoReports (inMountains : Talmud.Person → Prop)
    (inTemple : Talmud.Person → Catalog.Entry → Prop)
    (carries : Talmud.Person → Talmud.Person → Prop)
    (goes : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (death : inMountains Catalog.«antiochus-illustrious»)
    (body : carries Catalog.«philip-companion» Catalog.«antiochus-illustrious»)
    (journey : goes Catalog.«philip-companion» Catalog.«ptolemee-egypt» Catalog.egypt)
    (letter : inTemple Catalog.«antiochus-letter» Catalog.nanea) :
    ∃ a b p : Talmud.Person, a.slug ≠ b.slug ∧ inMountains a ∧ inTemple b Catalog.nanea ∧ carries p a ∧ goes p Catalog.«ptolemee-egypt» Catalog.egypt := by
  exact ⟨_,_,_,by decide,death,letter,body,journey⟩

/-! 2Ma.10.1 2Ma.10.2 2Ma.10.3 2Ma.10.4 2Ma.10.5 2Ma.10.6 2Ma.10.7 2Ma.10.8 1Ma.4.52 1Ma.4.53 1Ma.4.54 1Ma.4.55 1Ma.4.56 1Ma.4.57 1Ma.4.58 1Ma.4.59 | machabeus judah chislev | On which points do the two dedication accounts agree?
After Judas recovers the city and temple, purification, sacrifice and prayer lead to an eight-day celebration modelled on Tabernacles and an annual decree for the Jews. Both books name the twenty-fifth of Casleu and eight days. This agreement requires no alignment of their descriptions of elapsed years. -/
theorem commonDate (recovers decreesFor : Talmud.Person → Prop)
    (firstDay secondDay : Catalog.Entry → Nat)
    (firstSpan secondSpan : Nat)
    (leader : recovers Catalog.machabeus)
    (people : decreesFor Catalog.judah)
    (one : firstDay Catalog.chislev = 25 ∧ firstSpan = 8)
    (two : secondDay Catalog.chislev = 25 ∧ secondSpan = 8) :
    ∃ p h, recovers p ∧ decreesFor h ∧ firstDay Catalog.chislev = secondDay Catalog.chislev ∧ firstSpan = secondSpan := by
  exact ⟨_,_,leader,people,by omega,by omega⟩

/-! 2Ma.10.9 2Ma.10.10 2Ma.10.11 2Ma.10.12 2Ma.10.13 | antiochus-eupator antiochus-illustrious lysias-regent phoenicia syria ptolemee-macer judah ptolemee-egypt cyprus | How do the offices of Lysias and Ptolemee Macer differ in the account of Eupator?
The narrator turns from the elder Antiochus to his son. Eupator appoints Lysias over affairs after command in Phenicia and Syria. The accusations against Ptolemee Macer, who seeks justice for the Jews, invoke the earlier charge of Cyprus by Philometor and changes of allegiance. The regional commands have different holders. -/
theorem appointments (son appoints seeksJusticeFor : Talmud.Person → Talmud.Person → Prop)
    (commands : Talmud.Person → Catalog.Entry → Prop)
    (entrusts : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (change : son Catalog.«antiochus-eupator» Catalog.«antiochus-illustrious»)
    (court : appoints Catalog.«antiochus-eupator» Catalog.«lysias-regent»)
    (army : commands Catalog.«lysias-regent» Catalog.phoenicia ∧ commands Catalog.«lysias-regent» Catalog.syria)
    (peace : seeksJusticeFor Catalog.«ptolemee-macer» Catalog.judah)
    (island : entrusts Catalog.«ptolemee-egypt» Catalog.«ptolemee-macer» Catalog.cyprus) :
    ∃ k a b, son k Catalog.«antiochus-illustrious» ∧ appoints k a ∧ (commands a Catalog.phoenicia ∧ commands a Catalog.syria) ∧ a ≠ b ∧ seeksJusticeFor b Catalog.judah ∧ entrusts Catalog.«ptolemee-egypt» b Catalog.cyprus := by
  exact ⟨_,_,_,change,court,army,by decide,peace,island⟩

/-! 2Ma.10.14 2Ma.10.15 2Ma.10.16 2Ma.10.17 2Ma.10.18 2Ma.10.19 | gorgias judah jerusalem machabeus idumea simon-thasi joseph-division zacheus-towers | Does the capture of strongholds put an end to the siege work?
Gorgias repeatedly attacks the Jews. Those driven out of Jerusalem are received and Judas’s party attacks Idumean positions. Some retreat to supplied towers. Simon, Joseph and Zacheus are left to besiege them, so success in taking holds coexists with unfinished work. -/
theorem towers (attacks leaves : Talmud.Person → Talmud.Person → Prop)
    (fromCity winsIn : Talmud.Person → Catalog.Entry → Prop)
    (foe : attacks Catalog.gorgias Catalog.judah)
    (displaced : fromCity Catalog.judah Catalog.jerusalem)
    (capture : winsIn Catalog.machabeus Catalog.idumea)
    (detail : leaves Catalog.machabeus Catalog.«simon-thasi» ∧ leaves Catalog.machabeus Catalog.«joseph-division» ∧ leaves Catalog.machabeus Catalog.«zacheus-towers») :
    ∃ p a b c, attacks Catalog.gorgias Catalog.judah ∧ fromCity Catalog.judah Catalog.jerusalem ∧ winsIn p Catalog.idumea ∧ [a,b,c].Nodup ∧ leaves p a ∧ leaves p b ∧ leaves p c := by
  exact ⟨_,_,_,_,foe,displaced,capture,by decide,detail⟩

/-! 2Ma.10.18 2Ma.10.19 2Ma.10.20 2Ma.10.21 2Ma.10.22 2Ma.10.23 | simon-thasi machabeus | Is the acceptance of money predicated of Simon personally?
The passage ascribes the seventy thousand didrachmas to men with Simon. Judas accuses those who let adversaries escape and takes the two towers. Even when the leader’s company includes an offender, the two roles can be occupied by different people. -/
theorem subordinates (withLeader accusedBy : Talmud.Person → Talmud.Person → Prop)
    (offender : Talmud.Person)
    (post : withLeader offender Catalog.«simon-thasi»)
    (charge : accusedBy offender Catalog.machabeus) :
    ∃ accepts : Talmud.Person → Prop, withLeader offender Catalog.«simon-thasi» ∧ accusedBy offender Catalog.machabeus ∧ accepts offender ∧ (offender ≠ Catalog.«simon-thasi» → ¬ accepts Catalog.«simon-thasi») := by
  exact ⟨fun p => p = offender,post,charge,rfl,fun n e => n e.symm⟩

/-! 2Ma.10.24 2Ma.10.25 2Ma.10.26 2Ma.10.27 2Ma.10.28 | timotheus-gazara judah asia-kings judea machabeus | What does the renewed expedition of Timotheus show about the effect of an earlier defeat?
Despite his earlier defeat by the Jews, Timotheus gathers forces and Asian horsemen against Judea. Judas’s group prays at the altar before marching, resting and joining battle at sunrise. A previous defeat leaves the renewed threat possible. -/
theorem secondForce (defeatedBy : Talmud.Person → Talmud.Person → Prop)
    (recruitsAgainst : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (prays marches : Talmud.Person → Nat)
    (first : defeatedBy Catalog.«timotheus-gazara» Catalog.judah)
    (second : recruitsAgainst Catalog.«timotheus-gazara» Catalog.«asia-kings» Catalog.judea)
    (sequence : prays Catalog.machabeus < marches Catalog.machabeus) :
    ∃ p, prays p < marches p ∧ ¬ ∀ q, defeatedBy q Catalog.judah → ¬ recruitsAgainst q Catalog.«asia-kings» Catalog.judea := by
  exact ⟨_,sequence,fun h => h _ first second⟩

/-! 2Ma.10.29 2Ma.10.30 2Ma.10.31 | judah machabeus | How many of the five riders are outside the pair described as shielding Judas?
The account of the engagement names five heavenly horsemen guiding the Jews and singles out two flanking Judas. This leaves three outside the specified pair. The six hundred horsemen in the following loss report belong to a different count. -/
theorem riders (guides shields : Talmud.Person → Nat)
    (others cavalryLoss : Nat)
    (figures : guides Catalog.judah = 5 ∧ shields Catalog.machabeus = 2)
    (partitionRiders : shields Catalog.machabeus + others = guides Catalog.judah)
    (toll : cavalryLoss = 600) : others = 3 ∧ guides Catalog.judah < cavalryLoss := by
  omega

/-! 2Ma.10.32 2Ma.10.33 2Ma.10.34 2Ma.10.35 2Ma.10.36 2Ma.10.37 2Ma.10.38 | timotheus-gazara gazara-fort chereas machabeus apollophanes israel | Which relationship is added after the breach of Gazara?
Timotheus flees to the fortress governed by Chereas. After four days twenty of Judas’s men scale the wall on the fifth. The death report after the sack names Chereas as Timotheus’s brother and adds Apollophanes. Thanksgiving follows for the victory in Israel. The kinship links the fugitive to the governor. -/
theorem fort (flees governs : Talmud.Person → Catalog.Entry → Prop)
    (brother : Talmud.Person → Talmud.Person → Prop)
    (climbers : Talmud.Person → Nat → Nat)
    (slain victoryIn : Talmud.Person → Prop)
    (arrival : flees Catalog.«timotheus-gazara» Catalog.«gazara-fort»)
    (charge : governs Catalog.chereas Catalog.«gazara-fort»)
    (wall : climbers Catalog.machabeus 5 = 20)
    (kin : brother Catalog.chereas Catalog.«timotheus-gazara»)
    (others : slain Catalog.apollophanes ∧ victoryIn Catalog.israel) :
    ∃ a b c, flees a c ∧ governs b c ∧ brother b a ∧ a ≠ b ∧ climbers Catalog.machabeus 5 = 20 ∧ slain Catalog.apollophanes ∧ victoryIn Catalog.israel := by
  exact ⟨_,_,_,arrival,charge,kin,by decide,wall,others⟩

/-! 2Ma.11.1 2Ma.11.2 2Ma.11.3 2Ma.11.4 2Ma.11.5 | lysias-regent judah beth-zur judea jerusalem | What does the initial operation establish about Lysias’s wider plan?
Lysias plans to subordinate the Jews, profit from the temple and sell the priesthood yearly. He brings eighty thousand men and eighty elephants and besieges Bethsura in Judea, described here as five furlongs from Jerusalem. The text’s own distance distinguishes the two sites if a place has zero distance to itself. -/
theorem siege (targets : Talmud.Person → Talmud.Person → Prop)
    (besieges : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (distance : Catalog.Entry → Catalog.Entry → Nat)
    (plan : targets Catalog.«lysias-regent» Catalog.judah)
    (action : besieges Catalog.«lysias-regent» Catalog.«beth-zur» Catalog.judea)
    (notice : distance Catalog.«beth-zur» Catalog.jerusalem = 5)
    (same : ∀ c, distance c c = 0) :
    ∃ p c, targets p Catalog.judah ∧ besieges p c Catalog.judea ∧ distance c Catalog.jerusalem > 0 ∧ c ≠ Catalog.jerusalem := by
  refine ⟨_,_,plan,action,by omega,?_⟩
  intro equalSites
  have z := same Catalog.jerusalem
  rw [equalSites] at notice
  omega

/-! 2Ma.11.6 2Ma.11.7 2Ma.11.8 2Ma.11.9 2Ma.11.10 2Ma.11.11 2Ma.11.12 | machabeus israel jerusalem lysias-regent | What total follows from the two loss figures in the account of the relief force?
Judas prays for Israel and takes arms. The appearance of a horseman at Jerusalem precedes the advance. The two categories reported slain are eleven thousand footmen and sixteen hundred horsemen. Their sum excludes those described as fleeing, including Lysias. -/
theorem rider (praysFor : Talmud.Person → Talmud.Person → Prop)
    (rider : Catalog.Entry → Prop)
    (flees : Talmud.Person → Prop)
    (foot horse : Nat)
    (prayer : praysFor Catalog.machabeus Catalog.israel)
    (appearance : rider Catalog.jerusalem)
    (loss : foot = 11000 ∧ horse = 1600)
    (escape : flees Catalog.«lysias-regent») :
    ∃ p k, praysFor p Catalog.israel ∧ rider Catalog.jerusalem ∧ flees k ∧ foot + horse = 12600 ∧ horse < foot := by
  exact ⟨_,_,prayer,appearance,escape,by omega,by omega⟩

/-! 2Ma.11.12 2Ma.11.13 2Ma.11.14 2Ma.11.15 2Ma.11.16 | lysias-regent hebrews machabeus judah | What is the stated scope of the king’s approval after Lysias escapes?
Lysias reconsiders the prospects against the Hebrews and promises to advocate friendship. Judas consents and the narrative speaks of approval for what he wrote concerning the Jews. Restricting this to that class of requests makes no commitment about matters outside it. -/
theorem limits (addresses : Talmud.Person → Catalog.Entry → Prop)
    (writes : Talmud.Person → Talmud.Person → Talmud.Person → Nat → Prop)
    (granted : Nat → Prop)
    (message : addresses Catalog.«lysias-regent» Catalog.hebrews)
    (approval : ∀ x, writes Catalog.machabeus Catalog.«lysias-regent» Catalog.judah x → granted x) :
    ∃ p, addresses p Catalog.hebrews ∧ ∀ x, ¬ granted x → ¬ writes Catalog.machabeus p Catalog.judah x := by
  exact ⟨_,message,fun x n w => n (approval x w)⟩

/-! 2Ma.11.16 2Ma.11.17 2Ma.11.18 2Ma.11.19 2Ma.11.20 2Ma.11.21 | lysias-regent judah john-lysias abesalom-envoy dioscorus | Which part of Lysias’s response cannot be recovered merely by reading the written terms?
The greeting addresses the Jews. John and Abesalom have delivered their request. Lysias reports what could be put before the king, makes a conditional promise of further service and entrusts other details to oral messengers. An oral-only item would prevent the written response exhausting the instructions. -/
theorem bearers (addresses heardFrom : Talmud.Person → Talmud.Person → Prop)
    (day : Catalog.Entry → Nat)
    (oral written : Nat → Prop)
    (letter : addresses Catalog.«lysias-regent» Catalog.judah)
    (messengers : heardFrom Catalog.«lysias-regent» Catalog.«john-lysias» ∧ heardFrom Catalog.«lysias-regent» Catalog.«abesalom-envoy»)
    (date : day Catalog.dioscorus = 24) :
    ∃ p, addresses p Catalog.judah ∧ (heardFrom p Catalog.«john-lysias» ∧ heardFrom p Catalog.«abesalom-envoy») ∧ day Catalog.dioscorus = 24 ∧ ((∃ x, oral x ∧ ¬ written x) → ¬ ∀ x, oral x → written x) := by
  exact ⟨_,letter,messengers,date,by grind⟩

/-! 2Ma.11.22 2Ma.11.23 2Ma.11.24 2Ma.11.25 2Ma.11.26 | antiochus-eupator lysias-regent judah greeks-ma | How many concessions are paired in the king’s letter to Lysias?
Antiochus names the Jews’ refusal of Greek rites and desire to keep their own practices. The decree orders both restoration of the temple and observance of ancestral custom. Granting either in isolation would fall short of the paired terms that Lysias is to communicate. -/
theorem royalReply (writes : Talmud.Person → Talmud.Person → Prop)
    (resists : Talmud.Person → Catalog.Entry → Prop)
    (temple customs : Prop)
    (letter : writes Catalog.«antiochus-eupator» Catalog.«lysias-regent»)
    (occasion : resists Catalog.judah Catalog.«greeks-ma») :
    ∃ k, writes k Catalog.«lysias-regent» ∧ resists Catalog.judah Catalog.«greeks-ma» ∧ (¬ (temple ∧ customs) ↔ ¬ temple ∨ ¬ customs) := by
  exact ⟨_,letter,occasion,by grind⟩

/-! 2Ma.11.27 2Ma.11.28 2Ma.11.29 2Ma.11.30 2Ma.11.31 2Ma.11.32 2Ma.11.33 | antiochus-senate judah menelaus xanthicus | How does the safe-conduct limit compare to the closing date of the senate letter?
The greeting to the Jewish senate names Antiochus without a patronymic. Menelaus reports the request and is sent back. The letter permits ancestral foods and laws and specifies safe passage until day thirty of Xanthicus. Its date is the fifteenth. The numbers differ by fifteen without resolving inclusion of the last day. -/
theorem safeConduct (writes sends : Talmud.Person → Talmud.Person → Prop)
    (dated untilDay : Catalog.Entry → Nat)
    (address : writes Catalog.«antiochus-senate» Catalog.judah)
    (bearer : sends Catalog.«antiochus-senate» Catalog.menelaus)
    (terms : dated Catalog.xanthicus = 15 ∧ untilDay Catalog.xanthicus = 30) :
    ∃ p m, writes p Catalog.judah ∧ sends p Catalog.menelaus ∧ dated m + 15 = untilDay m := by
  exact ⟨_,Catalog.xanthicus,address,bearer,by omega⟩

/-! 2Ma.11.33 2Ma.11.34 2Ma.11.35 2Ma.11.36 2Ma.11.37 2Ma.11.38 | quintus-memmius romans titus-manilius judah antioch lysias-regent | Does the Roman letter automatically grant every matter referred to the king?
Quintus Memmius and Titus Manilius write to the Jews on the same stated day of Xanthicus as the preceding letter. They ratify Lysias’s grants and ask for a prompt response on referrals before going to Antioch. An unresolved referral outside the grants is compatible with ratifying all grants. -/
theorem romanLetter (envoy : Talmud.Person → Catalog.Entry → Prop)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (boundFor : Catalog.Entry → Prop)
    (granted : Talmud.Person → Nat → Prop)
    (referred : Nat → Prop)
    (senders : envoy Catalog.«quintus-memmius» Catalog.romans ∧ envoy Catalog.«titus-manilius» Catalog.romans)
    (recipients : addresses Catalog.«quintus-memmius» Catalog.judah ∧ addresses Catalog.«titus-manilius» Catalog.judah)
    (route : boundFor Catalog.antioch) :
    ∃ a b, (envoy a Catalog.romans ∧ envoy b Catalog.romans) ∧ (addresses a Catalog.judah ∧ addresses b Catalog.judah) ∧ boundFor Catalog.antioch ∧ ∀ x, referred x → ¬ granted Catalog.«lysias-regent» x → ∃ ratified : Nat → Prop, (∀ y, granted Catalog.«lysias-regent» y → ratified y) ∧ ¬ ratified x := by
  exact ⟨_,_,senders,recipients,route,fun _ _ n => ⟨granted Catalog.«lysias-regent»,fun _ h => h,n⟩⟩

end Bible.MachabeesTestimony

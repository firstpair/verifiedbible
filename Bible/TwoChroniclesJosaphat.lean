import Bible.Catalog

namespace Bible.TwoChroniclesJosaphat

-- Josaphat’s captains and their men (17:14–18).
def captains : List (String × Nat) :=
  [("Edna", 300000), ("Johanan", 280000), ("Amasias", 200000), ("Eliada", 200000), ("Jozabad", 180000)]

/-! 2Ch.17.1 2Ch.17.2 2Ch.17.3 2Ch.17.4 2Ch.17.5 2Ch.17.6 | judah jehoshaphat ephraim asa israel david baal asherah | Why was the Lord with Josaphat?
Josaphat strengthens Juda against Israel and garrisons the towns of Ephraim taken by Asa. The account compares his conduct with David’s early example, rejecting Baalim and removing the groves. -/
theorem firstWays (king took : Talmud.Person → Talmud.Person)
    (strongAgainst follows : Talmud.Person → Talmud.Person → Prop)
    (trusts removes : Talmud.Person → Catalog.Entry → Prop)
    (a : king Catalog.judah = Catalog.jehoshaphat ∧ took Catalog.ephraim = Catalog.asa)
    (b : strongAgainst Catalog.jehoshaphat Catalog.israel ∧ follows Catalog.jehoshaphat Catalog.david)
    (c : ¬ trusts Catalog.jehoshaphat Catalog.baal ∧ removes Catalog.jehoshaphat Catalog.asherah) :
    let k := king Catalog.judah
    took Catalog.ephraim ≠ k ∧ strongAgainst k Catalog.israel ∧ follows k Catalog.david ∧
    ¬ trusts k Catalog.baal ∧ removes k Catalog.asherah := by
  rw [a.1,a.2]
  exact ⟨by decide,b.1,b.2,c⟩

/-! 2Ch.17.7 2Ch.17.8 2Ch.17.9 | judah ben-hail obadiah-h5662n zechariah-h2148h nethanel-h5417l micaiah-h4322g levi shemaiah-h8098j nethaniah-h5418i zebadiah-h2069l asahel-h6214h shemiramoth-h8070h jehonathan adonijah-h0138h tobijah-h2900g tobadonijah elishama-h0476k jehoram-h3088h | Who taught in Juda?
The five princes, nine Levites and two priests bring the book of the law through the towns of Juda. The sixteen names are distinct. The two priests occur at the end of the list. -/
theorem teachers (princes delegates : Talmud.Person → List Talmud.Person)
    (priests : List Talmud.Person)
    (a : princes Catalog.judah = [Catalog.«ben-hail»,Catalog.«obadiah-h5662n»,Catalog.«zechariah-h2148h»,
       Catalog.«nethanel-h5417l»,Catalog.«micaiah-h4322g»])
    (b : delegates Catalog.levi = [Catalog.«shemaiah-h8098j»,Catalog.«nethaniah-h5418i»,Catalog.«zebadiah-h2069l»,
       Catalog.«asahel-h6214h»,Catalog.«shemiramoth-h8070h»,Catalog.jehonathan,
       Catalog.«adonijah-h0138h»,Catalog.«tobijah-h2900g»,Catalog.tobadonijah])
    (c : priests = [Catalog.«elishama-h0476k»,Catalog.«jehoram-h3088h»]) :
    let mission := princes Catalog.judah ++ delegates Catalog.levi ++ priests
    (princes Catalog.judah).length = 5 ∧ (delegates Catalog.levi).length = 9 ∧ mission.Nodup ∧
    mission.length = 16 ∧ mission.drop 14 = priests := by
  rw [a,b,c]
  decide

/-! 2Ch.17.10 2Ch.17.11 2Ch.17.12 2Ch.17.13 | philistia jehoshaphat arabia judah jerusalem | What tribute came to Josaphat?
The Philistines send silver. The Arabians send equal numbers of rams and he goats, together 15,400. Josaphat’s building in Juda and the presence of warriors in Jerusalem close the notice. -/
theorem arabians (silver : Catalog.Entry → Talmud.Person)
    (flocks : Catalog.Entry → Talmud.Person → Nat × Nat)
    (built : Talmud.Person → Talmud.Person → Prop)
    (warriors : Talmud.Person → Catalog.Entry)
    (a : silver Catalog.philistia = Catalog.jehoshaphat)
    (b : flocks Catalog.arabia Catalog.jehoshaphat = (7700,7700))
    (c : built Catalog.jehoshaphat Catalog.judah ∧ warriors Catalog.judah = Catalog.jerusalem) :
    let pair := flocks Catalog.arabia (silver Catalog.philistia)
    pair.1 = pair.2 ∧ pair.1 + pair.2 = 15400 ∧
    built (silver Catalog.philistia) Catalog.judah ∧ warriors Catalog.judah ≠ Catalog.arabia := by
  dsimp only
  rw [a,b,c.2]
  exact ⟨rfl,rfl,c.1,by decide⟩

/-! 2Ch.17.14 2Ch.17.15 2Ch.17.16 2Ch.17.17 2Ch.17.18 2Ch.17.19 | judah adnah-h5734h jehohanan-h3076j amasiah benjamin eliada-h0450i jehozabad-h3075i zichri-h2147n | How many warriors were at the king’s hand?
Juda’s three groups give 780,000 and Benjamin’s two give 380,000. The five captains account for 1,160,000 before the city garrisons. Amasias and Eliada command equal numbers. -/
theorem warriors (officers : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (a : officers Catalog.judah = [Catalog.«adnah-h5734h»,Catalog.«jehohanan-h3076j»,Catalog.amasiah])
    (b : officers Catalog.benjamin = [Catalog.«eliada-h0450i»,Catalog.«jehozabad-h3075i»])
    (c : father Catalog.amasiah = Catalog.«zichri-h2147n») :
    let force := (officers Catalog.judah ++ officers Catalog.benjamin).zip (captains.map Prod.snd)
    force.length = 5 ∧ (force.take 3 |>.map Prod.snd).sum = 780000 ∧
    (force.drop 3 |>.map Prod.snd).sum = 380000 ∧ (force.map Prod.snd).sum = 1160000 ∧
    force[2]? = some (Catalog.amasiah,200000) ∧ force[3]? = some (Catalog.«eliada-h0450i»,200000) ∧
    father Catalog.amasiah ∉ force.map Prod.fst := by
  rw [a,b,c]
  decide

/-! 2Ch.18.1 2Ch.18.2 2Ch.18.3 2Ch.18.4 2Ch.18.5 2Ch.18.6 2Ch.18.7 2Ch.18.8 | israel ahab judah jehoshaphat samaria ramoth gilead micaiah imlah | What did Josaphat ask before Ramoth?
At Samaria Achab of Israel urges Josaphat of Juda to march on Ramoth in Galaad. Josaphat seeks another prophet. Micheas son of Jemla is called in addition to the four hundred. -/
theorem prophet (king father : Talmud.Person → Talmud.Person)
    (met : Talmud.Person → Talmud.Person → Catalog.Entry)
    (goal : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (called : Talmud.Person → List Talmud.Person)
    (a : king Catalog.israel = Catalog.ahab ∧ king Catalog.judah = Catalog.jehoshaphat)
    (b : met Catalog.ahab Catalog.jehoshaphat = Catalog.samaria ∧ goal Catalog.ahab = (Catalog.ramoth,Catalog.gilead))
    (c : (called Catalog.ahab).length = 400 ∧ Catalog.micaiah ∉ called Catalog.ahab)
    (d : father Catalog.micaiah = Catalog.imlah) :
    let k := king Catalog.israel
    met k (king Catalog.judah) ≠ (goal k).1 ∧ (goal k).2 = Catalog.gilead ∧
    ∃ p, father p = Catalog.imlah ∧ p ∉ called k ∧ (called k ++ [p]).length = 401 := by
  dsimp only
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,rfl,_,d,c.2,by simp [c.1]⟩

/-! 2Ch.18.9 2Ch.18.10 2Ch.18.11 2Ch.18.12 2Ch.18.13 2Ch.18.14 2Ch.18.15 2Ch.18.16 2Ch.18.17 | judah jehoshaphat samaria zedekiah-h6667g chenaanah syria micaiah ramoth gilead israel | What did Micheas see?
At the gate of Samaria Sedecias predicts success against Syria. When pressed for the truth about Ramoth in Galaad, Micheas describes Israel scattered without a shepherd. The two reports have different speakers. -/
theorem noShepherd (king father : Talmud.Person → Talmud.Person)
    (sits : Talmud.Person → Catalog.Entry)
    (victory : Talmud.Person → Catalog.Entry)
    (question : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (scattered : Talmud.Person → Talmud.Person → Prop)
    (shepherds : Talmud.Person → Talmud.Person → Nat)
    (a : king Catalog.judah = Catalog.jehoshaphat ∧ sits Catalog.jehoshaphat = Catalog.samaria)
    (b : father Catalog.«zedekiah-h6667g» = Catalog.chenaanah ∧ victory Catalog.«zedekiah-h6667g» = Catalog.syria)
    (c : question Catalog.micaiah = (Catalog.ramoth,Catalog.gilead) ∧ scattered Catalog.micaiah Catalog.israel ∧ shepherds Catalog.micaiah Catalog.israel = 0) :
    sits (king Catalog.judah) ≠ (question Catalog.micaiah).1 ∧ (question Catalog.micaiah).2 = Catalog.gilead ∧
    ∃ p, father p = Catalog.chenaanah ∧ victory p = Catalog.syria ∧ p ≠ Catalog.micaiah ∧
      scattered Catalog.micaiah Catalog.israel ∧ ¬ 0 < shepherds Catalog.micaiah Catalog.israel := by
  rw [a.1,a.2,c.1]
  exact ⟨by decide,rfl,_,b.1,b.2,by decide,c.2.1,by rw [c.2.2]; decide⟩

/-! 2Ch.18.18 2Ch.18.19 2Ch.18.20 2Ch.18.21 2Ch.18.22 | israel ahab ramoth gilead | Who would deceive Achab?
In the vision a spirit offers to entice Achab to Ramoth in Galaad by the speech of all his prophets. Under the report that all carry the lie, no member of that set is exempt. -/
theorem lying (king : Talmud.Person → Talmud.Person)
    (goal : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (prophets : Talmud.Person → List Talmud.Person)
    (deceived : Talmud.Person → Prop)
    (a : king Catalog.israel = Catalog.ahab ∧ goal Catalog.ahab = (Catalog.ramoth,Catalog.gilead))
    (b : ∀ p ∈ prophets Catalog.ahab, deceived p) :
    goal (king Catalog.israel) = (Catalog.ramoth,Catalog.gilead) ∧ ¬ ∃ p ∈ prophets (king Catalog.israel), ¬ deceived p := by
  rw [a.1]
  refine ⟨a.2,?_⟩
  rintro ⟨p,h,k⟩
  exact k (b _ h)

/-! 2Ch.18.23 2Ch.18.24 2Ch.18.25 2Ch.18.26 2Ch.18.27 | zedekiah-h6667g chenaanah micaiah israel amon-h0526g joash-h3101h king-joash-father | What was Micheas given?
Sedecias strikes Micheas. The order sends him to Amon and Joas, called son of Amelech in Douay. Micheas gives a one-way test. A peaceful return would disprove his claim. Failure to return alone cannot verify it. -/
theorem test (father : Talmud.Person → Talmud.Person)
    (strikes : Talmud.Person → Talmud.Person → Prop)
    (custody : Talmud.Person → Talmud.Person → List Talmud.Person)
    (returns spoke : Prop)
    (a : father Catalog.«zedekiah-h6667g» = Catalog.chenaanah ∧ strikes Catalog.«zedekiah-h6667g» Catalog.micaiah)
    (b : custody Catalog.israel Catalog.micaiah = [Catalog.«amon-h0526g»,Catalog.«joash-h3101h»] ∧ father Catalog.«joash-h3101h» = Catalog.«king-joash-father»)
    (c : returns → ¬ spoke) :
    (∃ p, father p = Catalog.chenaanah ∧ strikes p Catalog.micaiah ∧ p ∉ custody Catalog.israel Catalog.micaiah) ∧
    (custody Catalog.israel Catalog.micaiah).getLast?.map father = some Catalog.«king-joash-father» ∧
    (spoke → ¬ returns) ∧ ¬ (∀ r s : Prop, (r → ¬ s) → ¬ r → s) := by
  rw [b.1]
  exact ⟨⟨_,a.1,a.2,by decide⟩,congrArg some b.2,fun h r => c r h,
      fun converse => converse False False (fun r => r.elim) id⟩

/-! 2Ch.18.28 2Ch.18.29 2Ch.18.30 2Ch.18.31 2Ch.18.32 2Ch.18.33 2Ch.18.34 | judah jehoshaphat israel ahab ramoth gilead syria | How was Josaphat saved?
Josaphat is mistaken for the king of Israel at Ramoth in Galaad. The Syrian captains turn back when they recognize the mistake. The later arrow strikes the intended king without the archer aiming at him. -/
theorem venture (king : Talmud.Person → Talmud.Person)
    (field : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (target : Catalog.Entry → Talmud.Person)
    (left hit aimed : Talmud.Person → Prop)
    (a : king Catalog.judah = Catalog.jehoshaphat ∧ king Catalog.israel = Catalog.ahab)
    (b : field Catalog.jehoshaphat = (Catalog.ramoth,Catalog.gilead) ∧ target Catalog.syria = king Catalog.israel)
    (c : left Catalog.jehoshaphat ∧ hit Catalog.ahab ∧ ¬ aimed Catalog.ahab) :
    field (king Catalog.judah) = (Catalog.ramoth,Catalog.gilead) ∧ king Catalog.judah ≠ target Catalog.syria ∧
    left (king Catalog.judah) ∧ hit (target Catalog.syria) ∧ ¬ aimed (target Catalog.syria) := by
  rw [a.1,b.1,b.2,a.2]
  exact ⟨rfl,by decide,c⟩

/-! 2Ch.19.1 2Ch.19.2 2Ch.19.3 | judah jehoshaphat jerusalem jehu-h3058g hanani asherah | What did Jehu son of Hanani say?
On the king’s return to Jerusalem, Jehu son of Hanani rebukes Josaphat and also recognizes his removal of the groves. The rebuke therefore does not exclude every good work. -/
theorem both (king father : Talmud.Person → Talmud.Person)
    (returns : Talmud.Person → Catalog.Entry)
    (rebukes : Talmud.Person → Talmud.Person → Prop)
    (removed : Talmud.Person → Catalog.Entry → Prop)
    (a : king Catalog.judah = Catalog.jehoshaphat ∧ returns Catalog.jehoshaphat = Catalog.jerusalem)
    (b : father Catalog.«jehu-h3058g» = Catalog.hanani ∧ rebukes Catalog.«jehu-h3058g» Catalog.jehoshaphat)
    (c : removed Catalog.jehoshaphat Catalog.asherah) :
    returns (king Catalog.judah) = Catalog.jerusalem ∧
    ∃ p k, father p = Catalog.hanani ∧ rebukes p k ∧ removed k Catalog.asherah := by
  rw [a.1]
  exact ⟨a.2,_,_,b.1,b.2,c⟩

/-! 2Ch.19.4 2Ch.19.5 2Ch.19.6 2Ch.19.7 | jehoshaphat jerusalem beersheba ephraim-mount ephraim judah | What did Josaphat charge the judges?
Josaphat’s journey extends from Bersabee to mount Ephraim. He appoints judges throughout Juda. If all follow his charge against partiality and gifts, a judge taking gifts is excluded. -/
theorem noGifts (home : Talmud.Person → Catalog.Entry)
    (journey : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (mountain : Talmud.Person → Catalog.Entry)
    (judges : Talmud.Person → List Talmud.Person)
    (biased gifts : Talmud.Person → Prop)
    (a : home Catalog.jehoshaphat = Catalog.jerusalem ∧ journey Catalog.jehoshaphat = (Catalog.beersheba,Catalog.«ephraim-mount»))
    (b : mountain Catalog.ephraim = Catalog.«ephraim-mount»)
    (c : ∀ p ∈ judges Catalog.judah, ¬ biased p ∧ ¬ gifts p) :
    home Catalog.jehoshaphat ≠ (journey Catalog.jehoshaphat).1 ∧ (journey Catalog.jehoshaphat).2 = mountain Catalog.ephraim ∧
    ¬ ∃ p ∈ judges Catalog.judah, biased p ∨ gifts p := by
  rw [a.1,a.2,b]
  refine ⟨by decide,rfl,?_⟩
  rintro ⟨p,h,k⟩
  exact k.elim (c _ h).1 (c _ h).2

/-! 2Ch.19.8 2Ch.19.9 2Ch.19.10 2Ch.19.11 | jehoshaphat israel jerusalem amariah-h0568j judah zebadiah-h2069m ishmael-h3458j levi | Who presided in Jerusalem?
Josaphat appoints judges for Israel in Jerusalem. The priest Amarias has charge in sacred matters. Zabadias son of Ismahel heads the king’s business. Levites serve as officers. -/
theorem twoChiefs (appointed : Talmud.Person → Talmud.Person → Catalog.Entry)
    (sacred royal father officers : Talmud.Person → Talmud.Person)
    (a : appointed Catalog.jehoshaphat Catalog.israel = Catalog.jerusalem)
    (b : sacred Catalog.israel = Catalog.«amariah-h0568j» ∧ royal Catalog.judah = Catalog.«zebadiah-h2069m»)
    (c : father Catalog.«zebadiah-h2069m» = Catalog.«ishmael-h3458j» ∧ officers Catalog.judah = Catalog.levi) :
    appointed Catalog.jehoshaphat Catalog.israel = Catalog.jerusalem ∧ father (royal Catalog.judah) = Catalog.«ishmael-h3458j» ∧
    [sacred Catalog.israel,royal Catalog.judah,officers Catalog.judah].Nodup := by
  rw [a,b.1,b.2,c.1,c.2]
  decide

/-! 2Ch.20.1 2Ch.20.2 2Ch.20.3 2Ch.20.4 | moab ammon meunites jehoshaphat syria edom engedi judah | What did Josaphat do when Moab and Ammon came?
The messengers say the force has come from beyond the sea and is at Engaddi. The five texts read Syria or Aram where the source index has Edom. The opening list repeats Ammon in Douay while Russian also mentions Maon. Josaphat proclaims a fast for Juda. -/
theorem fast (douay russian : List Catalog.Entry)
    (origin indexed place : Talmud.Person → Catalog.Entry)
    (fast : Talmud.Person → Talmud.Person → Prop)
    (a : douay = [Catalog.moab,Catalog.ammon,Catalog.ammon] ∧ russian = [Catalog.moab,Catalog.ammon,Catalog.meunites])
    (b : origin Catalog.jehoshaphat = Catalog.syria ∧ indexed Catalog.jehoshaphat = Catalog.edom)
    (c : place Catalog.jehoshaphat = Catalog.engedi ∧ fast Catalog.jehoshaphat Catalog.judah) :
    douay.take 2 = russian.take 2 ∧ ¬ douay.Nodup ∧ russian.Nodup ∧
    [origin Catalog.jehoshaphat,indexed Catalog.jehoshaphat,place Catalog.jehoshaphat].Nodup ∧ fast Catalog.jehoshaphat Catalog.judah := by
  rw [a.1,a.2,b.1,b.2,c.1]
  exact ⟨rfl,by decide,by decide,by decide,c.2⟩

/-! 2Ch.20.5 2Ch.20.6 2Ch.20.7 2Ch.20.8 2Ch.20.9 2Ch.20.10 2Ch.20.11 2Ch.20.12 | jehoshaphat judah jerusalem abraham israel egypt ammon moab seir-mount | How did Josaphat end his prayer?
Josaphat appeals in Jerusalem to the gift made to Abraham’s seed. He recalls three territories that Israel spared on the way from Egypt. A lack of sufficient strength and direction leads to the appeal for help. -/
theorem eyes (stands : Talmud.Person → Talmud.Person → Catalog.Entry)
    (seed : Talmud.Person → Talmud.Person)
    (left : Talmud.Person → Catalog.Entry)
    (spared : Talmud.Person → List Catalog.Entry)
    (able knows appeals : Talmud.Person → Prop)
    (a : stands Catalog.jehoshaphat Catalog.judah = Catalog.jerusalem ∧ seed Catalog.abraham = Catalog.israel)
    (b : left Catalog.israel = Catalog.egypt ∧ spared Catalog.israel = [Catalog.ammon,Catalog.moab,Catalog.«seir-mount»])
    (c : ¬ able Catalog.judah ∧ ¬ knows Catalog.judah)
    (d : ¬ able Catalog.judah → ¬ knows Catalog.judah → appeals Catalog.judah) :
    let p := seed Catalog.abraham
    (spared p).length = 3 ∧ left p ∉ spared p ∧ stands Catalog.jehoshaphat Catalog.judah ∉ spared p ∧
    appeals Catalog.judah := by
  dsimp only
  rw [a.1,a.2,b.1,b.2]
  exact ⟨rfl,by decide,by decide,d c.1 c.2⟩

/-! 2Ch.20.13 2Ch.20.14 2Ch.20.15 2Ch.20.16 2Ch.20.17 | jahaziel-h3166j zechariah-h2148i benaiah-h1141l jeiel-h3273j mattaniah-h4983i levi asaph jehoshaphat judah jerusalem ziz jeruel | What did Jahaziel say?
Jahaziel’s four named forebears trace the Levite to the line of Asaph. He addresses Josaphat, Juda and Jerusalem. The ascent of Sis and the wilderness of Jeruel locate the encounter. Going out to meet the enemy need not mean fighting. -/
theorem notYours (ancestry : Talmud.Person → List Talmud.Person)
    (line : Talmud.Person → Talmud.Person × Talmud.Person)
    (speaks : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (approach : Catalog.Entry → Catalog.Entry)
    (go fight : Talmud.Person → Prop)
    (a : ancestry Catalog.«jahaziel-h3166j» = [Catalog.«zechariah-h2148i»,Catalog.«benaiah-h1141l»,Catalog.«jeiel-h3273j»,
       Catalog.«mattaniah-h4983i»])
    (b : line Catalog.«jahaziel-h3166j» = (Catalog.levi,Catalog.asaph) ∧ speaks Catalog.«jahaziel-h3166j» Catalog.jehoshaphat Catalog.judah = Catalog.jerusalem)
    (c : approach Catalog.ziz = Catalog.jeruel)
    (d : go Catalog.judah ∧ ¬ fight Catalog.judah) :
    (ancestry Catalog.«jahaziel-h3166j»).length = 4 ∧ (line Catalog.«jahaziel-h3166j»).2 ∉ ancestry Catalog.«jahaziel-h3166j» ∧
    speaks Catalog.«jahaziel-h3166j» Catalog.jehoshaphat Catalog.judah ≠ approach Catalog.ziz ∧ ¬ (go Catalog.judah → fight Catalog.judah) := by
  rw [a,b.1,b.2,c]
  exact ⟨rfl,by decide,by decide,fun h => d.2 (h d.1)⟩

/-! 2Ch.20.18 2Ch.20.19 2Ch.20.20 2Ch.20.21 | jehoshaphat judah jerusalem tekoa levi kohath korah israel | Who went before the army?
After the worship at Jerusalem, the singers go ahead of the army in the march through the desert of Thecua. The praise involves the Levites of Caath and Core. Their song concerns the God of Israel. -/
theorem singers (leads : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (groups : Talmud.Person → List Talmud.Person)
    (praise : Talmud.Person → Talmud.Person → Prop)
    (singers army : Nat)
    (a : leads Catalog.jehoshaphat Catalog.judah = (Catalog.jerusalem,Catalog.tekoa))
    (b : groups Catalog.levi = [Catalog.kohath,Catalog.korah] ∧ praise Catalog.levi Catalog.israel)
    (c : singers < army) :
    (leads Catalog.jehoshaphat Catalog.judah).1 ≠ (leads Catalog.jehoshaphat Catalog.judah).2 ∧
    (groups Catalog.levi).length = 2 ∧ praise Catalog.levi Catalog.israel ∧ ¬ army ≤ singers := by
  rw [a,b.1]
  exact ⟨by decide,rfl,b.2,Nat.not_le_of_lt c⟩

/-! 2Ch.20.22 2Ch.20.23 2Ch.20.24 2Ch.20.25 | seir seir-mount ammon moab judah jehoshaphat | How long did the spoiling take?
Ammon and Moab strike the inhabitants of mount Seir before turning against each other. Juda arrives after the fighting and Josaphat’s company gathers spoil for three days. -/
theorem threeDays (attack : Catalog.Entry → Catalog.Entry → Nat)
    (mountain : Catalog.Entry → Catalog.Entry)
    (arrives days : Talmud.Person → Nat)
    (a : mountain Catalog.seir = Catalog.«seir-mount»)
    (b : attack Catalog.ammon Catalog.«seir-mount» < attack Catalog.ammon Catalog.moab ∧ attack Catalog.moab Catalog.«seir-mount» < attack Catalog.moab Catalog.ammon)
    (c : attack Catalog.ammon Catalog.moab < arrives Catalog.judah ∧ attack Catalog.moab Catalog.ammon < arrives Catalog.judah)
    (d : days Catalog.jehoshaphat = 3) :
    max (attack Catalog.ammon (mountain Catalog.seir)) (attack Catalog.moab (mountain Catalog.seir)) < arrives Catalog.judah ∧
    days Catalog.jehoshaphat + 1 = 4 := by
  rw [a,d]
  omega

/-! 2Ch.20.25 2Ch.20.26 2Ch.20.27 2Ch.20.28 2Ch.20.29 2Ch.20.30 | jehoshaphat beracah-valley judah jerusalem israel | Why the valley of Blessing?
The fourth day follows three days gathering spoil. The blessing gives the valley its name. Josaphat leads Juda back into Jerusalem. Peace follows the report of the victory for Israel. -/
theorem fourthDay (days : Talmud.Person → Nat)
    (assembly : Nat → Catalog.Entry)
    (returned : Talmud.Person → Talmud.Person → Catalog.Entry)
    (heard : Talmud.Person → Prop)
    (peace : Talmud.Person → Prop)
    (a : days Catalog.jehoshaphat = 3 ∧ assembly 4 = Catalog.«beracah-valley»)
    (b : returned Catalog.jehoshaphat Catalog.judah = Catalog.jerusalem)
    (c : heard Catalog.israel ∧ (heard Catalog.israel → peace Catalog.jehoshaphat)) :
    assembly (days Catalog.jehoshaphat + 1) = Catalog.«beracah-valley» ∧
    assembly 4 ≠ returned Catalog.jehoshaphat Catalog.judah ∧ peace Catalog.jehoshaphat := by
  rw [a.1,b]
  exact ⟨a.2,by rw [a.2]; decide,c.2 c.1⟩

/-! 2Ch.20.31 2Ch.20.32 2Ch.20.33 2Ch.20.34 | judah jehoshaphat jerusalem asa azubah-h5806g shilhi jehu-h3058g hanani israel | How long did Josaphat reign?
Josaphat son of Asa begins at thirty-five and reigns twenty-five years in Jerusalem. His mother is Azuba daughter of Selahi. The words of Jehu son of Hanani enter the record of Israel’s kings. -/
theorem josaphat (king mother father writer entry : Talmud.Person → Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (years : Talmud.Person → Nat × Nat)
    (a : king Catalog.judah = Catalog.jehoshaphat ∧ city Catalog.jehoshaphat = Catalog.jerusalem ∧ years Catalog.jehoshaphat = (35,25))
    (b : father Catalog.jehoshaphat = Catalog.asa ∧ mother Catalog.jehoshaphat = Catalog.«azubah-h5806g» ∧ father Catalog.«azubah-h5806g» = Catalog.shilhi)
    (c : writer Catalog.jehoshaphat = Catalog.«jehu-h3058g» ∧ father Catalog.«jehu-h3058g» = Catalog.hanani ∧ entry Catalog.«jehu-h3058g» = Catalog.israel) :
    let k := king Catalog.judah
    city k = Catalog.jerusalem ∧ (years k).1 + (years k).2 = 60 ∧
    [father k,father (mother k),father (writer k)].Nodup ∧ entry (writer k) ≠ Catalog.judah := by
  dsimp only
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2]
  decide

/-! 2Ch.20.35 2Ch.20.36 2Ch.20.37 | judah jehoshaphat israel ahaziah-h0274g ezion-geber tarshish eliezer-h0461l dodavahu mareshah | Why were the ships broken?
Josaphat of Juda and Ochozias of Israel build at Asiongaber for a voyage to Tharsis. Eliezer son of Dodau of Maresa connects the wreck with their alliance. Wreck before departure excludes sailing on those ships. -/
theorem broken (king father : Talmud.Person → Talmud.Person)
    (fromTown : Talmud.Person → Catalog.Entry)
    (builds : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (league : Talmud.Person → Talmud.Person → Prop)
    (warns : Talmud.Person → Talmud.Person → Prop)
    (wrecked sailed : Prop)
    (a : king Catalog.judah = Catalog.jehoshaphat ∧ king Catalog.israel = Catalog.«ahaziah-h0274g»)
    (b : builds Catalog.jehoshaphat Catalog.«ahaziah-h0274g» = (Catalog.«ezion-geber»,Catalog.tarshish))
    (c : father Catalog.«eliezer-h0461l» = Catalog.dodavahu ∧ fromTown Catalog.«eliezer-h0461l» = Catalog.mareshah)
    (d : league Catalog.jehoshaphat Catalog.«ahaziah-h0274g» ∧ warns Catalog.«eliezer-h0461l» Catalog.jehoshaphat)
    (judgment : warns Catalog.«eliezer-h0461l» Catalog.jehoshaphat → league Catalog.jehoshaphat Catalog.«ahaziah-h0274g» → wrecked)
    (requiresShips : sailed → ¬ wrecked) :
    let project := builds (king Catalog.judah) (king Catalog.israel)
    project.1 ≠ project.2 ∧ (∃ p, father p = Catalog.dodavahu ∧ fromTown p = Catalog.mareshah ∧
      warns p (king Catalog.judah)) ∧ wrecked ∧ ¬sailed := by
  dsimp only
  rw [a.1,a.2,b]
  have loss := judgment d.2 d.1
  exact ⟨by decide,⟨_,c.1,c.2,d.2⟩,loss,fun h => requiresShips h loss⟩

/-! 2Ch.21.1 2Ch.21.2 2Ch.21.3 2Ch.21.4 2Ch.21.5 2Ch.21.6 2Ch.21.7 | jehoshaphat david jehoram azariah-h5838q jehiel-h3171j zechariah-h2148j azariahu michael-h4317o shephatiah-h8203k judah israel jerusalem ahab | What did Joram do on his accession?
Joram succeeds Josaphat. The six named brothers include Azarias first and Azaria fourth. Douay gives Josaphat the title king of Juda here and Hebrew gives Israel. Joram’s eight years in Jerusalem follow his accession at thirty-two. -/
theorem joram (successor buried : Talmud.Person → Talmud.Person)
    (brothers : Talmud.Person → List Talmud.Person)
    (titles : Talmud.Person → Talmud.Person × Talmud.Person)
    (reign : Talmud.Person → Catalog.Entry → Nat × Nat)
    (marriedInto : Talmud.Person → Talmud.Person)
    (a : buried Catalog.jehoshaphat = Catalog.david ∧ successor Catalog.jehoshaphat = Catalog.jehoram)
    (b : brothers Catalog.jehoram = [Catalog.«azariah-h5838q»,Catalog.«jehiel-h3171j»,Catalog.«zechariah-h2148j»,Catalog.azariahu,
       Catalog.«michael-h4317o»,Catalog.«shephatiah-h8203k»])
    (c : titles Catalog.jehoshaphat = (Catalog.judah,Catalog.israel))
    (d : reign Catalog.jehoram Catalog.jerusalem = (32,8) ∧ marriedInto Catalog.jehoram = Catalog.ahab) :
    let k := successor Catalog.jehoshaphat
    let xs := brothers k
    let years := reign k Catalog.jerusalem
    xs.length = 6 ∧ xs.Nodup ∧ xs[0]? ≠ xs[3]? ∧ k ∉ xs ∧
    (titles Catalog.jehoshaphat).1 ≠ (titles Catalog.jehoshaphat).2 ∧ marriedInto k ≠ buried Catalog.jehoshaphat ∧
    years.1 + years.2 = 40 := by
  dsimp only
  rw [a.1,a.2,b,c,d.1,d.2]
  decide

/-! 2Ch.21.8 2Ch.21.9 2Ch.21.10 2Ch.21.11 | judah edom libnah jehoram jerusalem | Who revolted under Joram?
Joram’s action at night does not restore lasting rule over Edom. Edom and Lobna both revolt from Juda. The notice about Jerusalem concerns a different part of his rule. -/
theorem revolted (revolt : Talmud.Person → List Catalog.Entry)
    (strikes corrupts : Talmud.Person → Catalog.Entry → Prop)
    (a : revolt Catalog.judah = [Catalog.edom,Catalog.libnah])
    (b : strikes Catalog.jehoram Catalog.edom ∧ corrupts Catalog.jehoram Catalog.jerusalem) :
    (revolt Catalog.judah).length = 2 ∧ ∃ p ∈ revolt Catalog.judah, strikes Catalog.jehoram p ∧
    ∃ q ∉ revolt Catalog.judah, corrupts Catalog.jehoram q := by
  rw [a]
  exact ⟨rfl,Catalog.edom,by decide,b.1,Catalog.jerusalem,by decide,b.2⟩

/-! 2Ch.21.10 2Ch.21.12 2Ch.21.13 2Ch.21.14 2Ch.21.15 | elijah jehoram david judah jehoshaphat asa jerusalem ahab israel | What did Elias’ letter say?
The letter from Elias invokes David, names Josaphat and Asa as examples left aside, and compares the conduct in Juda and Jerusalem with the house of Achab in Israel. It warns of illness and harm to the household. -/
theorem letter (invokes recipient : Talmud.Person → Talmud.Person)
    (models : Talmud.Person → List Talmud.Person)
    (imitates : Talmud.Person → Catalog.Entry → Talmud.Person)
    (house : Talmud.Person → Talmud.Person)
    (warns : Talmud.Person → List String)
    (recipientKing : recipient Catalog.elijah = Catalog.jehoram)
    (a : invokes Catalog.elijah = Catalog.david ∧ models Catalog.judah = [Catalog.jehoshaphat,Catalog.asa])
    (b : imitates Catalog.judah Catalog.jerusalem = Catalog.ahab ∧ house Catalog.israel = Catalog.ahab)
    (c : warns Catalog.elijah = ["household","illness"]) :
    recipient Catalog.elijah ∉ models Catalog.judah ∧ imitates Catalog.judah Catalog.jerusalem = house Catalog.israel ∧
    imitates Catalog.judah Catalog.jerusalem ∉ List.cons (invokes Catalog.elijah) (models Catalog.judah) ∧
    (warns Catalog.elijah).length = 2 ∧ "illness" ∈ warns Catalog.elijah := by
  rw [recipientKing,a.1,a.2,b.1,b.2,c]
  decide

/-! 2Ch.21.16 2Ch.21.17 2Ch.21.18 2Ch.21.19 2Ch.21.20 | judah philistia arabia cush jehoram ahaziah jerusalem david | How did Joram die?
The raiders leave only the youngest son, here called Joachaz. The illness lasts two years in an eight-year reign. Burial in the city of David is compatible with exclusion from the royal tombs. -/
theorem notDesired (raiders : Talmud.Person → List Catalog.Entry)
    (beside : Catalog.Entry → Catalog.Entry)
    (king : Talmud.Person → Talmud.Person)
    (left : Talmud.Person → List Talmud.Person)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (ill : Talmud.Person → Nat)
    (buried : Talmud.Person → Talmud.Person)
    (royalTomb : Talmud.Person → Prop)
    (a : raiders Catalog.judah = [Catalog.philistia,Catalog.arabia] ∧ beside Catalog.arabia = Catalog.cush)
    (b : king Catalog.judah = Catalog.jehoram ∧ left Catalog.jehoram = [Catalog.ahaziah])
    (c : years Catalog.jehoram Catalog.jerusalem = 8 ∧ ill Catalog.jehoram = 2)
    (d : buried Catalog.jehoram = Catalog.david ∧ ¬ royalTomb Catalog.jehoram) :
    let k := king Catalog.judah
    beside Catalog.arabia ∉ raiders Catalog.judah ∧ (left k).length = 1 ∧
    years k Catalog.jerusalem = 4*ill k ∧ buried k = Catalog.david ∧ ¬ royalTomb k := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c.1,c.2]
  exact ⟨by decide,rfl,rfl,d⟩

/-! 2Ch.22.1 2Ch.22.2 2Ch.22.3 2Ch.22.4 2Ch.22.5 2Ch.22.6 | judah jerusalem arabia ahaziah jehoram athaliah omri israel joram ahab syria hazael ramoth gilead jezreel | Who counselled Ochozias?
Athalia and the house of Achab influence Ochozias. His father Joram of Juda and the wounded Joram of Israel are different men. He goes to Jezrahel to visit the latter after the fighting against Hazael at Ramoth Galaad. -/
theorem counsel (raiders : Talmud.Person → Catalog.Entry)
    (capital : Talmud.Person → Catalog.Entry)
    (king mother father descent : Talmud.Person → Talmud.Person)
    (rules : Catalog.Entry → Talmud.Person)
    (field : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (visits : Talmud.Person → Talmud.Person → Catalog.Entry)
    (atCourt : capital Catalog.judah = Catalog.jerusalem)
    (a : raiders Catalog.judah = Catalog.arabia ∧ king Catalog.judah = Catalog.ahaziah ∧ father Catalog.ahaziah = Catalog.jehoram)
    (b : mother Catalog.ahaziah = Catalog.athaliah ∧ descent Catalog.athaliah = Catalog.omri)
    (c : king Catalog.israel = Catalog.joram ∧ father Catalog.joram = Catalog.ahab)
    (d : rules Catalog.syria = Catalog.hazael ∧ field Catalog.joram Catalog.hazael = (Catalog.ramoth,Catalog.gilead))
    (e : visits Catalog.ahaziah Catalog.joram = Catalog.jezreel) :
    let k := king Catalog.judah
    let wounded := king Catalog.israel
    father k ≠ wounded ∧ descent (mother k) = Catalog.omri ∧ father wounded = Catalog.ahab ∧
    (field wounded (rules Catalog.syria)).2 = Catalog.gilead ∧
    [capital Catalog.judah,raiders Catalog.judah,(field wounded (rules Catalog.syria)).1,visits k wounded].Nodup := by
  dsimp only
  rw [atCourt,a.1,a.2.1,a.2.2,b.1,b.2,c.1,c.2,d.1,d.2,e]
  decide

/-! 2Ch.22.7 2Ch.22.8 2Ch.22.9 | judah ahaziah joram jehu nimshi ahab samaria jehoshaphat | Where was Ochozias found?
Ochozias comes to Joram. Jehu, named with Namsi, is commissioned against Achab’s house. The account sets the capture in Samaria and links the burial of Juda’s king to his descent from Josaphat. -/
theorem found (king visited line target : Talmud.Person → Talmud.Person)
    (captured : Talmud.Person → Talmud.Person → Catalog.Entry)
    (buriedFor : Talmud.Person → Talmud.Person)
    (a : king Catalog.judah = Catalog.ahaziah ∧ visited Catalog.ahaziah = Catalog.joram)
    (b : line Catalog.jehu = Catalog.nimshi ∧ target Catalog.jehu = Catalog.ahab)
    (c : captured Catalog.jehu Catalog.ahaziah = Catalog.samaria ∧ buriedFor Catalog.ahaziah = Catalog.jehoshaphat) :
    let k := king Catalog.judah
    ∃ p, line p = Catalog.nimshi ∧ captured p k = Catalog.samaria ∧
    [visited k,target p,buriedFor k].Nodup := by
  dsimp only
  rw [a.1]
  refine ⟨_,b.1,c.1,?_⟩
  rw [a.2,b.2,c.2]
  decide

/-! 2Ch.22.10 2Ch.22.11 2Ch.22.12 | jehosheba jehoram jehoiada joash ahaziah judah athaliah | How was Joas saved?
The attack by Athalia on the royal house is followed by an explicit exception. Josabeth, daughter of Joram and wife of Joiada, hides Joas son of Ochozias for six years. This preserves a child of the royal house of Juda. -/
theorem sixYears (father spouse : Talmud.Person → Talmud.Person)
    (hides : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (house : Talmud.Person → Talmud.Person)
    (survives : Talmud.Person → Prop)
    (a : father Catalog.jehosheba = Catalog.jehoram ∧ spouse Catalog.jehosheba = Catalog.jehoiada)
    (b : father Catalog.joash = Catalog.ahaziah ∧ house Catalog.joash = Catalog.judah)
    (c : hides Catalog.jehosheba Catalog.joash Catalog.athaliah = 6 ∧ survives Catalog.joash) :
    (∃ p q, father p = Catalog.jehoram ∧ spouse p = Catalog.jehoiada ∧ father q = Catalog.ahaziah ∧
      hides p q Catalog.athaliah + 1 = 7) ∧ ¬ ∀ x, house x = Catalog.judah → ¬ survives x := by
  exact ⟨⟨_,_,a.1,a.2,b.1,by rw [c.1]⟩,fun h => h _ b.2 c.2⟩

/-! 2Ch.22.11 2Ch.23.1 2Ch.23.2 2Ch.23.3 2Ch.23.4 2Ch.23.5 2Ch.23.6 2Ch.23.7 | jehoiada azariah-h5838s jeroham-h3395m ishmael-h3458k jehohanan-h3076k azariah-h5838t obed-h5744k maaseiah-h4641h adaiah-h5718j elishaphat zichri-h2147o judah levi israel jerusalem joash david sabbath foundation-gate | Who might enter the house of the Lord?
Five captains join Joiada, including two named Azarias with different fathers. Levites and family heads gather in Jerusalem. The sabbath rota includes the Foundation gate. Permission to enter is restricted to priests and ministering Levites. -/
theorem onlyPriests (officers : Talmud.Person → List (Talmud.Person × Talmud.Person))
    (gathered : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (line : Talmud.Person → Talmud.Person)
    (gate : Catalog.Entry → Catalog.Entry)
    (enter priest ministers : Talmud.Person → Prop)
    (a : officers Catalog.jehoiada = [(Catalog.«azariah-h5838s»,Catalog.«jeroham-h3395m»),(Catalog.«ishmael-h3458k»,Catalog.«jehohanan-h3076k»),
       (Catalog.«azariah-h5838t»,Catalog.«obed-h5744k»),(Catalog.«maaseiah-h4641h»,Catalog.«adaiah-h5718j»),
       (Catalog.elishaphat,Catalog.«zichri-h2147o»)])
    (b : gathered Catalog.judah Catalog.levi Catalog.israel = Catalog.jerusalem ∧ line Catalog.joash = Catalog.david)
    (c : gate Catalog.sabbath = Catalog.«foundation-gate»)
    (d : ∀ p, enter p → priest p ∨ ministers p) :
    let xs := officers Catalog.jehoiada
    xs.length = 5 ∧ (xs.map Prod.fst).Nodup ∧ (xs.map Prod.snd).Nodup ∧
    gate Catalog.sabbath ≠ gathered Catalog.judah Catalog.levi Catalog.israel ∧ line Catalog.joash = Catalog.david ∧
    ∀ p, ¬ priest p → ¬ ministers p → ¬ enter p := by
  rw [a,b.1,c]
  refine ⟨rfl,by decide,by decide,by decide,b.2,?_⟩
  intro p hp hm he
  exact (d p he).elim hp hm

/-! 2Ch.22.11 2Ch.23.8 2Ch.23.9 2Ch.23.10 2Ch.23.11 | jehoiada sabbath david joash levi judah | What was put upon Joas?
The incoming and outgoing sabbath courses are retained. Joiada gives out David’s weapons. The crown and testimony accompany Joas’s anointing before Juda and the Levites. -/
theorem crowned (held : Talmud.Person → Catalog.Entry → Bool → Prop)
    (weapons anointed : Talmud.Person → Talmud.Person)
    (obey : Talmud.Person → Talmud.Person → Prop)
    (received : Talmud.Person → List String)
    (a : held Catalog.jehoiada Catalog.sabbath true ∧ held Catalog.jehoiada Catalog.sabbath false)
    (b : weapons Catalog.jehoiada = Catalog.david ∧ anointed Catalog.jehoiada = Catalog.joash)
    (c : obey Catalog.levi Catalog.jehoiada ∧ obey Catalog.judah Catalog.jehoiada)
    (d : received Catalog.joash = ["crown","testimony"]) :
    (∀ incoming, held Catalog.jehoiada Catalog.sabbath incoming) ∧ weapons Catalog.jehoiada ≠ anointed Catalog.jehoiada ∧
    obey Catalog.levi Catalog.jehoiada ∧ obey Catalog.judah Catalog.jehoiada ∧ "crown" ∈ received (anointed Catalog.jehoiada) ∧
    "testimony" ∈ received (anointed Catalog.jehoiada) := by
  rw [b.1,b.2,d]
  exact ⟨by intro i; cases i; exact a.2; exact a.1,by decide,c.1,c.2,by decide⟩

/-! 2Ch.23.12 2Ch.23.13 2Ch.23.14 2Ch.23.15 | athaliah jehoiada | Where was Athalia slain?
Athalia enters the temple when she hears the acclamation. Joiada forbids killing her there. Her death inside the palace horse gate is distinguished from her entry into the temple. -/
theorem horseGate (entered death : Talmud.Person → String)
    (forbids : Talmud.Person → Talmud.Person → String → Prop)
    (a : entered Catalog.athaliah = "temple" ∧ forbids Catalog.jehoiada Catalog.athaliah "temple")
    (b : death Catalog.athaliah = "palace horse gate") :
    forbids Catalog.jehoiada Catalog.athaliah (entered Catalog.athaliah) ∧ entered Catalog.athaliah ≠ death Catalog.athaliah := by
  rw [a.1,b]
  exact ⟨a.2,by decide⟩

/-! 2Ch.22.11 2Ch.23.16 2Ch.23.17 2Ch.23.18 2Ch.23.19 2Ch.23.20 2Ch.23.21 | jehoiada joash baal mattan levi moses david athaliah | What covenant did Joiada make?
Joiada makes a covenant with the king and people. Mathan is identified with Baal’s altar. The restored service follows the law of Moses and the order of David. The city is quiet after Athalia’s death. -/
theorem covenant (covenant : Talmud.Person → Talmud.Person → Prop)
    (priest : Catalog.Entry → Talmud.Person)
    (law order : Talmud.Person → Talmud.Person)
    (dead : Talmud.Person → Prop)
    (quiet : Prop)
    (a : covenant Catalog.jehoiada Catalog.joash ∧ priest Catalog.baal = Catalog.mattan)
    (b : law Catalog.levi = Catalog.moses ∧ order Catalog.levi = Catalog.david)
    (c : dead Catalog.athaliah ∧ quiet) :
    covenant Catalog.jehoiada Catalog.joash ∧ priest Catalog.baal ≠ Catalog.jehoiada ∧ law Catalog.levi ≠ order Catalog.levi ∧
    dead Catalog.athaliah ∧ quiet := by
  rw [a.2,b.1,b.2]
  exact ⟨a.1,by decide,by decide,c⟩

end Bible.TwoChroniclesJosaphat

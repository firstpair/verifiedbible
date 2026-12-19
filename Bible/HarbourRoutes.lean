import Bible.Catalog

namespace Bible.HarbourRoutes

/-! 2Ma.5.21 | antiochus antiochus-illustrious antioch | Does the shared name identify the returning king by itself?
The passage describes the return to Antioch and a boast about sailing over land. The heading Antiochus covers several kings. The bearer here has a separate key, even when a search leads to the same passage. -/
theorem king (returned : Talmud.Person → Catalog.Entry → Prop)
    (home : returned Catalog.«antiochus-illustrious» Catalog.antioch) :
    Catalog.antiochus.kind = .spelling ∧ Catalog.antioch.kind = .place ∧
    ∃ p, returned p Catalog.antioch ∧ p.slug ≠ Catalog.antiochus.slug := by
  exact ⟨rfl, rfl, Catalog.«antiochus-illustrious», home, by decide⟩

/-! Act.13.4 Act.13.5 | seleucia cyprus salamis judah | Which place is the island and which the city of preaching?
The party sails from Seleucia to Cyprus and preaches at Salamina. The Juda key here denotes the Jewish community rather than an additional traveller. The three locations occupy different roles. -/
theorem salami (synagogue : Catalog.Entry → Talmud.Person → Prop)
    (meeting : synagogue Catalog.salamis Catalog.judah) : ∃ city, synagogue city Catalog.judah ∧ city ≠ Catalog.cyprus ∧ city ≠ Catalog.seleucia := by
  exact ⟨Catalog.salamis,meeting,by decide,by decide⟩

/-! Act.13.13 | paul mark paphos perga pamphylia jerusalem | How does the company divide at Perge?
Paul’s party sails from Paphos to Perge in Pamphylia. John leaves for Jerusalem. The port at which they separate and the stated destination of John differ. -/
theorem parting (leg : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (first : leg Catalog.paul Catalog.paphos = Catalog.perga)
    (whereAt : region Catalog.perga = Catalog.pamphylia)
    (returning : leg Catalog.mark Catalog.perga = Catalog.jerusalem) : region (leg Catalog.paul Catalog.paphos) = Catalog.pamphylia ∧ leg Catalog.mark Catalog.perga ≠ leg Catalog.paul Catalog.paphos := by
  rw [first, whereAt, returning]; decide

/-! Act.14.25 Act.14.26 | antioch gentile | What was reported at the end of the voyage?
The assembly at Antioch heard that the door of faith had opened to the Gentiles. This gives a named audience for the report of inclusion. -/
theorem report (hears : Catalog.Entry → Catalog.Entry → Prop)
    (news : hears Catalog.antioch Catalog.gentile) : ¬(∀ city, ¬hears city Catalog.gentile) := by
  exact fun none => none _ news

/-! Act.15.39 Act.15.40 Act.15.41 | barnabas mark cyprus paul silas syria cilicia | Who takes which companion after the disagreement?
Barnabas sails with Mark to Cyprus. Paul chooses Silas and passes through Syria and Cilicia. The companions differ, and the named island is outside Paul’s two-region list. -/
theorem companions (takes : Talmud.Person → Talmud.Person)
    (a : takes Catalog.barnabas = Catalog.mark)
    (b : takes Catalog.paul = Catalog.silas) : takes Catalog.barnabas ≠ takes Catalog.paul ∧ Catalog.cyprus ∉ [Catalog.syria,Catalog.cilicia] := by
  rw [a,b]; decide

/-! Act.16.11 Act.16.12 | troas samothrace neapolis philippi macedonia rome | Does a Roman colony add a stop in Rome?
The route goes by Samothracia and Neapolis to Philippi in Macedonia. Colony status adds no Roman port call to this route. -/
theorem colony (region : Catalog.Entry → Catalog.Entry)
    (location : region Catalog.philippi = Catalog.macedonia) : region Catalog.philippi ≠ Catalog.rome ∧ Catalog.rome ∉ [Catalog.troas,Catalog.samothrace,Catalog.neapolis,Catalog.philippi] := by
  rw [location]; decide

/-! Act.16.12 Act.16.13 Act.16.14 | lydia paul thyatira philippi | Does Lydia’s city of origin determine where she hears Paul?
She comes from Thyatira. The encounter by the river belongs to the stay at Philippi. These two places differ. -/
theorem listener (home : Talmud.Person → Catalog.Entry)
    (heardAt : Talmud.Person → Talmud.Person → Catalog.Entry)
    (trade : home Catalog.lydia = Catalog.thyatira)
    (river : heardAt Catalog.lydia Catalog.paul = Catalog.philippi) : home Catalog.lydia ≠ heardAt Catalog.lydia Catalog.paul := by
  rw [trade,river]; decide

/-! Act.18.18 Act.18.19 | paul aquila priscilla cenchreae syria ephesus | Must companions at departure stay together throughout the journey?
Priscilla and Aquila accompany Paul as he sets out for Syria. Cenchreae is named at departure. He leaves the pair at Ephesus. The three names at departure reduce to two in the group left behind. -/
theorem party : [Catalog.paul,Catalog.priscilla,Catalog.aquila].eraseDups.length - [Catalog.priscilla,Catalog.aquila].eraseDups.length = 1 ∧ Catalog.ephesus ∉ [Catalog.cenchreae,Catalog.syria] := by
  decide

/-! Act.18.19 Act.18.20 Act.18.21 Act.18.22 | paul judah ephesus caesarea antioch | Does the conditional promise of return describe the next landfall?
After speaking in the synagogue Paul leaves Ephesus, lands at Caesarea and reaches Antioch. The Juda key denotes his Jewish audience. The next landing differs from the place he hopes to revisit. -/
theorem leave (speaks : Catalog.Entry → Talmud.Person → Prop)
    (audience : speaks Catalog.ephesus Catalog.judah) : ∃ port, speaks port Catalog.judah ∧ port ∉ [Catalog.caesarea,Catalog.antioch] := by
  exact ⟨Catalog.ephesus,audience,by decide⟩

/-! Act.20.3 | paul judah syria macedonia | What changed after the plot was discovered?
The text describes a proposed voyage to Syria and a decision to return through Macedonia after the plot. The Juda key indexes the collective reference, without assigning the plot to every member of that people. -/
theorem detour (plan route : Talmud.Person → Catalog.Entry)
    (threat : Talmud.Person → Prop)
    (initial : plan Catalog.paul = Catalog.syria)
    (plot : threat Catalog.judah)
    (decision : threat Catalog.judah → route Catalog.paul = Catalog.macedonia) : plan Catalog.paul ≠ route Catalog.paul := by
  rw [initial,decision plot]; decide

/-! Act.20.4 | sopater pyrrhus aristarchus secundus gaius-g1050h timothy tychicus trophimus | Does naming the father make eight companions?
The list contains seven companions. Pyrrhus occurs as Sopater’s father and is outside the seven listed travellers. -/
theorem travellers : let party := [Catalog.sopater,Catalog.aristarchus,Catalog.secundus,Catalog.«gaius-g1050h»,Catalog.timothy,Catalog.tychicus,Catalog.trophimus]; party.eraseDups.length = 7 ∧ Catalog.pyrrhus ∉ party := by
  decide

/-! Act.20.4 Act.20.5 | berea thessalonica derbe asia troas | Is the meeting place one of the four origins named in the list?
The advance party waits in Troas. Berea, Thessalonica, Derbe and Asia describe origins in the preceding verse. -/
theorem origins : Catalog.troas ∉ [Catalog.berea,Catalog.thessalonica,Catalog.derbe,Catalog.asia] := by
  decide

/-! Act.20.5 Act.20.6 | philippi troas | How many days are counted for the voyage and the stay?
Five days from Philippi to Troas and a seven-day stay give twelve when counted as consecutive durations. -/
theorem days (sail : Catalog.Entry → Catalog.Entry → Nat)
    (stay : Catalog.Entry → Nat)
    (a : sail Catalog.philippi Catalog.troas = 5)
    (b : stay Catalog.troas = 7) : sail Catalog.philippi Catalog.troas + stay Catalog.troas = 12 := by
  omega

/-! Act.20.14 Act.20.15 | assos mitylene chios samos trogyllium miletus | Does the additional Greek stop change the order of the common landmarks?
After Assos the English account names Mitylene, Chios, Samos and Miletus. Removing Trogyllium from the longer Greek sequence gives that order. -/
theorem sequence : [Catalog.assos,Catalog.mitylene,Catalog.chios,Catalog.samos,Catalog.trogyllium,Catalog.miletus].erase Catalog.trogyllium = [Catalog.assos,Catalog.mitylene,Catalog.chios,Catalog.samos,Catalog.miletus] := by
  decide

/-! Act.20.16 Act.20.17 Act.20.37 Act.20.38 | paul ephesus asia jerusalem miletus | Does passing Ephesus preclude meeting its elders?
Paul wants to avoid delay in Asia on his way to Jerusalem. The farewell at Miletus can occur without a stop in Ephesus. -/
theorem farewell (destination : Talmud.Person → Catalog.Entry)
    (met : Talmud.Person → Catalog.Entry → Prop)
    (goal : destination Catalog.paul = Catalog.jerusalem)
    (tears : met Catalog.paul Catalog.miletus) : ∃ place, met Catalog.paul place ∧ place ≠ Catalog.ephesus ∧ destination Catalog.paul ≠ Catalog.asia := by
  refine ⟨Catalog.miletus,tears,by decide,?_⟩; rw [goal]; decide

/-! Act.21.1 | cos rhodes patara | Which island intervenes before Patara?
Starting with Coos, the route lists Rhodes second and Patara third. -/
theorem islands : [Catalog.cos,Catalog.rhodes,Catalog.patara][1]? = some Catalog.rhodes ∧ [Catalog.cos,Catalog.rhodes,Catalog.patara].getLast? = some Catalog.patara := by
  decide

/-! Act.20.16 Act.21.4 | paul jerusalem | Do the disciples advise Paul to follow his announced intention?
The intention and the warning have one destination. Paul hopes to reach Jerusalem and the disciples urge him to stay away. -/
theorem warning (plans warned : Talmud.Person → Catalog.Entry → Prop)
    (goal : plans Catalog.paul Catalog.jerusalem)
    (advice : warned Catalog.paul Catalog.jerusalem) : ∃ p, plans Catalog.paul p ∧ warned Catalog.paul p := by
  exact ⟨_,goal,advice⟩

/-! Act.21.7 Act.21.8 | tyre acco caesarea paul | Where does the voyage by sea end?
The passage from Tyre ends at Ptolemais. The next day the party reaches Caesarea. The directory indexes Ptolemais as Acco. -/
theorem lastLeg (seaEnd : Catalog.Entry → Catalog.Entry)
    (nextDay : Talmud.Person → Catalog.Entry)
    (a : seaEnd Catalog.tyre = Catalog.acco)
    (b : nextDay Catalog.paul = Catalog.caesarea) : seaEnd Catalog.tyre ≠ nextDay Catalog.paul := by
  rw [a,b]; decide

/-! Act.28.7 Act.28.8 | paul publius | Who visits the sick father?
The man visited by Paul is identified by his relationship to Publius. Substitution connects the visitor and the householder’s father. -/
theorem visit (father : Talmud.Person → Talmud.Person)
    (visited : Talmud.Person → Talmud.Person → Prop)
    (patient : Talmud.Person)
    (kin : patient = father Catalog.publius)
    (event : visited Catalog.paul patient) : visited Catalog.paul (father Catalog.publius) := by
  rw [← kin]; exact event

/-! 2Co.11.26 | paul gentile | Does Paul confine danger to the sea?
Alongside the perils of waters Paul names dangers from Gentiles. An inventory of his dangers must therefore accommodate people as well as places. -/
theorem danger (risk : Talmud.Person → Catalog.Entry → Prop)
    (people : risk Catalog.paul Catalog.gentile) : ∃ source, risk Catalog.paul source ∧ source.kind = .people := by
  exact ⟨Catalog.gentile,people,rfl⟩

/-! 2Ch.9.10 2Ch.9.11 | hiram solomon ophir judah | Do the trees have only one use after the voyage?
The servants of Hiram and Solomon bring the timber from Ophir. In Juda it goes into stairs and musical instruments. The latter use alone defeats a restriction to construction. -/
theorem uses (brought : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (used : Talmud.Person → String → Prop)
    (cargo : brought Catalog.hiram Catalog.solomon Catalog.ophir)
    (harps : used Catalog.judah "harps") : brought Catalog.hiram Catalog.solomon Catalog.ophir ∧ ¬(∀ use, used Catalog.judah use → use = "stairs") := by
  exact ⟨cargo,fun only => (by decide : "harps" ≠ "stairs") (only _ harps)⟩

/-! Neh.13.16 | tyre judah jerusalem | Does the merchant’s origin locate the sale?
The Tyrians sell fish to the children of Juda in Jerusalem. Seller origin, buyer community and place of sale occupy different roles. -/
theorem market (sale : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (fish : sale Catalog.tyre Catalog.judah Catalog.jerusalem) : ∃ origin town, sale origin Catalog.judah town ∧ origin ≠ town := by
  exact ⟨Catalog.tyre,Catalog.jerusalem,fish,by decide⟩

/-! Isa.23.2 Isa.23.3 Isa.23.4 Isa.23.5 | sidon brook-of-egypt nile egypt tyre | Whose loss reaches Egypt?
Merchants from Sidon and the harvest of the river fill the market. Egypt mourns news from Tyre. The directory links both the brook and Nile to the river passage, which need not collapse their separate keys. -/
theorem river (source : Catalog.Entry → Prop)
    (first : source Catalog.nile)
    (second : source Catalog.«brook-of-egypt») : ¬(∀ a b, source a → source b → a = b) ∧ [Catalog.sidon,Catalog.egypt,Catalog.tyre].Nodup := by
  exact ⟨fun rule => (by decide : Catalog.nile ≠ Catalog.«brook-of-egypt») (rule _ _ first second),by decide⟩

/-! Isa.23.6 Isa.23.7 Isa.23.8 Isa.23.9 Isa.23.10 Isa.23.11 | tarshish tyre nile canaan | Are the names in the oracle interchangeable with its river image?
The address concerns Tyre, its trading partners and the strongholds of Chanaan. The Hebrew reading names Tharsis and the Nile in the comparison. The index keeps the river distinct from the commercial and territorial entries. -/
theorem riverImage : Catalog.nile ∉ [Catalog.tarshish,Catalog.tyre,Catalog.canaan] := by
  decide

/-! Isa.23.12 | sidon cyprus | Does a crossing promise rest on the far side?
The instruction to cross from Sidon to Cethim is followed by a denial of rest there. Even a successful crossing would fail to guarantee respite. -/
theorem refuge (cross : Catalog.Entry → Catalog.Entry → Prop)
    (rest : Catalog.Entry → Prop)
    (voyage : cross Catalog.sidon Catalog.cyprus)
    (denied : ¬rest Catalog.cyprus) : ¬(∀ a b, cross a b → rest b) := by
  exact fun rule => denied (rule _ _ voyage)

/-! Isa.23.13 Isa.23.14 Isa.23.15 Isa.23.16 Isa.23.17 | assyria chaldea tyre | How long does the interruption of Tyre’s trade last?
After the reference to Assyria and the Chaldeans the oracle returns to Tyre. A return after seventy years places the visit later than the beginning of the interruption. -/
theorem visitTyre (start finish : Catalog.Entry → Nat)
    (delay : finish Catalog.tyre = start Catalog.tyre + 70) : finish Catalog.tyre > start Catalog.tyre ∧ Catalog.tyre ∉ [Catalog.assyria,Catalog.chaldea] := by
  exact ⟨by omega, by decide⟩

/-! Ezk.26.15 | tyre | What does the question about the islands imply?
Read the question as expecting the islands to shake at the news. On that reading an unmoved island is a counterexample to universal alarm. -/
theorem islandsShake (Island : Type)
    (shakes : Island → Catalog.Entry → Prop)
    (i : Island)
    (stillIsland : ¬shakes i Catalog.tyre) : ¬(∀ j, shakes j Catalog.tyre) := by
  exact fun all => stillIsland (all i)

/-! Ezk.27.10 Ezk.27.11 | libya lud persia arvad gamad helech | Which entries belong to the defence inventory?
The directory uses Lud for the Lydians and separate keys for the groups on the walls and towers. Even treating these as index labels alone, the two lists share no key. No count of individual soldiers follows. -/
theorem defenders : [Catalog.libya.slug,Catalog.lud.slug,Catalog.persia.slug,Catalog.arvad.slug,Catalog.gamad.slug,Catalog.helech.slug].Nodup := by
  decide

/-! Ezk.27.12 | tarshish | How many different metals appear in this entry?
The Hebrew heading is indexed under Tarshish. The Douay verse says Carthaginians and names silver, iron, tin and lead. The four terms are distinct. -/
theorem metals (goods : Catalog.Entry → List String)
    (list : goods Catalog.tarshish = ["silver","iron","tin","lead"]) : (goods Catalog.tarshish).eraseDups.length = 4 := by
  rw [list]; decide

/-! Ezk.27.13 Ezk.27.14 | greece tubal meshech beth-togarmah | Which house supplies horses after the list of three merchants?
The house of Thogorma comes after Greece, Thubal and Mosoch. Its livestock entry is distinct from the preceding group associated with slaves and vessels of brass. -/
theorem horses : Catalog.«beth-togarmah» ∉ [Catalog.greece,Catalog.tubal,Catalog.meshech] := by
  decide

/-! Ezk.27.15 Ezk.27.20 | dedan | Does Dedan occur with only one commodity?
The men of Dedan are linked to ivory and ebony and later to tapestry for seats. A single supplier therefore appears with distinct goods. -/
theorem dedan (offers : Catalog.Entry → String → Prop)
    (ivory : offers Catalog.dedan "ivory")
    (cloth : offers Catalog.dedan "tapestry") : ∃ a b, offers Catalog.dedan a ∧ offers Catalog.dedan b ∧ a ≠ b := by
  exact ⟨"ivory","tapestry",ivory,cloth,by decide⟩

/-! Ezk.27.16 Ezk.27.22 | syria sheba raamah-h7484h | Can precious stones identify a merchant uniquely?
Syria offers precious stones, and Saba and Reema also bring them. A list of suppliers for this commodity has more than one possible entry. -/
theorem stones (sells : Catalog.Entry → Prop)
    (syrian : sells Catalog.syria)
    (partners : sells Catalog.sheba ∧ sells Catalog.«raamah-h7484h») : ¬(∀ x y, sells x → sells y → x = y) := by
  exact fun rule => (by decide : Catalog.syria ≠ Catalog.sheba) (rule _ _ syrian partners.1)

/-! Ezk.27.17 | judah israel minnith | Does a common grain entry identify the two trading communities?
The Juda and Israel keys stand for the named communities. Minnith is indexed with the wheat in the Hebrew reading. A shared product reference does not merge the suppliers. -/
theorem grain (associated : Talmud.Person → Catalog.Entry → Prop)
    (south : associated Catalog.judah Catalog.minnith)
    (north : associated Catalog.israel Catalog.minnith) : ∃ a b, a ≠ b ∧ associated a Catalog.minnith ∧ associated b Catalog.minnith := by
  exact ⟨Catalog.judah,Catalog.israel,by decide,south,north⟩

/-! Ezk.27.18 | damascus helbon sahar | Are the two product labels additional merchants in the English line?
The Douay text identifies Damascus as the merchant and describes wine and wool. Helbon and Sahar are separate concordance labels for the product descriptions. Counting the three index entries as three sellers would add a premise. -/
theorem products : ∃ seller : Catalog.Entry → Prop, seller Catalog.damascus ∧ ¬seller Catalog.helbon ∧ ¬seller Catalog.sahar := by
  exact ⟨fun p => p = Catalog.damascus,rfl,by decide,by decide⟩

/-! Ezk.27.13 Ezk.27.19 | greece uzal-h0187h vedan tubal meshech | Does the iron entry repeat a merchant label from the brass entry?
Greece occurs in both descriptions. The remaining concordance labels in the wrought iron entry are Vedan and Uzal. The English wording gives Dan, Greece and Mosel. -/
theorem iron : ([Catalog.vedan,Catalog.greece,Catalog.«uzal-h0187h»].filter (fun p => [Catalog.greece,Catalog.tubal,Catalog.meshech].contains p)) = [Catalog.greece] := by
  decide

/-! Ezk.27.21 | arabia kedar | How many types of livestock are listed for Arabia and the princes of Cedar?
The ancestral key indexes the group named after Cedar. Lambs, rams and kids are three listed terms, without a count of animals. -/
theorem livestock (goods : Catalog.Entry → Talmud.Person → List String)
    (list : goods Catalog.arabia Catalog.kedar = ["lambs","rams","kids"]) : (goods Catalog.arabia Catalog.kedar).eraseDups.length = 3 := by
  rw [list]; decide

/-! Ezk.27.23 | assyria calneh chilmad eden-h5729 haran sheba | Does the second group repeat a name from the first?
Haran, Chene and Eden form the first group. Saba, Assur and Chelmad form the second. The six directory entries are distinct. -/
theorem six : [Catalog.haran,Catalog.calneh,Catalog.«eden-h5729»,Catalog.sheba,Catalog.assyria,Catalog.chilmad].eraseDups.length = 6 := by
  decide

end Bible.HarbourRoutes

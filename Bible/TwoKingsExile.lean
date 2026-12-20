import Bible.Catalog

namespace Bible.TwoKingsExile

-- Age in years, duration in months. Both three-month reigns remain visible.
def reignsInMonths : List (Talmud.Person × Nat × Nat) :=
  [(Catalog.«manasseh-h4519h», 12, 55 * 12), (Catalog.amon, 22, 2 * 12),
   (Catalog.josiah, 8, 31 * 12), (Catalog.«jehoahaz-h3059h», 23, 3),
   (Catalog.jehoiakim, 25, 11 * 12), (Catalog.jehoiachin, 18, 3),
   (Catalog.zedekiah, 21, 11 * 12)]

-- The display table records only whole years. See reignsInMonths for the two fractions.
def lastKings : List (String × Nat × Nat) :=
  [("Manasses", 12, 55), ("Amon", 22, 2), ("Josias", 8, 31), ("Joachaz", 23, 0), ("Joakim", 25, 11),
   ("Joachin", 18, 0), ("Sedecias", 21, 11)]

-- Whom Huldah’s messengers were: Helcias, Ahicam, Achobor, Saphan, Asaia (22:14).
def messengers : List String := ["Helcias", "Ahicam", "Achobor", "Saphan", "Asaia"]

/-! 2Ki.21.1 2Ki.21.2 2Ki.21.3 2Ki.21.4 2Ki.21.5 2Ki.21.6 | manasseh-h4519h hezekiah hephzibah ahab israel jerusalem | How long did Manasses reign?
Manasses son of Ezechias begins at twelve and reigns fifty-five years at Jerusalem. His mother is Haphsiba. He rebuilds the high places his father destroyed, and the model for his worship is Achab of Israel. -/
theorem manasses (father mother pattern king : Talmud.Person → Talmud.Person)
    (age : Talmud.Person → Nat)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (destroyed rebuilt : Talmud.Person → Prop)
    (line : father Catalog.«manasseh-h4519h» = Catalog.hezekiah ∧ mother Catalog.«manasseh-h4519h» = Catalog.hephzibah)
    (precedent : pattern Catalog.«manasseh-h4519h» = Catalog.ahab ∧ king Catalog.israel = Catalog.ahab)
    (works : destroyed Catalog.hezekiah ∧ rebuilt Catalog.«manasseh-h4519h»)
    (span : age Catalog.«manasseh-h4519h» = 12 ∧ years Catalog.«manasseh-h4519h» Catalog.jerusalem = 55) :
    let p := Catalog.«manasseh-h4519h»
  reignsInMonths.head? = some (p,age p,years p Catalog.jerusalem * 12) ∧ mother p = Catalog.hephzibah ∧ destroyed (father p) ∧ rebuilt p ∧ pattern p = king Catalog.israel ∧ pattern p ≠ father p := by
  dsimp only
  rw [span.1,span.2,line.1,precedent.1,precedent.2]
  exact ⟨rfl,line.2,works.1,works.2,rfl,by decide⟩

/-! 2Ki.21.7 2Ki.21.8 2Ki.21.9 | david solomon jerusalem israel moses manasseh-h4519h | Did Israel hearken?
The promise to David and Solomon concerning Jerusalem includes a condition of observance. The narrative says Israel did not listen under Manasses. The failed condition gives no converse prediction about the land. -/
theorem seduced (promise : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (observes listens leadsAstray : Talmud.Person → Talmud.Person → Prop)
    (rest : Prop)
    (word : promise Catalog.david Catalog.solomon Catalog.jerusalem)
    (condition : observes Catalog.israel Catalog.moses → rest)
    (requires : observes Catalog.israel Catalog.moses → listens Catalog.israel Catalog.moses)
    (refusal : ¬ listens Catalog.israel Catalog.moses)
    (rule : leadsAstray Catalog.«manasseh-h4519h» Catalog.israel) :
    promise Catalog.david Catalog.solomon Catalog.jerusalem ∧ leadsAstray Catalog.«manasseh-h4519h» Catalog.israel ∧ ¬ observes Catalog.israel Catalog.moses ∧ (observes Catalog.israel Catalog.moses → rest) ∧ (observes Catalog.israel Catalog.moses → ¬ rest) := by
  have h : ¬ observes Catalog.israel Catalog.moses := fun o => refusal (requires o)
  exact ⟨word,rule,h,condition,fun o => (h o).elim⟩

/-! 2Ki.21.3 2Ki.21.10 2Ki.21.11 2Ki.21.12 2Ki.21.13 2Ki.21.14 2Ki.21.15 | manasseh-h4519h amorites judah jerusalem samaria ahab israel egypt | What line would be stretched over Jerusalem?
The oracle charges Manasses with doing worse than the Amorrhites and leading Juda into sin. The measure applied to Jerusalem is borrowed from Samaria and the house of Achab. The indictment reaches back to the exodus from Egypt. -/
theorem wiped (worse : Talmud.Person → Catalog.Entry → Prop)
    (leads : Talmud.Person → Talmud.Person)
    (standard : Catalog.Entry → Catalog.Entry × Talmud.Person)
    (house : Talmud.Person → Talmud.Person)
    (exodus : Talmud.Person → Catalog.Entry)
    (fault : worse Catalog.«manasseh-h4519h» Catalog.amorites ∧ leads Catalog.«manasseh-h4519h» = Catalog.judah)
    (line : standard Catalog.jerusalem = (Catalog.samaria,Catalog.ahab))
    (past : house Catalog.ahab = Catalog.israel ∧ exodus Catalog.israel = Catalog.egypt) :
    let measure := standard Catalog.jerusalem
  worse Catalog.«manasseh-h4519h» Catalog.amorites ∧ measure.1 ≠ Catalog.jerusalem ∧ leads Catalog.«manasseh-h4519h» ≠ house measure.2 ∧ exodus (house measure.2) = Catalog.egypt := by
  rw [line,fault.2]
  dsimp only
  rw [past.1]
  exact ⟨fault.1,by decide,by decide,past.2⟩

/-! 2Ki.21.16 2Ki.21.17 2Ki.21.18 2Ki.21.26 | judah manasseh-h4519h jerusalem amon uzza-h1588g | Where was Manasses buried?
Manasses fills Jerusalem with innocent blood. Both he and his son Amon are buried in the garden of Oza. The two notices link the same place to two successive kings. -/
theorem garden (king heir : Talmud.Person → Talmud.Person)
    (blood burial : Talmud.Person → Catalog.Entry)
    (rule : king Catalog.judah = Catalog.«manasseh-h4519h» ∧ blood Catalog.«manasseh-h4519h» = Catalog.jerusalem)
    (line : heir Catalog.«manasseh-h4519h» = Catalog.amon)
    (graves : burial Catalog.«manasseh-h4519h» = Catalog.«uzza-h1588g» ∧ burial Catalog.amon = Catalog.«uzza-h1588g») :
    let p := king Catalog.judah
  blood p = Catalog.jerusalem ∧ p ≠ heir p ∧ burial p = burial (heir p) := by
  rw [rule.1]
  dsimp only
  rw [line,graves.1,graves.2]
  exact ⟨rule.2,by decide,rfl⟩

/-! 2Ki.21.19 2Ki.21.20 2Ki.21.21 2Ki.21.22 | amon manasseh-h4519h meshullemeth haruz jotbah jerusalem | How long did Amon reign?
Amon follows his father Manasses. His mother is Messalemeth, daughter of Harus of Jeteba. His two years in Jerusalem are twenty-four months on the twelve-month convention. -/
theorem amon (father mother follows : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (age : Talmud.Person → Nat)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (line : father Catalog.amon = Catalog.«manasseh-h4519h» ∧ follows Catalog.amon = Catalog.«manasseh-h4519h»)
    (maternal : mother Catalog.amon = Catalog.meshullemeth ∧ father Catalog.meshullemeth = Catalog.haruz)
    (place : home Catalog.haruz = Catalog.jotbah)
    (span : age Catalog.amon = 22 ∧ years Catalog.amon Catalog.jerusalem = 2) :
    follows Catalog.amon = father Catalog.amon ∧ home (father (mother Catalog.amon)) = Catalog.jotbah ∧ reignsInMonths[1]? = some (Catalog.amon,age Catalog.amon,years Catalog.amon Catalog.jerusalem * 12) ∧ years Catalog.amon Catalog.jerusalem * 12 = 24 := by
  rw [line.1,line.2,maternal.1,maternal.2,span.1,span.2]
  exact ⟨rfl,place,rfl,rfl⟩

/-! 2Ki.21.23 2Ki.21.24 2Ki.21.25 2Ki.21.26 | judah josiah amon uzza-h1588g | Who avenged Amon?
Amon’s servants plot against him. The people kill the conspirators and enthrone Josias. The new king is the son of the man laid in the garden of Oza. -/
theorem avenged (father king : Talmud.Person → Talmud.Person)
    (burial : Talmud.Person → Catalog.Entry)
    (plot killed : Nat → Talmud.Person → Prop)
    (who : king Catalog.judah = Catalog.josiah ∧ father Catalog.josiah = Catalog.amon)
    (place : burial Catalog.amon = Catalog.«uzza-h1588g»)
    (attack : ∃ p, plot p Catalog.amon)
    (reprisal : ∀ p, plot p Catalog.amon → killed p Catalog.judah) :
    burial (father (king Catalog.judah)) = Catalog.«uzza-h1588g» ∧ ∃ p, plot p (father (king Catalog.judah)) ∧ killed p Catalog.judah := by
  obtain ⟨p,h⟩ := attack
  rw [who.1,who.2]
  exact ⟨place,_,h,reprisal _ h⟩

/-! 2Ki.22.1 2Ki.22.2 | josiah jedidah adaiah-h5718g bozkath jerusalem david | Did Josias turn aside?
Josias begins at eight, the youngest accession among the seven final kings of Juda. His mother is Idida daughter of Hadaia of Besecath. The standard of conduct is David. -/
theorem straight (mother father model : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (span : Talmud.Person → Catalog.Entry → Nat × Nat)
    (line : mother Catalog.josiah = Catalog.jedidah ∧ father Catalog.jedidah = Catalog.«adaiah-h5718g»)
    (place : home Catalog.«adaiah-h5718g» = Catalog.bozkath)
    (opening : span Catalog.josiah Catalog.jerusalem = (8,31))
    (standard : model Catalog.josiah = Catalog.david) :
    let s := span Catalog.josiah Catalog.jerusalem
  home (father (mother Catalog.josiah)) = Catalog.bozkath ∧ model Catalog.josiah = Catalog.david ∧ (Catalog.josiah,s.1,s.2 * 12) ∈ reignsInMonths ∧ ∀ r ∈ reignsInMonths, r.1 ≠ Catalog.josiah → s.1 < r.2.1 := by
  rw [line.1,line.2,opening]
  exact ⟨place,standard,by decide,by decide⟩

/-! 2Ki.22.3 2Ki.22.4 2Ki.22.5 2Ki.22.6 2Ki.22.7 | shaphan azaliah meshullam-h4918g josiah hilkiah | Was the money reckoned?
In his eighteenth year Josias sends the scribe Saphan to Helcias. The collection is totaled before delivery. The instruction against a further reckoning concerns the entrusted workmen, a different stage of the repair. -/
theorem faithful (father : Talmud.Person → Talmud.Person)
    (commission : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (counts : Nat → Prop)
    (line : father Catalog.shaphan = Catalog.azaliah ∧ father Catalog.azaliah = Catalog.«meshullam-h4918g»)
    (year : commission Catalog.josiah Catalog.shaphan Catalog.hilkiah = 18)
    (first : counts 1)
    (second : ¬ counts 2) :
    father (father Catalog.shaphan) = Catalog.«meshullam-h4918g» ∧ commission Catalog.josiah Catalog.shaphan Catalog.hilkiah = 18 ∧ ¬ (∀ i, counts i ↔ counts 1) := by
  rw [line.1]
  exact ⟨line.2,year,fun h => second ((h 2).2 first)⟩

/-! 2Ki.22.3 2Ki.22.8 2Ki.22.9 2Ki.22.10 2Ki.22.11 2Ki.22.12 2Ki.22.13 | hilkiah shaphan josiah judah ahikam achbor asaiah micaiah-h4320g | What did Helcias find?
Helcias gives the book to Saphan, who reads it to Josias. The king rends his clothes and orders five men to inquire for Juda. Saphan and his son Ahicam are both on the mission. Achobor is the son of Micha. -/
theorem found (father gives reads : Talmud.Person → Talmud.Person)
    (tears : Talmud.Person → Prop)
    (delegation : Talmud.Person → List Talmud.Person)
    (book : gives Catalog.hilkiah = Catalog.shaphan ∧ reads Catalog.shaphan = Catalog.josiah)
    (response : tears Catalog.josiah)
    (list : delegation Catalog.judah = [Catalog.hilkiah,Catalog.ahikam,Catalog.achbor,Catalog.shaphan,Catalog.asaiah])
    (families : father Catalog.ahikam = Catalog.shaphan ∧ father Catalog.achbor = Catalog.«micaiah-h4320g») :
    tears (reads (gives Catalog.hilkiah)) ∧ (delegation Catalog.judah).Nodup ∧ Catalog.ahikam ∈ delegation Catalog.judah ∧ father Catalog.ahikam ∈ delegation Catalog.judah ∧ father Catalog.achbor ∉ delegation Catalog.judah := by
  rw [book.1,book.2,list,families.1,families.2]
  exact ⟨response,by decide,by decide,by decide,by decide⟩

/-! 2Ki.22.14 2Ki.22.15 2Ki.22.16 2Ki.22.17 2Ki.22.18 | huldah hilkiah ahikam achbor shaphan asaiah shallum-h7967h tikvah harhas jerusalem second-quarter israel judah | Who went to Holda?
Five distinct messengers consult Holda in the Second Quarter of Jerusalem. Her husband Sellum is the son of Thecua and grandson of Araas. The judgment on the place and the answer for the king of Juda have distinct addressees. -/
theorem fiveMessengers (goTo : Talmud.Person → List Talmud.Person)
    (spouse father : Talmud.Person → Talmud.Person)
    (dwells : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (answer : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (group : goTo Catalog.huldah = [Catalog.hilkiah,Catalog.ahikam,Catalog.achbor,Catalog.shaphan,Catalog.asaiah])
    (line : spouse Catalog.huldah = Catalog.«shallum-h7967h» ∧ father Catalog.«shallum-h7967h» = Catalog.tikvah ∧ father Catalog.tikvah = Catalog.harhas)
    (place : dwells Catalog.huldah = (Catalog.jerusalem,Catalog.«second-quarter»))
    (words : answer Catalog.huldah Catalog.israel Catalog.judah) :
    (goTo Catalog.huldah).length = messengers.length ∧ (goTo Catalog.huldah).Nodup ∧ spouse Catalog.huldah ∉ goTo Catalog.huldah ∧ father (father (spouse Catalog.huldah)) = Catalog.harhas ∧ dwells Catalog.huldah = (Catalog.jerusalem,Catalog.«second-quarter») ∧ answer Catalog.huldah Catalog.israel Catalog.judah := by
  rw [group,line.1,line.2.1]
  exact ⟨rfl,by decide,by decide,line.2.2,place,words⟩

/-! 2Ki.22.1 2Ki.22.18 2Ki.22.19 2Ki.22.20 2Ki.23.29 2Ki.23.30 | judah josiah israel megiddo | Why would Josias be spared the sight?
Holda’s reply to the king promises that he will be gathered before seeing the calamity. It does not specify the manner of his death. The later report places his death at Mageddo. -/
theorem inPeace (king : Talmud.Person → Talmud.Person)
    (word : Talmud.Person → Talmud.Person → Prop)
    (humbled sees : Talmud.Person → Prop)
    (slain : Talmud.Person → Catalog.Entry → Prop)
    (who : king Catalog.judah = Catalog.josiah)
    (oracle : word Catalog.israel Catalog.josiah)
    (condition : ∀ p, word Catalog.israel p → humbled p → ¬ sees p)
    (response : humbled Catalog.josiah)
    (endOfLife : slain Catalog.josiah Catalog.megiddo) :
    ¬ sees (king Catalog.judah) ∧ ¬ (∀ p, ¬ sees p → ¬ slain p Catalog.megiddo) := by
  rw [who]
  have h := condition _ oracle response
  exact ⟨h,fun f => f _ h endOfLife⟩

/-! 2Ki.23.1 2Ki.23.2 2Ki.23.3 | judah jerusalem | Who stood to the covenant?
The elders of Juda and Jerusalem gather. The covenant is read before all, from small to great. Under the account’s universal statement of assent, no member of either group present can be a dissenter. -/
theorem agreed (assembled : Talmud.Person → Catalog.Entry → Prop)
    (small great present assent : Nat → Prop)
    (called : assembled Catalog.judah Catalog.jerusalem)
    (range : ∀ p, small p ∨ great p → present p)
    (agree : ∀ p, present p → assent p) :
    assembled Catalog.judah Catalog.jerusalem ∧ ¬ ∃ p, (small p ∨ great p) ∧ ¬ assent p := by
  refine ⟨called,?_⟩
  rintro ⟨p,a,h⟩
  exact h (agree p (range p a))

/-! 2Ki.23.4 2Ki.23.5 2Ki.23.6 2Ki.23.7 2Ki.23.8 2Ki.23.9 | jerusalem hilkiah kidron bethel judah geba beersheba joshua-h3091i | What did Josias burn?
The order to Helcias leads from the temple in Jerusalem to the valley of Cedron and then to Bethel with the ashes. The reform extends from Gabaa to Bersabee. Josue here is the governor associated with the gate. -/
theorem burnt (priest : Catalog.Entry → Talmud.Person)
    (route : Talmud.Person → List Catalog.Entry)
    (limits : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (governor : Catalog.Entry → Talmud.Person)
    (order : priest Catalog.jerusalem = Catalog.hilkiah)
    (ashes : route Catalog.hilkiah = [Catalog.jerusalem,Catalog.kidron,Catalog.bethel])
    (extent : limits Catalog.judah = (Catalog.geba,Catalog.beersheba))
    (gate : governor Catalog.jerusalem = Catalog.«joshua-h3091i») :
    let path := route (priest Catalog.jerusalem)
  path.Nodup ∧ path.getLast? = some Catalog.bethel ∧ (limits Catalog.judah).1 ∉ path ∧ (limits Catalog.judah).2 ∉ path ∧ governor Catalog.jerusalem ≠ priest Catalog.jerusalem := by
  rw [order,ashes,extent,gate]
  decide

/-! 2Ki.23.10 2Ki.23.11 2Ki.23.12 2Ki.23.13 2Ki.23.14 | topheth nathan-melech parvarim judah ahaz manasseh-h4519h kidron israel solomon jerusalem sidon ashtoreth moab chemosh ammon molech | What did Josias defile?
Josias defiles Topheth and removes the horses near Nathanmelech’s room. The rooftop over Achaz’ chamber and the courts used by Manasses are distinguished. Three sanctuaries of Solomon are associated with Sidon, Moab and Ammon. -/
theorem topheth (defiled : Catalog.Entry → Prop)
    (chamber : Talmud.Person → Catalog.Entry)
    (roof courts : Talmud.Person → Talmud.Person)
    (ashes : Talmud.Person → Catalog.Entry)
    (king : Talmud.Person → Talmud.Person)
    (shrines : Talmud.Person → Catalog.Entry → List (Catalog.Entry × Catalog.Entry))
    (prohibition : defiled Catalog.topheth)
    (location : chamber Catalog.«nathan-melech» = Catalog.parvarim)
    (altars : roof Catalog.judah = Catalog.ahaz ∧ courts Catalog.judah = Catalog.«manasseh-h4519h» ∧ ashes Catalog.judah = Catalog.kidron)
    (old : king Catalog.israel = Catalog.solomon)
    (sites : shrines Catalog.solomon Catalog.jerusalem = [(Catalog.sidon,Catalog.ashtoreth),(Catalog.moab,Catalog.chemosh),(Catalog.ammon,Catalog.molech)]) :
    let three := shrines (king Catalog.israel) Catalog.jerusalem
  defiled Catalog.topheth ∧ chamber Catalog.«nathan-melech» ≠ ashes Catalog.judah ∧ roof Catalog.judah ≠ courts Catalog.judah ∧ three.length = 3 ∧ (three.map Prod.fst).Nodup ∧ (three.map Prod.snd).Nodup := by
  rw [old,sites,location,altars.1,altars.2.1,altars.2.2]
  exact ⟨prohibition,by decide,by decide,rfl,by decide,by decide⟩

/-! 2Ki.23.15 2Ki.23.16 2Ki.23.17 2Ki.23.18 2Ki.23.19 2Ki.23.20 | jeroboam nebat israel bethel josiah judah samaria jerusalem | Whose bones were spared?
Josias destroys the altar Jeroboam son of Nabat built at Bethel. He exempts the bones of the man of God from Juda together with those of the prophet from Samaria. His reforms take him back to Jerusalem. -/
theorem spared (father erectedFor : Talmud.Person → Talmud.Person)
    (altar : Talmud.Person → Catalog.Entry)
    (exempts : Talmud.Person → Catalog.Entry → Talmud.Person × Catalog.Entry)
    (tour : Talmud.Person → List Catalog.Entry)
    (line : father Catalog.jeroboam = Catalog.nebat ∧ erectedFor Catalog.jeroboam = Catalog.israel)
    (place : altar Catalog.jeroboam = Catalog.bethel)
    (order : exempts Catalog.josiah Catalog.bethel = (Catalog.judah,Catalog.samaria))
    (route : tour Catalog.josiah = [Catalog.bethel,Catalog.samaria,Catalog.jerusalem]) :
    let r := tour Catalog.josiah
  father Catalog.jeroboam = Catalog.nebat ∧ r.head? = some (altar Catalog.jeroboam) ∧ r.getLast? = some Catalog.jerusalem ∧ (exempts Catalog.josiah (altar Catalog.jeroboam)).1 ≠ erectedFor Catalog.jeroboam ∧ (exempts Catalog.josiah (altar Catalog.jeroboam)).2 ∈ r := by
  rw [route,place,order,line.2]
  exact ⟨line.1,rfl,rfl,by decide,by decide⟩

/-! 2Ki.22.3 2Ki.23.21 2Ki.23.22 2Ki.23.23 | josiah jerusalem shaphan israel judah | Was there such a Pasch?
The comparison looks back to the judges and the kings of Israel and Juda. The celebration at Jerusalem falls in the same numbered year of Josias as the commission to Saphan. -/
theorem pasch (pasch : Talmud.Person → Catalog.Entry → Nat)
    (sent : Talmud.Person → Talmud.Person → Nat)
    (likeIt : Talmud.Person → Prop)
    (year : pasch Catalog.josiah Catalog.jerusalem = 18)
    (earlier : sent Catalog.josiah Catalog.shaphan = 18)
    (comparison : ¬ likeIt Catalog.israel ∧ ¬ likeIt Catalog.judah) :
    pasch Catalog.josiah Catalog.jerusalem = sent Catalog.josiah Catalog.shaphan ∧ ¬ ∃ p ∈ [Catalog.israel,Catalog.judah], likeIt p := by
  refine ⟨year.trans earlier.symm,?_⟩
  simp [comparison.1,comparison.2]

/-! 2Ki.17.21 2Ki.17.22 2Ki.17.23 2Ki.23.24 2Ki.23.25 2Ki.23.26 2Ki.23.27 | hilkiah moses josiah judah manasseh-h4519h jerusalem israel jeroboam | Was there a king like Josias?
The law found by Helcias supplies the standard for Josias’ return with heart, soul and strength. This praise and the continued sentence against Juda because of Manasses occur together. Israel is the earlier comparison. -/
theorem likeNone (finds : Talmud.Person → Talmud.Person)
    (returned : Talmud.Person → Talmud.Person → Prop)
    (charge : Talmud.Person → Talmud.Person → Prop)
    (rejects : Talmud.Person → Catalog.Entry → Prop)
    (book : finds Catalog.hilkiah = Catalog.moses)
    (turn : returned Catalog.josiah Catalog.moses)
    (unique : ∀ p, returned p Catalog.moses → p = Catalog.josiah)
    (wrath : charge Catalog.judah Catalog.«manasseh-h4519h»)
    (place : rejects Catalog.judah Catalog.jerusalem)
    (former : charge Catalog.israel Catalog.jeroboam) :
    (∀ p, returned p (finds Catalog.hilkiah) ↔ p = Catalog.josiah) ∧ ¬ (returned Catalog.josiah Catalog.moses → ¬ rejects Catalog.judah Catalog.jerusalem) ∧ charge Catalog.judah Catalog.«manasseh-h4519h» ∧ charge Catalog.israel Catalog.jeroboam := by
  rw [book]
  exact ⟨fun p => ⟨unique p,fun h => h.symm ▸ turn⟩,fun f => f turn place,wrath,former⟩

/-! 2Ki.23.28 2Ki.23.29 2Ki.23.30 2Ch.35.22 2Ch.35.23 2Ch.35.24 | egypt neco judah josiah assyria euphrates megiddo jerusalem jehoahaz-h3059h | Where did Josias fall?
Nechao heads for the Euphrates in the campaign involving Assyria. Kings describes Josias as carried dead from Mageddo to Jerusalem. The account in Chronicles places his death after the return. Joachaz succeeds him. -/
theorem mageddo (ruler : Catalog.Entry → Talmud.Person)
    (expedition : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (deathKings deathChronicles burial : Talmud.Person → Catalog.Entry)
    (king heir : Talmud.Person → Talmud.Person)
    (sides : ruler Catalog.egypt = Catalog.neco ∧ king Catalog.judah = Catalog.josiah)
    (river : expedition Catalog.neco Catalog.assyria = Catalog.euphrates)
    (west : deathKings Catalog.josiah = Catalog.megiddo)
    (parallel : deathChronicles Catalog.josiah = Catalog.jerusalem)
    (grave : burial Catalog.josiah = Catalog.jerusalem)
    (throne : heir Catalog.josiah = Catalog.«jehoahaz-h3059h») :
    let p := king Catalog.judah
  expedition (ruler Catalog.egypt) Catalog.assyria = Catalog.euphrates ∧ deathKings p ≠ deathChronicles p ∧ deathChronicles p = burial p ∧ heir p = Catalog.«jehoahaz-h3059h» := by
  rw [sides.1,sides.2]
  dsimp only
  rw [west,parallel,grave]
  exact ⟨river,by decide,rfl,throne⟩

/-! 2Ki.23.30 2Ki.23.31 2Ki.23.32 2Ki.23.33 2Ki.23.34 2Ki.23.35 | jehoahaz-h3059h josiah jehoiakim hamutal jeremiah-h3414g libnah jerusalem neco riblah hamath egypt | How long did Joachaz reign?
Joachaz son of Josias reigns three months. Nechao holds him in Rebla, sets a hundred talents of silver and one of gold, renames Eliacim as Joakim and carries the former king to Egypt. Both brothers have the same father. -/
theorem threeMonths (father mother : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (partOf : Catalog.Entry → Catalog.Entry)
    (term : Talmud.Person → Catalog.Entry → Nat × Nat)
    (binds takesTo : Talmud.Person → Talmud.Person → Catalog.Entry)
    (fine : Talmud.Person → Nat × Nat)
    (renames : Talmud.Person → String → Talmud.Person)
    (line : father Catalog.«jehoahaz-h3059h» = Catalog.josiah ∧ father Catalog.jehoiakim = Catalog.josiah)
    (maternal : mother Catalog.«jehoahaz-h3059h» = Catalog.hamutal ∧ father Catalog.hamutal = Catalog.«jeremiah-h3414g» ∧ home Catalog.«jeremiah-h3414g» = Catalog.libnah)
    (time : term Catalog.«jehoahaz-h3059h» Catalog.jerusalem = (23,3))
    (place : binds Catalog.neco Catalog.«jehoahaz-h3059h» = Catalog.riblah ∧ partOf Catalog.riblah = Catalog.hamath)
    (price : fine Catalog.neco = (100,1))
    (change : renames Catalog.neco "Eliacim" = Catalog.jehoiakim ∧ takesTo Catalog.neco Catalog.«jehoahaz-h3059h» = Catalog.egypt) :
    let old := Catalog.«jehoahaz-h3059h»
  let new := renames Catalog.neco "Eliacim"
  new ≠ old ∧ father new = father old ∧ home (father (mother old)) = Catalog.libnah ∧ reignsInMonths[3]? = some (old,term old Catalog.jerusalem) ∧ partOf (binds Catalog.neco old) ≠ takesTo Catalog.neco old ∧ (fine Catalog.neco).1 = 100 * (fine Catalog.neco).2 := by
  rw [change.1]
  dsimp only
  rw [line.1,line.2,maternal.1,maternal.2.1,time,place.1,place.2,change.2,price]
  exact ⟨by decide,rfl,maternal.2.2,rfl,by decide,rfl⟩

/-! 2Ki.23.36 2Ki.23.37 | jehoiakim zebidah pedaiah-h6305g rumah jerusalem | How long did Joakim reign?
Joakim’s eleven years in Jerusalem amount to 132 nominal months. His mother Zebida is the daughter of Phadaia of Ruma. This is the town named in her family notice. -/
theorem joakim (mother father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (span : Talmud.Person → Catalog.Entry → Nat × Nat)
    (line : mother Catalog.jehoiakim = Catalog.zebidah ∧ father Catalog.zebidah = Catalog.«pedaiah-h6305g»)
    (place : home Catalog.«pedaiah-h6305g» = Catalog.rumah)
    (start : span Catalog.jehoiakim Catalog.jerusalem = (25,11)) :
    let s := span Catalog.jehoiakim Catalog.jerusalem
  reignsInMonths[4]? = some (Catalog.jehoiakim,s.1,s.2 * 12) ∧ s.2 * 12 = 132 ∧ home (father (mother Catalog.jehoiakim)) = Catalog.rumah := by
  rw [start,line.1,line.2]
  exact ⟨rfl,rfl,place⟩

/-! 2Ki.24.1 2Ki.24.2 2Ki.24.3 2Ki.24.4 2Ki.24.5 2Ki.24.6 2Ki.24.7 | babylon nebuchadnezzar jehoiakim judah chaldea syria moab ammon manasseh-h4519h jerusalem jehoiachin egypt brook-of-egypt euphrates | Who came against Joakim?
Joakim serves Babylon for three years before rebelling. The four bands sent against Juda and the charge concerning the blood shed by Manasses are distinct parts of the account. Joachin succeeds him. The territorial notice names two different rivers. -/
theorem rovers (ruler : Catalog.Entry → Talmud.Person)
    (serves : Talmud.Person → Talmud.Person → Nat)
    (bands : Talmud.Person → List Catalog.Entry)
    (blood : Talmud.Person → Catalog.Entry)
    (heir : Talmud.Person → Talmud.Person)
    (extent : Catalog.Entry → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (king : ruler Catalog.babylon = Catalog.nebuchadnezzar)
    (term : serves Catalog.jehoiakim Catalog.nebuchadnezzar = 3)
    (forces : bands Catalog.judah = [Catalog.chaldea,Catalog.syria,Catalog.moab,Catalog.ammon])
    (fault : blood Catalog.«manasseh-h4519h» = Catalog.jerusalem)
    (nextKing : heir Catalog.jehoiakim = Catalog.jehoiachin)
    (boundary : extent Catalog.babylon Catalog.egypt = (Catalog.«brook-of-egypt»,Catalog.euphrates)) :
    let r := extent Catalog.babylon Catalog.egypt
  serves Catalog.jehoiakim (ruler Catalog.babylon) = 3 ∧ (bands Catalog.judah).length = 4 ∧ (bands Catalog.judah).Nodup ∧ blood Catalog.«manasseh-h4519h» = Catalog.jerusalem ∧ heir Catalog.jehoiakim = Catalog.jehoiachin ∧ r.1 ≠ r.2 := by
  rw [boundary,king,forces]
  exact ⟨term,rfl,by decide,fault,nextKing,by decide⟩

/-! 2Ki.24.8 2Ki.24.9 2Ki.24.10 2Ki.24.11 2Ki.24.12 2Ch.36.9 | judah jehoiachin babylon nebuchadnezzar nehushta elnathan-h0494g jerusalem | How long did Joachin reign?
Kings gives Joachin eighteen years at accession and three months of rule. Chronicles gives eight years and three months plus ten days. The age notices differ by ten years. The eighth year of the Babylonian king is a separate date. -/
theorem joachin (king mother father : Talmud.Person → Talmud.Person)
    (ruler : Catalog.Entry → Talmud.Person)
    (kings : Talmud.Person → Catalog.Entry → Nat × Nat)
    (chronicles : Talmud.Person → Catalog.Entry → Nat × Nat × Nat)
    (received : Talmud.Person → Talmud.Person → Nat)
    (crowns : king Catalog.judah = Catalog.jehoiachin ∧ ruler Catalog.babylon = Catalog.nebuchadnezzar)
    (line : mother Catalog.jehoiachin = Catalog.nehushta ∧ father Catalog.nehushta = Catalog.«elnathan-h0494g»)
    (a : kings Catalog.jehoiachin Catalog.jerusalem = (18,3))
    (b : chronicles Catalog.jehoiachin Catalog.jerusalem = (8,3,10))
    (date : received Catalog.nebuchadnezzar Catalog.jehoiachin = 8) :
    let x := kings (king Catalog.judah) Catalog.jerusalem
  let y := chronicles (king Catalog.judah) Catalog.jerusalem
  x.1 = y.1 + 10 ∧ x.2 = y.2.1 ∧ y.2.2 = 10 ∧ reignsInMonths[5]? = some (king Catalog.judah,x) ∧ father (mother (king Catalog.judah)) = Catalog.«elnathan-h0494g» ∧ received (ruler Catalog.babylon) (king Catalog.judah) = 8 := by
  rw [crowns.1,crowns.2,a,b,line.1]
  exact ⟨rfl,rfl,rfl,rfl,line.2,date⟩

/-! 2Ki.24.13 2Ki.24.14 2Ki.24.15 2Ki.24.16 | israel solomon jerusalem jehoiachin babylon | How many were carried away?
The removal includes Joachin and the temple vessels Solomon made. If the seven thousand strong men and the thousand artisans are disjoint parts of the ten thousand, a further two thousand remain outside those categories. The partition is an explicit assumption. -/
theorem captives (king : Talmud.Person → Talmud.Person)
    (maker : Catalog.Entry → Talmud.Person)
    (deported : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (total soldiers artisans other : Nat)
    (works : king Catalog.israel = Catalog.solomon ∧ maker Catalog.jerusalem = Catalog.solomon)
    (exile : deported Catalog.jehoiachin = (Catalog.jerusalem,Catalog.babylon))
    (figures : total = 10000 ∧ soldiers = 7000 ∧ artisans = 1000)
    (partition : soldiers + artisans + other = total) :
    maker (deported Catalog.jehoiachin).1 = king Catalog.israel ∧ (deported Catalog.jehoiachin).2 = Catalog.babylon ∧ other = 2000 := by
  rw [exile,works.1]
  exact ⟨works.2,rfl,by omega⟩

/-! 2Ki.23.31 2Ki.23.36 2Ki.24.17 2Ki.24.18 2Ki.24.19 2Ki.24.20 | babylon zedekiah judah hamutal jeremiah-h3414g libnah jehoahaz-h3059h jehoiakim jerusalem | Who was the last king?
The king of Babylon renames Matthanias as Sedecias. His mother Amital, daughter of Jeremias of Lobna, is also the mother named for Joachaz. The reign of eleven years equals Joakim’s in duration, while their accession ages differ. -/
theorem sedecias (king mother father model : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (renames : Catalog.Entry → String → Talmud.Person)
    (age years : Talmud.Person → Catalog.Entry → Nat)
    (appointment : renames Catalog.babylon "Matthanias" = Catalog.zedekiah ∧ king Catalog.judah = Catalog.zedekiah)
    (line : mother Catalog.zedekiah = Catalog.hamutal ∧ father Catalog.hamutal = Catalog.«jeremiah-h3414g» ∧ home Catalog.«jeremiah-h3414g» = Catalog.libnah)
    (alsoMother : mother Catalog.«jehoahaz-h3059h» = Catalog.hamutal)
    (earlier : age Catalog.jehoiakim Catalog.jerusalem = 25 ∧ years Catalog.jehoiakim Catalog.jerusalem = 11)
    (later : age Catalog.zedekiah Catalog.jerusalem = 21 ∧ years Catalog.zedekiah Catalog.jerusalem = 11)
    (way : model Catalog.zedekiah = Catalog.jehoiakim) :
    let p := king Catalog.judah
  p = renames Catalog.babylon "Matthanias" ∧ mother p = mother Catalog.«jehoahaz-h3059h» ∧ home (father (mother p)) = Catalog.libnah ∧ years p Catalog.jerusalem = years (model p) Catalog.jerusalem ∧ age p Catalog.jerusalem + 4 = age (model p) Catalog.jerusalem ∧ reignsInMonths.getLast? = some (p,age p Catalog.jerusalem,years p Catalog.jerusalem * 12) := by
  rw [appointment.2,appointment.1,alsoMother]
  dsimp only
  rw [line.1,line.2.1,way,earlier.1,earlier.2,later.1,later.2]
  exact ⟨rfl,rfl,line.2.2,rfl,rfl,rfl⟩

/-! 2Ki.25.1 2Ki.25.2 2Ki.25.3 Jer.52.4 Jer.52.5 Jer.52.6 | babylon nebuchadnezzar jerusalem zedekiah | How long was the siege?
Kings gives the start in Sedecias’ ninth year, month ten, day ten, and famine on day nine in his eleventh year. Jeremiah supplies month four for the latter. In a calendar of twelve numbered months per year, the month numbers are eighteen months apart. This does not assume a count of days. -/
theorem siege (king : Catalog.Entry → Talmud.Person)
    (started : Talmud.Person → Catalog.Entry → Talmud.Person → Nat × Nat × Nat)
    (kings : Talmud.Person → Nat × Nat)
    (jeremiah : Talmud.Person → Nat × Nat × Nat)
    (who : king Catalog.babylon = Catalog.nebuchadnezzar)
    (start : started Catalog.nebuchadnezzar Catalog.jerusalem Catalog.zedekiah = (9,10,10))
    (famine : kings Catalog.zedekiah = (11,9))
    (parallel : jeremiah Catalog.zedekiah = (11,4,9)) :
    let a := started (king Catalog.babylon) Catalog.jerusalem Catalog.zedekiah
  let b := jeremiah Catalog.zedekiah
  kings Catalog.zedekiah = (b.1,b.2.2) ∧ 12 * b.1 + b.2.1 = 12 * a.1 + a.2.1 + 18 ∧ b.2.2 + 1 = a.2.2 := by
  rw [who,start,famine,parallel]
  decide

/-! 2Ki.25.4 2Ki.25.5 2Ki.25.6 2Ki.25.7 | zedekiah arabah chaldea jericho riblah babylon | What was done to Sedecias?
The king flees toward the plain and the Chaldeans catch him near Jericho. Judgment comes at Rebla. He sees his sons killed before he is blinded, bound and brought to Babylon. -/
theorem blinded (toward trial exile : Talmud.Person → Catalog.Entry)
    (caught : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (sons blinded bound : Talmud.Person → Nat)
    (flight : toward Catalog.zedekiah = Catalog.arabah ∧ caught Catalog.chaldea Catalog.zedekiah = Catalog.jericho)
    (judgment : trial Catalog.zedekiah = Catalog.riblah ∧ exile Catalog.zedekiah = Catalog.babylon)
    (order : sons Catalog.zedekiah < blinded Catalog.zedekiah ∧ blinded Catalog.zedekiah < bound Catalog.zedekiah) :
    [toward Catalog.zedekiah,caught Catalog.chaldea Catalog.zedekiah,trial Catalog.zedekiah,exile Catalog.zedekiah].Nodup ∧ sons Catalog.zedekiah < bound Catalog.zedekiah := by
  rw [flight.1,flight.2,judgment.1,judgment.2]
  exact ⟨by decide,Nat.lt_trans order.1 order.2⟩

/-! 2Ki.25.8 2Ki.25.9 2Ki.25.10 2Ki.25.11 2Ki.25.12 Jer.52.12 | babylon nebuchadnezzar chaldea nebuzaradan jerusalem | Who was left in the land?
The two accounts name Nabuzardan, the same king, the nineteenth year and the fifth month. Kings gives day seven and Jeremiah day ten. In Kings the Chaldeans dismantle the walls, while some of the poor remain to work the land. -/
theorem left (king commander : Catalog.Entry → Talmud.Person)
    (serves : Talmud.Person → Talmud.Person)
    (kings jeremiah : Talmud.Person → Catalog.Entry → Nat × Nat × Nat)
    (left : List String)
    (rule : king Catalog.babylon = Catalog.nebuchadnezzar ∧ commander Catalog.chaldea = Catalog.nebuzaradan)
    (office : serves Catalog.nebuzaradan = Catalog.nebuchadnezzar)
    (notice : kings Catalog.nebuzaradan Catalog.jerusalem = (19,5,7))
    (parallel : jeremiah Catalog.nebuzaradan Catalog.jerusalem = (19,5,10))
    (workers : left = ["vine dressers","husbandmen"]) :
    let x := kings (commander Catalog.chaldea) Catalog.jerusalem
  let y := jeremiah (commander Catalog.chaldea) Catalog.jerusalem
  serves (commander Catalog.chaldea) = king Catalog.babylon ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 + 3 = y.2.2 ∧ left.Nodup ∧ left.length = 2 := by
  rw [rule.2,rule.1,notice,parallel,workers]
  exact ⟨office,rfl,rfl,rfl,by decide,rfl⟩

/-! 2Ki.25.13 2Ki.25.14 2Ki.25.15 2Ki.25.16 2Ki.25.17 Jer.52.21 Jer.52.22 | molten-sea solomon chaldea babylon | How high were the pillars?
The Chaldeans carry the bronze of Solomon’s pillars and sea to Babylon. Both accounts give eighteen cubits for the pillar. The capital measures three in Kings and five in Jeremiah. Neither the list nor the heights supply a weight. -/
theorem pillars (maker : Catalog.Entry → Talmud.Person)
    (carried : Catalog.Entry → Catalog.Entry → Catalog.Entry)
    (kings jeremiah : Nat × Nat)
    (works : maker Catalog.«molten-sea» = Catalog.solomon)
    (route : carried Catalog.chaldea Catalog.«molten-sea» = Catalog.babylon)
    (one : kings = (18,3))
    (two : jeremiah = (18,5)) :
    ∃ x, maker x = Catalog.solomon ∧ carried Catalog.chaldea x = Catalog.babylon ∧ kings.1 = jeremiah.1 ∧ kings.2 + 2 = jeremiah.2 := by
  rw [one,two]
  exact ⟨_,works,route,rfl,rfl⟩

/-! 2Ki.25.18 2Ki.25.19 2Ki.25.20 2Ki.25.21 Jer.52.24 Jer.52.25 Jer.52.26 Jer.52.27 | seraiah zephaniah scribe-army nebuzaradan babylon riblah hamath judah | Who were slain at Rebla?
Two priests, three doorkeepers, one officer, one scribe and sixty men are common to both counts. Kings names five courtiers and Jeremiah seven. Counting each group separately gives seventy-two and seventy-four. Sopher marks the mustering scribe’s office. -/
theorem atRebla (priests : List Talmud.Person)
    (scribe : Talmud.Person)
    (delivers : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (exiled : Talmud.Person → Prop)
    (kings jeremiah : Nat)
    (pair : priests = [Catalog.seraiah,Catalog.zephaniah])
    (title : scribe = Catalog.«scribe-army»)
    (journey : delivers Catalog.nebuzaradan Catalog.babylon = Catalog.riblah ∧ region Catalog.riblah = Catalog.hamath)
    (result : exiled Catalog.judah)
    (a : kings = 5)
    (b : jeremiah = 7) :
    let shared := priests.length + 3 + 1 + 1 + 60
  scribe ∉ priests ∧ priests.Nodup ∧ region (delivers Catalog.nebuzaradan Catalog.babylon) = Catalog.hamath ∧ exiled Catalog.judah ∧ shared + kings = 72 ∧ shared + jeremiah = 74 := by
  rw [pair,title,journey.1,a,b]
  exact ⟨by decide,by decide,journey.2,result,rfl,rfl⟩

/-! 2Ki.25.22 2Ki.25.23 2Ki.25.24 2Ki.25.25 2Ki.25.26 | babylon nebuchadnezzar judah gedaliah ahikam shaphan mizpah ishmael-h3458h johanan seraiah-h8304i jezaniah nethaniah elishama-h0476i kareah tanhumeth netophah maacah chaldea egypt | What did Godolias swear?
Godolias, grandson of Saphan, urges service to the Chaldeans. The four captains at Maspha include his later killer, Ismael grandson of Elisama. After the killing the people flee to Egypt for fear of the Chaldeans. -/
theorem godolias (father : Talmud.Person → Talmud.Person)
    (ruler : Catalog.Entry → Talmud.Person)
    (appoints : Talmud.Person → Talmud.Person → Talmud.Person)
    (captains : Catalog.Entry → List Talmud.Person)
    (fromPlace : Talmud.Person → Catalog.Entry)
    (killer : Talmud.Person → Talmud.Person)
    (flight : Catalog.Entry → Catalog.Entry)
    (rule : ruler Catalog.babylon = Catalog.nebuchadnezzar ∧ appoints Catalog.nebuchadnezzar Catalog.judah = Catalog.gedaliah)
    (line : father Catalog.gedaliah = Catalog.ahikam ∧ father Catalog.ahikam = Catalog.shaphan)
    (party : captains Catalog.mizpah = [Catalog.«ishmael-h3458h»,Catalog.johanan,Catalog.«seraiah-h8304i»,Catalog.jezaniah])
    (ancestry : father Catalog.«ishmael-h3458h» = Catalog.nethaniah ∧ father Catalog.nethaniah = Catalog.«elishama-h0476i»)
    (others : father Catalog.johanan = Catalog.kareah ∧ father Catalog.«seraiah-h8304i» = Catalog.tanhumeth)
    (origins : fromPlace Catalog.tanhumeth = Catalog.netophah ∧ fromPlace Catalog.jezaniah = Catalog.maacah)
    (attack : killer Catalog.gedaliah = Catalog.«ishmael-h3458h»)
    (fear : flight Catalog.chaldea = Catalog.egypt) :
    let governor := appoints (ruler Catalog.babylon) Catalog.judah
  (captains Catalog.mizpah).Nodup ∧ killer governor ∈ captains Catalog.mizpah ∧ father (father governor) ≠ father (father (killer governor)) ∧ father Catalog.johanan = Catalog.kareah ∧ fromPlace (father Catalog.«seraiah-h8304i») ≠ fromPlace Catalog.jezaniah ∧ flight Catalog.chaldea = Catalog.egypt := by
  rw [rule.1,rule.2,party,others.2,origins.1,origins.2]
  dsimp only
  rw [attack,line.1,line.2,ancestry.1,ancestry.2]
  exact ⟨by decide,by decide,by decide,others.1,by decide,fear⟩

/-! 2Ki.25.27 2Ki.25.28 2Ki.25.29 2Ki.25.30 Jer.52.31 Jer.52.32 Jer.52.33 Jer.52.34 | judah jehoiachin babylon evil-merodach | How did the book end?
Evilmerodach releases Joachin of Juda and grants him a continuing allowance. The two accounts put the release in the thirty-seventh year and the twelfth month. Kings gives day twenty-seven and Jeremiah day twenty-five. -/
theorem raised (king : Talmud.Person → Talmud.Person)
    (ruler : Catalog.Entry → Talmud.Person)
    (kings jeremiah : Talmud.Person → Talmud.Person → Nat × Nat × Nat)
    (living paid : Talmud.Person → Nat → Prop)
    (who : king Catalog.judah = Catalog.jehoiachin ∧ ruler Catalog.babylon = Catalog.«evil-merodach»)
    (a : kings Catalog.«evil-merodach» Catalog.jehoiachin = (37,12,27))
    (b : jeremiah Catalog.«evil-merodach» Catalog.jehoiachin = (37,12,25))
    (allowance : ∀ d, living Catalog.jehoiachin d → paid Catalog.jehoiachin d) :
    let x := kings (ruler Catalog.babylon) (king Catalog.judah)
  let y := jeremiah (ruler Catalog.babylon) (king Catalog.judah)
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2 + 2 ∧ ¬ ∃ d, living (king Catalog.judah) d ∧ ¬ paid (king Catalog.judah) d := by
  rw [who.1,who.2,a,b]
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro ⟨d,h,n⟩
  exact n (allowance d h)

end Bible.TwoKingsExile

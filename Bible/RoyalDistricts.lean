import Bible.Catalog

namespace Bible.RoyalDistricts

/-! 1Ki.4.7 1Ki.4.8 1Ki.4.9 1Ki.4.10 | ben-hur hur-h1133h ben-deker deker ben-hesed hesed ephraim ephraim-mount makaz shaalbim beth-shemesh elonbeth-hanan arubboth socoh hepher-h2660b | How do the names of the first three governors describe their posts?
The three designations start with “son of”. Their fathers’ names identify different officers. Mount Ephraim begins the list. Elon and Bethanan form a compound place in the Hebrew index. -/
theorem firstThree (father : Talmud.Person → Talmud.Person)
    (mount : Talmud.Person → Catalog.Entry)
    (district : Talmud.Person → List Catalog.Entry)
    (patrons : father Catalog.«ben-hur» = Catalog.«hur-h1133h» ∧ father Catalog.«ben-deker» = Catalog.deker ∧ father Catalog.«ben-hesed» = Catalog.hesed)
    (hill : mount Catalog.ephraim = Catalog.«ephraim-mount»)
    (one : district Catalog.«ben-hur» = [mount Catalog.ephraim])
    (two : district Catalog.«ben-deker» = [Catalog.makaz,Catalog.shaalbim,Catalog.«beth-shemesh»,Catalog.«elonbeth-hanan»])
    (three : district Catalog.«ben-hesed» = [Catalog.arubboth,Catalog.socoh,Catalog.«hepher-h2660b»]) :
    [Catalog.«ben-hur»,Catalog.«ben-deker»,Catalog.«ben-hesed»].map father = [Catalog.«hur-h1133h»,Catalog.deker,Catalog.hesed] ∧ (district Catalog.«ben-hur» ++ district Catalog.«ben-deker» ++ district Catalog.«ben-hesed»).Nodup ∧ (district Catalog.«ben-deker»).length = (district Catalog.«ben-hesed»).length + 1 := by
  rw [one,two,three,hill]
  exact ⟨by simp [patrons.1,patrons.2.1,patrons.2.2],by decide,rfl⟩

/-! 1Ki.4.11 1Ki.4.15 | ben-abinadab abinadab-h0041j dor taphath ahimaaz-h0290i naphtali basemath solomon a-wife-of-solomon | Do the marriages identify the mothers of the two daughters?
Both women are daughters of Solomon. Each notice names her husband. Whether one inserts the STEP placeholder for a wife of Solomon or leaves the maternal line empty makes no difference to those identifications. -/
theorem daughters (father wife : Talmud.Person → Talmud.Person)
    (atDor : Talmud.Person → Catalog.Entry)
    (tribe : Talmud.Person → Talmud.Person)
    (line : father Catalog.«ben-abinadab» = Catalog.«abinadab-h0041j»)
    (coast : atDor Catalog.«ben-abinadab» = Catalog.dor ∧ wife Catalog.«ben-abinadab» = Catalog.taphath)
    (inland : tribe Catalog.«ahimaaz-h0290i» = Catalog.naphtali ∧ wife Catalog.«ahimaaz-h0290i» = Catalog.basemath)
    (king : father Catalog.taphath = Catalog.solomon ∧ father Catalog.basemath = Catalog.solomon) :
    ((∃ p, father p = Catalog.«abinadab-h0041j» ∧ atDor p = Catalog.dor ∧ father (wife p) = Catalog.solomon) ∧ (∃ p, tribe p = Catalog.naphtali ∧ father (wife p) = Catalog.solomon)) ∧ wife Catalog.«ben-abinadab» ≠ wife Catalog.«ahimaaz-h0290i» ∧ ¬ ∃ recover : Talmud.Person → Talmud.Person → Talmud.Person → Option Talmud.Person, ∀ m ∈ [none,some Catalog.«a-wife-of-solomon»], recover Catalog.«ben-abinadab» (wife Catalog.«ben-abinadab») (father (wife Catalog.«ben-abinadab»)) = m := by
  refine ⟨⟨⟨_,line,coast.1,?_⟩,⟨_,inland.1,?_⟩⟩,?_,?_⟩
  · rw [coast.2,king.1]
  · rw [inland.2,king.2]
  · rw [coast.2,inland.2]
    decide
  · rintro ⟨f,h⟩
    have empty := h none (by simp)
    have filled := h (some Catalog.«a-wife-of-solomon») (by simp)
    have contradiction := empty.symm.trans filled
    cases contradiction

/-! 1Ki.4.12 1Ki.4.16 | baana ahilud baana-h1195h hushai taanach megiddo beth-shean zarethan jezreel abel-meholah jokmeam asher aloth | Can the names Bana and Baana refer to a single officer in the roster?
Their fathers differ. A single-valued father relation distinguishes the man governing Thanac and Bethsan from the man appointed in Aser and Baloth. -/
theorem twoBaanas (father : Talmud.Person → Talmud.Person)
    (district : Talmud.Person → List Catalog.Entry)
    (tribe : Talmud.Person → Talmud.Person)
    (first : father Catalog.baana = Catalog.ahilud)
    (other : father Catalog.«baana-h1195h» = Catalog.hushai)
    (valley : district Catalog.baana = [Catalog.taanach,Catalog.megiddo,Catalog.«beth-shean»,Catalog.zarethan,Catalog.jezreel,Catalog.«abel-meholah»,Catalog.jokmeam])
    (west : tribe Catalog.«baana-h1195h» = Catalog.asher ∧ district Catalog.«baana-h1195h» = [Catalog.aloth]) :
    ∃ p q, p ≠ q ∧ father p = Catalog.ahilud ∧ father q = Catalog.hushai ∧ Catalog.«beth-shean» ∈ district p ∧ tribe q = Catalog.asher ∧ Catalog.aloth ∈ district q := by
  refine ⟨Catalog.baana,Catalog.«baana-h1195h»,?_,first,other,?_,west.1,?_⟩
  · intro same
    have bad := first.symm.trans ((congrArg father same).trans other)
    exact (by decide : Catalog.ahilud ≠ Catalog.hushai) bad
  · rw [valley]
    decide
  · rw [west.2]
    decide

/-! 1Ki.4.13 1Ki.4.19 | ben-geber ramoth gilead argob bashan jair manasseh geber uri-h0221h amorites sihon og | Why does Galaad appear in two appointments?
Bengaber’s notice names Ramoth in Galaad, Jair of Manasses and sixty fortified cities in Argob in Basan. Gaber son of Uri has the lands of Sehon and Og. Sharing a regional name does not show that both men had the same charge. -/
theorem galaad (district : Talmud.Person → List Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (tribe : Talmud.Person → Talmud.Person)
    (rules : Talmud.Person → Catalog.Entry)
    (cities : Catalog.Entry → Nat)
    (first : district Catalog.«ben-geber» = [Catalog.ramoth,Catalog.gilead,Catalog.argob,Catalog.bashan])
    (towns : tribe Catalog.jair = Catalog.manasseh ∧ cities Catalog.argob = 60)
    (last : father Catalog.geber = Catalog.«uri-h0221h» ∧ district Catalog.geber = [Catalog.gilead,Catalog.amorites,Catalog.bashan])
    (old : rules Catalog.sihon = Catalog.amorites ∧ rules Catalog.og = Catalog.bashan) :
    tribe Catalog.jair = Catalog.manasseh ∧ (∃ site ∈ district Catalog.«ben-geber», cities site = 60) ∧ father Catalog.geber = Catalog.«uri-h0221h» ∧ (∀ p ∈ [Catalog.sihon,Catalog.og], rules p ∈ district Catalog.geber) ∧ Catalog.gilead ∈ district Catalog.«ben-geber» ∧ Catalog.gilead ∈ district Catalog.geber ∧ district Catalog.«ben-geber» ≠ district Catalog.geber := by
  rw [first,last.2]
  exact ⟨towns.1,⟨Catalog.argob,by decide,towns.2⟩,last.1,by simp [old.1,old.2],by decide,by decide,by decide⟩

/-! 1Ki.4.3 1Ki.4.14 1Ki.4.17 1Ki.4.18 | jehoshaphat-h3092g ahilud jehoshaphat-h3092h paruah issachar ahinadab iddo-h5714g mahanaim shimei-h8096i ela benjamin | Is the governor of Issachar the recorder called Josaphat?
The recorder is the son of Ahilud. The governor in Issachar is the son of Pharue. The notices also identify Addo’s son in Manaim and Ela’s son in Benjamin. -/
theorem recorder (father : Talmud.Person → Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (tribe : Talmud.Person → Talmud.Person)
    (court : father Catalog.«jehoshaphat-h3092g» = Catalog.ahilud)
    (land : father Catalog.«jehoshaphat-h3092h» = Catalog.paruah ∧ tribe Catalog.«jehoshaphat-h3092h» = Catalog.issachar)
    (one : father Catalog.ahinadab = Catalog.«iddo-h5714g» ∧ town Catalog.ahinadab = Catalog.mahanaim)
    (two : father Catalog.«shimei-h8096i» = Catalog.ela ∧ tribe Catalog.«shimei-h8096i» = Catalog.benjamin) :
    (∃ p, tribe p = Catalog.issachar ∧ father p ≠ father Catalog.«jehoshaphat-h3092g») ∧ (∃ p, father p = Catalog.«iddo-h5714g» ∧ town p = Catalog.mahanaim) ∧ (∃ p, father p = Catalog.ela ∧ tribe p = Catalog.benjamin) := by
  exact ⟨⟨_,land.2,by rw [land.1,court]; decide⟩,⟨_,one⟩,⟨_,two⟩⟩

end Bible.RoyalDistricts

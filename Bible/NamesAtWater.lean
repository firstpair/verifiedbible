import Bible.Catalog

namespace Bible.NamesAtWater

/-! Neh.3.3 Neh.3.21 | senaah fish-gate meremoth eliashib-h0475m uriah-h0223h hakkoz-h6976j | Do the changes in spelling require two builders after the Fish Gate?
Marimuth son of Urias son of Accus works next to the sons of Asnaa. Merimuth son of Urias son of Haccus later repairs another section by the house of Eliasib. Under the shared identification, the same man works on two distinct sections with the same father and grandfather. -/
theorem twoSections (sonsBuilt works houseOf : Talmud.Person → Catalog.Entry → Prop)
    (beside : Catalog.Entry → Catalog.Entry → Prop)
    (father : Talmud.Person → Talmud.Person)
    (first second : Catalog.Entry)
    (gate : sonsBuilt Catalog.senaah Catalog.«fish-gate»)
    (neighbour : beside first Catalog.«fish-gate»)
    (builder : works Catalog.meremoth first)
    (house : houseOf Catalog.«eliashib-h0475m» second)
    (work : works Catalog.meremoth second)
    (another : first ≠ second)
    (line : father Catalog.meremoth = Catalog.«uriah-h0223h»)
    (grand : father Catalog.«uriah-h0223h» = Catalog.«hakkoz-h6976j») :
    ∃ mason a b, works mason a ∧ works mason b ∧ a ≠ b ∧ beside a Catalog.«fish-gate» ∧ houseOf Catalog.«eliashib-h0475m» b ∧ father (father mason) = Catalog.«hakkoz-h6976j» ∧ sonsBuilt Catalog.senaah Catalog.«fish-gate» := by
  exact ⟨_,_,_,builder,work,another,neighbour,house,by rw [line,grand],gate⟩

/-! Num.34.10 Num.34.11 Num.34.12 | riblah-h7247g daphnis hazar-enan shepham chinnereth jordan salt-sea ain-h5871g | Which points follow the fountain on the eastern boundary?
Rebla is opposite the fountain of Daphnis. The boundary proceeds east to the sea of Cenereth, reaches the Jordan and ends at the salt sea. A landmark opposite a point can identify it without adding a second step to the route. The STEP entry for the spring is Ain. -/
theorem eastSide (opposite : Catalog.Entry → Catalog.Entry → Prop)
    (landmark : opposite Catalog.«riblah-h7247g» Catalog.daphnis)
    (route : List Catalog.Entry)
    (line : route = [Catalog.«hazar-enan»,Catalog.shepham,Catalog.«riblah-h7247g»,Catalog.chinnereth,Catalog.jordan,Catalog.«salt-sea»])
    (parallel : opposite Catalog.«riblah-h7247g» Catalog.«ain-h5871g») :
    ∃ point, route[2]? = some point ∧ opposite point Catalog.daphnis ∧ opposite point Catalog.«ain-h5871g» ∧ route.drop 3 = [Catalog.chinnereth,Catalog.jordan,Catalog.«salt-sea»] ∧ Catalog.daphnis ∉ route := by
  rw [line]
  exact ⟨_,rfl,landmark,parallel,rfl,by decide⟩

/-! 1Ch.11.32 2Sa.23.30 | hiddai gaash abi-albon beth-arabah azmaveth-h5820g bahurim eliahba shaalbim | Which member of the four-man list is identified by a torrent?
Hurai stands first with Gaas. Abiel, Azmoth and Eliaba are followed by three different descriptions of origin. Samuel uses Heddai for the man at Gaas. In the catalog alignment only the first pair has the torrent for its second component. -/
theorem torrent (roll : List (Talmud.Person × Catalog.Entry))
    (text : roll = [(Catalog.hiddai,Catalog.gaash),(Catalog.«abi-albon»,Catalog.«beth-arabah»),
    (Catalog.«azmaveth-h5820g»,Catalog.bahurim),(Catalog.eliahba,Catalog.shaalbim)]) :
    (roll.filter (fun p => p.2 == Catalog.gaash)).map Prod.fst = [Catalog.hiddai] ∧ (roll.map Prod.fst).Nodup ∧ (roll.map Prod.snd).Nodup := by
  rw [text]
  decide

/-! Gen.5.28 Gen.5.29 Gen.5.30 Gen.5.31 Gen.5.32 | lamech noah shem ham japheth | Whose years close the chapter, and whose sons follow?
Lamech lives 182 years before the birth of Noe and another 595 afterwards. The 500 years in the next line belong to Noe. Reading both ages as Lamech’s total would conflict with the sum of the two periods. -/
theorem lastLines (age : Talmud.Person → Nat)
    (sons : Talmud.Person → List Talmud.Person)
    (periods : age Catalog.lamech = 182 + 595)
    (newLine : age Catalog.noah = 500)
    (house : sons Catalog.noah = [Catalog.shem,Catalog.ham,Catalog.japheth]) :
    age Catalog.lamech = age Catalog.noah + 277 ∧ age Catalog.lamech ≠ age Catalog.noah ∧ (sons Catalog.noah).Nodup ∧ (sons Catalog.noah).length = 3 := by
  rw [periods,newLine,house]
  decide

/-! 1Ch.2.11 1Ch.2.12 1Ki.7.21 2Ch.3.17 | obed boaz salmon jesse nahshon jachin-h3199h boaz-h1162h | Can a single spelling distinguish Booz from the temple pillar?
The family list places Booz after Salma and before Obed. The temple list gives Booz as the pillar paired with Jachin. A function of the spelling alone cannot recover both catalog identifiers. Supplying the source list resolves the ambiguity. -/
theorem twoUses (father : Talmud.Person → Talmud.Person)
    (family : father Catalog.obed = Catalog.boaz ∧ father Catalog.boaz = Catalog.salmon)
    (endLine : father Catalog.jesse = Catalog.obed)
    (startLine : father Catalog.salmon = Catalog.nahshon)
    (pair : List Catalog.Entry)
    (temple : pair = [Catalog.«jachin-h3199h»,Catalog.«boaz-h1162h»]) :
    father (father Catalog.jesse) = Catalog.boaz ∧ father (father Catalog.boaz) = Catalog.nahshon ∧ pair.getLast? = some Catalog.«boaz-h1162h» ∧
    ¬ ∃ resolve : String → String, resolve "Booz" = Catalog.boaz.slug ∧ resolve "Booz" = Catalog.«boaz-h1162h».slug := by
  rw [endLine,family.1,family.2,startLine,temple]
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro ⟨_,a,b⟩
  exact (by decide : Catalog.boaz.slug ≠ Catalog.«boaz-h1162h».slug) (a.symm.trans b)

/-! 1Ch.12.14 1Ch.12.15 | gad jordan | When did the captains of Gad cross the Jordan?
The captains of Gad crossed the Jordan in the first month, when the river was accustomed to overflow its banks. If the first month lies in the usual overflow season, the recorded crossing belongs to that season. A seasonal habit alone gives no water depth. -/
theorem atFlood (crossed : Talmud.Person → Catalog.Entry → Nat)
    (season : Catalog.Entry → Nat → Prop)
    (whenCrossed : crossed Catalog.gad Catalog.jordan = 1)
    (custom : season Catalog.jordan 1) :
    season Catalog.jordan (crossed Catalog.gad Catalog.jordan) ∧ ¬ crossed Catalog.gad Catalog.jordan < 1 := by
  rw [whenCrossed]
  exact ⟨custom,by decide⟩

/-! Hos.11.1 Hos.11.3 Hos.11.4 | israel egypt ephraim | Does a failure to recognize care establish its absence?
The king’s departure ends the first sentence. Israel as a child is then loved and called out of Egypt. The next image has Ephraim taught to walk and cared for without recognizing the help. A failure to recognize care cannot establish its absence. -/
theorem child (called : Talmud.Person → Catalog.Entry → Prop)
    (cared knows : Talmud.Person → Prop)
    (out : called Catalog.israel Catalog.egypt)
    (help : cared Catalog.ephraim)
    (unaware : ¬ knows Catalog.ephraim) :
    called Catalog.israel Catalog.egypt ∧ ¬ ∀ p, ¬ knows p → ¬ cared p := by
  exact ⟨out,fun all => all _ unaware help⟩

end Bible.NamesAtWater

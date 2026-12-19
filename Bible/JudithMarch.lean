import Bible.Catalog

namespace Bible.JudithMarch

/-! Jdt.1.8 Jdt.4.5 Jdt.7.3 | carmelus cedar-judith galilee esdrelon dothan chelmon | How do the names of the plain tie the summons to the approaches to Bethulia?
The summons places Carmelus and Cedar alongside Galilee in the plain called Asdrelon. The later instructions concern Dothain near Esdrelon and the siege line reaches Chelmon opposite it. The index treats the two spellings of the plain as one entry. -/
theorem plain (summoned : List Catalog.Entry)
    (names : summoned = [Catalog.carmelus,Catalog.«cedar-judith»,Catalog.galilee])
    (plain : Catalog.Entry → Catalog.Entry)
    (call : plain Catalog.galilee = Catalog.esdrelon)
    (letter : plain Catalog.dothan = Catalog.esdrelon)
    (siege : plain Catalog.chelmon = Catalog.esdrelon) :
    ∃ p ∈ summoned, plain p = plain Catalog.dothan ∧ plain p = plain Catalog.chelmon ∧ p ≠ Catalog.chelmon := by
  rw [names,letter,siege]
  exact ⟨Catalog.galilee,by decide,call,call,by decide⟩

/-! Jdt.2.9 Jdt.2.12 Jdt.2.13 Jdt.2.14 Jdt.2.15 Jdt.2.16 Jdt.2.17 Jdt.3.1 Jdt.3.14 | syria ange melothus cellon tharsis-judith ismahel-judith euphrates midian damascus | Which events precede the crossing and which come after it?
The order follows the narrative. Grain from Syria precedes the march past Ange and Melothus. Two peoples are named near Cellon before the Euphrates. The seizure of the Madianites and burning near Damascus come later. -/
theorem euphrates (stage : Catalog.Entry → Nat)
    (before : stage Catalog.syria < stage Catalog.ange)
    (city : stage Catalog.ange < stage Catalog.melothus)
    (desert : stage Catalog.melothus < stage Catalog.cellon)
    (near : ∀ p ∈ [Catalog.«tharsis-judith»,Catalog.«ismahel-judith»], stage p = stage Catalog.cellon)
    (river : stage Catalog.cellon < stage Catalog.euphrates)
    (captives : stage Catalog.euphrates < stage Catalog.midian)
    (harvest : stage Catalog.midian < stage Catalog.damascus) :
    stage Catalog.syria < stage Catalog.euphrates ∧ stage Catalog.«tharsis-judith» < stage Catalog.euphrates ∧
    stage Catalog.«ismahel-judith» < stage Catalog.midian ∧ stage Catalog.melothus < stage Catalog.damascus := by
  have h₁ := near Catalog.«tharsis-judith» (by decide)
  have h₂ := near Catalog.«ismahel-judith» (by decide)
  omega

/-! Jdt.3.1 Jdt.3.2 Jdt.3.14 Jdt.3.15 | syria mesopotamia aram-zobah libya cilicia apamea gabaa-judith idumea | How does the list of emissaries compare with the route to the thirty-day stay?
The two lists both name Syria Sobal and Mesopotamia. Libya occurs in the delegation list and Apamea in the itinerary. The stay follows in Gabaa among the Idumeans. -/
theorem gabaa (envoys road : List Catalog.Entry)
    (send : envoys = [Catalog.syria,Catalog.mesopotamia,Catalog.«aram-zobah»,Catalog.libya,Catalog.cilicia])
    (march : road = [Catalog.«aram-zobah»,Catalog.apamea,Catalog.mesopotamia,Catalog.«gabaa-judith»])
    (region : Catalog.Entry → Catalog.Entry)
    (host : region Catalog.«gabaa-judith» = Catalog.idumea)
    (days : Catalog.Entry → Nat)
    (stay : days Catalog.«gabaa-judith» = 30) :
    envoys.filter (fun p => road.contains p) = [Catalog.mesopotamia,Catalog.«aram-zobah»] ∧ Catalog.libya ∉ road ∧ Catalog.apamea ∉ envoys ∧
    ∃ p, road.getLast? = some p ∧ region p = Catalog.idumea ∧ days p = 30 := by
  rw [send,march]
  exact ⟨by decide,by decide,by decide,_,rfl,host,stay⟩

/-! Jdt.4.1 Jdt.4.2 Jdt.4.10 Jdt.4.11 Jdt.4.12 Jdt.4.13 Jdt.8.34 | israel judah ozias-bethulia eliachim-judith moses amalek judith-douay | Whose example links the danger to Jerusalem with the blessing of Ozias?
Eliachim tells Israel in Juda to remember Moses’ victory over Amalec. Later Ozias, prince of Juda, bids Judith go in peace. Under this reading the two appeals involve different leaders addressing the same danger. -/
theorem appeal (resident : Talmud.Person → Talmud.Person)
    (prince : Talmud.Person → Talmud.Person)
    (recalls : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (blesses : Talmud.Person → Talmud.Person → Prop)
    (land : resident Catalog.israel = Catalog.judah)
    (office : prince Catalog.judah = Catalog.«ozias-bethulia»)
    (precedent : recalls Catalog.«eliachim-judith» Catalog.moses Catalog.amalek)
    (peace : blesses Catalog.«ozias-bethulia» Catalog.«judith-douay») :
    blesses (prince (resident Catalog.israel)) Catalog.«judith-douay» ∧
    ∃ p, recalls p Catalog.moses Catalog.amalek ∧ p ≠ prince Catalog.judah := by
  rw [land,office]
  exact ⟨peace,_,precedent,by decide⟩

/-! Jdt.5.2 Jdt.5.5 Jdt.5.6 Jdt.5.7 Jdt.5.8 Jdt.5.9 Jdt.5.20 Jdt.7.8 Jdt.7.9 Jdt.7.10 | moab ammon achior-judith israel chaldea canaan jebusites perizzites heth hivites amorites | Which two groups are consulted and later propose guarding the springs?
Holofernes calls Moab and Ammon. Achior speaks as a captain of Ammon. His history starts with the Chaldeans and later names six peoples in connection with the land. The spring proposal is collective and need not be attributed personally to Achior. -/
theorem advisers (consulted advise : List Catalog.Entry)
    (first : consulted = [Catalog.moab,Catalog.ammon])
    (second : advise = [Catalog.ammon,Catalog.moab])
    (captain : Talmud.Person → Catalog.Entry)
    (role : captain Catalog.«achior-judith» = Catalog.ammon)
    (origin : Talmud.Person → Catalog.Entry)
    (account : origin Catalog.israel = Catalog.chaldea)
    (earlier : List (Sum Talmud.Person Catalog.Entry))
    (land : earlier = [.inr Catalog.canaan,.inr Catalog.jebusites,.inr Catalog.perizzites,.inl Catalog.heth,.inr Catalog.hivites,.inr Catalog.amorites]) :
    consulted.reverse = advise ∧ captain Catalog.«achior-judith» ∈ advise ∧
    earlier.length = 6 ∧ .inr (origin Catalog.israel) ∉ earlier ∧ .inr Catalog.ammon ∉ earlier := by
  rw [first,second,role,account,land]
  decide

/-! Jdt.6.10 Jdt.6.11 Jdt.6.12 Jdt.6.13 Jdt.8.1 Jdt.8.9 | bethulia ozias-bethulia micha-judith ozias-judith elai-judith joseph-judith | Which Ozias receives the report about Achior?
The official in Bethulia is the son of Micha of Simeon. The namesake in Judith’s genealogy is the son of Elai and father of Joseph. The two father lists prevent a unique resolution by spelling. -/
theorem twoOzias (father : Talmud.Person → Talmud.Person)
    (elder : Catalog.Entry → Talmud.Person)
    (governor : elder Catalog.bethulia = Catalog.«ozias-bethulia»)
    (office : father Catalog.«ozias-bethulia» = Catalog.«micha-judith»)
    (family : father Catalog.«ozias-judith» = Catalog.«elai-judith»)
    (son : father Catalog.«joseph-judith» = Catalog.«ozias-judith») :
    father (elder Catalog.bethulia) ≠ father (father Catalog.«joseph-judith») ∧ elder Catalog.bethulia ≠ Catalog.«ozias-judith» := by
  rw [governor,office,son,family]
  decide

/-! Jdt.5.10 Jdt.5.11 Jdt.5.12 Jdt.5.13 Jdt.5.14 Jdt.9.6 Jdt.9.7 Jdt.9.8 Jdt.9.9 Jdt.9.10 | egypt assyria judith-douay | What is the role of Egypt’s army in the petition concerning Assyria?
Judith remembers the earlier pursuit in which the waters overwhelmed the Egyptians. Her comparison has a direction. Reversing it would assign the remembered defeat and the current danger to different camps. -/
theorem twoCamps (camp : Catalog.Entry → Bool)
    (remembered : camp Catalog.egypt = true)
    (present : camp Catalog.assyria = false)
    (compare : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (prayer : compare Catalog.«judith-douay» = (Catalog.assyria,Catalog.egypt)) :
    let pair := compare Catalog.«judith-douay»
    camp pair.1 ≠ camp pair.2 ∧ pair ≠ pair.swap := by
  rw [prayer]
  exact ⟨by change camp Catalog.assyria ≠ camp Catalog.egypt; rw [present,remembered]; decide,by decide⟩

/-! Jdt.10.12 Jdt.10.18 Jdt.12.10 Jdt.14.16 Jdt.15.2 Jdt.16.31 | hebrews | How do the descriptions of Judith recur in the report of the retreat?
Judith presents herself as a daughter of the Hebrews. The later invitation and Vagao’s report use the singular Hebrew. The flight account and festival notice return to the plural. -/
theorem people (speaker report invitation feared feast : Catalog.Entry)
    (first : speaker = Catalog.hebrews)
    (atTable : invitation = Catalog.hebrews)
    (news : report = Catalog.hebrews)
    (retreat : feared = Catalog.hebrews)
    (observance : feast = Catalog.hebrews) :
    [speaker,invitation,report,feared,feast].eraseDups = [Catalog.hebrews] := by
  rw [first,atTable,news,retreat,observance]
  decide

/-! Jdt.16.8 Jdt.16.9 Jdt.16.10 Jdt.16.11 Jdt.16.12 Jdt.16.13 | persia media assyria titan judith-douay merari-judith | How does the song distinguish the excluded warriors from the peoples who tremble?
The sons of Titan are among those excluded from the victory. The song names the Persians and the Medes and then describes the reaction of the Assyrian camp. Merari’s daughter is the person credited with the deed. -/
theorem song (reactions : List Catalog.Entry)
    (alarm : reactions = [Catalog.persia,Catalog.media,Catalog.assyria])
    (excluded : Catalog.Entry → Prop)
    (sons : excluded Catalog.titan)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.«judith-douay» = Catalog.«merari-judith») :
    reactions.Nodup ∧ Catalog.titan ∉ reactions ∧ excluded Catalog.titan ∧ ∃ p, father p = Catalog.«merari-judith» := by
  rw [alarm]
  exact ⟨by decide,by decide,sons,_,line⟩

end Bible.JudithMarch

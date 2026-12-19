import Bible.Catalog

namespace Bible.LakeNames

/-! Num.34.11 | shepham riblah-h7247g ain-h5871g chinnereth | Is the fountain a separate stage on the descent to Cenereth?
The boundary moves from Sephama to Rebla opposite the fountain and then to the lake. The directory identifies the fountain under Ain. The phrase opposite the fountain locates Rebla while leaving three successive boundary points. -/
theorem bounds : Catalog.«ain-h5871g» ∉ [Catalog.shepham,Catalog.«riblah-h7247g»,Catalog.chinnereth] ∧ [Catalog.shepham,Catalog.«riblah-h7247g»,Catalog.chinnereth].eraseDups.length = 3 := by
  decide

/-! Deu.3.17 Jos.12.3 | arabah jordan pisgah salt-sea chinnereth beth-jeshimoth | Which two waters bound both accounts?
The plain, Jordan and foot of Phasga orient the first account. The second adds the road toward Bethsimoth. Both distinguish Cenereth from the salt sea. The river and the road point are outside the pair. -/
theorem limits : [Catalog.chinnereth,Catalog.«salt-sea»].eraseDups.length = 2 ∧ [Catalog.arabah,Catalog.jordan,Catalog.pisgah,Catalog.«beth-jeshimoth»].filter (fun x => x == Catalog.chinnereth || x == Catalog.«salt-sea») = [] := by
  decide

/-! Jos.11.2 | arabah shephelah dor chinnereth | Which geographical settings are distinguished in the northern summons?
The plain south of Ceneroth and the lowlands are distinguished from the coastal region of Dor. The catalogue represents the plain and lowlands by Arabah and Shephelah. The lake supplies a direction for the first region. -/
theorem north : [Catalog.arabah.slug,Catalog.shephelah.slug,Catalog.dor.slug,Catalog.chinnereth.slug].eraseDups.length = 4 := by
  decide

/-! Jos.13.27 | beth-haram beth-nimrah succoth zaphon sihon heshbon jordan chinnereth | Which four valley settlements precede the royal and boundary descriptions?
Betharan, Bethnemra, Socoth and Saphon are listed before Sehon of Hesebon. The Jordan and Cenereth delimit the territory. Neither the royal city nor either water belongs to the four-name list. -/
theorem valley (king : Talmud.Person → Catalog.Entry → Prop)
    (office : king Catalog.sihon Catalog.heshbon) : (∃ p, king p Catalog.heshbon) ∧ ([Catalog.«beth-haram»,Catalog.«beth-nimrah»,Catalog.succoth,Catalog.zaphon].filter (fun x => x != Catalog.heshbon && x != Catalog.jordan && x != Catalog.chinnereth)).length = 4 := by
  exact ⟨⟨_,office⟩,by decide⟩

/-! Jos.19.35 | ziddim zer hammath rakkath chinnereth | Where does Cenereth occur in the list of fortified cities?
After Assedim, Ser, Emath and Reccath the fifth name is Cenereth. Here the name occurs in a list of cities, even though the same heading also leads to lake passages. -/
theorem forts : [Catalog.ziddim,Catalog.zer,Catalog.hammath,Catalog.rakkath,Catalog.chinnereth].eraseDups[4]? = some Catalog.chinnereth := by
  decide

/-! 1Ki.15.20 | ben-hadad asa israel ijon dan abel-beth-maacah chinnereth naphtali | How many targets precede the explanation about Nephtali?
Benadad answers Asa and attacks the cities of Israel. Ahion, Dan, Abeldomum Maacha and Cenneroth precede the explanatory reference to the land of Nephtali. The latter describes the extent of the last target. -/
theorem campaign (answers attacks : Talmud.Person → Talmud.Person → Prop)
    (request : answers Catalog.«ben-hadad» Catalog.asa)
    (raid : attacks Catalog.«ben-hadad» Catalog.israel) : (∃ p, answers p Catalog.asa ∧ attacks p Catalog.israel) ∧ [Catalog.ijon.slug,Catalog.dan.slug,Catalog.«abel-beth-maacah».slug,Catalog.chinnereth.slug].eraseDups.length = 4 ∧ Catalog.naphtali.slug ≠ Catalog.chinnereth.slug := by
  exact ⟨⟨_,request,raid⟩,by decide,by decide⟩

/-! 1Ma.11.67 Mat.14.34 | jonathan-apphus chinnereth | Which place name joins the encampment to the later landing?
Jonathan camps by the water of Genesar. Matthew names the country of Genesar after the crossing. A common place key links an encampment and a landing despite the different travellers. -/
theorem genesar (camp : Talmud.Person → Catalog.Entry → Prop)
    (land : Catalog.Entry → Prop)
    (army : camp Catalog.«jonathan-apphus» Catalog.chinnereth)
    (arrival : land Catalog.chinnereth) : ∃ p, camp Catalog.«jonathan-apphus» p ∧ land p := by
  exact ⟨_,army,arrival⟩

/-! Mat.8.28 Mat.8.34 Mrk.5.1 Mrk.5.15 Luk.8.35 | gerasa jesus | Does going out to meet Jesus establish a wish for him to stay?
Matthew places the encounter in the country of the Gerasens and records the city asking Jesus to leave. Mark and Luke describe fear at the sight of the restored man. The meeting alone cannot establish welcome. -/
theorem meeting (meets dismisses : Catalog.Entry → Talmud.Person → Prop)
    (city : meets Catalog.gerasa Catalog.jesus)
    (request : dismisses Catalog.gerasa Catalog.jesus) : ¬(∀ place p, meets place p → ¬dismisses place p) := by
  exact fun h => h _ _ city request

/-! Mrk.5.20 Luk.8.38 Luk.8.39 Luk.8.40 | jesus decapolis | Does the refusal of a request to accompany Jesus end the man’s testimony?
Luke records the instruction to return home and the report through the city before Jesus returns. Mark names Decapolis as the region of proclamation. The two reports distinguish permission to travel from speaking about what happened. -/
theorem report (travelsWith : Talmud.Person → Prop)
    (reportsAbout : Talmud.Person → Catalog.Entry → Prop)
    (sentHome : ¬travelsWith Catalog.jesus)
    (told : reportsAbout Catalog.jesus Catalog.decapolis) : ¬(reportsAbout Catalog.jesus Catalog.decapolis → travelsWith Catalog.jesus) := by
  exact fun h => sentHome (h told)

/-! Mat.13.1 Mat.15.29 Mat.15.30 Mat.15.31 Mat.15.32 Mrk.6.34 | jesus chinnereth israel | Who sits to teach and later takes pity on a crowd?
The shoreline and the mountain near the lake are two settings for Jesus. The crowds glorify the God of Israel. Mark also links compassion and teaching. The national name in the acclamation does not identify a second teacher. -/
theorem teacher (sits : Talmud.Person → Catalog.Entry → Prop)
    (compassion : Talmud.Person → Prop)
    (lake : sits Catalog.jesus Catalog.chinnereth)
    (crowd : compassion Catalog.jesus) : ∃ p, sits p Catalog.chinnereth ∧ compassion p ∧ p ≠ Catalog.israel := by
  exact ⟨_,lake,crowd,by decide⟩

/-! Mat.17.23 Mat.17.24 Mat.17.25 Mat.17.26 | capernaum peter jesus | Who is questioned at Capharnaum and for whom does the payment count?
The collectors address Peter about his master. The answer about the coin in the fish provides for both Peter and Jesus. The question has one addressee while the payment has two beneficiaries. -/
theorem coin (question : Catalog.Entry → Talmud.Person → Prop)
    (asked : question Catalog.capernaum Catalog.peter) : ∃ p, question Catalog.capernaum p ∧ [p,Catalog.jesus].eraseDups.length = 2 := by
  exact ⟨_,asked,by decide⟩

/-! Mrk.3.7 Mrk.3.8 | jesus galilee judea jerusalem idumea jordan tyre sidon | How many geographical references describe the crowd coming to Jesus?
Galilee and Judea precede Jerusalem, Idumea, the country beyond the Jordan and the vicinity of Tyre and Sidon. The seven names need not describe disjoint populations. -/
theorem crowd (follow : Catalog.Entry → Talmud.Person → Prop)
    (first : follow Catalog.galilee Catalog.jesus)
    (second : follow Catalog.judea Catalog.jesus) : (∃ p, follow Catalog.galilee p ∧ follow Catalog.judea p) ∧ [Catalog.galilee,Catalog.judea,Catalog.jerusalem,Catalog.idumea,Catalog.jordan,Catalog.tyre,Catalog.sidon].eraseDups.length = 7 := by
  exact ⟨⟨_,first,second⟩,by decide⟩

/-! Mrk.7.31 | tyre sidon chinnereth decapolis | Which places lie between departure from Tyre and arrival at the lake?
The itinerary names Sidon and the territory of Decapolis on the way to the sea of Galilee. Listing the references in travel order leaves two interior entries. -/
theorem coast : ([Catalog.tyre,Catalog.sidon,Catalog.decapolis,Catalog.chinnereth].drop 1).take 2 = [Catalog.sidon,Catalog.decapolis] := by
  decide

/-! Mrk.8.11 Mrk.8.15 Mrk.8.16 Mrk.8.17 | pharisee herod jesus | Does the warning about leaven have just one named source?
The Pharisees request a sign. Jesus later warns about their leaven and that of Herod before questioning the disciples’ concern with bread. The warning thus names a second source beyond the group asking for the sign. -/
theorem leaven (warns : Talmud.Person → String → Prop)
    (group : warns Catalog.jesus Catalog.pharisee.slug)
    (ruler : warns Catalog.jesus Catalog.herod.slug) : ∃ x y, warns Catalog.jesus x ∧ warns Catalog.jesus y ∧ x ≠ y := by
  exact ⟨_,_,group,ruler,by decide⟩

/-! Jhn.6.1 Jhn.6.4 Jhn.6.15 | jesus chinnereth judah passover | Does the crowd’s intention after the crossing establish that Jesus accepted kingship?
The crossing of the sea of Galilee and the approach of the Jewish pasch frame the feeding. The crowd plans to make Jesus king by force and he withdraws. The feast provides a time marker for the account. -/
theorem withdrawal (crossed : Talmud.Person → Catalog.Entry → Prop) (wanted withdrew : Talmud.Person → Prop)
    (water : crossed Catalog.jesus Catalog.chinnereth)
    (crown : wanted Catalog.jesus)
    (mountain : withdrew Catalog.jesus) : ∃ p, crossed p Catalog.chinnereth ∧ wanted p ∧ withdrew p ∧ p ≠ Catalog.judah := by
  exact ⟨_,water,crown,mountain,by decide⟩

/-! Wis.11.15 Wis.18.5 | moses | Does being exposed as a child imply perishing in the water?
Wisdom contrasts the earlier scorn with later admiration and recalls one exposed child who was saved. The directory identifies the child as Moses. That example refutes any rule that all the exposed children perished. -/
theorem child (exposed saved : Talmud.Person → Prop)
    (danger : exposed Catalog.moses)
    (rescue : saved Catalog.moses) : ¬(∀ child, exposed child → ¬saved child) := by
  exact fun h => h _ danger rescue

/-! Jos.11.5 Jos.11.7 Jos.11.8 | israel joshua merom mizpeh-valley sidon misrephoth-maim | Does the pursuit end where the kings assembled?
The kings gather against Israel at Merom and Josue arrives there. The pursuit reaches Sidon, the waters of Maserophot and the field of Masphe. The assembly site lies outside that list of endpoints. -/
theorem pursuit (opposed led : Talmud.Person → Catalog.Entry → Prop)
    (kings : opposed Catalog.israel Catalog.merom)
    (army : led Catalog.joshua Catalog.merom) : ∃ p, opposed Catalog.israel p ∧ led Catalog.joshua p ∧ p ∉ [Catalog.sidon,Catalog.«misrephoth-maim»,Catalog.«mizpeh-valley»] := by
  exact ⟨_,kings,army,by decide⟩

/-! Jos.11.8 Jos.13.6 | israel sidon lebanon misrephoth-maim | Which waters recur in the description of the inheritance?
The pursuit mentions Sidon and Maserophot. The inheritance passage extends from Libanus to Maserephoth and mentions the Sidonians. The spelling changes while the water entry stays the same. -/
theorem inheritance (pursuit : Catalog.Entry → Catalog.Entry → Prop)
    (land : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (first : pursuit Catalog.sidon Catalog.«misrephoth-maim»)
    (second : land Catalog.israel Catalog.lebanon Catalog.«misrephoth-maim») : ∃ water, pursuit Catalog.sidon water ∧ land Catalog.israel Catalog.lebanon water := by
  exact ⟨_,first,second⟩

/-! 1Ki.7.13 1Ki.7.14 1Ki.7.40 1Ki.7.45 2Ch.4.16 | hiram-h2438h solomon tyre naphtali tribe-naphtali | Who is summoned from Tyre and later credited with finishing the vessels?
Solomon sends for the craftsman Hiram. His mother’s tribe is identified by Nephtali. The closing inventories attribute the vessels to Hiram. The tribe and its ancestral heading have separate keys. -/
theorem craftsman (sent : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (made : Talmud.Person → Talmud.Person → Prop)
    (order : sent Catalog.solomon Catalog.«hiram-h2438h» Catalog.tyre)
    (vessels : made Catalog.«hiram-h2438h» Catalog.solomon) : (∃ p, sent Catalog.solomon p Catalog.tyre ∧ made p Catalog.solomon) ∧ Catalog.naphtali.slug ≠ Catalog.«tribe-naphtali».slug := by
  exact ⟨⟨_,order,vessels⟩,by decide⟩

/-! 1Ki.7.46 2Ch.4.17 | jordan succoth zarethan | Do both casting accounts give the same endpoints?
Both descriptions locate the casting in clay near the Jordan between Socoth and the place indexed as Zarethan. The two endpoints differ from the river marking the district. -/
theorem casting (kings chronicles : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (a : kings Catalog.jordan Catalog.succoth Catalog.zarethan)
    (b : chronicles Catalog.jordan Catalog.succoth Catalog.zarethan) : ∃ x y, kings Catalog.jordan x y ∧ chronicles Catalog.jordan x y ∧ x ≠ y := by
  exact ⟨_,_,a,b,by decide⟩

/-! 2Ki.16.17 | ahaz | What changes when Achaz takes the sea down?
The bronze oxen give way to stone pavement as support for the same sea. Recording the two supports under the same king forces a change in the support record. -/
theorem supports (base : Talmud.Person → Nat → String)
    (oxen : base Catalog.ahaz 0 = "oxen")
    (stone : base Catalog.ahaz 1 = "stone") : base Catalog.ahaz 0 ≠ base Catalog.ahaz 1 := by
  rw [oxen,stone]; decide

/-! 2Ki.25.13 2Ki.25.16 Jer.52.17 Jer.52.20 | babylon chaldea solomon | How many seas are counted when the vessels are broken up?
Both accounts name Solomon and describe two pillars and one sea. The Chaldeans take the bronze to Babylon. Counting just the pillars and sea yields three items before breakage, independent of the weight of the metal. -/
theorem bronze (carried : Catalog.Entry → Catalog.Entry → Prop) (pillars seas : Talmud.Person → Nat)
    (journey : carried Catalog.chaldea Catalog.babylon)
    (two : pillars Catalog.solomon = 2)
    (one : seas Catalog.solomon = 1) : (∃ fromPlace, carried fromPlace Catalog.babylon ∧ fromPlace ≠ Catalog.babylon) ∧ pillars Catalog.solomon + seas Catalog.solomon = 3 := by
  exact ⟨⟨_,journey,by decide⟩,by omega⟩

/-! Jer.27.20 Jer.27.21 Jer.27.22 | babylon jehoiachin jehoiakim jerusalem judah nebuchadnezzar israel | Were the remaining vessels taken on the same occasion as Jechonias?
Nabuchodonosor takes Jechonias son of Joakim from Jerusalem to Babylon. The God of Israel addresses the vessels left in Juda and predicts a later removal. Different cargo at two times allows the destination to recur. -/
theorem removal (took : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (king : took Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.babylon)
    (lineage : son Catalog.jehoiachin Catalog.jehoiakim)
    (vessels : Talmud.Person → Catalog.Entry → Nat → Prop)
    (left : ¬vessels Catalog.judah Catalog.babylon 0)
    (later : vessels Catalog.judah Catalog.babylon 1)
    (announced : Talmud.Person → Talmud.Person → Prop)
    (oracle : announced Catalog.israel Catalog.judah) : (∃ p, took Catalog.nebuchadnezzar p Catalog.jerusalem Catalog.babylon ∧ son p Catalog.jehoiakim) ∧ (∃ p, announced Catalog.israel p ∧ ¬vessels p Catalog.babylon 0 ∧ vessels p Catalog.babylon 1) := by
  exact ⟨⟨_,king,lineage⟩,⟨_,oracle,left,later⟩⟩

/-! 1Ch.18.8 | david hadadezer solomon tibhath berothah | Are the two cities that supplied the bronze for the sea the same city?
David brings bronze from Thebath and Chun (identified in parallel accounts with Berothai), cities of Adarezer, and Solomon makes the brazen sea from it. The supplier ruler, the taker, and the builder are distinct people, and the two source cities are distinct place keys. -/
theorem sourceCities (took : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (built : Talmud.Person → Prop)
    (first : took Catalog.david Catalog.hadadezer Catalog.tibhath)
    (second : took Catalog.david Catalog.hadadezer Catalog.berothah)
    (sea : built Catalog.solomon) :
    (∃ c1 c2, c1 ≠ c2 ∧ took Catalog.david Catalog.hadadezer c1 ∧ took Catalog.david Catalog.hadadezer c2) ∧
    built Catalog.solomon ∧ [Catalog.david, Catalog.hadadezer, Catalog.solomon].eraseDups.length = 3 := by
  exact ⟨⟨_, _, by decide, first, second⟩, sea, by decide⟩

end Bible.LakeNames

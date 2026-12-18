import Bible.Catalog

namespace Bible.SeaCrossings

/-! Exo.10.19 | egypt red-sea | Does the west wind leave any locusts in Egypt?
The account places the displaced locusts in the Red Sea and reports none left in Egypt. With those as the two destinations in a closed count, the number moved equals the initial number. -/
theorem locusts (initial : Nat)
    (count : Catalog.Entry → Nat)
    (balance : initial = count Catalog.egypt + count Catalog.«red-sea»)
    (empty : count Catalog.egypt = 0) : count Catalog.«red-sea» = initial := by
  omega

/-! Exo.13.17 Exo.13.18 | pharaoh egypt philistia israel red-sea | Which direction follows the release by Pharao?
The near way through Philistine country raises the prospect of retreat to Egypt. Israel is led by the desert route toward the Red Sea. The risk of retreat and the two route descriptions have different roles. -/
theorem detour (released : Talmud.Person → Talmud.Person → Prop)
    (toward : Talmud.Person → Catalog.Entry → Prop)
    (exit : released Catalog.pharaoh Catalog.israel)
    (sea : toward Catalog.israel Catalog.«red-sea») : ∃ p place, released Catalog.pharaoh p ∧ toward p place ∧ place ≠ Catalog.philistia ∧ place ≠ Catalog.egypt := by
  exact ⟨_,_,exit,sea,by decide,by decide⟩

/-! Exo.13.19 | moses joseph israel | Who carries the bones and who had requested the journey?
Joseph bound the children of Israel by an oath. Moses carries Joseph’s bones. The person whose bones are carried is also the one who asked the community to take them. -/
theorem bones (binds carries : Talmud.Person → Talmud.Person → Prop)
    (oath : binds Catalog.joseph Catalog.israel)
    (action : carries Catalog.moses Catalog.joseph) : ∃ p, binds p Catalog.israel ∧ carries Catalog.moses p ∧ p ≠ Catalog.moses := by
  exact ⟨_,oath,action,by decide⟩

/-! Exo.13.20 Num.33.8 Num.33.9 | succoth-h5523h etham pi-hahiroth marah elim | Where do the two route descriptions meet?
The departure from Socoth reaches Etham. Numbers mentions the wilderness of Etham after Phihahiroth before Mara and Elim. Counting the directory key once leaves five locations across the two lists. -/
theorem places : [Catalog.«succoth-h5523h»,Catalog.etham,Catalog.«pi-hahiroth»,Catalog.etham,Catalog.marah,Catalog.elim].eraseDups.length = 5 := by
  decide

/-! Exo.14.1 Exo.14.2 Exo.14.9 | moses israel pi-hahiroth migdol baal-zephon egypt pharaoh | Do the pursuit and the instruction identify the same campsite?
Moses is to direct Israel to the site by Magdal. When Pharao’s forces arrive the description repeats Phihahiroth and Beelsephon. The shared ordered pair identifies the two landmarks repeated in both accounts. -/
theorem camp (instructed : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (found : Catalog.Entry → Catalog.Entry → Prop)
    (word : instructed Catalog.moses Catalog.israel Catalog.«pi-hahiroth» Catalog.«baal-zephon»)
    (pursuit : found Catalog.«pi-hahiroth» Catalog.«baal-zephon») : ∃ a b, instructed Catalog.moses Catalog.israel a b ∧ found a b ∧ a ≠ Catalog.migdol ∧ b ≠ Catalog.migdol := by
  exact ⟨_,_,word,pursuit,by decide,by decide⟩

/-! Exo.14.3 Exo.14.4 Exo.14.5 Exo.14.7 Exo.14.8 Exo.14.9 Exo.14.10 | pharaoh egypt israel | Does releasing the people preclude later pursuit?
Pharao imagines Israel trapped. The decision to let Israel go is reconsidered in Egypt, chariots are taken and the departing people see the pursuit. One ruler both releases and pursues the same people. -/
theorem pursuit (freed chased : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (release : freed Catalog.pharaoh Catalog.israel Catalog.egypt)
    (army : chased Catalog.pharaoh Catalog.israel Catalog.egypt) : ¬(∀ p q land, freed p q land → ¬chased p q land) := by
  exact fun rule => rule _ _ _ release army

/-! Exo.14.11 Exo.14.12 Exo.14.13 Exo.14.15 Exo.14.16 | moses egypt israel | Who answers the complaint and then receives the command to advance?
The people invoke service in Egypt in their complaint to Moses. His reassurance is followed by the command to tell Israel to move. Both exchanges involve the same intermediary. -/
theorem complaint (answers : Talmud.Person → Catalog.Entry → Prop)
    (directs : Talmud.Person → Talmud.Person → Prop)
    (reply : answers Catalog.moses Catalog.egypt)
    (instruction : directs Catalog.moses Catalog.israel) : ∃ p, answers p Catalog.egypt ∧ directs p Catalog.israel := by
  exact ⟨_,reply,instruction⟩

/-! Exo.14.17 Exo.14.18 Exo.14.19 Exo.14.20 Exo.14.23 Exo.14.24 Exo.14.25 | pharaoh egypt israel | Does following Israel mean reaching its camp during the night?
The announced pursuit by Pharao’s forces meets a barrier between the camps of Egypt and Israel. The later pursuit into the sea and the call to withdraw leave the night’s separation intact. -/
theorem barrier (pursues : Talmud.Person → Talmud.Person → Prop)
    (reaches : Catalog.Entry → Talmud.Person → Prop)
    (army : pursues Catalog.pharaoh Catalog.israel)
    (cloud : ¬reaches Catalog.egypt Catalog.israel) : ¬(pursues Catalog.pharaoh Catalog.israel → reaches Catalog.egypt Catalog.israel) := by
  exact fun h => cloud (h army)

/-! Exo.14.21 Exo.14.22 Exo.14.26 Exo.14.27 Exo.14.28 Exo.14.29 Exo.14.30 Exo.14.31 Exo.15.1 | moses egypt israel pharaoh | Who appears at both movements of the water and at the song?
Moses stretches out his hand before Israel crosses and again when the waters return on Pharao’s force from Egypt. The account of deliverance leads into the song of Moses with Israel. The hand movements have a common agent despite opposite effects. -/
theorem hands (opens closes : Talmud.Person → Prop)
    (sings : Talmud.Person → Talmud.Person → Prop)
    (first : opens Catalog.moses)
    (second : closes Catalog.moses)
    (song : sings Catalog.moses Catalog.israel) : ∃ p, opens p ∧ closes p ∧ sings p Catalog.israel := by
  exact ⟨_,first,second,song⟩

/-! Exo.14.26 Exo.14.27 Exo.14.28 Exo.14.29 Exo.14.30 Exo.14.31 Exo.15.19 | egypt pharaoh israel moses | What does the reprise add to the return of the water?
The command to Moses names Egypt. Pharao’s forces are overtaken while Israel walks on dry ground. The reprise pairs a leader with his army and keeps that party distinct from the people crossing safely. -/
theorem reprise (army : Talmud.Person → Catalog.Entry → Prop)
    (crossed : Talmud.Person → Prop)
    (force : army Catalog.pharaoh Catalog.egypt)
    (safe : crossed Catalog.israel) : ∃ p q, army p Catalog.egypt ∧ crossed q ∧ p ≠ q := by
  exact ⟨_,_,force,safe,by decide⟩

/-! Exo.15.14 Exo.15.15 | philistia edom moab canaan | How many populations hear the news in this part of the song?
The inhabitants of Philistine country, the princes of Edom, the strong of Moab and the inhabitants of Chanaan form four groups despite their different descriptions. -/
theorem listeners : [Catalog.philistia.slug,Catalog.edom.slug,Catalog.moab.slug,Catalog.canaan.slug].eraseDups.length = 4 := by
  decide

/-! Exo.15.20 Exo.15.21 | miriam aaron | Whose sister leads the response with a timbrel?
The text calls the prophetess Mary and names Aaron as her brother. The directory records her as Miriam. The kinship and response identify a single leader. -/
theorem timbrel (sister : Talmud.Person → Talmud.Person → Prop)
    (leads : Talmud.Person → Prop)
    (kin : sister Catalog.miriam Catalog.aaron)
    (response : leads Catalog.miriam) : ∃ p, sister p Catalog.aaron ∧ leads p ∧ p ≠ Catalog.aaron := by
  exact ⟨_,kin,response,by decide⟩

/-! Exo.15.22 | moses israel red-sea shur | Where does the three-day search for water begin and end?
Moses leads Israel away from the Red Sea into the wilderness of Sur. The presence of the sea at departure does not supply water on the subsequent march. -/
theorem thirst (leads : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (journey : leads Catalog.moses Catalog.israel Catalog.«red-sea» Catalog.shur) : ∃ start finish, leads Catalog.moses Catalog.israel start finish ∧ start ≠ finish := by
  exact ⟨_,_,journey,by decide⟩

/-! Exo.23.31 | red-sea great-sea philistia | How many seas mark the first boundary?
The sea of the Palestines is indexed as the Great Sea with Philistia as its geographical qualifier. The qualifier does not supply a third sea. -/
theorem bounds (coast : String → Catalog.Entry → Prop)
    (west : coast Catalog.philistia.slug Catalog.«great-sea») : ∃ sea, coast Catalog.philistia.slug sea ∧ sea ≠ Catalog.«red-sea» := by
  exact ⟨_,west,by decide⟩

/-! Num.14.25 Deu.1.40 Deu.2.1 | amalek canaan red-sea seir-mount | Which road is repeated after the report about the valleys?
Numbers names Amalec and Chanaan in the valleys before ordering a return. Deuteronomy repeats the Red Sea direction and then describes going around Seir. The road marker and the mountain have separate roles. -/
theorem turn (valley : String → Prop)
    (route : Nat → Catalog.Entry → Prop)
    (a : valley Catalog.amalek.slug)
    (c : valley Catalog.canaan.slug)
    (n : route 1 Catalog.«red-sea»)
    (d : route 2 Catalog.«red-sea») : (∃ x y, valley x ∧ valley y ∧ x ≠ y) ∧ ∃ p, route 1 p ∧ route 2 p ∧ p ≠ Catalog.«seir-mount» := by
  exact ⟨⟨_,_,a,c,by decide⟩,_,n,d,by decide⟩

/-! Num.21.4 | hor-mount red-sea edom | Which land is skirted on the road from Hor?
The mountain gives the departure point and the Red Sea gives the direction. The passage describes going around Edom. None of these three roles requires an arrival at the sea. -/
theorem hor : [Catalog.«hor-mount».slug,Catalog.«red-sea».slug,Catalog.edom.slug].eraseDups.length = 3 := by
  decide

/-! Num.21.14 | arnon suphah waheb red-sea | Does one English sea name settle the other place readings?
The Douay comparison names the Red Sea and Arnon. The concordance also records Waheb and Suphah here. Keeping all four keys distinct allows the reader to find the variant without appending two stops to the English journey. -/
theorem wars : [Catalog.arnon.slug,Catalog.«red-sea».slug,Catalog.waheb.slug,Catalog.suphah.slug].eraseDups.length = 4 := by
  decide

/-! Num.33.9 Num.33.10 Num.33.11 | marah elim red-sea sin | What lies between the springs of Elim and the desert of Sin?
The itinerary moves from Mara to Elim, then to the Red Sea and the desert of Sin. Removing the endpoints leaves Elim and the sea in that order. -/
theorem stages : ([Catalog.marah,Catalog.elim,Catalog.«red-sea»,Catalog.sin].drop 1).take 2 = [Catalog.elim,Catalog.«red-sea»] := by
  decide

/-! Deu.1.1 | moses israel jordan arabah suph red-sea paran tophel laban-h3837b hazeroth dizahab | Which names belong to the setting of the address rather than a series of camps?
Moses speaks to Israel beyond the Jordan. The concordance supplies Arabah for the plain, Suph alongside the Douay Red Sea and Dizahab where the English speaks of gold. The four names after the sea identify landmarks without fixing an order of travel. -/
theorem address (speaks : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (speech : speaks Catalog.moses Catalog.israel Catalog.jordan) : (∃ p, speaks p Catalog.israel Catalog.jordan) ∧ [Catalog.paran.slug,Catalog.tophel.slug,Catalog.«laban-h3837b».slug,Catalog.hazeroth.slug].eraseDups.length = 4 ∧ [Catalog.arabah.slug,Catalog.suph.slug,Catalog.«red-sea».slug,Catalog.dizahab.slug].eraseDups.length = 4 := by
  exact ⟨⟨_,speech⟩,by decide,by decide⟩

/-! Deu.11.4 Jos.24.6 Neh.9.9 Neh.9.10 Act.7.36 | egypt red-sea pharaoh moses | Which two places recur in the recollections of deliverance?
The pursuit, the cry and the signs are told from different perspectives. Egypt and the Red Sea recur in the accounts, with Pharao in the confession and Moses as the leader in Stephen’s speech. -/
theorem retelling (pursues leads : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (army : pursues Catalog.pharaoh Catalog.egypt Catalog.«red-sea»)
    (signs : leads Catalog.moses Catalog.egypt Catalog.«red-sea») : ∃ a b, pursues Catalog.pharaoh a b ∧ leads Catalog.moses a b ∧ a ≠ b := by
  exact ⟨_,_,army,signs,by decide⟩

/-! Jos.2.10 | red-sea egypt jordan sihon og amorites | Does Rahab put both victories at the sea?
She recalls departure from Egypt through the Red Sea and separately places the two Amorite kings beyond the Jordan. The paired kings and the two bodies of water are distinct entries. -/
theorem report (king : Talmud.Person → String → Prop)
    (first : king Catalog.sihon Catalog.amorites.slug)
    (second : king Catalog.og Catalog.amorites.slug) : (∃ a b, king a Catalog.amorites.slug ∧ king b Catalog.amorites.slug ∧ a ≠ b) ∧ [Catalog.egypt,Catalog.«red-sea»,Catalog.jordan].eraseDups.length = 3 := by
  exact ⟨⟨_,_,first,second,by decide⟩,by decide⟩

/-! Jos.4.23 Jos.4.24 | jordan red-sea | Which crossing supplies the precedent for the Jordan?
The earlier drying of the Red Sea is recalled to explain the Jordan crossing. Being strictly earlier rules out treating the two as a single event on the same day. -/
theorem precedent (day : Catalog.Entry → Nat)
    (before : day Catalog.«red-sea» < day Catalog.jordan) : day Catalog.jordan ≠ day Catalog.«red-sea» := by
  omega

/-! Jdg.11.16 Jdt.5.14 | israel egypt red-sea kadesh sinai | Do the accounts continue to the same named place after the sea?
Judges traces Israel from Egypt by the Red Sea to Cades. Judith describes a stay in the wilderness of mount Sina. The two accounts select different later landmarks without asserting that either was the first stop. -/
theorem later (route : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (judges : route Catalog.israel Catalog.egypt Catalog.«red-sea» Catalog.kadesh) : ∃ p, route Catalog.israel Catalog.egypt Catalog.«red-sea» p ∧ p ≠ Catalog.sinai := by
  exact ⟨_,judges,by decide⟩

/-! Psa.105.7 Psa.105.9 Psa.105.22 Psa.135.13 Psa.135.14 Psa.135.15 1Ma.4.9 | red-sea egypt pharaoh | What common site links failure to remember and the later call to remember?
The first psalm recalls forgetfulness after the wonders in Egypt and the drying of the sea. The second names the overthrow of Pharao there. The appeal in Machabees asks the hearers to remember that rescue. -/
theorem memory (forgot remember : Catalog.Entry → Prop)
    (pursuit : Talmud.Person → Catalog.Entry → Prop)
    (past : forgot Catalog.«red-sea»)
    (call : remember Catalog.«red-sea»)
    (army : pursuit Catalog.pharaoh Catalog.«red-sea») : ∃ site, forgot site ∧ remember site ∧ pursuit Catalog.pharaoh site ∧ site ≠ Catalog.egypt := by
  exact ⟨_,past,call,army,by decide⟩

/-! Jer.49.21 | red-sea edom | Does hearing a cry at the sea place the fall itself there?
In the oracle against Edom the cry reaches the Red Sea. A hearing relation can connect a source with a different destination, so the hearing does not identify the two. -/
theorem cry (heard : String → String → Prop)
    (sound : heard Catalog.edom.slug Catalog.«red-sea».slug) : ¬(∀ a b, heard a b → a = b) := by
  exact fun rule => (by decide : Catalog.edom.slug ≠ Catalog.«red-sea».slug) (rule _ _ sound)

/-! 1Co.10.1 1Co.10.2 Heb.11.29 | moses red-sea egypt | Does Paul’s word all include the pursuing Egyptians?
Paul speaks of the fathers passing and being baptized in Moses. Hebrews names the Red Sea and gives the Egyptians a different outcome. If everyone in the first group passed safely, the unsuccessful pursuers lie outside it. -/
theorem scope (company : Talmud.Person → Catalog.Entry → Prop)
    (safe : Catalog.Entry → Catalog.Entry → Prop)
    (all : ∀ p, company Catalog.moses p → safe p Catalog.«red-sea»)
    (loss : ¬safe Catalog.egypt Catalog.«red-sea») : ¬company Catalog.moses Catalog.egypt := by
  exact fun h => loss (all _ h)

/-! 2Ch.8.17 | solomon ezion-geber elath red-sea edom | How many ports does the coastal visit name?
Solomon visits Asiongaber and Ailath in Edom on the Red Sea. The land and sea describe the setting of both places. The count of destinations includes just the two ports. -/
theorem ports (visit : Talmud.Person → Catalog.Entry → Prop)
    (a : visit Catalog.solomon Catalog.«ezion-geber»)
    (b : visit Catalog.solomon Catalog.elath) : (∃ x y, visit Catalog.solomon x ∧ visit Catalog.solomon y ∧ x ≠ y) ∧ Catalog.«red-sea».slug ∉ [Catalog.«ezion-geber».slug,Catalog.elath.slug,Catalog.edom.slug] := by
  exact ⟨⟨_,_,a,b,by decide⟩,by decide⟩

/-! Wis.10.18 Wis.19.7 | red-sea | Which sea receives both the guide and path descriptions?
Wisdom first leads the people through a great water. The later description tells of dry ground and an unhindered way. Both accounts place the passage at the Red Sea. -/
theorem path (led dry : Catalog.Entry → Prop)
    (guide : led Catalog.«red-sea»)
    (ground : dry Catalog.«red-sea») : ∃ sea, led sea ∧ dry sea := by
  exact ⟨_,guide,ground⟩

end Bible.SeaCrossings

import Bible.Catalog

namespace Bible.NumbersInheritance

/-! Num.19.1 Num.19.2 Num.19.3 Num.19.4 Num.19.5 Num.19.6 Num.19.7 Num.19.8 Num.19.9 Num.19.10 | moses aaron israel eleazar | Who is unclean through the red cow?
Moses and Aaron receive the instruction for Israel. Eleazar carries out the priestly part. Distinguish the three offices whose holders have to wash and remain unclean until evening from the seven applications of blood. -/
theorem threeUnclean (charge : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person)
    (priest : charge Catalog.moses Catalog.aaron Catalog.israel = Catalog.eleazar)
    (actions : Talmud.Person → Nat)
    (sprinkles : actions Catalog.eleazar = 7)
    (untilEvening : List String)
    (steps : untilEvening = ["priest","burner","gatherer"]) :
    actions (charge Catalog.moses Catalog.aaron Catalog.israel) = 7 ∧ untilEvening.Nodup ∧ untilEvening.length = 3 := by
  rw [priest,sprinkles,steps]
  decide

/-! Num.19.11 Num.19.12 Num.19.13 Num.19.14 Num.19.15 Num.19.16 Num.19.17 Num.19.18 Num.19.19 | israel | On which days is the unclean sprinkled?
An Israelite who touched a corpse needs both sprinklings. Track the third and seventh days of the period and check that postponing the first to the last day would leave one required day uncovered. -/
theorem sprinklings (days : Talmud.Person → List Nat)
    (law : days Catalog.israel = [3,7]) :
    (days Catalog.israel).all (· ≤ 7) = true ∧ (days Catalog.israel).getLast? = some 7 ∧
  ¬ (∀ d ∈ days Catalog.israel, d ∈ [7]) := by
  rw [law]
  decide

/-! Num.20.14 Num.20.15 Num.20.16 Num.20.17 Num.20.18 Num.20.19 Num.20.20 Num.20.21 | moses kadesh edom egypt israel king-s-highway | What does Israel do when Edom refuses?
Moses sends from Cades and recalls Israel’s time in Egypt. The request concerns passage along the highway. When Edom refuses, the promise to pay for water leaves the travelers with the detour. -/
theorem goAround (message : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry)
    (fromKadesh : message Catalog.moses Catalog.kadesh Catalog.edom = Catalog.egypt)
    (consent pass : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (around : Talmud.Person → Catalog.Entry → Prop)
    (needs : pass Catalog.edom Catalog.israel Catalog.«king-s-highway» → consent Catalog.edom Catalog.israel Catalog.«king-s-highway»)
    (refusal : ¬ consent Catalog.edom Catalog.israel Catalog.«king-s-highway»)
    (choice : pass Catalog.edom Catalog.israel Catalog.«king-s-highway» ∨ around Catalog.israel Catalog.edom) :
    message Catalog.moses Catalog.kadesh Catalog.edom ≠ Catalog.kadesh ∧ around Catalog.israel Catalog.edom := by
  rw [fromKadesh]
  exact ⟨by decide, choice.resolve_left (fun h => refusal (needs h))⟩

/-! Num.20.22 Num.20.23 Num.20.24 Num.20.25 Num.20.26 Num.20.27 Num.20.28 Num.20.29 Num.20.30 | israel kadesh hor-mount edom aaron meribah moses eleazar | Who wears the high priest’s vesture after mount Hor?
Israel travels from Cades to mount Hor on the border of Edom. The sentence recalls the waters of contradiction. Moses transfers the vestments to Eleazar before returning with him, and Israel mourns Aaron thirty days. -/
theorem vesture (route : Talmud.Person → List Catalog.Entry)
    (way : route Catalog.israel = [Catalog.kadesh,Catalog.«hor-mount»])
    (border : Catalog.Entry → Catalog.Entry)
    (there : border Catalog.«hor-mount» = Catalog.edom)
    (cause : Talmud.Person → Catalog.Entry)
    (waters : cause Catalog.aaron = Catalog.meribah)
    (clothe : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (handover : clothe Catalog.moses Catalog.«hor-mount» = [Catalog.aaron,Catalog.eleazar])
    (mourn : Talmud.Person → Talmud.Person → Nat)
    (days : mourn Catalog.israel Catalog.aaron = 30) :
    ((route Catalog.israel).map border).getLast? = some Catalog.edom ∧ cause Catalog.aaron ≠ Catalog.«hor-mount» ∧
  (clothe Catalog.moses Catalog.«hor-mount»).getLast? = some Catalog.eleazar ∧
  (clothe Catalog.moses Catalog.«hor-mount»).Nodup ∧ mourn Catalog.israel Catalog.aaron = 30 := by
  rw [way,waters,handover,days]
  change some (border Catalog.«hor-mount») = some Catalog.edom ∧ _
  rw [there]
  decide

/-! Num.21.1 Num.21.2 Num.21.3 | israel atharim arad negeb canaan hormah | Was the vow of Horma kept?
After the attack from Arad in the south on the way of the spies Israel makes a conditional vow. Apply the condition to the stated deliverance and the naming of Horma. -/
theorem vowKept (encounter : Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (attack : encounter Catalog.israel Catalog.atharim = (Catalog.arad,Catalog.negeb))
    (delivered destroyed : Talmud.Person → Catalog.Entry → Prop)
    (vow : delivered Catalog.israel Catalog.canaan → destroyed Catalog.israel Catalog.canaan)
    (d : delivered Catalog.israel Catalog.canaan)
    (name : Talmud.Person → Catalog.Entry)
    (report : destroyed Catalog.israel Catalog.canaan → name Catalog.israel = Catalog.hormah) :
    (encounter Catalog.israel Catalog.atharim).1 ≠ name Catalog.israel ∧ destroyed Catalog.israel Catalog.canaan := by
  rw [attack,report (vow d)]
  exact ⟨by decide,vow d⟩

/-! Num.21.4 Num.21.5 Num.21.6 Num.21.7 Num.21.8 Num.21.9 | israel moses egypt | How does the plague of serpents end?
The complaint recalls the departure from Egypt. Israel confesses and asks Moses to intercede. The promise attached to the sign applies to one who has been bitten and looks. -/
theorem serpents (complaint : Talmud.Person → Talmud.Person → Catalog.Entry)
    (fromLand : complaint Catalog.israel Catalog.moses = Catalog.egypt)
    (confess pray : Talmud.Person → Prop)
    (c : confess Catalog.israel)
    (asks : confess Catalog.israel → pray Catalog.moses)
    (bitten looks heals : Talmud.Person → Prop)
    (sign : ∀ p, pray Catalog.moses → bitten p → looks p → heals p) :
    complaint Catalog.israel Catalog.moses = Catalog.egypt ∧ ∀ p, bitten p ∧ looks p → heals p := by
  exact ⟨fromLand,fun p h => sign p (asks c) h.1 h.2⟩

-- Stations of Numbers 21:10–20 in order.
def stations : List String := ["Oboth", "Jeabarim", "Mathana", "Nahaliel", "Bamoth", "Phasga"]

/-! Num.21.10 Num.21.11 Num.21.12 Num.21.13 Num.21.14 Num.21.15 Num.21.16 Num.21.17 Num.21.18 Num.21.19 Num.21.20 | israel oboth iye-abarim zered arnon beer mattanah nahaliel bamoth pisgah moab amorites ar moses | Where does Nahaliel lie on the way?
From Oboth the journey runs past the torrents of Zared and Arnon. At the border of Moab and the Amorrhites the account mentions Ar. After the song of the well the sequence Mathana, Nahaliel and Bamoth leads to Phasga. Check the two neighbors of Nahaliel in both lists. -/
theorem nahaliel (route : Talmud.Person → List Catalog.Entry)
    (order : route Catalog.israel = [Catalog.oboth,Catalog.«iye-abarim»,Catalog.zered,Catalog.arnon,Catalog.beer,Catalog.mattanah,Catalog.nahaliel,Catalog.bamoth,Catalog.pisgah])
    (boundary : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (river : boundary Catalog.arnon = (Catalog.moab,Catalog.amorites))
    (town : Catalog.Entry → Catalog.Entry)
    (ar : town Catalog.ar = Catalog.moab)
    (gather : Talmud.Person → Catalog.Entry)
    (well : gather Catalog.moses = Catalog.beer) :
    (boundary Catalog.arnon).1 = town Catalog.ar ∧ (route Catalog.israel)[4]? = some (gather Catalog.moses) ∧
  ((route Catalog.israel).drop 5).take 3 = [Catalog.mattanah,Catalog.nahaliel,Catalog.bamoth] ∧
  (stations.drop 2).take 3 = ["Mathana","Nahaliel","Bamoth"] := by
  rw [order,river,ar,well]
  decide

/-! Num.21.25 Num.21.26 Num.21.27 Num.21.28 Num.21.29 Num.21.30 Num.21.31 Num.21.32 | heshbon moab sihon israel amorites arnon ar bamoth-baal dibon nophah medeba moses jazer | Whose was Hesebon when Israel took it?
The proverb remembers an earlier change of possession. Sehon, king of the Amorrhites, took the region from Moab before Israel took Hesebon. The poem names Ar and the heights of Arnon and traces the loss as far as Nophe and Medaba. Moses then sends scouts to Jazer. -/
theorem heshbon (rule : Catalog.Entry → List (Sum Talmud.Person Catalog.Entry))
    (chain : rule Catalog.heshbon = [.inr Catalog.moab,.inl Catalog.sihon,.inl Catalog.israel])
    (king : Catalog.Entry → Talmud.Person)
    (ruler : king Catalog.amorites = Catalog.sihon)
    (song : Catalog.Entry → List Catalog.Entry)
    (named : song Catalog.arnon = [Catalog.heshbon,Catalog.ar,Catalog.«bamoth-baal»,Catalog.dibon,Catalog.nophah,Catalog.medeba])
    (scout : Talmud.Person → Catalog.Entry)
    (after : scout Catalog.moses = Catalog.jazer) :
    (rule Catalog.heshbon)[1]? = some (.inl (king Catalog.amorites)) ∧ (rule Catalog.heshbon).Nodup ∧
  (rule Catalog.heshbon).getLast? = some (.inl Catalog.israel) ∧
  ((song Catalog.arnon).drop 3) = [Catalog.dibon,Catalog.nophah,Catalog.medeba] ∧ scout Catalog.moses ∉ song Catalog.arnon := by
  rw [chain,ruler,named,after]
  decide

/-! Num.21.33 Num.21.34 Num.21.35 | sihon amorites og bashan heshbon edrei moses | Why need Moses not fear Og?
Og comes to battle at Edrai. The assurance to Moses refers back to the defeat of Sehon of Hesebon. Use the comparison to transfer the stated result of the earlier battle to the new king. -/
theorem og (king home : Talmud.Person → Catalog.Entry)
    (people : king Catalog.sihon = Catalog.amorites)
    (land : king Catalog.og = Catalog.bashan)
    (city : home Catalog.sihon = Catalog.heshbon)
    (fight : Talmud.Person → Catalog.Entry)
    (met : fight Catalog.og = Catalog.edrei)
    (wins : Talmud.Person → Talmud.Person → Prop)
    (earlier : wins Catalog.moses Catalog.sihon)
    (likeBefore : wins Catalog.moses Catalog.sihon → wins Catalog.moses Catalog.og) :
    king Catalog.sihon ≠ king Catalog.og ∧ home Catalog.sihon ≠ fight Catalog.og ∧ wins Catalog.moses Catalog.og := by
  rw [people,land,city,met]
  exact ⟨by decide,by decide,likeBefore earlier⟩

/-! Num.22.2 Num.22.3 Num.22.4 Num.22.5 Num.22.6 Num.22.7 Num.22.8 Num.22.9 Num.22.10 Num.22.11 Num.22.12 | moab amorites israel balak zippor balaam beor midian pethor amaw euphrates egypt | What does Balac fear?
Balac son of Sephor tells the elders of Madian that Israel threatens Moab. The comparison of strengths is a premise of this argument. The messengers seek Balaam son of Beor near the river. Pethor and the land of his people have distinct directory entries. -/
theorem balakFears (strength : Sum Talmud.Person Catalog.Entry → Nat)
    (first : strength (.inr Catalog.moab) < strength (.inr Catalog.amorites))
    (second : strength (.inr Catalog.amorites) < strength (.inl Catalog.israel))
    (father : Talmud.Person → Talmud.Person)
    (p : father Catalog.balak = Catalog.zippor)
    (q : father Catalog.balaam = Catalog.beor)
    (embassy : Catalog.Entry → Catalog.Entry → Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (sent : embassy Catalog.moab Catalog.midian Catalog.balak Catalog.balaam = (Catalog.pethor,Catalog.amaw,Catalog.euphrates))
    (origin : Talmud.Person → Catalog.Entry)
    (came : origin Catalog.israel = Catalog.egypt) :
    strength (.inr Catalog.moab) < strength (.inl Catalog.israel) ∧ father Catalog.balak ≠ father Catalog.balaam ∧
  (embassy Catalog.moab Catalog.midian Catalog.balak Catalog.balaam).2.2 ≠ origin Catalog.israel := by
  rw [p,q,sent,came]
  exact ⟨by omega,by decide⟩

/-! Num.22.13 Num.22.14 Num.22.15 Num.22.16 Num.22.17 Num.22.18 Num.22.19 Num.22.20 Num.22.21 Num.22.34 Num.22.35 Num.22.36 Num.22.37 Num.22.38 Num.22.39 | balak zippor balaam arnon kiriath-huzoth moab | Can a reward change Balaam’s word?
Balac sends a more distinguished embassy and offers honor. When they meet at the border of Moab, Balaam limits his speech to what he is given to say. Compare two rewards under that limit. -/
theorem fixedWord (Reward Word : Type)
    (father : Talmud.Person → Talmud.Person)
    (p : father Catalog.balak = Catalog.zippor)
    (journey : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (way : journey Catalog.balak Catalog.balaam = [Catalog.arnon,Catalog.«kiriath-huzoth»])
    (land : Catalog.Entry → Catalog.Entry)
    (edge : land Catalog.«kiriath-huzoth» = Catalog.moab)
    (say : Talmud.Person → Talmud.Person → Reward → Word)
    (word : Word)
    (fixed : ∀ r, say Catalog.balaam Catalog.balak r = word)
    (r₁ r₂ : Reward) :
    father Catalog.balak ≠ Catalog.balaam ∧ ((journey Catalog.balak Catalog.balaam).map land).getLast? = some Catalog.moab ∧
  say Catalog.balaam Catalog.balak r₁ = say Catalog.balaam Catalog.balak r₂ := by
  rw [p,way,fixed r₁,fixed r₂]
  exact ⟨by decide,congrArg some edge,rfl⟩

-- Ways left to turn aside at each place the angel stood.
def ways : List Nat := [2, 1, 0]

/-! Num.22.22 Num.22.23 Num.22.24 Num.22.25 Num.22.26 Num.22.27 Num.22.28 Num.22.29 Num.22.30 Num.22.31 | balaam | Why does the ass fall at the third place?
First the ass can turn into the field. Then, between the walls of the vineyards, she can only press against the wall. At the third place there is no way to turn to the right or to the left, so she falls under him. The ways left shrink at each place, and none is left the third time. -/
theorem threeStrikes (options : Talmud.Person → List Nat)
    (path : options Catalog.balaam = ways) :
    (options Catalog.balaam).length = 3 ∧ (options Catalog.balaam).getLast? = some 0 ∧
  (options Catalog.balaam).zip (options Catalog.balaam).tail = [(2,1),(1,0)] := by
  rw [path]
  decide

/-! Num.22.40 Num.22.41 Num.23.1 Num.23.2 Num.23.3 Num.23.4 Num.23.5 Num.23.6 Num.23.14 Num.23.15 Num.23.16 Num.23.17 Num.23.28 Num.23.29 Num.23.30 | balak balaam bamoth-baal pisgah peor zophim moab | How many animals are laid on the altars?
Balac and Balaam prepare seven altars on each of three occasions. On the second occasion the field of Sophim is on Phasga, so its two place names describe one stop. Count a calf and a ram per altar. -/
theorem altars (sites : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (whereAt : sites Catalog.balak Catalog.balaam = [Catalog.«bamoth-baal»,Catalog.pisgah,Catalog.peor])
    (summit : Catalog.Entry → Catalog.Entry)
    (field : summit Catalog.zophim = Catalog.pisgah)
    (princes : Catalog.Entry → Talmud.Person)
    (moab : princes Catalog.moab = Catalog.balak) :
    (sites (princes Catalog.moab) Catalog.balaam)[1]? = some (summit Catalog.zophim) ∧
  ((sites Catalog.balak Catalog.balaam).map (fun _ => 7 * (1 + 1))).sum = 42 := by
  rw [moab,field,whereAt]
  decide

/-! Num.23.7 Num.23.8 Num.23.9 Num.23.10 Num.23.11 Num.23.12 | moab balak balaam syria israel | Why does Balaam bless instead of cursing?
Balac king of Moab brings Balaam from Aram to curse Israel. The command to bless and the restriction on what Balaam may say rule out compliance with the request. -/
theorem blesses (king : Catalog.Entry → Talmud.Person)
    (k : king Catalog.moab = Catalog.balak)
    (fromLand : Talmud.Person → Catalog.Entry)
    (origin : fromLand Catalog.balaam = Catalog.syria)
    (request commanded spoken : Talmud.Person → Talmud.Person → String)
    (wants : request Catalog.balak Catalog.israel = "curse")
    (follows : spoken Catalog.balaam Catalog.israel = commanded Catalog.balaam Catalog.israel)
    (word : commanded Catalog.balaam Catalog.israel = "bless") :
    fromLand Catalog.balaam ≠ Catalog.moab ∧ spoken Catalog.balaam Catalog.israel ≠ request (king Catalog.moab) Catalog.israel := by
  rw [origin,k,wants,follows,word]
  decide

/-! Num.23.18 Num.23.19 Num.23.20 Num.23.21 Num.23.22 Num.23.23 | balak zippor israel egypt | Will God do what he has said?
The second oracle addresses Balac son of Sephor and recalls Israel’s deliverance from Egypt. Apply the general assertion that the divine promise is kept to this particular blessing. -/
theorem notAMan (father : Talmud.Person → Talmud.Person)
    (p : father Catalog.balak = Catalog.zippor)
    (ledOut : Talmud.Person → Catalog.Entry → Prop)
    (past : ledOut Catalog.israel Catalog.egypt)
    (said done : Talmud.Person → Prop)
    (truthful : ∀ w, said w → done w)
    (blessing : said Catalog.israel) :
    father Catalog.balak = Catalog.zippor ∧ ledOut Catalog.israel Catalog.egypt ∧ done Catalog.israel := by
  exact ⟨p,past,truthful _ blessing⟩

/-! Num.23.25 Num.23.26 Num.23.27 Num.23.28 Num.22.41 Num.23.13 Num.23.14 | balak balaam israel bamoth-baal pisgah peor zophim | How many places does Balac try?
After the high places of Baal and the top of Phasga, Balac says, “Neither curse, nor bless him.” Then he brings Balaam to the top of Phogor. That is three places, all different. -/
theorem threePlaces (lookouts : Talmud.Person → Talmud.Person → Talmud.Person → List Catalog.Entry)
    (route : lookouts Catalog.balak Catalog.balaam Catalog.israel = [Catalog.«bamoth-baal»,Catalog.pisgah,Catalog.peor])
    (height : Catalog.Entry → Catalog.Entry)
    (field : height Catalog.zophim = Catalog.pisgah) :
    (lookouts Catalog.balak Catalog.balaam Catalog.israel).Nodup ∧ (lookouts Catalog.balak Catalog.balaam Catalog.israel).length = 3 ∧
  (lookouts Catalog.balak Catalog.balaam Catalog.israel)[1]? = some (height Catalog.zophim) := by
  rw [route,field]
  decide

/-! Num.24.1 Num.24.2 Num.24.3 Num.24.4 Num.24.5 Num.24.7 Num.24.8 Num.24.15 Num.24.16 | balaam beor israel balak agag-h0090g egypt | Why does Balaam no longer seek divination?
Balaam son of Beor sees Israel encamped. With blessing settled, a search premised on further uncertainty is excluded. The oracle mentions Egypt and Agag before Balac objects. -/
theorem noDivination (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.balaam = Catalog.beor)
    (settled seek : Talmud.Person → Talmud.Person → Prop)
    (purpose : seek Catalog.balaam Catalog.israel → ¬ settled Catalog.balaam Catalog.israel)
    (s : settled Catalog.balaam Catalog.israel)
    (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (words : hears Catalog.balak Catalog.«agag-h0090g» Catalog.egypt) :
    father Catalog.balaam = Catalog.beor ∧ ¬ seek Catalog.balaam Catalog.israel ∧ hears Catalog.balak Catalog.«agag-h0090g» Catalog.egypt := by
  exact ⟨son,fun h => purpose h s,words⟩

/-! Num.24.17 Num.24.18 Num.24.19 Num.24.20 Num.24.21 Num.24.22 | israel moab seth edom seir amalek kenite assyria | Is the star near?
The star is seen at a distance in time. The sayings about Moab, the sons of Seth, Edom and Seir precede those concerning Amalec and the Cinite. The final question names Assur as captor. Keep the peoples and places distinct from the time of rising. -/
theorem notNow (now : Nat)
    (rising : Talmud.Person → Nat)
    (later : now < rising Catalog.israel)
    (subjects : List (Sum Talmud.Person Catalog.Entry))
    (order : subjects = [.inr Catalog.moab,.inl Catalog.seth,.inr Catalog.edom,.inr Catalog.seir,.inr Catalog.amalek,.inr Catalog.kenite])
    (captor : Catalog.Entry → Catalog.Entry)
    (endOfOracle : captor Catalog.kenite = Catalog.assyria) :
    rising Catalog.israel ≠ now ∧ subjects.getLast? = some (.inr Catalog.kenite) ∧
  .inr (captor Catalog.kenite) ∉ subjects := by
  rw [order,endOfOracle]
  exact ⟨by omega,by decide⟩

/-! Num.24.10 Num.24.11 Num.24.12 Num.24.13 Num.24.14 Num.24.25 | balaam balak israel beor | How many times did Balaam bless?
Balac complains that the three requests to curse Israel have each resulted in a blessing. Count only those three replies. A further oracle precedes the departure of the two men. -/
theorem threeBlessings (answers : Talmud.Person → Talmud.Person → Talmud.Person → List String)
    (three : answers Catalog.balaam Catalog.balak Catalog.israel = List.replicate 3 "bless")
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.balaam = Catalog.beor)
    (goHome : List Talmud.Person)
    (last : goHome = [Catalog.balaam,Catalog.balak]) :
    (answers Catalog.balaam Catalog.balak Catalog.israel).count "curse" = 0 ∧
  (answers Catalog.balaam Catalog.balak Catalog.israel).length = 3 ∧ father Catalog.balaam ∉ goHome := by
  rw [three,son,last]
  decide

/-! Num.25.3 Num.25.4 Num.25.5 Num.25.6 Num.25.7 Num.25.8 Num.25.10 Num.25.11 Num.25.12 Num.25.13 Num.25.15 Num.25.16 Num.25.17 Num.25.18 | phinehas eleazar aaron moses israel | To whom is the covenant of peace given?
Moses receives the word concerning Phinees. The line descends from Aaron through Eleazar. Apply the promise to Phinees and to every descendant specified by the promise, keeping the genealogy distinct from the account of Zambri and Cozbi. -/
theorem covenantOfPeace (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.phinehas = Catalog.eleazar)
    (grandson : father Catalog.eleazar = Catalog.aaron)
    (message : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (toMoses : message Catalog.moses Catalog.israel Catalog.phinehas)
    (seed covenant : Talmud.Person → Talmud.Person → Prop)
    (given : ∀ p, p = Catalog.phinehas ∨ seed p Catalog.phinehas → covenant Catalog.phinehas p) :
    father (father Catalog.phinehas) = Catalog.aaron ∧ message Catalog.moses Catalog.israel Catalog.phinehas ∧
  covenant Catalog.phinehas Catalog.phinehas ∧ ∀ p, seed p Catalog.phinehas → covenant Catalog.phinehas p := by
  exact ⟨by rw [son,grandson],toMoses,given _ (.inl rfl),fun p h => given p (.inr h)⟩

-- The order of heirs in Numbers 27:8–11.
def heirs : List String := ["son", "daughter", "brothers", "father's brothers", "next of kin"]

-- The first heir present.
def heir (present : String → Bool) : Option String := heirs.find? present

/-! Num.27.1 Num.27.2 Num.27.3 Num.27.4 Num.27.5 Num.27.6 Num.27.7 Num.27.8 Num.27.9 Num.27.10 Num.27.11 | zelophehad mahlah noah-h5270 hoglah milcah-h4435h tirzah-h8656g hepher gilead-h1568h machir manasseh joseph korah israel moses eleazar | Who inherits from a man with daughters and no son?
The five daughters of Salphaad present their case to Moses and Eleazar. They distinguish their father from Core’s company. Verify the link through Hepher, Galaad and Machir to Manasses and Joseph. The stated priority places a daughter before the brothers when no son survives. -/
theorem daughtersInherit (daughters : Talmud.Person → List Talmud.Person)
    (five : daughters Catalog.zelophehad = [Catalog.mahlah,Catalog.«noah-h5270»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«tirzah-h8656g»])
    (line : Talmud.Person → List Talmud.Person)
    (family : line Catalog.zelophehad = [Catalog.hepher,Catalog.«gilead-h1568h»,Catalog.machir,Catalog.manasseh,Catalog.joseph])
    (company : Talmud.Person → List Talmud.Person)
    (apart : Catalog.zelophehad ∉ company Catalog.korah)
    (judges : Talmud.Person → List Talmud.Person)
    (heard : judges Catalog.israel = [Catalog.moses,Catalog.eleazar]) :
    (daughters Catalog.zelophehad).length = 5 ∧ (daughters Catalog.zelophehad).Nodup ∧
  (line Catalog.zelophehad).getLast? = some Catalog.joseph ∧ Catalog.zelophehad ∉ company Catalog.korah ∧
  (judges Catalog.israel).Nodup ∧ heir (fun h => h == "daughter" || h == "brothers") = some "daughter" := by
  rw [five,family,heard]
  exact ⟨rfl,by decide,by decide,apart,by decide⟩

/-! Num.27.15 Num.27.16 Num.27.17 Num.27.18 Num.27.19 Num.27.20 Num.27.21 Num.27.22 Num.27.23 | joshua nun moses eleazar israel | Why does Moses ask for a successor?
Moses asks that Israel have a shepherd. Josue son of Nun is set before Eleazar. If the commissioning supplies the requested leadership, the people cannot be left without a leader. -/
theorem shepherd (father : Talmud.Person → Talmud.Person)
    (p : father Catalog.joshua = Catalog.nun)
    (setBefore : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (act : setBefore Catalog.moses Catalog.joshua Catalog.eleazar)
    (leads : Talmud.Person → Talmud.Person → Prop)
    (commission : ∀ man, setBefore Catalog.moses man Catalog.eleazar → leads man Catalog.israel) :
    ∃ man, father man = Catalog.nun ∧ leads man Catalog.israel := by
  exact ⟨Catalog.joshua,p,commission _ act⟩

-- Whether a vow stands, by whether it was heard and whether it was annulled on that day.
def stands (heard annulledThatDay : Bool) : Bool := !(heard && annulledThatDay)

/-! Num.30.1 Num.30.5 Num.30.6 Num.30.8 Num.30.11 Num.30.12 Num.30.13 Num.30.16 | moses | When does a woman’s vow stand?
If her father or husband hears and holds his peace, she is bound. If he gainsays it as soon as he hears, the vow is void and the Lord is merciful to her. If he gainsays it later, he bears her iniquity. The vow is void only if he annuls it on the day he hears. -/
theorem vowStands (heard annulled : Bool) : stands heard annulled = false ↔ heard = true ∧ annulled = true := by
  cases heard <;> cases annulled <;> decide

/-! Num.32.1 Num.32.2 Num.32.3 Num.32.4 Num.32.5 Num.32.6 Num.32.7 Num.32.8 Num.32.10 Num.32.11 Num.32.12 Num.32.13 Num.32.14 Num.32.15 Num.32.16 Num.32.17 Num.32.18 Num.32.19 Num.32.20 Num.32.21 Num.32.22 Num.32.23 Num.32.24 Num.32.25 Num.32.26 Num.32.27 Num.32.28 Num.32.29 Num.32.30 Num.32.31 Num.32.32 | gad reuben moses eleazar joshua nun israel jordan gilead canaan | On what condition do Gad and Ruben receive Galaad?
Moses requires the men of Gad and Ruben to cross the Jordan armed with Israel. He tells Eleazar and Josue what to do in either case. The promised share in Galaad depends on fighting, while failure to cross leaves a share among their brethren in Chanaan. -/
theorem condition (tribes : List Talmud.Person)
    (applicants : tribes = [Catalog.gad,Catalog.reuben])
    (witnesses : Talmud.Person → List Talmud.Person)
    (told : witnesses Catalog.moses = [Catalog.eleazar,Catalog.joshua])
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (armed : List Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (share : List Talmud.Person → Catalog.Entry)
    (east : armed tribes Catalog.israel Catalog.jordan → share tribes = Catalog.gilead)
    (west : ¬ armed tribes Catalog.israel Catalog.jordan → share tribes = Catalog.canaan) :
    tribes.Nodup ∧ ((witnesses Catalog.moses).map father).getLast? = some Catalog.nun ∧
  (share tribes = Catalog.gilead ↔ armed tribes Catalog.israel Catalog.jordan) := by
  refine ⟨by rw [applicants]; decide, ?_, ?_, east⟩
  · rw [told]
    exact congrArg some son
  · intro h
    apply Classical.byContradiction
    intro no
    exact (by decide : Catalog.gilead ≠ Catalog.canaan) (h.symm.trans (west no))

-- The cities built by Gad and by Ruben in Numbers 32:34–38.
def gadCities : List String := ["Dibon", "Ataroth", "Aroer", "Etroth", "Sophan", "Jazer", "Jegbaa", "Bethnemra", "Betharan"]
def rubenCities : List String := ["Hesebon", "Eleale", "Cariathaim", "Nabo", "Baalmeon", "Sabama"]

/-! Num.32.33 Num.32.34 Num.32.35 Num.32.36 Num.32.37 Num.32.38 Num.32.39 Num.32.40 Num.32.41 Num.32.42 | gad dibon ataroth-h5852g aroer-h6177g atroth-shophan jazer jogbehah beth-nimrah beth-haram reuben heshbon elealeh kiriathaim nebo baal-meon sibmah tribe-gad | How many cities do Gad and Ruben build?
Douay lists nine towns for Gad and six for Ruben. Counting Etroth and Sophan together under the compound place key Atroth-shophan yields eight entries for Gad. Check that the two lists stay disjoint even with this difference in segmentation. -/
theorem cities (towns : Talmud.Person → List Catalog.Entry)
    (gad : towns Catalog.gad = [Catalog.dibon,Catalog.«ataroth-h5852g»,Catalog.«aroer-h6177g»,Catalog.«atroth-shophan»,Catalog.jazer,Catalog.jogbehah,Catalog.«beth-nimrah»,Catalog.«beth-haram»])
    (ruben : towns Catalog.reuben = [Catalog.heshbon,Catalog.elealeh,Catalog.kiriathaim,Catalog.nebo,Catalog.«baal-meon»,Catalog.sibmah])
    (group : Talmud.Person → Catalog.Entry)
    (name : group Catalog.gad = Catalog.«tribe-gad») :
    group Catalog.gad = Catalog.«tribe-gad» ∧ gadCities.length = 9 ∧ (towns Catalog.gad).length + 1 = gadCities.length ∧
  rubenCities.length = 6 ∧ (towns Catalog.reuben).length = rubenCities.length ∧
  (towns Catalog.gad ++ towns Catalog.reuben).Nodup ∧ (gadCities ++ rubenCities).Nodup := by
  rw [gad,ruben,name]
  decide

/-! Num.33.52 Num.33.53 Num.33.54 |  | Does the lot override the size of a tribe?
The land is divided by lot, and to the more a larger part, to the fewer a lesser. If a share grows with the size of a family, a larger family never receives less. -/
theorem byNumber (share : Nat → Nat) (mono : ∀ a b, a ≤ b → share a ≤ share b) (few many : Nat)
    (h : few ≤ many) : share few ≤ share many :=
  mono few many h

/-! Num.34.1 Num.34.2 Num.34.4 Num.34.8 Num.34.9 Num.34.10 Num.34.13 Num.34.14 Num.34.15 | moses israel canaan jordan jericho reuben gad manasseh tribe-manasseh | How many tribes receive land west of the Jordan?
Moses assigns the shares in Chanaan by lot. Ruben, Gad and half of Manasses already have land across the Jordan facing Jericho. Count shares in halves. The remainder is nine whole shares and one half. -/
theorem nineAndHalf (rule : Talmud.Person → Talmud.Person → Catalog.Entry)
    (land : rule Catalog.moses Catalog.israel = Catalog.canaan)
    (east : Catalog.Entry → Catalog.Entry → List (Talmud.Person × Nat))
    (given : east Catalog.jordan Catalog.jericho = [(Catalog.reuben,2),(Catalog.gad,2),(Catalog.manasseh,1)])
    (half : Talmud.Person → Catalog.Entry)
    (who : half Catalog.manasseh = Catalog.«tribe-manasseh») :
    rule Catalog.moses Catalog.israel ≠ Catalog.jericho ∧ half Catalog.manasseh = Catalog.«tribe-manasseh» ∧
  (east Catalog.jordan Catalog.jericho).getLast? = some (Catalog.manasseh,1) ∧
  24 - ((east Catalog.jordan Catalog.jericho).map Prod.snd).sum = 2 * 9 + 1 := by
  rw [land,who,given]
  decide

-- The tribes of the princes who divide the land in Numbers 34:19–28.
def dividers : List String :=
  ["Juda", "Simeon", "Benjamin", "Dan", "Manasses", "Ephraim", "Zabulon", "Issachar", "Aser", "Nephtali"]

/-! Num.34.16 Num.34.17 Num.34.18 Num.34.19 Num.34.20 Num.34.21 Num.34.22 Num.34.23 Num.34.24 Num.34.25 Num.34.26 Num.34.27 Num.34.28 Num.34.29 | moses eleazar joshua tribe-judah caleb jephunneh tribe-simeon shemuel-h8050h ammihud-h5989h tribe-benjamin elidad chislon tribe-dan bukki-h1231g jogli tribe-manasseh hanniel-h2592g ephod tribe-ephraim kemuel-h7055h shiphtan tribe-zebulun elizaphan-h0469h parnach tribe-issachar paltiel azzan tribe-asher ahihud-h0282 shelomi tribe-naphtali pedahel ammihud-h5989i nun israel canaan | Which tribes send princes to divide the land?
Eleazar and Josue preside. Ten representatives serve, including one for Manasses with its remaining half share. Check each tribe and prince once. The two fathers called Ammiud are indexed separately. -/
theorem dividersTribes (commission : Talmud.Person → Talmud.Person → Talmud.Person → List (Catalog.Entry × Talmud.Person × Talmud.Person))
    (named : commission Catalog.moses Catalog.eleazar Catalog.joshua = [(Catalog.«tribe-judah»,Catalog.caleb,Catalog.jephunneh),
        (Catalog.«tribe-simeon»,Catalog.«shemuel-h8050h»,Catalog.«ammihud-h5989h»),
        (Catalog.«tribe-benjamin»,Catalog.elidad,Catalog.chislon),
        (Catalog.«tribe-dan»,Catalog.«bukki-h1231g»,Catalog.jogli),
        (Catalog.«tribe-manasseh»,Catalog.«hanniel-h2592g»,Catalog.ephod),
        (Catalog.«tribe-ephraim»,Catalog.«kemuel-h7055h»,Catalog.shiphtan),
        (Catalog.«tribe-zebulun»,Catalog.«elizaphan-h0469h»,Catalog.parnach),
        (Catalog.«tribe-issachar»,Catalog.paltiel,Catalog.azzan),
        (Catalog.«tribe-asher»,Catalog.«ahihud-h0282»,Catalog.shelomi),
        (Catalog.«tribe-naphtali»,Catalog.pedahel,Catalog.«ammihud-h5989i»)])
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (land : Talmud.Person → Catalog.Entry)
    (portion : land Catalog.israel = Catalog.canaan) :
    let roll := commission Catalog.moses Catalog.eleazar Catalog.joshua
  roll.length = dividers.length ∧ dividers.length = 10 ∧ dividers.Nodup ∧
  (roll.map Prod.fst).Nodup ∧ (roll.map fun d => d.2.1).Nodup ∧
  father Catalog.joshua ∉ roll.map (fun d => d.2.2) ∧ land Catalog.israel = Catalog.canaan ∧
  Catalog.«ammihud-h5989h» ≠ Catalog.«ammihud-h5989i» := by
  rw [named,son,portion]
  decide

/-! Num.35.2 Num.35.3 Num.35.4 Num.35.5 Num.35.6 Num.35.7 Num.35.8 Num.35.9 Num.35.14 | israel levi moses | How many cities do the Levites receive?
Moses instructs Israel to provide for the Levites. The six cities of refuge form part of the forty-eight, leaving forty-two others. The six are divided equally across the Jordan. -/
theorem levitesCities (cities refuge : Talmud.Person → Talmud.Person → Nat)
    (allCities : cities Catalog.israel Catalog.levi = 48)
    (parts : refuge Catalog.israel Catalog.levi = 3 + 3)
    (instruct : Talmud.Person → Talmud.Person → Prop)
    (word : instruct Catalog.moses Catalog.israel) :
    instruct Catalog.moses Catalog.israel ∧ refuge Catalog.israel Catalog.levi = 6 ∧
  cities Catalog.israel Catalog.levi - refuge Catalog.israel Catalog.levi = 42 := by
  exact ⟨word,by omega,by omega⟩

/-! Num.35.15 Num.35.16 Num.35.17 Num.35.18 Num.35.19 Num.35.20 Num.35.21 Num.35.22 Num.35.23 Num.35.24 | israel | What makes a slaying murder?
For the stated case of a lethal blow with iron, a stone or wood capable of killing, the rule classifies the killing as murder. A separate rule treats the case without enmity. The proof uses only the first condition. -/
theorem instruments (law : Talmud.Person → String → Prop)
    (weapon : String)
    (h : weapon ∈ ["iron","stone","wood"])
    (dies : Prop)
    (fatal : dies)
    (rule : ∀ w ∈ ["iron","stone","wood"], dies → law Catalog.israel w) :
    law Catalog.israel weapon := by
  exact rule _ h fatal

/-! Num.35.26 Num.35.27 Num.35.31 Num.35.32 |  | Is the avenger guilty outside the city?
If the slayer is found beyond the limits of his city of refuge and the avenger strikes him, the avenger is not guilty. No ransom is taken for a murderer. The fugitive may not return before the high priest dies. Safety belongs only within the limits. -/
theorem outsideLimits (inside safe : Prop) (only : safe → inside) (out : ¬ inside) : ¬ safe :=
  fun p => out (only p)

-- The tribe that holds an inheritance after a marriage.
def holder (wifeTribe husbandTribe : String) : String := if wifeTribe = husbandTribe then wifeTribe else husbandTribe

/-! Num.36.1 Num.36.2 Num.36.3 Num.36.4 Num.36.5 Num.36.6 Num.36.7 Num.36.8 Num.36.9 Num.36.10 Num.36.11 Num.36.12 | gilead-h1568h machir manasseh joseph zelophehad mahlah tirzah-h8656g hoglah milcah-h4435h noah-h5270 moses israel | Does the inheritance stay in Manasses?
The princes trace Galaad to Machir, Manasses and Joseph. The five daughters marry within their father’s family. The names are listed in a different order from the petition in chapter 27. With the same tribe on both sides the family’s share stays in Manasses. -/
theorem staysInTribe (line : Talmud.Person → List Talmud.Person)
    (ancestry : line Catalog.«gilead-h1568h» = [Catalog.machir,Catalog.manasseh,Catalog.joseph])
    (daughters : Talmud.Person → List Talmud.Person)
    (married : daughters Catalog.zelophehad = [Catalog.mahlah,Catalog.«tirzah-h8656g»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«noah-h5270»])
    (rule : Talmud.Person → Talmud.Person → Talmud.Person → String)
    (law : ∀ p ∈ daughters Catalog.zelophehad, rule Catalog.moses Catalog.israel p = "Manasses") :
    (line Catalog.«gilead-h1568h»).getLast? = some Catalog.joseph ∧ (daughters Catalog.zelophehad).Nodup ∧
  ∀ p ∈ daughters Catalog.zelophehad, holder "Manasses" (rule Catalog.moses Catalog.israel p) = "Manasses" := by
  refine ⟨by rw [ancestry]; rfl,by rw [married]; decide,?_⟩
  intro p h
  rw [law p h]
  rfl

end Bible.NumbersInheritance

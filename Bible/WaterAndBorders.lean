import Bible.Catalog
import VerifiedTalmud.KingsCountedFromNisanAndSihon
import VerifiedTalmud.ShittimAndTheCallToSacrifices
import VerifiedTalmud.ZimriKozbiAndJethrosDaughter
import VerifiedTalmud.RiversAndTheGreatSea
import VerifiedTalmud.AvengerBeforeTrial

namespace Bible.WaterAndBorders

open Talmud

/-! Num.20.1 Num.20.2 Num.20.3 Num.20.4 Num.20.5 Num.20.6 Num.20.7 Num.20.8 Num.20.9 Num.20.10 Num.20.11 Num.20.12 Num.20.13 Num.27.12 Num.27.13 Num.27.14 Deu.32.49 Deu.32.50 Deu.32.51 | israel kadesh miriam moses aaron egypt zin meribah abarim-mountains nebo-mount | Is the place where Moses sees the land also the place of the dispute over water?
Mary dies at Cades in the wilderness of Sin. Israel, recalling Egypt, complains to Moses and Aaron about water. The later instruction to view the land from Abarim recalls the offense at Cades. Distinguish the summit from the waters named in the explanation. -/
theorem view (abides buried : Talmud.Person → Catalog.Entry)
    (camp : abides Catalog.israel = Catalog.kadesh)
    (there : buried Catalog.miriam = abides Catalog.israel)
    (complaint : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (fromEgypt : complaint Catalog.israel Catalog.moses Catalog.aaron = Catalog.egypt)
    (district : Catalog.Entry → Catalog.Entry)
    (desert : district Catalog.kadesh = Catalog.zin)
    (waters : Catalog.Entry → Catalog.Entry)
    (quarrel : waters Catalog.kadesh = Catalog.meribah)
    (view : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (range : view Catalog.moses = (Catalog.«abarim-mountains»,Catalog.«nebo-mount»)) :
    district (buried Catalog.miriam) = Catalog.zin ∧ complaint Catalog.israel Catalog.moses Catalog.aaron ≠ abides Catalog.israel ∧
  waters (abides Catalog.israel) ≠ (view Catalog.moses).2 ∧ (view Catalog.moses).1 ≠ district Catalog.kadesh := by
  rw [there,camp,desert,fromEgypt,quarrel,range]
  decide

/-! Num.20.17 Num.20.18 Num.20.19 Num.20.20 Num.20.21 Num.21.21 Num.21.22 Num.21.23 Num.21.24 Num.21.25 | israel edom king-s-highway amorites sihon jahaz arnon jabbok ammon | Does refusal of passage along the highway always lead to a detour?
Compare the requests to Edom and to Sehon king of the Amorrhites. Both refuse. Israel turns away from Edom but meets Sehon at Jasa. The territory described after the battle stretches from Arnon to Jeboc and stops at Ammon. -/
theorem refusals (answer : Talmud.Person → Catalog.Entry → Catalog.Entry → Bool)
    (ed : answer Catalog.israel Catalog.edom Catalog.«king-s-highway» = false)
    (am : answer Catalog.israel Catalog.amorites Catalog.«king-s-highway» = false)
    (king : Catalog.Entry → Talmud.Person)
    (k : king Catalog.amorites = Catalog.sihon)
    (battle : Talmud.Person → Catalog.Entry → Option Catalog.Entry)
    (first : battle Catalog.israel Catalog.edom = none)
    (second : battle Catalog.israel Catalog.amorites = some Catalog.jahaz)
    (line : Talmud.Person → List Catalog.Entry)
    (limits : line Catalog.sihon = [Catalog.arnon,Catalog.jabbok,Catalog.ammon]) :
    answer Catalog.israel Catalog.edom Catalog.«king-s-highway» = answer Catalog.israel Catalog.amorites Catalog.«king-s-highway» ∧
  battle Catalog.israel Catalog.edom ≠ battle Catalog.israel Catalog.amorites ∧
  (line (king Catalog.amorites)).getLast? = some Catalog.ammon := by
  rw [ed,am,first,second,k,limits]
  decide

/-! Num.21.23 Num.21.24 Num.33.38 Num.33.39 Num.33.40 Deu.1.3 Deu.1.4 | sihon aaron | How does the death of Aaron locate the victory over Sehon in the fortieth year?
The discussion relates Aaron’s death to the notice concerning Sehon. Apply its two chronological conditions to the king named at Jasa. The time before Nisan remains an explicit assumption. The imported passage uses the shared person for Sehon. -/
theorem fortieth (after : Talmud.Person → Talmud.Person → Bool)
    (order : after Catalog.sihon Catalog.aaron = true)
    (beforeNisan : Talmud.Person → Bool) :
    KingsCountedFromNisanAndSihon.inPassage Catalog.sihon = true ∧
  KingsCountedFromNisanAndSihon.stillFortiethYear (after Catalog.sihon Catalog.aaron) (beforeNisan Catalog.sihon) = true ↔
  beforeNisan Catalog.sihon = true := by
  obtain ⟨names,h⟩ := KingsCountedFromNisanAndSihon.consequence (after Catalog.sihon Catalog.aaron) (beforeNisan Catalog.sihon)
  rw [h]
  exact ⟨fun h => h.2.2,fun b => ⟨names.2.1,order,b⟩⟩

/-! Num.22.1 Num.25.1 Num.25.2 Num.31.12 Num.31.13 Num.31.14 Num.31.15 Num.31.16 Num.33.48 Num.33.49 | israel moab-plains jordan jericho moses eleazar balaam peor | Where do the march, the encampment and the return of the army converge?
Israel camps opposite Jericho. The army comes back to Moses and Eleazar at that same stretch of the Jordan. In the account of the return, Moses recalls Balaam’s counsel in the affair of Phogor. Keep the place of the report separate from the place it mentions. -/
theorem plains (camp : Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (arrive : camp Catalog.israel = (Catalog.«moab-plains»,Catalog.jordan,Catalog.jericho))
    (returnTo : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (back : returnTo Catalog.moses Catalog.eleazar = (Catalog.«moab-plains»,Catalog.jordan,Catalog.jericho))
    (advice : Talmud.Person → Catalog.Entry)
    (matter : advice Catalog.balaam = Catalog.peor) :
    camp Catalog.israel = returnTo Catalog.moses Catalog.eleazar ∧ (returnTo Catalog.moses Catalog.eleazar).1 ≠ advice Catalog.balaam := by
  rw [arrive,back,matter]
  decide

/-! Num.25.1 Num.25.2 | israel moab shittim | How can a place on the itinerary also be read as a comment on conduct?
Israel stays at Settim when the account introduces the daughters of Moab. Compare the two codes in the discussion. Under the first reading Settim is treated as a place name. The other takes it as a reference to folly. -/
theorem shittim (stay : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (place : stay Catalog.israel Catalog.moab = Catalog.shittim)
    (literal : Bool) :
    stay Catalog.israel Catalog.moab = Catalog.shittim ∧
  ShittimAndTheCallToSacrifices.reading (if literal then Talmud.Catalog.«rabbi-eliezer-b-hyrcanus» else Talmud.Catalog.«rabbi-yehoshua-b-hananyah») 1 = 0 ↔ literal = true := by
  obtain ⟨a,b⟩ := ShittimAndTheCallToSacrifices.textualCase.2
  rw [place]
  cases literal
  · simp [b]
  · simp [a]

/-! Num.25.5 Num.25.6 Num.25.7 Num.25.8 Num.25.9 Num.25.14 Num.25.15 Num.25.16 Num.25.17 Num.25.18 | zimri-h2174g salu cozbi zur-h6698g midian peor moses phinehas | Which four participants can be matched to the discussion of Zambri?
Zambri son of Salu and Cozbi daughter of Sur are identified after the narrative. The discussion also names Moses and Phinees. Compare the number gathered in the discussion with the twenty-four thousand in the account. Equality of the numbers alone cannot identify the two groups. -/
theorem named (father : Talmud.Person → Talmud.Person)
    (z : father Catalog.«zimri-h2174g» = Catalog.salu)
    (c : father Catalog.cozbi = Catalog.«zur-h6698g»)
    (origin : Talmud.Person → Catalog.Entry)
    (woman : origin Catalog.cozbi = Catalog.midian)
    (occasion : Talmud.Person → Catalog.Entry)
    (event : occasion Catalog.cozbi = Catalog.peor)
    (thousands : Nat) :
    thousands * 1000 = 24000 ∧ father Catalog.«zimri-h2174g» ≠ father Catalog.cozbi ∧
  origin Catalog.cozbi ≠ occasion Catalog.cozbi ∧
  [Catalog.moses,Catalog.«zimri-h2174g»,Catalog.cozbi,Catalog.phinehas].all ZimriKozbiAndJethrosDaughter.inPassage = true ↔ thousands = 24 := by
  obtain ⟨names,total⟩ := ZimriKozbiAndJethrosDaughter.textualCase thousands
  refine ⟨fun h => by have := h.1; omega,fun h => ⟨total h,by rw [z,c]; decide,by rw [woman,event]; decide,?_⟩⟩
  exact List.all_eq_true.mpr (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact names.1
    · exact names.2.1
    · exact names.2.2.1
    · exact names.2.2.2.1)

/-! Num.30.1 Num.30.2 Num.30.3 Num.30.4 Num.30.5 Num.30.6 Num.30.10 Num.30.11 Num.30.12 Num.30.13 Num.30.14 Num.30.15 Num.30.16 Num.30.17 | moses israel | When does a delay leave a vow in force?
Moses transmits the rule to the leaders of Israel. In the cases that allow an objection on the day of hearing, a later objection alone cannot annul the vow. The rule here is restricted to those cases. -/
theorem vows (law : Talmud.Person → Talmud.Person → Nat → Nat → Prop)
    (rule : ∀ heard objects, law Catalog.moses Catalog.israel heard objects ↔ objects = heard)
    (heard later : Nat)
    (late : heard < later) :
    law Catalog.moses Catalog.israel heard heard ∧ ¬ law Catalog.moses Catalog.israel heard later := by
  rw [rule,rule]
  omega

/-! Num.32.1 Num.32.2 Num.32.3 Num.32.4 Num.32.5 Num.32.34 Num.32.35 Num.32.36 Num.32.37 Num.32.38 | gad reuben ataroth-h5852g dibon jazer beth-nimrah heshbon elealeh sebam nebo baal-meon aroer-h6177g atroth-shophan jogbehah beth-haram kiriathaim sibmah | Which of the nine places in the request recur by the same keys in the building lists?
The petition of Gad and Ruben begins with Ataroth and Dibon. Eight keys recur in the two lists of towns. Keep Saban and Sabama under their respective spellings when measuring the overlap. The result concerns the directory entries alone. -/
theorem request (petition : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (nine : petition Catalog.gad Catalog.reuben = [Catalog.«ataroth-h5852g»,Catalog.dibon,Catalog.jazer,Catalog.«beth-nimrah»,Catalog.heshbon,Catalog.elealeh,Catalog.sebam,Catalog.nebo,Catalog.«baal-meon»])
    (build : Talmud.Person → List Catalog.Entry)
    (g : build Catalog.gad = [Catalog.dibon,Catalog.«ataroth-h5852g»,Catalog.«aroer-h6177g»,Catalog.«atroth-shophan»,Catalog.jazer,Catalog.jogbehah,Catalog.«beth-nimrah»,Catalog.«beth-haram»])
    (r : build Catalog.reuben = [Catalog.heshbon,Catalog.elealeh,Catalog.kiriathaim,Catalog.nebo,Catalog.«baal-meon»,Catalog.sibmah]) :
    let towns := build Catalog.gad ++ build Catalog.reuben
  (petition Catalog.gad Catalog.reuben).Nodup ∧ (petition Catalog.gad Catalog.reuben).length = 9 ∧
  ((petition Catalog.gad Catalog.reuben).filter towns.contains).length = 8 ∧
  (petition Catalog.gad Catalog.reuben).filter (fun p => !towns.contains p) = [Catalog.sebam] := by
  rw [nine,g,r]
  decide

/-! Num.32.6 Num.32.7 Num.32.8 Num.32.9 Num.32.10 Num.32.11 Num.32.12 Num.32.13 Num.32.14 | moses kadesh eshcol-valley egypt abraham isaac israel caleb jephunneh joshua nun kenizzites | Why does Moses recall the valley of the cluster?
The earlier party went from Cadesbarne to the valley of the cluster. Moses recalls the oath to the patriarchs and names the two exceptions among the counted men who left Egypt. Keep Caleb’s family designation separate from his father’s name. -/
theorem memory (way : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (report : way Catalog.moses = (Catalog.kadesh,Catalog.«eshcol-valley»))
    (recalledOnLeaving : Catalog.Entry → List Talmud.Person)
    (promise : recalledOnLeaving Catalog.egypt = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (except : List (Talmud.Person × Talmud.Person))
    (two : except = [(Catalog.caleb,Catalog.jephunneh),(Catalog.joshua,Catalog.nun)])
    (family : Talmud.Person → Catalog.Entry)
    (line : family Catalog.jephunneh = Catalog.kenizzites) :
    (way Catalog.moses).1 ≠ (way Catalog.moses).2 ∧ (recalledOnLeaving Catalog.egypt).length = 3 ∧
  (except.map Prod.fst).Nodup ∧ (except.map Prod.fst).length = 2 ∧
  (except.map (fun p => family p.2)).head? = some Catalog.kenizzites := by
  rw [report,promise,two]
  exact ⟨by decide,rfl,by decide,rfl,congrArg some line⟩

/-! Num.32.33 Num.32.39 Num.32.40 Num.32.41 Num.32.42 | amorites sihon bashan og moses tribe-gad tribe-reuben tribe-manasseh manasseh joseph machir gilead jair havvoth-jair nobah kenath | Do the two conquered kingdoms correspond one for one to the recipients?
Two kings are named but the grant goes to Gad, Ruben and half of Manasses. Machir receives Galaad. Jair and Nobe give their names to places in the ensuing account. Distinguish the two kings from the men who receive or name settlements. -/
theorem conquests (king : Catalog.Entry → Talmud.Person)
    (s : king Catalog.amorites = Catalog.sihon)
    (o : king Catalog.bashan = Catalog.og)
    (shares : Talmud.Person → List (Catalog.Entry × Nat))
    (grant : shares Catalog.moses = [(Catalog.«tribe-gad»,2),(Catalog.«tribe-reuben»,2),(Catalog.«tribe-manasseh»,1)])
    (father : Talmud.Person → Talmud.Person)
    (j : father Catalog.manasseh = Catalog.joseph)
    (m : father Catalog.machir = Catalog.manasseh)
    (land : Talmud.Person → Catalog.Entry)
    (g : land Catalog.machir = Catalog.gilead)
    (towns : land Catalog.jair = Catalog.«havvoth-jair»)
    (city : land Catalog.nobah = Catalog.kenath) :
    ([Catalog.amorites,Catalog.bashan].map king).length < (shares Catalog.moses).length ∧
  ([Catalog.amorites,Catalog.bashan].map king ++ [Catalog.machir,Catalog.jair,Catalog.nobah]).Nodup ∧
  father (father Catalog.machir) = Catalog.joseph ∧ ([Catalog.machir,Catalog.jair,Catalog.nobah].map land).Nodup := by
  simp only [List.map_cons,List.map_nil,s,o,grant,m,j,g,towns,city]
  decide

/-! Num.34.3 Num.34.4 Num.34.5 Num.34.6 Num.34.7 Num.34.8 Num.34.9 Num.34.10 Num.34.11 Num.34.12 | salt-sea akrabbim zin kadesh hazar-addar azmon brook-of-egypt great-sea hor-north hamath zedad ziphron hazar-enan shepham riblah-h7247g chinnereth jordan ain-h5871g daphnis | Do the southern, northern and eastern limits close the circuit?
Follow the southern limits from the Salt Sea through Cadesbarne and the torrent of Egypt to the Great Sea. The northern line begins from that sea and reaches the village of Enan. The eastern side runs from there to the Jordan and back to the Salt Sea. Check the endpoints in sequence. -/
theorem circuit (south north east : List Catalog.Entry)
    (s : south = [Catalog.«salt-sea»,Catalog.akrabbim,Catalog.zin,Catalog.kadesh,Catalog.«hazar-addar»,Catalog.azmon,Catalog.«brook-of-egypt»,Catalog.«great-sea»])
    (n : north = [Catalog.«great-sea»,Catalog.«hor-north»,Catalog.hamath,Catalog.zedad,Catalog.ziphron,Catalog.«hazar-enan»])
    (e : east = [Catalog.«hazar-enan»,Catalog.shepham,Catalog.«riblah-h7247g»,Catalog.chinnereth,Catalog.jordan,Catalog.«salt-sea»])
    (bySpring : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (water : bySpring Catalog.«riblah-h7247g» = (Catalog.«ain-h5871g»,Catalog.daphnis)) :
    south.getLast? = north.head? ∧ north.getLast? = east.head? ∧ east.getLast? = south.head? ∧
  (south ++ north.tail ++ east.tail.dropLast).Nodup ∧
  (bySpring Catalog.«riblah-h7247g»).1 ≠ (bySpring Catalog.«riblah-h7247g»).2 := by
  rw [s,n,e,water]
  decide

/-! Num.34.5 Num.34.6 Num.34.7 Num.34.11 Num.34.12 | great-sea jordan | When does the water opposite the coast have the same status as an inland river?
The western boundary is the Great Sea and the east reaches the Jordan. Apply the distinction between an inland river and water in the sea opposite the land. It is Rabbi Yehuda’s position that makes the two results coincide for these inputs. -/
theorem coast (inland : Catalog.Entry → Bool)
    (sea : inland Catalog.«great-sea» = false)
    (river : inland Catalog.jordan = true)
    (yehuda : Bool) :
    RiversAndTheGreatSea.countsAsLand (inland Catalog.«great-sea») true yehuda =
  RiversAndTheGreatSea.countsAsLand (inland Catalog.jordan) true yehuda ↔ yehuda = true := by
  rw [sea,river,(RiversAndTheGreatSea.consequence yehuda).2,(RiversAndTheGreatSea.textualCase true yehuda).2]

/-! Num.34.16 Num.34.17 Num.34.18 Num.34.19 Num.34.20 Num.34.21 Num.34.22 Num.34.23 Num.34.24 Num.34.25 Num.34.26 Num.34.27 Num.34.28 Num.34.29 | judah simeon benjamin dan manasseh ephraim zebulun issachar asher naphtali joseph | How do ten divisions supply princes for nine and a half shares?
The two branches of Joseph have separate representatives. Count Manasses once among the delegations and allot it only a half share in the west. The remaining nine each have two halves. -/
theorem shares (west : List (Sum Talmud.Person Catalog.Entry))
    (delegations : west = [.inl Catalog.judah,.inl Catalog.simeon,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.manasseh,.inl Catalog.ephraim,
        .inl Catalog.zebulun,.inl Catalog.issachar,.inl Catalog.asher,.inl Catalog.naphtali])
    (branches : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (sons : branches Catalog.joseph = [.inl Catalog.manasseh,.inl Catalog.ephraim]) :
    west.Nodup ∧ west.length = 10 ∧ (west.drop 4).take 2 = branches Catalog.joseph ∧
  (west.map fun p => if p = .inl Catalog.manasseh then 1 else 2).sum = 19 := by
  rw [delegations,sons]
  decide

/-! Num.35.9 Num.35.10 Num.35.11 Num.35.12 Num.35.13 Num.35.14 Num.35.15 Num.35.30 Num.35.31 Num.35.32 Num.35.33 Num.35.34 | israel jordan canaan | Can an avenger act before trial on either bank of the Jordan?
Three cities are assigned to each side for Israel, the stranger and the sojourner. Test the same limit on both banks. In the Talmudic model the bar before trial holds wherever that condition is unsatisfied. The model tests this condition alone. -/
theorem refuge (cities : Talmud.Person → Catalog.Entry → Nat)
    (beyond : cities Catalog.israel Catalog.jordan = 3)
    (within : cities Catalog.israel Catalog.canaan = 3)
    (trial : Bool) :
    cities Catalog.israel Catalog.jordan + cities Catalog.israel Catalog.canaan = 6 ∧ AvengerBeforeTrial.mayKill trial = false ↔ trial = false := by
  rw [beyond,within,(AvengerBeforeTrial.textualCase trial).2]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

end Bible.WaterAndBorders

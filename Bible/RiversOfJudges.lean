import Bible.Catalog
import VerifiedTalmud.SiseraAndTheKishon
import VerifiedTalmud.ThreeThingsNotCommanded
import VerifiedTalmud.SamsonsFoxesThatTurnBack
import VerifiedTalmud.SamsonBetweenZorahAndEshtaol

namespace Bible.RiversOfJudges

open Talmud

/-! Jdg.2.6 Jdg.2.7 Jdg.2.8 Jdg.2.9 Jos.24.28 Jos.24.29 Jos.24.30 Jos.24.31 | joshua israel timnath-heres ephraim-mount gaash nun ephraim | Where do the two notices of Josue’s death agree?
The dismissal of the people, the service of Israel under Josue and the surviving elders, the death at 110 and the burial all recur. The notice about Israel’s service changes position. Both give the town in mount Ephraim north of Gaas. -/
theorem twoAccounts (close opening : Talmud.Person → Talmud.Person → List String)
    (a : close Catalog.joshua Catalog.israel = ["dismissal","death","burial","service"])
    (b : opening Catalog.joshua Catalog.israel = ["dismissal","service","death","burial"])
    (burial : Bool → Talmud.Person → Nat × List Catalog.Entry)
    (j : burial false Catalog.joshua = (110,[Catalog.«timnath-heres»,Catalog.«ephraim-mount»,Catalog.gaash]))
    (d : burial true Catalog.joshua = (110,[Catalog.«timnath-heres»,Catalog.«ephraim-mount»,Catalog.gaash]))
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (mount : Talmud.Person → Catalog.Entry)
    (hill : mount Catalog.ephraim = Catalog.«ephraim-mount») :
    burial false Catalog.joshua = burial true Catalog.joshua ∧ (burial true Catalog.joshua).2[1]? = some (mount Catalog.ephraim) ∧
  father Catalog.joshua ≠ Catalog.ephraim ∧ close Catalog.joshua Catalog.israel ≠ opening Catalog.joshua Catalog.israel ∧
  (close Catalog.joshua Catalog.israel).erase "service" = (opening Catalog.joshua Catalog.israel).erase "service" := by
  rw [j,d,hill,son,a,b]
  decide

/-! Jdg.4.7 Jdg.4.13 Jdg.5.19 Jdg.5.20 Jdg.5.21 | taanach megiddo kishon cadumim sisera | What extra step takes the torrent of Cison to the sea in the discussion?
The song places the fight near the waters of Mageddo and says the torrent swept the enemy away. The discussion adds the heated spears and a pledge to the sea. Given the descent of the stars and the sweep, compare the two additional conditions for the full account. -/
theorem torrent (battle : Catalog.Entry → Catalog.Entry)
    (waters : battle Catalog.taanach = Catalog.megiddo)
    (refrain : List Catalog.Entry)
    (names : refrain = [Catalog.kishon,Catalog.cadumim,Catalog.kishon])
    (heated : Talmud.Person → Bool)
    (toSea : Catalog.Entry → Bool) :
    SiseraAndTheKishon.wentToKishon true (heated Catalog.sisera) = true ∧
  SiseraAndTheKishon.guaranteePaid true (toSea Catalog.kishon) = true ↔
  heated Catalog.sisera = true ∧ toSea Catalog.kishon = true ∧ battle Catalog.taanach = Catalog.megiddo ∧
  refrain.head? = refrain.getLast? ∧ (refrain.erase Catalog.cadumim).length = 2 := by
  rw [(SiseraAndTheKishon.textualCase _).2,(SiseraAndTheKishon.consequence _).2.1,waters,names]
  exact ⟨fun h => ⟨h.1,h.2,rfl,rfl,rfl⟩,fun h => ⟨h.1,h.2.1⟩⟩

/-! Jdg.4.18 Jdg.4.19 Jdg.4.20 Jdg.4.21 Jdg.4.22 Jdg.5.24 Jdg.5.25 Jdg.5.26 Jdg.5.27 | sisera jael | What do the prose and the song agree Jahel gave Sisara?
In both accounts he asks for water and receives milk. The song also names butter, a dish and the hands holding the peg and hammer. Check the common substitution and distinguish the two implements. -/
theorem insteadOfWater (ask : Talmud.Person → String)
    (water : ask Catalog.sisera = "water")
    (gave : Bool → Talmud.Person → Talmud.Person → List String)
    (prose : gave false Catalog.jael Catalog.sisera = ["milk"])
    (song : gave true Catalog.jael Catalog.sisera = ["milk","butter"])
    (hand : Talmud.Person → Bool → String)
    (left : hand Catalog.jael false = "peg")
    (right : hand Catalog.jael true = "hammer") :
    gave false Catalog.jael Catalog.sisera = (gave true Catalog.jael Catalog.sisera).take 1 ∧
  ask Catalog.sisera ∉ gave true Catalog.jael Catalog.sisera ∧ hand Catalog.jael false ≠ hand Catalog.jael true := by
  rw [prose,song,water,left,right]
  decide

/-! Jdg.10.7 Jdg.10.8 Jdg.10.9 Jdg.10.17 Jdg.11.4 Jdg.11.5 | israel amorites gilead ammon jordan judah benjamin ephraim | Did the fighting remain on the far side of the Jordan?
The account gives eighteen years of distress in the Amorite territory of Galaad. Ammon crosses the river to attack three tribes. The river is therefore a boundary in the description and also a route of attack. -/
theorem overJordan (years : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (term : years Catalog.israel Catalog.amorites Catalog.gilead = 18)
    (beyond : Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (cross : beyond Catalog.ammon Catalog.jordan = [Catalog.judah,Catalog.benjamin,Catalog.ephraim]) :
    years Catalog.israel Catalog.amorites Catalog.gilead = 18 ∧ (beyond Catalog.ammon Catalog.jordan).Nodup ∧
  (beyond Catalog.ammon Catalog.jordan).length = 3 ∧ Catalog.benjamin ∈ beyond Catalog.ammon Catalog.jordan := by
  rw [term,cross]
  decide

/-! Jdg.11.25 Jdg.11.26 Jos.24.9 Jos.24.10 | moab balak zippor israel heshbon aroer jordan arnon | Which river accompanies Hesebon and Aroer in Jephte’s reply?
After the appeal to Balac son of Sephor, Jephte invokes three hundred years of occupation. The Douay gives the Jordan in the last clause while the Hebrew gives the Arnon. Check the agreement on the cities apart from this difference. -/
theorem riverName (king : Catalog.Entry → Talmud.Person)
    (moab : king Catalog.moab = Catalog.balak)
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.balak = Catalog.zippor)
    (claims : Bool → Talmud.Person → Nat × List Catalog.Entry)
    (west : claims false Catalog.israel = (300,[Catalog.heshbon,Catalog.aroer,Catalog.jordan]))
    (east : claims true Catalog.israel = (300,[Catalog.heshbon,Catalog.aroer,Catalog.arnon])) :
    father (king Catalog.moab) = Catalog.zippor ∧ (claims false Catalog.israel).1 = (claims true Catalog.israel).1 ∧
  (claims false Catalog.israel).2.take 2 = (claims true Catalog.israel).2.take 2 ∧
  (claims false Catalog.israel).2.getLast? ≠ (claims true Catalog.israel).2.getLast? := by
  rw [moab,son,west,east]
  decide

/-! Jdg.11.30 Jdg.11.31 Jdg.11.34 Jdg.11.35 Jdg.11.36 Jdg.11.37 Jdg.11.38 Jdg.11.39 Jdg.11.40 Jer.19.5 2Ki.3.27 Gen.22.2 | jephthah isaac | To which of the three clauses does the discussion assign Jephte?
The discussion on Jeremiah assigns the unnamed son of the king of Moab to the first clause. It names Jephte for the second and Isaac for the third. The argument identifies the two explicit names without treating Jephte’s vow as a divine command. -/
theorem notSpoken (p : Talmud.Person) :
    p = Catalog.jephthah ↔ ThreeThingsNotCommanded.clauseAbout 2 = some p ∧
  ThreeThingsNotCommanded.clauseAbout ThreeThingsNotCommanded.clauses.length = some Catalog.isaac ∧ p ≠ Catalog.isaac := by
  rw [ThreeThingsNotCommanded.consequence.2,ThreeThingsNotCommanded.textualCase.2.1,ThreeThingsNotCommanded.textualCase.2.2]
  constructor
  · rintro rfl; exact ⟨rfl,rfl,by decide⟩
  · exact fun h => (Option.some.inj h.1).symm

/-! Jdg.12.4 Jdg.12.5 Jdg.12.6 Jdg.3.27 Jdg.3.28 Jdg.3.29 | ehud jordan moab jephthah ephraim gileadites | Do both seizures of the Jordan fords test the same people?
In Aod’s account the fords cut off Moab. The Galaadites in Jephte’s day later guard the same river against Ephraim. The two commanders identify the campaigns. They distinguish the two pronunciations. Compare who is stopped and which word fails the test. -/
theorem fords (barred : Talmud.Person → Catalog.Entry → Sum Talmud.Person Catalog.Entry)
    (earlier : barred Catalog.ehud Catalog.jordan = .inr Catalog.moab)
    (later : barred Catalog.jephthah Catalog.jordan = .inl Catalog.ephraim)
    (challenge : Catalog.Entry → String)
    (command : challenge Catalog.gileadites = "Scibboleth")
    (said : Talmud.Person → String)
    (reply : said Catalog.ephraim = "Sibboleth")
    (permitsPassage : Talmud.Person → Prop)
    (rule : ∀ p,permitsPassage p ↔ said p = challenge Catalog.gileadites) :
    barred Catalog.ehud Catalog.jordan ≠ barred Catalog.jephthah Catalog.jordan ∧ ¬ permitsPassage Catalog.ephraim := by
  rw [earlier,later,rule,reply,command]
  decide

/-! Jdg.13.24 Jdg.13.25 Jdg.16.31 | mahaneh-dan zorah eshtaol samson | What connects the place of Samson’s first stirring with the place of his burial?
The pair of names on either side of the camp reappears at the burial. The teachers speak of two mountains and name Samson. Compare the paired Hebrew labels with their place keys and identify the person in that reading. -/
theorem mountains (markers : Catalog.Entry → List (Catalog.Entry × String))
    (pair : markers Catalog.«mahaneh-dan» = [(Catalog.zorah,"צרעה"),(Catalog.eshtaol,"אשתאול")])
    (p : Talmud.Person) :
    SamsonBetweenZorahAndEshtaol.uprooter (markers Catalog.«mahaneh-dan»).length = some p ↔
  p = Catalog.samson ∧ (markers Catalog.«mahaneh-dan»).map Prod.snd = SamsonBetweenZorahAndEshtaol.mountains ∧
  (markers Catalog.«mahaneh-dan»).map Prod.fst = [Catalog.zorah,Catalog.eshtaol] := by
  rw [pair]
  change SamsonBetweenZorahAndEshtaol.uprooter 2 = some p ↔ _
  rw [SamsonBetweenZorahAndEshtaol.consequence.2.2]
  exact ⟨fun h => ⟨(Option.some.inj h).symm,rfl,rfl⟩,fun h => congrArg some h.1.symm⟩

/-! Jdg.15.4 Jdg.15.5 Jdg.15.6 | samson philistia | How many pairs accompany the discussion’s choice of foxes?
The three hundred animals are coupled tail to tail. With two per pair that gives one hundred fifty pairs. The discussion also compares turning back with breaking an oath. Test the latter reading with the turning back held fixed. -/
theorem pairs (caught : Talmud.Person → Nat)
    (n : caught Catalog.samson = 300)
    (pairs : Nat)
    (coupled : 2*pairs = caught Catalog.samson)
    (oath : Catalog.Entry → Bool) :
    SamsonsFoxesThatTurnBack.fitting true (oath Catalog.philistia) = true ↔
  oath Catalog.philistia = true ∧ pairs = 150 ∧ SamsonsFoxesThatTurnBack.inPassage Catalog.samson = true := by
  rw [(SamsonsFoxesThatTurnBack.consequence _).2]
  exact ⟨fun h => ⟨h,by omega,(SamsonsFoxesThatTurnBack.consequence true).1.1⟩,And.left⟩

/-! Jdg.15.14 Jdg.15.15 Jdg.15.16 Jdg.15.17 Jdg.15.18 Jdg.15.19 | samson lehi ramath-lehi en-hakkore | Which name recalls the cry for water after Samson’s victory?
The place called Ramathlechi follows the casting away of the jawbone. The name of the spring follows the cry and the drink at Lechi. Compare the two names and the order of the events they recall. -/
theorem spring (named : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (record : named Catalog.samson Catalog.lehi = [Catalog.«ramath-lehi»,Catalog.«en-hakkore»])
    (cast cry drink revive : Talmud.Person → Nat)
    (a : cast Catalog.samson < cry Catalog.samson)
    (b : cry Catalog.samson < drink Catalog.samson)
    (c : drink Catalog.samson ≤ revive Catalog.samson) :
    (named Catalog.samson Catalog.lehi).getLast? = some Catalog.«en-hakkore» ∧ (named Catalog.samson Catalog.lehi).Nodup ∧
  cast Catalog.samson + 2 ≤ revive Catalog.samson := by
  rw [record]
  exact ⟨rfl,by decide,by omega⟩

end Bible.RiversOfJudges

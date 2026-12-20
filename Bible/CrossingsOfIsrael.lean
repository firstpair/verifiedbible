import Bible.Catalog
import VerifiedTalmud.FacesOfMosesAndJoshua
import VerifiedTalmud.ArkAtTheJordanAndThreeCarryings
import VerifiedTalmud.JordanHeightBounds
import VerifiedTalmud.JordanLodging
import VerifiedTalmud.HuldahsAncestry
import VerifiedTalmud.JoshuaCurseScope

namespace Bible.CrossingsOfIsrael

open Talmud

/-! Jos.1.10 Jos.1.11 Jos.2.1 Jos.2.7 Jos.2.22 Jos.2.23 Jos.2.24 Jos.3.1 | joshua nun jordan shittim jericho moses | Do the pursuers reach the same destination as the scouts?
Josue son of Nun sends two men from Setim. The pursuers head for the fords. The pair return to Josue across the Jordan. Reaching the bank alone gives no crossing for the pursuers. -/
theorem fords (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (order : Talmud.Person → Catalog.Entry → Nat)
    (days : order Catalog.joshua Catalog.jordan = 3)
    (sent : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (two : sent Catalog.joshua Catalog.shittim Catalog.jericho = 2)
    (seek cross : Bool → Catalog.Entry → Prop)
    (chase : seek false Catalog.jordan)
    (report : cross true Catalog.jordan)
    (noEvidence : ¬ cross false Catalog.jordan) :
    sent Catalog.joshua Catalog.shittim Catalog.jericho < order Catalog.joshua Catalog.jordan ∧ father Catalog.joshua ≠ Catalog.moses ∧
  cross true Catalog.jordan ∧ ¬ (∀ p,seek p Catalog.jordan → cross p Catalog.jordan) := by
  rw [days,two,son]
  exact ⟨by decide,by decide,report,fun h => noEvidence (h _ chase)⟩

/-! Jos.2.1 Jos.2.18 Jos.2.21 Jos.6.25 | joshua rahab huldah | Whom do the two teachers name in the account of Holda’s ancestry?
The discussion relates Holda to Josue and to Rahab. Identify each reported ancestor using the imported speaker and person keys. The two reports single out different people. Descent from both is possible. -/
theorem ancestry (a b : Talmud.Person) :
    HuldahsAncestry.ancestor Talmud.Catalog.«rav-nachman-b-yaakov» = some a ∧
  HuldahsAncestry.ancestor Talmud.Catalog.«rabbi-yehudah-b-ilai» = some b ↔
  a = Catalog.joshua ∧ b = Catalog.rahab ∧ a ≠ b ∧ HuldahsAncestry.inPassage Catalog.huldah = true := by
  rw [HuldahsAncestry.textualCase.2,HuldahsAncestry.consequence.2.1]
  constructor
  · rintro ⟨first,second⟩
    cases first
    cases second
    exact ⟨rfl,rfl,by decide,HuldahsAncestry.consequence.1.2.1⟩
  · rintro ⟨rfl,rfl,_⟩
    exact ⟨rfl,rfl⟩

/-! Jos.3.1 Jos.3.2 Jos.3.3 Jos.3.4 Jos.3.5 Jos.3.6 Jos.3.8 Jos.3.9 Jos.4.10 Jos.4.11 Jos.4.15 Jos.4.16 Jos.4.17 Jos.4.18 | joshua israel shittim jordan levi | Who was already at the river when the people began to cross?
Israel moves from Setim to the Jordan. Under the orders given to Josue the priests of Levi enter first and stay until the crossing is over. Thus there is no interval of the people’s crossing outside the time of the priests’ station. -/
theorem banks (route : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (move : route Catalog.joshua Catalog.israel = [Catalog.shittim,Catalog.jordan])
    (arrive leave : Talmud.Person → Catalog.Entry → Nat)
    (before : arrive Catalog.levi Catalog.jordan ≤ arrive Catalog.israel Catalog.jordan)
    (after : leave Catalog.israel Catalog.jordan ≤ leave Catalog.levi Catalog.jordan)
    (time : Nat)
    (pass : arrive Catalog.israel Catalog.jordan ≤ time ∧ time ≤ leave Catalog.israel Catalog.jordan) :
    (route Catalog.joshua Catalog.israel).getLast? = some Catalog.jordan ∧
  arrive Catalog.levi Catalog.jordan ≤ time ∧ time ≤ leave Catalog.levi Catalog.jordan := by
  rw [move]
  exact ⟨rfl,Nat.le_trans before pass.1,Nat.le_trans pass.2 after⟩

/-! Jos.3.7 Jos.4.10 Jos.4.14 Num.27.18 Num.27.19 Num.27.20 | israel joshua moses | Does “as with Moses” imply equal brightness in the teachers’ comparison?
Josue comes to be revered in Israel as Moses was. The discussion compares the two faces with the moon and sun. Equal public reverence is compatible with the strict order in that analogy. -/
theorem esteem (reverence : Talmud.Person → Talmud.Person → Nat) :
    reverence Catalog.israel Catalog.joshua = reverence Catalog.israel Catalog.moses ↔
  reverence Catalog.israel Catalog.joshua = reverence Catalog.israel Catalog.moses ∧
  FacesOfMosesAndJoshua.brightness Catalog.joshua < FacesOfMosesAndJoshua.brightness Catalog.moses := by
  exact ⟨fun h => ⟨h,FacesOfMosesAndJoshua.textualCase.2⟩,And.left⟩

/-! Jos.3.3 Jos.3.6 Jos.3.8 Jos.3.11 Jos.6.12 1Ki.8.3 | levi jordan jericho jerusalem | How many distinct settings does the discussion count for priestly carrying?
Distinguish the crossing of the Jordan, the circuit of Jericho and the arrival at the temple in Jerusalem. Assign one occasion to each of those sites and use the count in the discussion. -/
theorem carrying (occasions : Talmud.Person → Catalog.Entry → Nat)
    (river : occasions Catalog.levi Catalog.jordan = 1)
    (city : occasions Catalog.levi Catalog.jericho = 1) :
    occasions Catalog.levi Catalog.jerusalem = 1 ↔
  [Catalog.jordan,Catalog.jericho,Catalog.jerusalem].Nodup ∧
  ArkAtTheJordanAndThreeCarryings.priestsCarried (occasions Catalog.levi Catalog.jordan) (occasions Catalog.levi Catalog.jericho) (occasions Catalog.levi Catalog.jerusalem) = 3 := by
  constructor
  · exact fun temple => ⟨by decide,(ArkAtTheJordanAndThreeCarryings.consequence _ _ _).2 river city temple⟩
  · rintro ⟨_,h⟩
    unfold ArkAtTheJordanAndThreeCarryings.priestsCarried at h
    omega

/-! Jos.3.9 Jos.3.10 Jos.24.11 | joshua canaan heth hivites perizzites girgashite jebusites amorites | Does the final recollection include the same peoples as the list before the crossing?
Josue’s address before the crossing and the account at Sichem list the same seven groups. The Amorites move from last to first. Compare membership in both directions while checking the change in order. -/
theorem peoples (before after : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (first : before Catalog.joshua = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.hivites,.inr Catalog.perizzites,.inr Catalog.girgashite,.inr Catalog.jebusites,.inr Catalog.amorites])
    (last : after Catalog.joshua = [.inr Catalog.amorites,.inr Catalog.perizzites,.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.girgashite,.inr Catalog.hivites,.inr Catalog.jebusites]) :
    (before Catalog.joshua).getLast? = (after Catalog.joshua).head? ∧ before Catalog.joshua ≠ after Catalog.joshua ∧
  (before Catalog.joshua).Nodup ∧ (after Catalog.joshua).Nodup ∧ (∀ k,k ∈ before Catalog.joshua ↔ k ∈ after Catalog.joshua) := by
  rw [first,last]
  refine ⟨rfl,by decide,by decide,by decide,?_⟩
  intro k
  simp only [List.mem_cons,List.not_mem_nil]
  grind

/-! Jos.3.13 Jos.3.16 | jordan | What is the first admissible whole number in the larger account of the heap?
Two reported heights at the Jordan differ greatly. For the smallest whole number satisfying the second reading’s strict bound, apply the imported boundary result. This arithmetic describes the reports and makes no hydraulic assumption. -/
theorem heap (height : Catalog.Entry → Nat) :
    JordanHeightBounds.test Talmud.Catalog.«rabbi-elazar-b-shimon» (height Catalog.jordan) ∧
  ¬ JordanHeightBounds.test Talmud.Catalog.«rabbi-elazar-b-shimon» (height Catalog.jordan - 1) ↔ height Catalog.jordan = 301 := by
  constructor
  · exact fun h => JordanHeightBounds.boundary 12 _ (Or.inl ⟨rfl,rfl⟩) h.1 h.2
  · intro e
    rw [e]
    simp [JordanHeightBounds.test]

/-! Jos.4.10 Jos.4.11 Jos.4.12 Jos.4.13 Jos.4.14 | moses israel reuben gad manasseh tribe-manasseh jericho | What can we infer about the sizes of the three contingents at Jericho?
The two tribes and half of Manasses march before Israel according to Moses’ command. At forty thousand men in all, at least one of the three contingents must have exceeded thirteen thousand three hundred and thirty-three. -/
theorem armed (order : Talmud.Person → Talmud.Person → List Talmud.Person)
    (march : order Catalog.moses Catalog.israel = [Catalog.reuben,Catalog.gad,Catalog.manasseh])
    (half : Talmud.Person → Catalog.Entry)
    (part : half Catalog.manasseh = Catalog.«tribe-manasseh»)
    (size : Talmud.Person → Catalog.Entry → Nat)
    (total : size Catalog.reuben Catalog.jericho + size Catalog.gad Catalog.jericho + size Catalog.manasseh Catalog.jericho = 40000) :
    (order Catalog.moses Catalog.israel).getLast?.map half = some Catalog.«tribe-manasseh» ∧
  ∃ p,p ∈ order Catalog.moses Catalog.israel ∧ 13333 < size p Catalog.jericho := by
  rw [march]
  refine ⟨congrArg some part,?_⟩
  simp only [List.mem_cons,List.not_mem_nil]
  by_cases h : 13333 < size Catalog.reuben Catalog.jericho
  · exact ⟨_,Or.inl rfl,h⟩
  by_cases k : 13333 < size Catalog.gad Catalog.jericho
  · exact ⟨_,Or.inr (Or.inl rfl),k⟩
  exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),by omega⟩

/-! Jos.4.19 Jos.4.20 Jos.4.21 Jos.4.22 | joshua jordan gilgal | Can a second night at Galgal add to the twelve stones taken from the Jordan?
The teachers assign the deposit to the first night. On any two consecutive nights in that model a positive total is equivalent to starting on the first, and the pair cannot exceed twelve stones. -/
theorem lodging (stones : Catalog.Entry → Catalog.Entry → Nat → Nat)
    (d : Nat)
    (here : JordanLodging.deposit Catalog.joshua d (stones Catalog.jordan Catalog.gilgal d))
    (next : JordanLodging.deposit Catalog.joshua (d+1) (stones Catalog.jordan Catalog.gilgal (d+1))) :
    let total := stones Catalog.jordan Catalog.gilgal d + stones Catalog.jordan Catalog.gilgal (d+1)
  (0 < total ↔ d = 1) ∧ total ≤ 12 := by
  have h := JordanLodging.adjacent d _ _ here next
  refine ⟨?_,h.2⟩
  simp only [h.1,Nat.add_zero]
  exact (JordanLodging.singleNight _ _ here).1

/-! Jos.4.19 Jos.4.20 Jos.4.21 Jos.4.22 Jos.5.10 Jos.5.11 Jos.5.12 | israel jordan gilgal jericho canaan | How many days separate the Jordan crossing from the first meal of local grain?
Count elapsed days in the first month. Israel arrives at Galgal on the tenth, keeps the feast near Jericho on the fourteenth and eats grain of Chanaan the next day. The account puts the end of manna after this meal without supplying another date. -/
theorem grain (arrive : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (tenth : arrive Catalog.israel Catalog.jordan Catalog.gilgal = 10)
    (feast grain : Talmud.Person → Catalog.Entry → Nat)
    (fourteenth : feast Catalog.israel Catalog.jericho = 14)
    (next : grain Catalog.israel Catalog.canaan = feast Catalog.israel Catalog.jericho + 1)
    (last : Nat)
    (stop : grain Catalog.israel Catalog.canaan ≤ last) :
    grain Catalog.israel Catalog.canaan - arrive Catalog.israel Catalog.jordan Catalog.gilgal = 5 ∧
  arrive Catalog.israel Catalog.jordan Catalog.gilgal + 5 ≤ last := by
  omega

/-! Jos.6.26 1Ki.16.34 | joshua jericho hiel | Is changing the name alone enough to escape the curse on rebuilding Jericho?
In the discussion either the original site or the original name suffices. For the curse attributed to Josue son of Nun, apply this test to every choice of site and name, including Hiel’s rebuilding at Jericho. -/
theorem rebuilt (banned : Talmud.Person → Catalog.Entry → Catalog.Entry → Bool)
    (rule : ∀ s n,banned Catalog.joshua s n = JoshuaCurseScope.cursed (decide (s = Catalog.jericho)) (decide (n = Catalog.jericho)))
    (site : Talmud.Person → Catalog.Entry)
    (built : site Catalog.hiel = Catalog.jericho)
    (s n : Catalog.Entry) :
    (banned Catalog.joshua s n = false ↔ s ≠ Catalog.jericho ∧ n ≠ Catalog.jericho) ∧
  banned Catalog.joshua (site Catalog.hiel) n = true := by
  constructor
  · rw [rule,(JoshuaCurseScope.textualCase _ _).2]
    simp
  · rw [built,rule]
    simp [JoshuaCurseScope.cursed]

/-! Jos.11.5 Jos.11.6 Jos.11.7 Jos.11.8 Jos.11.9 Jos.11.19 Jos.11.20 Jos.13.6 | joshua israel merom sidon misrephoth-maim mizpeh-valley moses lebanon | Does the pursuit from Merom settle every place it reaches?
Josue leads Israel in the fighting commanded through Moses. The pursuit reaches the waters of Maserophot, but that name occurs again in the territory yet to be assigned. Reaching the limit of a pursuit need not settle a district. -/
theorem pursuit (pursued : Talmud.Person → Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (chase : pursued Catalog.joshua Catalog.israel Catalog.merom = [Catalog.sidon,Catalog.«misrephoth-maim»,Catalog.«mizpeh-valley»])
    (charge : Talmud.Person → Talmud.Person → Prop)
    (order : charge Catalog.moses Catalog.israel)
    (remaining : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (frontier : remaining Catalog.israel Catalog.lebanon Catalog.«misrephoth-maim») :
    charge Catalog.moses Catalog.israel ∧
  ¬ (∀ x,x ∈ pursued Catalog.joshua Catalog.israel Catalog.merom → ¬ remaining Catalog.israel Catalog.lebanon x) := by
  rw [chase]
  exact ⟨order,fun h => h _ (by simp) frontier⟩

/-! Jos.24.6 Jos.24.7 Jos.24.8 Jos.4.22 Jos.4.23 Jos.4.24 | israel egypt red-sea amorites jordan | Which crossing comes first in Israel’s recollection?
The departure from Egypt and the pursuit to the Red Sea precede the fighting against the Amorites beyond the Jordan. The two crossings share the dry passage of Israel, but there is an intervening campaign. -/
theorem twoWaters (dry : Talmud.Person → Catalog.Entry → Nat)
    (depart : Talmud.Person → Catalog.Entry → Nat)
    (war : Talmud.Person → Catalog.Entry → Nat)
    (first : depart Catalog.israel Catalog.egypt ≤ dry Catalog.israel Catalog.«red-sea»)
    (next : dry Catalog.israel Catalog.«red-sea» < war Catalog.israel Catalog.amorites)
    (east : war Catalog.israel Catalog.amorites < dry Catalog.israel Catalog.jordan) :
    depart Catalog.israel Catalog.egypt + 2 ≤ dry Catalog.israel Catalog.jordan ∧
  dry Catalog.israel Catalog.«red-sea» ≠ dry Catalog.israel Catalog.jordan := by
  omega

end Bible.CrossingsOfIsrael

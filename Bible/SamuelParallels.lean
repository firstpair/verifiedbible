import Bible.Catalog
import VerifiedTalmud.AmasaDidNotSuspect
import VerifiedTalmud.BenaiahAndTheTwoSensesOfLife

namespace Bible.SamuelParallels

open Talmud

/-! 2Sa.8.2 | david moab | How many measuring lines are described in the accounts of Moab?
The Douay, Latin and Italian specify two lines in all, one for death and one for life. The Hebrew and Russian describe two for death and one for life. The two descriptions agree on the last count. A length alone gives no count of people. -/
theorem twoMeasures (lines : Bool → Talmud.Person → Catalog.Entry → Nat × Nat)
    (west : lines false Catalog.david Catalog.moab = (1,1))
    (east : lines true Catalog.david Catalog.moab = (2,1)) :
    (lines false Catalog.david Catalog.moab).2 = (lines true Catalog.david Catalog.moab).2 ∧ (lines false Catalog.david Catalog.moab).1 + (lines false Catalog.david Catalog.moab).2 = 2 ∧ (lines true Catalog.david Catalog.moab).1 + (lines true Catalog.david Catalog.moab).2 = 3 := by
  rw [west,east]
  decide

/-! 2Sa.8.12 2Sa.8.13 2Sa.8.14 1Ch.18.11 1Ch.18.12 1Ch.18.13 | david syria salt-valley abishai edom zeruiah | Does agreement on the eighteen thousand settle who fought in the Valley of Salt?
Samuel has David and Syria, then garrisons in Edom. Chronicles names Abisai son of Sarvia and Edom. The same place and total do not force agreement on both parties. -/
theorem saltValley (account : Bool → Talmud.Person × Catalog.Entry × Catalog.Entry × Nat)
    (mother : Talmud.Person → Talmud.Person)
    (first : account false = (Catalog.david,Catalog.syria,Catalog.«salt-valley»,18000))
    (second : account true = (Catalog.abishai,Catalog.edom,Catalog.«salt-valley»,18000))
    (family : mother Catalog.abishai = Catalog.zeruiah) :
    (account false).2.2 = (account true).2.2 ∧ (account false).1 ≠ (account true).1 ∧ (account false).2.1 ≠ (account true).2.1 ∧ mother (account true).1 = Catalog.zeruiah := by
  rw [first,second]
  exact ⟨rfl,by decide,by decide,family⟩

/-! 2Sa.10.18 2Sa.10.19 1Ch.19.18 1Ch.19.19 | israel syria shobach david | Do forty thousand horsemen and forty thousand footmen give the same report?
The Syrian defeat before Israel and the loss of the commander appear in both accounts. The number forty thousand qualifies different troops. Samuel counts the men of seven hundred chariots, Chronicles gives seven thousand chariots. -/
theorem syrianArmy (army : Bool → Talmud.Person → Catalog.Entry → Nat × Nat × String)
    (captain : Bool → Catalog.Entry → Talmud.Person)
    (victor : Talmud.Person → Talmud.Person)
    (samuel : army false Catalog.israel Catalog.syria = (700,40000,"horsemen"))
    (chronicles : army true Catalog.israel Catalog.syria = (7000,40000,"footmen"))
    (command : ∀ b, captain b Catalog.syria = Catalog.shobach)
    (king : victor Catalog.israel = Catalog.david) :
    victor Catalog.israel = Catalog.david ∧ captain false Catalog.syria = captain true Catalog.syria ∧ (army true Catalog.israel Catalog.syria).1 = 10 * (army false Catalog.israel Catalog.syria).1 ∧ (army true Catalog.israel Catalog.syria).2.1 = (army false Catalog.israel Catalog.syria).2.1 ∧ (army true Catalog.israel Catalog.syria).2 ≠ (army false Catalog.israel Catalog.syria).2 := by
  rw [king,command,command,chronicles,samuel]
  decide

/-! 2Sa.5.5 2Sa.12.7 2Sa.12.8 2Sa.12.9 | nathan david israel judah jerusalem hebron uriah | Which two houses does Nathan name together?
David’s terms in Hebron and Jerusalem distinguish his rule over Juda and his rule over Israel. Both names recur as gifts when Nathan addresses him about Urias. The rebuke follows the list of gifts. -/
theorem houses (gave : Talmud.Person → Talmud.Person → List Talmud.Person)
    (seat : Talmud.Person → Catalog.Entry)
    (charges : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (word : gave Catalog.nathan Catalog.david = [Catalog.israel,Catalog.judah])
    (places : seat Catalog.israel = Catalog.jerusalem ∧ seat Catalog.judah = Catalog.hebron)
    (rebuke : charges Catalog.nathan Catalog.david Catalog.uriah) :
    (gave Catalog.nathan Catalog.david).map seat = [Catalog.jerusalem,Catalog.hebron] ∧ (gave Catalog.nathan Catalog.david).Nodup ∧ charges Catalog.nathan Catalog.david Catalog.uriah := by
  rw [word]
  exact ⟨by simp [places.1,places.2],by decide,rebuke⟩

/-! 2Sa.17.25 1Ch.2.16 1Ch.2.17 | absalom amasa abigail-h0026h joab zeruiah nahash-h5176i jether jezreel israel ishmael | What makes Amasa and Joab relatives across the two accounts?
Amasa takes Joab’s post. His mother Abigail and Joab’s mother Sarvia are sisters. Samuel calls Abigail a daughter of Naas. The Douay of Samuel has Jethra of Jezrael, the Hebrew an Israelite, and Chronicles an Ismahelite. The maternal connection is independent of the father’s designation. -/
theorem kinsmen (mother father : Talmud.Person → Talmud.Person)
    (sisters : Talmud.Person → Talmud.Person → Prop)
    (commander : Talmud.Person → Talmud.Person)
    (designation : List (Sum Talmud.Person Catalog.Entry))
    (office : commander Catalog.absalom = Catalog.amasa)
    (family : mother Catalog.amasa = Catalog.«abigail-h0026h» ∧ mother Catalog.joab = Catalog.zeruiah ∧ sisters Catalog.«abigail-h0026h» Catalog.zeruiah)
    (line : father Catalog.«abigail-h0026h» = Catalog.«nahash-h5176i» ∧ father Catalog.amasa = Catalog.jether)
    (readings : designation = [.inr Catalog.jezreel,.inl Catalog.israel,.inl Catalog.ishmael]) :
    sisters (mother (commander Catalog.absalom)) (mother Catalog.joab) ∧ father (mother Catalog.amasa) = Catalog.«nahash-h5176i» ∧ father (commander Catalog.absalom) = Catalog.jether ∧ designation.Nodup := by
  rw [office,family.1,family.2.1,line.1,line.2,readings]
  exact ⟨family.2.2,rfl,rfl,by decide⟩

/-! 2Sa.20.8 2Sa.20.9 2Sa.20.10 | amasa joab | What changes when Amasa suspects Joab?
The Talmud identifies both men and attributes Amasa’s lack of caution to his lack of suspicion. With the sword present in either case, the imported rule takes opposite values when suspicion changes. -/
theorem unseenSword (suspicion : Bool) :
    (AmasaDidNotSuspect.inPassage Catalog.amasa = true ∧ AmasaDidNotSuspect.inPassage Catalog.joab = true ∧ AmasaDidNotSuspect.guarded suspicion true = true) ↔ suspicion = true := by
  obtain ⟨names,rule⟩ := AmasaDidNotSuspect.consequence
  cases suspicion
  · simp [rule.1]
  · exact ⟨fun _ => rfl,fun _ => ⟨names.1,names.2.1,rule.2⟩⟩

/-! 2Sa.21.18 2Sa.21.19 1Ch.20.4 1Ch.20.5 | sibbecai gob elhanan goliath gezer lahmi gath | Which names differ in the two accounts of the warriors?
Samuel has Gob and Goliath of Geth. Chronicles locates the first battle at Gazer and names the second opponent as Goliath’s brother, called Lahmi in Hebrew. The comparison keeps these differences visible. -/
theorem twoBattles (firstSite : Bool → Talmud.Person → Catalog.Entry)
    (secondFoe : Bool → Talmud.Person → Talmud.Person)
    (brother : Talmud.Person → Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (here : firstSite false Catalog.sibbecai = Catalog.gob ∧ secondFoe false Catalog.elhanan = Catalog.goliath)
    (there : firstSite true Catalog.sibbecai = Catalog.gezer ∧ secondFoe true Catalog.elhanan = Catalog.lahmi)
    (family : brother Catalog.lahmi = Catalog.goliath)
    (home : town Catalog.goliath = Catalog.gath) :
    firstSite false Catalog.sibbecai ≠ firstSite true Catalog.sibbecai ∧ secondFoe false Catalog.elhanan ≠ secondFoe true Catalog.elhanan ∧ brother (secondFoe true Catalog.elhanan) = secondFoe false Catalog.elhanan ∧ town (secondFoe false Catalog.elhanan) = Catalog.gath := by
  rw [here.1,there.1,here.2,there.2,family,home]
  decide

/-! 2Sa.23.20 Ecc.9.5 | benaiah jehoiada-h3077g | Whose name follows Banaias in the Talmud’s citation?
The quoted father is Joiada. His name is read here directly from the quoted phrase, leaving the priest called Joiada in Kings a separate entry. The model’s two uses of “living” agree precisely in the righteous case. -/
theorem fatherOfBenaiah (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.benaiah = Catalog.«jehoiada-h3077g»)
    (r : Bool) :
    (father Catalog.benaiah = Catalog.«jehoiada-h3077g» ∧ BenaiahAndTheTwoSensesOfLife.inPassage Catalog.benaiah = true ∧ (BenaiahAndTheTwoSensesOfLife.words.drop 47).take 3 = ["ובניהו","בן","יהוידע"] ∧ BenaiahAndTheTwoSensesOfLife.calledLiving true r = BenaiahAndTheTwoSensesOfLife.calledLiving false r) ↔ r = true := by
  obtain ⟨facts,rule⟩ := BenaiahAndTheTwoSensesOfLife.consequence r
  exact ⟨fun h => rule.mp h.2.2.2,fun h => ⟨line,facts.1,by decide,rule.mpr h⟩⟩

/-! 2Sa.24.9 2Sa.24.10 1Ch.21.5 1Ch.21.6 | israel judah joab levi benjamin | Do both census figures change in the same direction?
The figure for Israel is 300,000 higher in Chronicles. The figure for Juda is 30,000 lower. If the figures are added as separate contingents the sums differ by 270,000. Chronicles says Joab left out Levi and Benjamin. The arithmetic does not settle which populations the two accounts cover. -/
theorem twoCensuses (count : Bool → Talmud.Person → Nat)
    (leftOut : Talmud.Person → List Talmud.Person)
    (samuel : count false Catalog.israel = 800000 ∧ count false Catalog.judah = 500000)
    (chronicles : count true Catalog.israel = 1100000 ∧ count true Catalog.judah = 470000)
    (excepted : leftOut Catalog.joab = [Catalog.levi,Catalog.benjamin]) :
    count true Catalog.israel = count false Catalog.israel + 300000 ∧ count false Catalog.judah = count true Catalog.judah + 30000 ∧ count true Catalog.israel + count true Catalog.judah = count false Catalog.israel + count false Catalog.judah + 270000 ∧ Catalog.judah ∉ leftOut Catalog.joab := by
  rw [samuel.1,samuel.2,chronicles.1,chronicles.2,excepted]
  decide

/-! 2Sa.24.11 2Sa.24.12 2Sa.24.13 2Sa.24.14 2Sa.24.15 1Ch.21.9 1Ch.21.10 1Ch.21.11 1Ch.21.12 1Ch.21.13 | gad-h1410h david | Which durations agree in Gad’s alternatives?
The Douay of Samuel gives seven years of famine and Chronicles three. Both give three months of flight and three days of pestilence. Compare years, months and days in their own positions. -/
theorem famine (offer : Bool → Talmud.Person → Talmud.Person → Nat × Nat × Nat)
    (first : offer false Catalog.«gad-h1410h» Catalog.david = (7,3,3))
    (second : offer true Catalog.«gad-h1410h» Catalog.david = (3,3,3)) :
    (offer false Catalog.«gad-h1410h» Catalog.david).1 - (offer true Catalog.«gad-h1410h» Catalog.david).1 = 4 ∧ (offer false Catalog.«gad-h1410h» Catalog.david).2 = (offer true Catalog.«gad-h1410h» Catalog.david).2 := by
  rw [first,second]
  decide

/-! 2Sa.24.21 2Sa.24.22 2Sa.24.23 2Sa.24.24 2Sa.24.25 1Ch.21.22 1Ch.21.23 1Ch.21.24 1Ch.21.25 | david ornan | What is priced at fifty and what at six hundred?
The two records identify the same parties. Samuel describes the floor and oxen for fifty sicles of silver. Chronicles describes the place for six hundred sicles of gold. Neither account supplies a conversion rate. -/
theorem payment (sale : Bool → Talmud.Person → Talmud.Person → String × String × Nat)
    (floor : sale false Catalog.david Catalog.ornan = ("floor and oxen","silver",50))
    (site : sale true Catalog.david Catalog.ornan = ("place","gold",600)) :
    (sale false Catalog.david Catalog.ornan).1 ≠ (sale true Catalog.david Catalog.ornan).1 ∧ (sale false Catalog.david Catalog.ornan).2.1 ≠ (sale true Catalog.david Catalog.ornan).2.1 ∧ ∀ b, 0 < (sale b Catalog.david Catalog.ornan).2.2 := by
  rw [floor,site]
  refine ⟨by decide,by decide,?_⟩
  intro b
  cases b <;> simp [floor,site]

/-! 2Sa.5.19 2Sa.5.20 2Sa.5.24 2Sa.5.25 1Ch.14.10 1Ch.14.11 1Ch.14.15 1Ch.14.16 | david philistia baal-perazim geba gezer gibeon | Where do the two reports of the breakthrough agree?
Both compare David’s defeat of the Philistines at Baal Pharisim to water breaking through. In the later pursuit the endpoints agree. The starting point is Gabaa in Samuel and Gabaon in Chronicles. -/
theorem watersDivided (site : Bool → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (route : Bool → Catalog.Entry × Catalog.Entry)
    (first : ∀ b, site b Catalog.david Catalog.philistia = Catalog.«baal-perazim»)
    (samuel : route false = (Catalog.geba,Catalog.gezer))
    (chronicles : route true = (Catalog.gibeon,Catalog.gezer)) :
    site true Catalog.david Catalog.philistia = site false Catalog.david Catalog.philistia ∧ (route true).2 = (route false).2 ∧ (route true).1 ≠ (route false).1 := by
  rw [first,first,chronicles,samuel]
  decide

end Bible.SamuelParallels

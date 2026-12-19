import Bible.Catalog

namespace Bible.ActsStephen

/-! Act.7.1 Act.7.2 Act.7.3 Act.7.4 Gen.11.31 Gen.11.32 | stephen abraham mesopotamia haran chaldea terah | Which movement in Stephen’s answer comes before the stay at Charan?
Asked whether the accusations are true, Stephen begins with Abraham in Mesopotamia before dwelling in Charan. The departure from Chaldea leads to that stay. The further move follows his father’s death. Genesis supplies the father’s name Thare. The appearance and the move after his death fall on opposite sides of the stay. -/
theorem call (tellsOf : Talmud.Person → Talmud.Person → Prop)
    (appears leaves dwells : Talmud.Person → Catalog.Entry → Nat)
    (death movesOn : Talmud.Person → Nat)
    (reply : tellsOf Catalog.stephen Catalog.abraham)
    (first : appears Catalog.abraham Catalog.mesopotamia < dwells Catalog.abraham Catalog.haran)
    (road : leaves Catalog.abraham Catalog.chaldea ≤ dwells Catalog.abraham Catalog.haran)
    (stay : dwells Catalog.abraham Catalog.haran ≤ death Catalog.terah)
    (next : death Catalog.terah < movesOn Catalog.abraham) :
    tellsOf Catalog.stephen Catalog.abraham ∧ appears Catalog.abraham Catalog.mesopotamia < death Catalog.terah ∧ leaves Catalog.abraham Catalog.chaldea < movesOn Catalog.abraham := by
  exact ⟨reply,by omega,by omega⟩

/-! Act.7.5 Act.7.6 Act.7.7 Act.7.8 | abraham isaac israel | How does a promise precede both a present holding and a child?
Stephen says Abraham then had neither an inheritance nor a child. The description of four hundred years of affliction concerns descendants. The covenant and the eighth day lead into the line from Isaac through Jacob to the twelve. Later descendants do not imply a child already present at the promise. -/
theorem promise (hadChild promised : Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (sons : Talmud.Person → Nat)
    (earlier : promised Catalog.abraham ∧ ¬ hadChild Catalog.abraham)
    (line : father Catalog.isaac = Catalog.abraham ∧ father Catalog.israel = Catalog.isaac)
    (count : sons Catalog.israel = 12) :
    promised (father (father Catalog.israel)) ∧ ¬ hadChild (father Catalog.isaac) ∧ sons Catalog.israel = 12 := by
  rw [line.2,line.1]
  exact ⟨earlier.1,earlier.2,count⟩

/-! Act.7.9 Act.7.10 Act.7.11 Act.7.12 Act.7.13 | egypt canaan pharaoh-h6547h joseph israel | When is Joseph made known to his brethren?
After being sold into Egypt, Joseph gains favour with Pharao. Famine extends to Chanaan and brings two visits from his brethren at Jacob’s initiative. Stephen locates the disclosure on the second visit. Knowledge in the Egyptian court about the governor is distinct from recognition by the brothers. -/
theorem recognition (famine : Catalog.Entry → Prop)
    (favours : Talmud.Person → Talmud.Person → Prop)
    (sentBy disclosed : Talmud.Person → Nat)
    (lands : famine Catalog.egypt ∧ famine Catalog.canaan)
    (governor : favours Catalog.«pharaoh-h6547h» Catalog.joseph)
    (initial : sentBy Catalog.israel = 1)
    (meeting : disclosed Catalog.joseph = 2) :
    famine Catalog.egypt ∧ famine Catalog.canaan ∧ favours Catalog.«pharaoh-h6547h» Catalog.joseph ∧ sentBy Catalog.israel < disclosed Catalog.joseph := by
  grind

/-! Act.7.14 Act.7.15 Gen.46.26 Gen.46.27 | israel egypt joseph | How far apart are the two totals for Jacob’s family?
Joseph calls his father Jacob and all his kindred to Egypt. Stephen gives seventy-five. Genesis distinguishes sixty-six descendants travelling with Jacob apart from his sons’ wives, Joseph’s two sons born in Egypt, and seventy for the house. Comparing the last total with Stephen’s gives a difference of five. The arithmetic alone cannot identify those five. -/
theorem householdNumbers (calledBy house descendants : Talmud.Person → Nat)
    (destination : Talmud.Person → Catalog.Entry)
    (journey : destination Catalog.israel = Catalog.egypt)
    (acts : calledBy Catalog.joseph = 75)
    (genesis : house Catalog.israel = 70)
    (travellers : descendants Catalog.israel = 66) :
    destination Catalog.israel = Catalog.egypt ∧ calledBy Catalog.joseph = house Catalog.israel + 5 ∧ calledBy Catalog.joseph ≠ descendants Catalog.israel + 5 := by
  exact ⟨journey,by omega,by omega⟩

/-! Act.7.16 Gen.33.19 Jos.24.32 | abraham israel joseph shechem hamor sichem-acts shechem-h7927h | Can a single buyer field represent both descriptions of the purchase at Sichem?
Acts names Abraham in the purchase of the sepulchre and reads “Hemor, the son of Sichem.” Genesis calls Hemor the father of Sichem. Josue names Jacob as buyer of the field where Joseph’s bones are buried. The town, the two kinship descriptions and the two buyers need separate fields. This comparison leaves the relationship between the transactions open. -/
theorem buyers (grave field : Talmud.Person)
    (burial : Talmud.Person → Catalog.Entry)
    (actsFather genesisSon : Talmud.Person → Talmud.Person)
    (a : grave = Catalog.abraham)
    (j : field = Catalog.israel)
    (place : burial Catalog.joseph = Catalog.shechem)
    (kin : actsFather Catalog.hamor = Catalog.«sichem-acts» ∧ genesisSon Catalog.hamor = Catalog.«shechem-h7927h») :
    grave ≠ field ∧ burial Catalog.joseph = Catalog.shechem ∧ actsFather Catalog.hamor ≠ genesisSon Catalog.hamor := by
  rw [a,j,kin.1,kin.2]
  exact ⟨by decide,place,by decide⟩

/-! Act.7.17 Act.7.18 Act.7.19 Act.7.20 Act.7.21 Act.7.22 Exo.2.5 Exo.2.10 | abraham pharaoh-h6547i joseph moses daughter-of-pharaoh-h6547o nile egypt | Does the king’s policy settle the fate of every exposed infant?
A ruler who does not know Joseph threatens the growing people in Egypt as the promise to Abraham approaches fulfilment. Moses is hidden three months and exposed. Pharao’s daughter takes him for her son. Exodus places the discovery at the river. His education and deeds supply a counterexample to universal death after exposure. -/
theorem exposed (unaware adopts : Talmud.Person → Talmud.Person → Prop)
    (promise exposed survives : Talmud.Person → Prop)
    (foundAt educatedIn : Talmud.Person → Catalog.Entry)
    (era : promise Catalog.abraham ∧ unaware Catalog.«pharaoh-h6547i» Catalog.joseph)
    (child : exposed Catalog.moses ∧ survives Catalog.moses)
    (palace : adopts Catalog.«daughter-of-pharaoh-h6547o» Catalog.moses)
    (river : foundAt Catalog.moses = Catalog.nile)
    (training : educatedIn Catalog.moses = Catalog.egypt) :
    promise Catalog.abraham ∧ unaware Catalog.«pharaoh-h6547i» Catalog.joseph ∧ ∃ p, foundAt p = Catalog.nile ∧ adopts Catalog.«daughter-of-pharaoh-h6547o» p ∧ educatedIn p = Catalog.egypt ∧ exposed p ∧ survives p := by
  exact ⟨era.1,era.2,Catalog.moses,river,palace,training,child⟩

/-! Act.7.23 Act.7.24 Act.7.25 Act.7.26 Act.7.27 Act.7.28 Act.7.29 | moses israel egypt midian | Where does the inference from intervention to recognition fail?
At forty Moses visits the children of Israel, strikes the Egyptian and expects his brethren to understand. The next day an aggressor rejects his intervention and recalls the killing. Moses flees to Madian and has two sons there. His expectation and the response cannot be represented as the same judgement. -/
theorem misunderstood (expects understood : Talmud.Person → Talmud.Person → Prop)
    (origin refuge : Talmud.Person → Catalog.Entry)
    (years sons : Talmud.Person → Nat)
    (visit : years Catalog.moses = 40)
    (belief : expects Catalog.moses Catalog.israel)
    (response : ¬ understood Catalog.israel Catalog.moses)
    (path : origin Catalog.moses = Catalog.egypt ∧ refuge Catalog.moses = Catalog.midian)
    (family : sons Catalog.moses = 2) :
    years Catalog.moses = 40 ∧ origin Catalog.moses = Catalog.egypt ∧ refuge Catalog.moses = Catalog.midian ∧ sons Catalog.moses = 2 ∧ ¬ ∀ a b, expects a b → understood b a := by
  grind

/-! Act.7.23 Act.7.30 Act.7.31 Act.7.32 Act.7.33 Act.7.34 Act.7.35 | moses sinai abraham isaac israel egypt | Which Moses is sent back after the objection to his authority?
Forty years elapse after Moses’ flight. At Sinai the voice names the God of Abraham, Isaac and Jacob and sends him to Egypt. Stephen repeats the earlier challenge to identify the one refused with the one sent back. Taking the first forty and the next forty together locates the call eighty years from birth. -/
theorem commission (heard sent : Talmud.Person → Catalog.Entry → Prop)
    (rejected : Talmud.Person → Prop)
    (names : List Talmud.Person)
    (age interval : Nat)
    (first : age = 40)
    (later : interval = 40)
    (place : heard Catalog.moses Catalog.sinai)
    (voice : names = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (thenRefused : rejected Catalog.moses)
    (nowSent : sent Catalog.moses Catalog.egypt) :
    age + interval = 80 ∧ names.length = 3 ∧ ∃ p, heard p Catalog.sinai ∧ rejected p ∧ sent p Catalog.egypt := by
  exact ⟨by omega,by rw [voice] <;> rfl,Catalog.moses,place,thenRefused,nowSent⟩

/-! Act.7.35 Act.7.36 Act.7.37 Act.7.38 Exo.14.21 Exo.14.22 | moses egypt red-sea sinai israel | Which crossing connects the deliverer in Egypt to the assembly at Sinai?
Stephen names Egypt, the Red Sea and the wilderness in that order. Exodus describes Moses stretching out his hand and Israel going through on dry ground. Stephen continues with the promise of a prophet and Moses receiving words on Sinai. The forty years describe the wilderness period. They do not measure time spent in the water. -/
theorem sea (sign : Talmud.Person → Catalog.Entry → Nat)
    (through : Talmud.Person → Catalog.Entry → Prop)
    (desertYears : Nat)
    (order : sign Catalog.moses Catalog.egypt < sign Catalog.moses Catalog.«red-sea»)
    (afterSea : sign Catalog.moses Catalog.«red-sea» < sign Catalog.moses Catalog.sinai)
    (passage : through Catalog.israel Catalog.«red-sea»)
    (years : desertYears = 40) :
    through Catalog.israel Catalog.«red-sea» ∧ sign Catalog.moses Catalog.egypt < sign Catalog.moses Catalog.sinai ∧ desertYears = 40 := by
  exact ⟨passage,by omega,years⟩

/-! Act.7.39 Act.7.40 Act.7.41 Act.7.42 Act.7.43 | israel egypt aaron moses babylon | Does departure from Egypt exclude a return in intention?
The fathers turn back in their hearts, ask Aaron for gods in Moses’ absence and rejoice in the calf. Stephen’s quotation addresses Israel, recalls the forty years and announces removal beyond Babylon. Departure, inward return and the later destination are distinct predicates. -/
theorem turnedBack (left turned carriedBeyond : Talmud.Person → Catalog.Entry → Prop)
    (askedAbout : Talmud.Person → Talmud.Person → Prop)
    (exit : left Catalog.israel Catalog.egypt)
    (heart : turned Catalog.israel Catalog.egypt)
    (appeal : askedAbout Catalog.aaron Catalog.moses)
    (sentence : carriedBeyond Catalog.israel Catalog.babylon) :
    askedAbout Catalog.aaron Catalog.moses ∧ carriedBeyond Catalog.israel Catalog.babylon ∧ ¬ ∀ p e, left p e → ¬ turned p e := by
  grind

/-! Act.7.44 Act.7.45 Act.7.46 Act.7.47 Act.7.55 | moses joshua gentile david israel solomon jesus | Who brings the tabernacle into the land, and who builds the house?
The tabernacle is made to the pattern shown to Moses. The “Jesus” who brings it into the possession of the Gentiles is Josue. David seeks a dwelling for the God of Jacob. Solomon builds. The name printed again in Stephen’s vision has a different referent. -/
theorem bearers (shownTo bearer petitioner builder seen : Talmud.Person)
    (into : Catalog.Entry)
    (forGodOf : Talmud.Person → Talmud.Person)
    (tent : shownTo = Catalog.moses ∧ bearer = Catalog.joshua ∧ into = Catalog.gentile)
    (request : petitioner = Catalog.david ∧ forGodOf petitioner = Catalog.israel)
    (work : builder = Catalog.solomon)
    (vision : seen = Catalog.jesus) :
    shownTo = Catalog.moses ∧ into = Catalog.gentile ∧ bearer ≠ seen ∧ forGodOf Catalog.david = Catalog.israel ∧ petitioner ≠ builder := by
  obtain ⟨rfl,rfl,rfl⟩ := tent
  obtain ⟨rfl,req⟩ := request
  subst builder seen
  exact ⟨rfl,rfl,by decide,req,by decide⟩

/-! Act.7.47 Act.7.48 Act.7.49 Act.7.50 Isa.66.1 Isa.66.2 | solomon | What conclusion about the builder does the quotation rule out?
Solomon built a house. The following quotation identifies heaven as throne, earth as footstool and all things as made by God. If making a house implied enclosing the maker of all things, the two claims in this passage would conflict. -/
theorem house (built encloses : Talmud.Person → Prop)
    (work : built Catalog.solomon)
    (question : ¬ encloses Catalog.solomon) : ¬ ∀ p, built p → encloses p := by
  grind

/-! Act.7.51 Act.7.52 Act.7.53 Act.7.54 |  | Why do the final charges distinguish receiving the law from keeping it?
Stephen compares the hearers’ resistance to that of their fathers and contrasts the prophets’ announcement with their treatment of the Just One. He expressly grants receipt of the law while denying observance. Their angry response does not remove either half of his charge. -/
theorem received (received kept resisted enraged : Prop)
    (law : received ∧ ¬ kept)
    (charge : resisted)
    (reaction : enraged) : resisted ∧ enraged ∧ ¬ (received → kept) := by
  grind

/-! Act.7.54 Act.7.55 Act.7.56 Act.7.57 Act.7.58 Act.7.59 | stephen jesus paul | What role does the text assign the young man called Saul?
Stephen sees Jesus and declares what he sees. His hearers stop their ears and stone him outside the city. The witnesses lay garments at Saul’s feet. Stephen asks Jesus to receive his spirit and prays for those responsible. The text assigns Saul consent to the death. From consent alone a claim that he threw a stone would require another premise. -/
theorem witnesses (sees praysTo consentsTo : Talmud.Person → Talmud.Person → Prop)
    (garmentsAt : Talmud.Person → Prop)
    (vision : sees Catalog.stephen Catalog.jesus)
    (prayer : praysTo Catalog.stephen Catalog.jesus)
    (clothes : garmentsAt Catalog.paul)
    (consent : consentsTo Catalog.paul Catalog.stephen) :
    sees Catalog.stephen Catalog.jesus ∧ praysTo Catalog.stephen Catalog.jesus ∧ garmentsAt Catalog.paul ∧ consentsTo Catalog.paul Catalog.stephen ∧ (∃ throws : Talmud.Person → Prop, ¬ throws Catalog.paul) := by
  exact ⟨vision,prayer,clothes,consent,fun _ => False,id⟩

end Bible.ActsStephen

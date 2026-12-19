import Bible.Catalog
import Bible.Ruth

namespace Bible.MatthewBirth

def first : List Talmud.Person :=
  [Catalog.abraham,Catalog.isaac,Catalog.israel,Catalog.judah,Catalog.perez,Catalog.hezron,Catalog.ram,
   Catalog.amminadab,Catalog.nahshon,Catalog.salmon,Catalog.boaz,Catalog.obed,Catalog.jesse,Catalog.david]

def kings : List Talmud.Person :=
  [Catalog.solomon,Catalog.rehoboam,Catalog.abijah,Catalog.asa,Catalog.jehoshaphat,Catalog.jehoram,Catalog.uzziah,
   Catalog.jotham,Catalog.ahaz,Catalog.hezekiah,Catalog.«manasseh-h4519h»,Catalog.amon,Catalog.josiah,Catalog.jehoiachin]

def last : List Talmud.Person :=
  [Catalog.jehoiachin,Catalog.shealtiel,Catalog.zerubbabel,Catalog.abiud,Catalog.«eliakim-g1662g»,Catalog.azor,Catalog.«zadok-g4524»,
   Catalog.achim,Catalog.eliud,Catalog.«eleazar-g1648»,Catalog.matthan,Catalog.jacob,Catalog.«joseph-g2501g»,Catalog.jesus]

/-! Mat.1.1 Mat.1.2 Mat.1.3 Mat.1.4 Mat.1.5 Mat.1.6 Rut.4.18 Rut.4.19 Rut.4.20 Rut.4.21 Rut.4.22 | abraham isaac israel judah perez hezron ram amminadab nahshon salmon boaz obed jesse david | How much of the line from Abraham to David occurs in the closing list of Ruth?
Keep the patriarch Jacob under the same key as Israel. Dropping Abraham, Isaac, Jacob and Judas leaves precisely the ten names that Ruth traces from Phares to David. The typed lookup uses David’s shared Talmud identity even though the Bible directory calls him david. -/
theorem firstNames :
    first.take 4 = [Catalog.abraham,Catalog.isaac,Catalog.israel,Catalog.judah] ∧
  Ruth.line.zip (first.drop 4) = [("perez",Catalog.perez),("hezron",Catalog.hezron),("ram",Catalog.ram),
   ("amminadab",Catalog.amminadab),("nahshon",Catalog.nahshon),("salmon",Catalog.salmon),
   ("boaz",Catalog.boaz),("obed",Catalog.obed),("jesse",Catalog.jesse),("david",Catalog.david)] ∧
  Ruth.line.length = (first.drop 4).length ∧ Catalog.david = Talmud.Catalog.«king-david» := by
  decide

/-! Mat.1.3 Mat.1.4 Mat.1.5 Mat.1.6 | bathsheba uriah tamar-h8559g perez zerah rahab boaz ruth obed solomon | How does the line treat the brothers born of Thamar and the wife of Urias?
Matthew names both Phares and Zara. Only Phares continues in the selected line. The index supplies Bathsheba for the wife of Urias. Her son Solomon opens the next group. The other three women connect to sons before David. -/
theorem mothers (wife : Talmud.Person → Talmud.Person → Prop)
    (identification : wife Catalog.bathsheba Catalog.uriah) :
    let pairs := [(Catalog.«tamar-h8559g»,Catalog.perez),(Catalog.«tamar-h8559g»,Catalog.zerah),(Catalog.rahab,Catalog.boaz),(Catalog.ruth,Catalog.obed),(Catalog.bathsheba,Catalog.solomon)]
  (pairs.map Prod.fst).eraseDups.length = 4 ∧
  (pairs.map Prod.snd).filter first.contains = [Catalog.perez,Catalog.boaz,Catalog.obed] ∧
  (pairs.map Prod.snd).filter kings.contains = [Catalog.solomon] ∧ wife Catalog.bathsheba Catalog.uriah := by
  exact ⟨by decide,by decide,by decide,identification⟩

/-! Mat.1.6 Mat.1.7 Mat.1.8 Mat.1.9 Mat.1.10 Mat.1.11 Mat.1.12 | jehoiachin babylon david solomon rehoboam abijah asa jehoshaphat jehoram uzziah jotham ahaz hezekiah manasseh-h4519h amon josiah | Where do the seven names beginning at Solomon end, and who closes the royal sequence?
The king David precedes two runs of seven in this count. The midpoint is Ozias, followed by Joatham. Jechonias stands at the move to Babylon. This counts the entries as given, without requiring each successive pair to be separated by exactly one biological generation. -/
theorem royalNames (atExile : Talmud.Person → Catalog.Entry → Prop)
    (boundary : atExile Catalog.jehoiachin Catalog.babylon) :
    first.getLast? = some Catalog.david ∧ kings.take 7 = [Catalog.solomon,Catalog.rehoboam,Catalog.abijah,Catalog.asa,Catalog.jehoshaphat,Catalog.jehoram,Catalog.uzziah] ∧
  kings.drop 7 = [Catalog.jotham,Catalog.ahaz,Catalog.hezekiah,Catalog.«manasseh-h4519h»,Catalog.amon,Catalog.josiah,Catalog.jehoiachin] ∧
  ∃ p, kings.getLast? = some p ∧ atExile p Catalog.babylon := by
  exact ⟨rfl,rfl,rfl,_,rfl,boundary⟩

/-! Mat.1.11 Mat.1.12 Mat.1.13 Mat.1.14 Mat.1.15 Mat.1.16 | joseph-g2501g mary jesus jehoiachin shealtiel zerubbabel abiud eliakim-g1662g azor zadok-g4524 achim eliud eleazar-g1648 matthan jacob israel | Which Jacob follows Mathan, and how does the wording change at Joseph?
The sequence resumes with Jechonias after the exile. Mathan is followed by Jacob the father of Joseph. Joseph is described as Mary’s husband and Jesus as born of her. The two Jacobs have distinct identities in this register. -/
theorem postExile (husband bornOf : Talmud.Person → Talmud.Person → Prop)
    (marriage : husband Catalog.«joseph-g2501g» Catalog.mary)
    (mother : bornOf Catalog.jesus Catalog.mary) :
    last.take 7 = [Catalog.jehoiachin,Catalog.shealtiel,Catalog.zerubbabel,Catalog.abiud,Catalog.«eliakim-g1662g»,Catalog.azor,Catalog.«zadok-g4524»] ∧
  last.drop 7 = [Catalog.achim,Catalog.eliud,Catalog.«eleazar-g1648»,Catalog.matthan,Catalog.jacob,Catalog.«joseph-g2501g»,Catalog.jesus] ∧
  Catalog.jacob ≠ Catalog.israel ∧ ∃ p, husband Catalog.«joseph-g2501g» p ∧ bornOf Catalog.jesus p := by
  exact ⟨rfl,rfl,by decide,_,marriage,mother⟩

/-! Mat.1.1 Mat.1.2 Mat.1.3 Mat.1.4 Mat.1.5 Mat.1.6 Mat.1.7 Mat.1.8 Mat.1.9 Mat.1.10 Mat.1.11 Mat.1.12 Mat.1.13 Mat.1.14 Mat.1.15 Mat.1.16 Mat.1.17 | babylon jehoiachin abraham david jesus | Can the three fourteens be counted with forty-one distinct entries?
Count Abraham through David, Solomon through Jechonias, then Jechonias through Christ. On this convention the Babylonian boundary is counted on both sides. Removing the second occurrence of Jechonias leaves a list without repetitions. This verifies one possible convention for the boundary in verse 17. -/
theorem fourteens (boundary : Catalog.Entry → Talmud.Person)
    (exile : boundary Catalog.babylon = Catalog.jehoiachin) :
    [first,kings,last].map List.length = [14,14,14] ∧
  first.head? = some Catalog.abraham ∧ first.getLast? = some Catalog.david ∧ last.getLast? = some Catalog.jesus ∧
  kings.getLast? = some (boundary Catalog.babylon) ∧ last.head? = kings.getLast? ∧
  (first ++ kings ++ last).length = 42 ∧
  (first ++ kings ++ last.tail).length = 41 ∧ (first ++ kings ++ last.tail).Nodup := by
  rw [exile]
  decide

/-! Mat.1.18 Mat.1.19 Mat.1.20 Mat.1.21 Mat.1.24 Mat.1.25 | joseph-g2501g david mary jesus | Which parts of the message to Joseph are carried out after he wakes?
Joseph, addressed as son of David, has contemplated a private separation. The message about Mary’s child contains two distinguishable instructions. Compliance covers receiving Mary and naming the son Jesus, whose name the angel relates to saving his people. -/
theorem instructions (line receives names : Talmud.Person → Talmud.Person → Prop)
    (awake : Prop)
    (son : line Catalog.«joseph-g2501g» Catalog.david)
    (wife : awake → receives Catalog.«joseph-g2501g» Catalog.mary)
    (child : awake → names Catalog.«joseph-g2501g» Catalog.jesus) :
    awake → ∃ p, line p Catalog.david ∧ receives p Catalog.mary ∧ names p Catalog.jesus := by
  intro h
  exact ⟨_,son,wife h,child h⟩

/-! Mat.1.21 Mat.1.22 Mat.1.23 Mat.1.24 Mat.1.25 | jesus | Does the explanation of Emmanuel displace the name given by Joseph?
The instruction specifies Jesus. The quoted prophecy gives Emmanuel and supplies its sense, God with us. A single bearer can answer to two different expressions. Treating the expression as uniquely recoverable from its bearer would fail here. -/
theorem twoNames (bearer : String → Talmud.Person)
    (given : bearer "Jesus" = Catalog.jesus)
    (sign : bearer "Emmanuel" = Catalog.jesus) : ¬ ∀ a b, bearer a = bearer b → a = b := by
  intro unique
  exact (by decide : "Jesus" ≠ "Emmanuel") (unique _ _ (given.trans sign.symm))

/-! Mat.2.1 Mat.2.2 Mat.2.3 Mat.2.4 Mat.2.5 Mat.2.6 | magi-matthew jerusalem judah herod-g2264g jesus bethlehem judea israel | Where is the question about the king asked, and where does the answer put his birth?
The wise men speak in Jerusalem of the king of the Jews. Herod hears and consults others. The answer points to Bethlehem of Juda, the place from which a ruler of Israel is to come. The city of the inquiry differs from the city in the answer. -/
theorem inquiry (ask : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (heard : Talmud.Person → Catalog.Entry → Prop)
    (birth : Talmud.Person → Catalog.Entry)
    (district : Catalog.Entry → Catalog.Entry)
    (rule : Talmud.Person → Talmud.Person → Prop)
    (question : ask Catalog.«magi-matthew» Catalog.jerusalem Catalog.judah)
    (king : heard Catalog.«herod-g2264g» Catalog.jerusalem)
    (answer : birth Catalog.jesus = Catalog.bethlehem ∧ district Catalog.bethlehem = Catalog.judea)
    (prophecy : rule Catalog.jesus Catalog.israel) :
    ∃ city, ask Catalog.«magi-matthew» city Catalog.judah ∧ heard Catalog.«herod-g2264g» city ∧ city ≠ birth Catalog.jesus ∧ district (birth Catalog.jesus) = Catalog.judea ∧ rule Catalog.jesus Catalog.israel := by
  exact ⟨_,question,king,by rw [answer.1] <;> decide,by rw [answer.1,answer.2],prophecy⟩

/-! Mat.2.7 Mat.2.8 Mat.2.9 Mat.2.10 Mat.2.11 Mat.2.12 | magi-matthew bethlehem mary herod-g2264g | Did the visitors carry out every part of Herod’s request?
Having established the time of the star, Herod sends the visitors to seek the child and asks for a report. The star leads them to the house. They find the child with Mary and leave by a different way after the warning. Finding and reporting come apart. -/
theorem route (went : Catalog.Entry → Catalog.Entry → Prop)
    (found reported : Catalog.Entry → Talmud.Person → Prop)
    (star : went Catalog.«magi-matthew» Catalog.bethlehem)
    (house : found Catalog.«magi-matthew» Catalog.mary)
    (warning : ¬ reported Catalog.«magi-matthew» Catalog.«herod-g2264g») :
    ¬ ∀ group, went group Catalog.bethlehem → found group Catalog.mary → reported group Catalog.«herod-g2264g» := by
  grind

/-! Mat.2.1 Mat.2.11 | magi-matthew | Can the number of visitors be recovered from the list of gifts?
Gold, frankincense and myrrh name three gifts. Even requiring each visitor to present something leaves open a pair sharing the three gifts or three visitors presenting one apiece. Both assignments use exactly the same gift list. -/
theorem gifts (party : Catalog.Entry → Prop)
    (east : party Catalog.«magi-matthew») :
    let gifts := ["gold","frankincense","myrrh"]
  let two := gifts.zip [1,1,2]
  let three := gifts.zip [1,2,3]
  party Catalog.«magi-matthew» ∧ two.map Prod.fst = gifts ∧ three.map Prod.fst = gifts ∧
  (two.map Prod.snd).eraseDups.length = 2 ∧ (three.map Prod.snd).Nodup := by
  exact ⟨east,rfl,rfl,by decide,by decide⟩

/-! Mat.2.13 Mat.2.14 Mat.2.15 Mat.2.19 Mat.2.20 Mat.2.21 | joseph-g2501g egypt herod-g2264g israel | How does the stay in Egypt fit the later summons out of Egypt?
After the departure of the visitors Joseph takes the household away by night. Herod’s death marks the end of the required stay. Joseph receives the next message in Egypt and takes the family to the land of Israel. The command to return can follow the command to stay without overlap. -/
theorem refuge (arrival death summons returnDay : Talmud.Person → Nat)
    (inPlace : Talmud.Person → Catalog.Entry → Prop)
    (home : Talmud.Person → Talmud.Person → Prop)
    (flight : inPlace Catalog.«joseph-g2501g» Catalog.egypt ∧ arrival Catalog.«joseph-g2501g» < death Catalog.«herod-g2264g»)
    (signal : death Catalog.«herod-g2264g» ≤ summons Catalog.«joseph-g2501g»)
    (obeys : summons Catalog.«joseph-g2501g» < returnDay Catalog.«joseph-g2501g» ∧ home Catalog.«joseph-g2501g» Catalog.israel) :
    ∃ p, inPlace p Catalog.egypt ∧ home p Catalog.israel ∧ arrival p < death Catalog.«herod-g2264g» ∧ death Catalog.«herod-g2264g» < returnDay p := by
  exact ⟨_,flight.1,obeys.2,flight.2,Nat.lt_of_le_of_lt signal obeys.1⟩

/-! Mat.2.7 Mat.2.16 | herod-g2264g magi-matthew bethlehem | Does Herod’s age limit determine the exact time of the star?
The time learned from the wise men informs the order concerning Bethlehem and its borders. A limit of two years and under includes several completed ages. Knowing that an age falls within the order gives no unique value. -/
theorem ageLimit (consulted : Talmud.Person → Catalog.Entry → Prop)
    (limit : Talmud.Person → Catalog.Entry → Nat)
    (star : consulted Catalog.«herod-g2264g» Catalog.«magi-matthew»)
    (order : limit Catalog.«herod-g2264g» Catalog.bethlehem = 2) :
    ∃ p, consulted p Catalog.«magi-matthew» ∧ ∃ a b, a < b ∧ a ≤ limit p Catalog.bethlehem ∧ b ≤ limit p Catalog.bethlehem := by
  exact ⟨_,star,1,2,by decide,by omega,by omega⟩

/-! Mat.2.16 Mat.2.17 Mat.2.18 | herod-g2264g bethlehem jeremiah rachel ramah | Does the place named in Rachel’s lament replace the place in the account of Herod’s order?
The order concerns Bethlehem. The quotation attributed to Jeremias locates the voice of Rachel in Rama. Preserving separate locations for the action and the voice permits a connection by lament without making their locations equal. -/
theorem lament (orders : Talmud.Person → Catalog.Entry)
    (quotes : Talmud.Person → Talmud.Person → Catalog.Entry)
    (action : orders Catalog.«herod-g2264g» = Catalog.bethlehem)
    (voice : quotes Catalog.jeremiah Catalog.rachel = Catalog.ramah) :
    orders Catalog.«herod-g2264g» ≠ quotes Catalog.jeremiah Catalog.rachel := by
  rw [action,voice]
  decide

/-! Mat.2.20 Mat.2.21 Mat.2.22 Mat.2.23 | archelaus herod-g2264g judea joseph-g2501g nazareth galilee israel | How does the choice of Nazareth narrow the return destination?
The initial command concerns the land of Israel. Joseph learns that Archelaus succeeds his father Herod in Judea and withdraws into Galilee. The town of settlement belongs to that district. A return to the country did not require settlement in the province he feared. -/
theorem settlement (succeeds : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (district : Catalog.Entry → Catalog.Entry)
    (country : Catalog.Entry → Talmud.Person)
    (report : succeeds Catalog.archelaus Catalog.«herod-g2264g» Catalog.judea)
    (settles : town Catalog.«joseph-g2501g» = Catalog.nazareth)
    (region : district Catalog.nazareth = Catalog.galilee)
    (land : country Catalog.galilee = Catalog.israel) :
    ∃ regionOfRule, succeeds Catalog.archelaus Catalog.«herod-g2264g» regionOfRule ∧ district (town Catalog.«joseph-g2501g») ≠ regionOfRule ∧ country (district (town Catalog.«joseph-g2501g»)) = Catalog.israel := by
  refine ⟨_,report,?_⟩
  rw [settles,region,land]
  decide

end Bible.MatthewBirth

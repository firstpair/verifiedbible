import Bible.Catalog
import Bible.MatthewBirth

namespace Bible.LukeDescent

set_option maxHeartbeats 1800000

set_option maxRecDepth 4096

def opening : List Talmud.Person :=
  [Catalog.jesus,Catalog.«joseph-g2501g»,Catalog.heli,Catalog.matthat,Catalog.«levi-g3017g»,Catalog.melchi,Catalog.jannai,Catalog.«joseph-g2501j»]

def middle : List Talmud.Person :=
  [Catalog.mattathias,Catalog.«amos-g0301g»,Catalog.nahum,Catalog.esli,Catalog.naggai,
   Catalog.maath,Catalog.«mattathias-g3161h»,Catalog.semein,Catalog.josech,Catalog.joda,
   Catalog.joanan,Catalog.rhesa,Catalog.«zerubbabel-g2216g»,Catalog.«shealtiel-g4528g»,Catalog.neri,
   Catalog.«melchi-g3197h»,Catalog.addi,Catalog.cosam,Catalog.elmadam,Catalog.«er-g2262»]

def toNathan : List Talmud.Person :=
  [Catalog.«joshua-g2424k»,Catalog.«eliezer-g1663»,Catalog.jorim,Catalog.«matthat-g3158h»,Catalog.«levi-g3017h»,
   Catalog.«simeon-g4826h»,Catalog.«judah-g2455j»,Catalog.«joseph-g2501l»,Catalog.jonam,Catalog.«eliakim-g1662h»,
   Catalog.melea,Catalog.menna,Catalog.mattatha,Catalog.«nathan-h5416g»]

def toAbraham : List Talmud.Person :=
  [Catalog.david,Catalog.jesse,Catalog.obed,Catalog.boaz,Catalog.salmon,Catalog.nahshon,Catalog.amminadab,
   Catalog.ram,Catalog.hezron,Catalog.perez,Catalog.judah,Catalog.israel,Catalog.isaac,Catalog.abraham]

def toAdam : List Talmud.Person :=
  [Catalog.terah,Catalog.«nahor-h5152g»,Catalog.serug,Catalog.reu,Catalog.peleg,Catalog.eber,Catalog.shelah,
   Catalog.cainan,Catalog.arpachshad,Catalog.shem,Catalog.noah,Catalog.lamech,Catalog.methuselah,Catalog.enoch,
   Catalog.jared,Catalog.mahalalel,Catalog.kenan,Catalog.enosh,Catalog.seth,Catalog.adam]

def line : List Talmud.Person := opening ++ middle ++ toNathan ++ toAbraham ++ toAdam

/-! Luk.3.23 Luk.3.24 | jesus joseph-g2501g heli matthat levi-g3017g melchi jannai joseph-g2501j | Does moving Mathat across the verse boundary change the opening sequence?
The English, Latin and Italian editions place the first Mathat at the end of verse 23. Russian and Greek begin verse 24 with him. Both divisions yield Jesus, Joseph, Heli, Mathat and the next four names in the same order. The qualification about supposed sonship is part of verse 23. -/
theorem boundary :
    opening.take 4 = [Catalog.jesus,Catalog.«joseph-g2501g»,Catalog.heli,Catalog.matthat] ∧
  opening.drop 4 = [Catalog.«levi-g3017g»,Catalog.melchi,Catalog.jannai,Catalog.«joseph-g2501j»] ∧
  opening.take 3 ++ (Catalog.matthat :: opening.drop 4) = opening ∧ Catalog.«joseph-g2501g» ≠ Catalog.«joseph-g2501j» := by
  decide

/-! Luk.3.23 Luk.3.24 Mat.1.15 Mat.1.16 | jesus joseph-g2501g heli jacob | How far does the reverse of Matthew’s final group agree with Luke at the beginning?
The first two identities in Luke are the last two in Matthew in reverse order. The third name in Luke is Heli. Matthew’s entry before Joseph is Jacob. This statement compares list positions and does not decide how to reconstruct the family. -/
theorem joseph :
    opening.take 2 = [Catalog.jesus,Catalog.«joseph-g2501g»] ∧ MatthewBirth.last.reverse.take 2 = opening.take 2 ∧
  opening[2]? = some Catalog.heli ∧ MatthewBirth.last.reverse[2]? = some Catalog.jacob ∧ opening.take 3 ≠ MatthewBirth.last.reverse.take 3 := by
  decide

/-! Luk.3.25 Luk.3.26 Luk.3.27 Luk.3.28 Luk.8.3 | mattathias amos-g0301g nahum esli naggai maath mattathias-g3161h semein josech joda joanan rhesa zerubbabel-g2216g shealtiel-g4528g neri melchi-g3197h addi cosam elmadam er-g2262 joanna | How do the four groups of five distinguish the two men named Mathathias?
One Mathathias precedes Amos and the other follows Mahath. The next groups place Joanna before Reza and Zorobabel and end with Her. The keys also distinguish the name Joanna in this line from the woman named in chapter 8. -/
theorem twenties :
    middle.take 5 = [Catalog.mattathias,Catalog.«amos-g0301g»,Catalog.nahum,Catalog.esli,Catalog.naggai] ∧
  (middle.drop 5).take 5 = [Catalog.maath,Catalog.«mattathias-g3161h»,Catalog.semein,Catalog.josech,Catalog.joda] ∧
  (middle.drop 10).take 5 = [Catalog.joanan,Catalog.rhesa,Catalog.«zerubbabel-g2216g»,Catalog.«shealtiel-g4528g»,Catalog.neri] ∧
  middle.drop 15 = [Catalog.«melchi-g3197h»,Catalog.addi,Catalog.cosam,Catalog.elmadam,Catalog.«er-g2262»] ∧
  middle.length = 20 ∧ Catalog.mattathias ≠ Catalog.«mattathias-g3161h» ∧ Catalog.joanan ≠ Catalog.joanna := by
  decide

/-! Luk.3.23 Luk.3.24 Luk.3.28 Luk.3.29 Luk.3.30 Luk.3.31 | er-g2262 joshua-g2424k eliezer-g1663 jorim matthat-g3158h levi-g3017h simeon-g4826h judah-g2455j joseph-g2501l jonam eliakim-g1662h melea menna mattatha nathan-h5416g jesus matthat levi-g3017g melchi | Does the second occurrence of Jesus lead back to Joseph at the head of the genealogy?
The English reading after Her is Jesus, followed by Eliezer. That ancestor also has a different key from the subject of the genealogy. The sequence Mathat and Levi occurs twice, with distinct identities in both positions. Only the earlier pair is followed by Melchi. -/
theorem homonyms :
    middle.getLast? = some Catalog.«er-g2262» ∧ toNathan.take 5 = [Catalog.«joshua-g2424k»,Catalog.«eliezer-g1663»,Catalog.jorim,Catalog.«matthat-g3158h»,Catalog.«levi-g3017h»] ∧
  (toNathan.drop 5).take 5 = [Catalog.«simeon-g4826h»,Catalog.«judah-g2455j»,Catalog.«joseph-g2501l»,Catalog.jonam,Catalog.«eliakim-g1662h»] ∧
  toNathan.drop 10 = [Catalog.melea,Catalog.menna,Catalog.mattatha,Catalog.«nathan-h5416g»] ∧ Catalog.jesus ≠ Catalog.«joshua-g2424k» ∧
  (opening.drop 3).take 3 = [Catalog.matthat,Catalog.«levi-g3017g»,Catalog.melchi] ∧ Catalog.matthat ≠ Catalog.«matthat-g3158h» ∧ Catalog.«levi-g3017g» ≠ Catalog.«levi-g3017h» := by
  decide

/-! Luk.3.31 Luk.3.32 Luk.3.33 Luk.3.34 Mat.1.2 Mat.1.3 Mat.1.4 Mat.1.5 Mat.1.6 Mat.1.7 | david jesse obed boaz salmon nahshon amminadab ram hezron perez judah israel isaac abraham nathan-h5416g solomon | Which fourteen names occur in reverse order in Luke and Matthew?
Reading from David to Abraham gives the reverse of the first group already checked for Matthew. Luke reaches David from Nathan. Matthew continues from David to Solomon. The agreement of this fourteen-name segment does not extend one step further toward the later generations. -/
theorem common :
    toAbraham.take 7 = [Catalog.david,Catalog.jesse,Catalog.obed,Catalog.boaz,Catalog.salmon,Catalog.nahshon,Catalog.amminadab] ∧
  toAbraham.drop 7 = [Catalog.ram,Catalog.hezron,Catalog.perez,Catalog.judah,Catalog.israel,Catalog.isaac,Catalog.abraham] ∧
  toAbraham.reverse = MatthewBirth.first ∧ toNathan.getLast? = some Catalog.«nathan-h5416g» ∧
  MatthewBirth.kings.head? = some Catalog.solomon ∧ Catalog.«nathan-h5416g» ≠ Catalog.solomon := by
  decide

/-! Luk.3.34 Luk.3.35 Luk.3.36 Luk.3.37 Luk.3.38 Gen.11.10 Gen.11.11 Gen.11.12 Gen.11.13 Gen.11.14 | terah nahor-h5152g serug reu peleg eber shelah cainan arpachshad shem noah lamech methuselah enoch jared mahalalel kenan enosh seth adam | Where does Luke put Cainan between Sale and Arphaxad?
Luke includes a Cainan between Sale and Arphaxad. Genesis 11 in this edition places them together. Removing the first Cainan in Luke produces the order of the four named generations in Genesis when reversed. It leaves the earlier Cainan between Malaleel and Henos untouched. -/
theorem cainan :
    toAdam.take 7 = [Catalog.terah,Catalog.«nahor-h5152g»,Catalog.serug,Catalog.reu,Catalog.peleg,Catalog.eber,Catalog.shelah] ∧
  (toAdam.drop 7).take 7 = [Catalog.cainan,Catalog.arpachshad,Catalog.shem,Catalog.noah,Catalog.lamech,Catalog.methuselah,Catalog.enoch] ∧
  toAdam.drop 14 = [Catalog.jared,Catalog.mahalalel,Catalog.kenan,Catalog.enosh,Catalog.seth,Catalog.adam] ∧
  (((toAdam.drop 5).take 5).erase Catalog.cainan).reverse = [Catalog.shem,Catalog.arpachshad,Catalog.shelah,Catalog.eber] ∧
  Catalog.kenan ∈ toAdam.erase Catalog.cainan ∧ Catalog.kenan ≠ Catalog.cainan := by
  decide

/-! Luk.3.23 Luk.3.24 Luk.3.25 Luk.3.26 Luk.3.27 Luk.3.28 Luk.3.29 Luk.3.30 Luk.3.31 Luk.3.32 Luk.3.33 Luk.3.34 Luk.3.35 Luk.3.36 Luk.3.37 Luk.3.38 | jesus adam | How many people are counted if the subject and Adam are both included?
Count Jesus at the beginning and Adam at the end. The closing words “of God” are outside this list of human names. The five segments give 76 people at distinct keys despite repeated spellings. There are 75 steps between the endpoints. The calculation does not assign durations to generations. -/
theorem count :
    [opening,middle,toNathan,toAbraham,toAdam].map List.length = [8,20,14,14,20] ∧
  line.length = 76 ∧ line.Nodup ∧ line.head? = some Catalog.jesus ∧ line.getLast? = some Catalog.adam ∧
  (line.zip line.tail).length = 75 := by
  decide

end Bible.LukeDescent

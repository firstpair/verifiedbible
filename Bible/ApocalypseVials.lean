import Bible.Catalog
import Bible.Apocalypse

namespace Bible.ApocalypseVials

/-! Rev.16.1 Rev.16.2 Rev.16.3 Rev.16.4 Rev.16.8 Rev.16.10 Rev.16.12 Rev.16.17 |  | At which positions do the vials reach the sea, the freshwater sources and the Euphrates?
The instruction is given to seven angels. The sea and rivers are consecutive targets. The river named individually comes after the sun and the seat of the beast. Numbering from one places the three water targets at two, three and six. -/
theorem sequence :
    let order := ["earth","sea","rivers and springs","sun","seat of the beast","Euphrates","air"]
  let water := ["sea","rivers and springs","Euphrates"]
  order.length = 7 ∧ order.Nodup ∧ water.map (fun x => order.idxOf x + 1) = [2,3,6] := by
  decide

/-! Rev.16.2 Rev.13.16 Rev.13.17 |  | Who is included in the description of those wounded by the first vial?
Those marked and those who worship the image are both named. If someone belongs to either class the two applications of the judgment give the wound. The two descriptions need not be exclusive or identical. -/
theorem wound (marked worships wounded : Nat → Prop)
    (one : ∀ x, marked x → wounded x)
    (two : ∀ x, worships x → wounded x) : ∀ x, ¬ wounded x → ¬ marked x ∧ ¬ worships x := by
  exact fun x h => ⟨fun m => h (one _ m),fun a => h (two _ a)⟩

/-! Rev.16.3 Rev.8.8 Rev.8.9 |  | Can the fraction of sea life lost in the trumpet vision be substituted into the second vial?
To compare the two reports, suppose the same positive number of living creatures was counted in each. With a third lost at the trumpet and every one lost at the vial, the latter loss is strictly greater. This comparison of scopes does not assert that the two visions share a population. -/
theorem sea (living third allLost : Nat)
    (existsLife : 0 < living)
    (trumpet : living = 3 * third)
    (vial : allLost = living) : third < allLost ∧ third ≠ allLost := by
  have h := Apocalypse.sea _ _ trumpet
  omega

/-! Rev.16.4 Rev.16.5 Rev.16.6 Rev.16.7 | angel-waters | What connects the angel of the waters with the answer from the altar?
The angel speaks after the rivers and springs change. The reason given joins the shedding of blood to the drink received. The voice from the altar concurs in the verdict. Applying the earlier conditional argument to this speaker yields the two affirmations together. -/
theorem waters (namesJust : Talmud.Person → Prop)
    (blood drink agrees : Prop)
    (reason : blood ∧ drink → namesJust Catalog.«angel-waters»)
    (charge : blood)
    (result : drink)
    (answer : namesJust Catalog.«angel-waters» → agrees) :
    namesJust Catalog.«angel-waters» ∧ agrees := by
  have h := (Apocalypse.judgment _ _ _ reason charge result).1
  exact ⟨h,answer h⟩

/-! Rev.16.8 Rev.16.9 Rev.16.10 Rev.16.11 Rev.16.21 |  | Which judgments are followed by explicit failures to repent, and where is blasphemy repeated?
Heat and darkness are followed by statements of blasphemy and failure to repent. Blasphemy recurs when hail falls. Recording the two lists of explicit reactions keeps a silence about repentance in the final line from becoming a report of repentance. -/
theorem responses :
    let blasphemy := [4,5,7]
  let refusal := [4,5]
  blasphemy.filter refusal.contains = [4,5] ∧ blasphemy.filter (fun x => !refusal.contains x) = [7] := by
  decide

/-! Rev.16.12 Rev.16.13 Rev.16.14 Rev.16.16 | euphrates kings-east megiddo | Is making a way for the kings the same event as gathering them at the named place?
The Euphrates is dried to prepare a way for the kings from the east. The spirits go to kings throughout the earth. The gathering then has the Hebrew place name Armagedon, indexed by the Megiddo entry. An available route alone would not imply that every king arrived by that route. -/
theorem way (prepares : Catalog.Entry → Catalog.Entry → Prop)
    (assembly : Catalog.Entry)
    (way : prepares Catalog.euphrates Catalog.«kings-east»)
    (place : assembly = Catalog.megiddo) :
    prepares Catalog.euphrates Catalog.«kings-east» ∧ assembly ≠ Catalog.euphrates ∧ ¬ (∀ route arrive : Prop, route → arrive) := by
  refine ⟨way,?_,?_⟩
  · rw [place]
    decide
  · exact fun h => h True False trivial

/-! Rev.16.13 Rev.16.14 Rev.19.20 | satan false-prophet-rev | Which three speakers supply the spirits and which two are taken together later?
The dragon, the beast and the false prophet have separate places in the list of mouths. The seizure later concerns the beast and the false prophet. Comparing the roles leaves the dragon outside that pair. The text at the mouths does not specify a new personal name for the prophet. -/
theorem mouths :
    let mouths := [Catalog.satan.slug,"beast",Catalog.«false-prophet-rev».slug]
  let seized := ["beast",Catalog.«false-prophet-rev».slug]
  mouths.length = 3 ∧ mouths.Nodup ∧ mouths.filter seized.contains = seized ∧ mouths.filter (fun k => !(seized.contains k)) = [Catalog.satan.slug] := by
  decide

/-! Rev.16.15 Rev.16.16 Rev.16.17 |  | What does the intervening blessing require while the gathering is described?
The saying comes between the errand of the spirits and the gathering. It associates blessing with watching and keeping one's garments. With one condition given, failing to receive the promised blessing would exclude the other. The timing of the arrival is left open. -/
theorem watch (watches clothed blessed : Prop)
    (promise : watches ∧ clothed → blessed) :
    ¬ blessed → (watches → ¬ clothed) ∧ (clothed → ¬ watches) := by
  grind

/-! Rev.16.17 Rev.16.18 Rev.16.19 Rev.16.20 Rev.16.21 | gentile babylon | What is divided into three when the seventh vial is poured out?
The city is divided into parts, the cities of the Gentiles fall, Babylon is remembered and the islands flee. These are four predicates. Counting parts of the first city supplies no count for the cities or the islands. Two different positive counts satisfy the same constraint on the parts. -/
theorem earthquake (fallenCities remembered : Catalog.Entry → Prop)
    (report : fallenCities Catalog.gentile ∧ remembered Catalog.babylon)
    (parts : Nat)
    (division : parts = 3) :
    fallenCities Catalog.gentile ∧ remembered Catalog.babylon ∧ ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a < parts ∧ parts < b := by
  exact ⟨report.1,report.2,1,4,by omega⟩

end Bible.ApocalypseVials

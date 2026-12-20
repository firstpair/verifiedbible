import Bible.Catalog
import VerifiedTalmud.CherubimFacing
import VerifiedTalmud.PaintedCherubimSecondTemple

namespace Bible.FiguresAtTheArk

def article (k : Catalog.Entry) := if k = Catalog.cherubim then "הכרבים" else ""

/-! Gen.3.24 Exo.37.7 Exo.37.8 Exo.37.9 | cherubim | Does the plural in the garden establish the same number as the pair on the ark?
In Genesis the name follows the place and object marker. The way to the tree is to be guarded. In Exodus the maker is explicitly said to make two and to set one at either end. The comparison tests for the written numeral and the repeated word for one. -/
theorem guard :
    let garden := ["מקדם","לגן","עדן","את","הכרבים","ואת","להט","החרב","המתהפכת",
      "לשמר","את","דרך","עץ","החיים"]
    let work := ["ויעש","שני","כרבים","זהב","מקשה"]
    let sides := ["כרוב","אחד","מקצה","מזה","וכרוב","אחד","מקצה","מזה"]
    garden[4]? = some (article Catalog.cherubim) ∧ "שני" ∉ garden ∧
      work[1]? = some "שני" ∧ sides.count "אחד" = 2 ∧
      sides.drop 5 = (sides.drop 1).take 3 := by
  decide

/-! Exo.37.7 Exo.37.8 Num.7.89 | cherubim | Where can the voice heard by Moses be located relative to the two ends?
The two figures stand at opposite ends of the cover. The voice is heard from above the cover between them. On a line with the first end as origin, the two distances are positive and sum to the full width. No midpoint is required. -/
theorem between (edge : Catalog.Entry → Bool → Nat)
    (voice : Nat)
    (origin : edge Catalog.cherubim false = 0) :
    edge Catalog.cherubim false < voice ∧ voice < edge Catalog.cherubim true ↔
      ∃ left right : Nat, 0 < left ∧ 0 < right ∧ voice = left ∧ left + right = edge Catalog.cherubim true := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨voice,edge Catalog.cherubim true - voice,by omega,by omega,rfl,by omega⟩
  · rintro ⟨l,r,hl,hr,h,e⟩
    omega

/-! Exo.37.9 2Ch.3.13 | cherubim | What position lies strictly between facing outward and facing one another in the second reading?
The tabernacle description says each toward the other. The temple description has the faces toward the house. The discussion also offers a turned position. With its three numerical assignments only that intermediate position satisfies both strict inequalities. -/
theorem faces (direction : Catalog.Entry → Nat) :
    let d := direction Catalog.cherubim
    (0 < d ∧ d < 2) ↔ d = 1 := by
  dsimp only
  constructor
  · omega
  · intro h
    exact (Talmud.CherubimFacing.consequence 0 2 (direction Catalog.cherubim)).2 rfl rfl h

/-! 1Sa.4.4 2Sa.6.2 1Ch.13.6 | cherubim | How do the three ark journeys vary the Hebrew title?
The account from Silo and that of David in Samuel have the same two unpointed words following “of hosts”. The parallel in Chronicles has fuller spellings of both words. Removing the extra vav from each yields the two shorter forms. -/
theorem fetching :
    let silo := ["יהוה","צבאות","ישב","הכרבים"]
    let david := ["יהוה","צבאות","ישב","הכרבים","עליו"]
    let parallel := ["יהוה","יושב","הכרובים","אשר","נקרא","שם"]
    let short := fun (s : String) => String.ofList (s.toList.filter (· != 'ו'))
    silo.drop 2 = (david.drop 2).take 2 ∧ (parallel.drop 1).take 2 ≠ silo.drop 2 ∧
      ((parallel.drop 1).take 2).map short = ["ישב",article Catalog.cherubim] := by
  decide

/-! 2Ki.19.15 Isa.37.16 Dan.3.55 2Sa.22.11 | cherubim | What distinguishes the prayer of Ezechias and the hymn about the depths from David’s song of flight?
The two prayers and the praise in the furnace use the seated image. In the song the rider flies. The Hebrew song has כרוב in the singular where Douay has cherubims. The two prayers have the same six words beginning with the God of Israel. -/
theorem depths :
    let kings := ["יהוה","אלהי","ישראל","ישב","הכרבים","אתה","הוא"]
    let prophet := ["יהוה","צבאות","אלהי","ישראל","ישב","הכרבים","אתה","הוא"]
    let song := ["וירכב","על","כרוב","ויעף","וירא","על","כנפי","רוח"]
    kings.drop 1 = prophet.drop 2 ∧ kings[4]? = some (article Catalog.cherubim) ∧
      song[2]? ≠ kings[4]? ∧ song.drop 6 = ["כנפי","רוח"] := by
  decide

/-! 1Ki.6.23 1Ki.6.24 1Ki.6.25 1Ki.6.26 1Ki.6.27 1Ki.6.28 2Ch.3.10 2Ch.3.11 2Ch.3.12 2Ch.3.13 | cherubim | How do the wing lengths account for the full width in both accounts of Solomon’s temple?
Each figure has two equal wings. The two outer tips touch opposite walls and the other two tips meet. For four equal wings with no gap or overlap the recorded twenty cubits force each wing to be five cubits. The height of ten equals one span. -/
theorem span (wing height : Catalog.Entry → Nat)
    (tall : height Catalog.cherubim = 10) :
    4 * wing Catalog.cherubim = 20 ↔ wing Catalog.cherubim = 5 ∧ 2 * wing Catalog.cherubim = height Catalog.cherubim := by
  omega

/-! 1Ki.6.29 1Ki.6.32 1Ki.6.35 2Ch.3.7 2Ch.3.14 | cherubim | Can wall figures remain visible if the figures on the ark are absent?
Kings records carvings on walls and doors. Chronicles also mentions the veil. The discussion of a later temple separates the figures attached to the ark from wall figures. In that two-source model the absence of the former leaves precisely the latter as a means of display. -/
theorem surfaces (walls : Catalog.Entry → Bool) :
    Talmud.PaintedCherubimSecondTemple.shown false (walls Catalog.cherubim) = true ↔
      walls Catalog.cherubim = true := by
  exact (Talmud.PaintedCherubimSecondTemple.textualCase _).2

/-! 1Ki.7.29 1Ki.7.36 | cherubim | Which figures recur in the two descriptions of the bases of the lavers?
One list has lions, oxen and cherubim. The list on the brass plates and corners has cherubim, lions and palms. Reading in the first order gives two common members, and the second reverses them. -/
theorem lavers :
    let animal := fun s => (Sum.inl s : Sum String Catalog.Entry)
    let figure := Sum.inr Catalog.cherubim
    let ledges := [animal "lion",animal "ox",figure]
    let plates := [figure,animal "lion",animal "palm"]
    ledges.filter plates.contains = [animal "lion",figure] ∧
      plates.filter ledges.contains = (ledges.filter plates.contains).reverse := by
  decide

/-! 1Ch.28.18 1Ki.8.6 1Ki.8.7 2Ch.5.7 2Ch.5.8 | cherubim | Does the account of placing the ark go beyond the plan of the chariot?
David’s provision of gold names the spreading wings and the covered ark. At the installation both Kings and Chronicles include the staves under the wings. That fuller inventory entails the first claim, and the shorter inventory alone leaves the staves undecided. -/
theorem covered (covers : Catalog.Entry → String → Prop) :
    ((∀ x ∈ ["ark","staves"], covers Catalog.cherubim x) ↔
       covers Catalog.cherubim "ark" ∧ covers Catalog.cherubim "staves") ∧
      ∃ c : Catalog.Entry → String → Prop, c Catalog.cherubim "ark" ∧ ¬ c Catalog.cherubim "staves" := by
  refine ⟨by simp,fun _ s => s = "ark",rfl,by decide⟩

end Bible.FiguresAtTheArk

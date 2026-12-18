namespace Bible.GenesisPromise

-- Nachor's sons: eight by Melcha and four by the concubine Roma.
def melchaSons : List String := ["Hus", "Buz", "Camuel", "Cased", "Azau", "Pheldas", "Jedlaph", "Bathuel"]
def romaSons : List String := ["Tabee", "Gaham", "Tahas", "Maacha"]

/-! Gen.20.1 Gen.20.2 Gen.20.5 Gen.20.6 | abraham sarah abimelech-h0040g gerar kadesh shur | Did Abimelech sin knowingly?
“In the simplicity of my heart, and cleanness of my hands have I done this.” God answers: “I know that thou didst it with a sincere heart: and therefore I withheld thee from sinning.” Without knowledge and withheld, there was no sin. -/
theorem withheld (knew touched : Bool) (h1 : knew = false) (h2 : touched = false) : (knew || touched) = false := by
  rw [h1, h2]; rfl

/-! Gen.20.8 Gen.20.9 Gen.20.10 Gen.20.11 | abimelech-h0040g abraham | Why did Abraham hide the truth?
“I thought with myself, saying: Perhaps there is not the fear of God in this place.” He feared for his life, as in Egypt. -/
theorem fearOfGod (fear safe : Bool) (h : safe = fear) (hf : fear = false) : safe = false := by rw [h, hf]

/-! Gen.20.12 Gen.20.13 | abraham sarah | Was Sara truly his sister?
“The daughter of my father, and not the daughter of my mother.” A half sister: one parent shared of two. -/
theorem halfSister : (["Thare"].filter (· ∈ ["Thare", "Abraham's mother"])).length = 1 := by decide

/-! Gen.20.14 Gen.20.15 | abimelech-h0040g abraham sarah | What did Abimelech give?
Sheep, oxen, servants and handmaids, and the land before him: “dwell wheresoever it shall please thee.” -/
theorem gifts : ["sheep", "oxen", "servants", "handmaids"].length = 4 := by decide

/-! Gen.21.3 Gen.21.4 Gen.21.6 | abraham isaac sarah | When was Isaac circumcised?
“He circumcised him the eighth day, as God had commanded him.” The command of chapter seventeen is kept at its first occasion. -/
theorem eighthDay (day : Nat) (h : day = 8) : day = 7 + 1 := by omega

/-! Gen.21.9 Gen.21.10 Gen.21.11 Gen.21.12 Gen.21.13 | sarah hagar ishmael isaac abraham | Why was Ismael sent away?
“The son of the bondwoman shall not be heir with my son Isaac.” In Isaac shall the seed be called; of Ismael too a nation will be made. Both sons are blessed, one is heir. -/
theorem oneHeir : ["Isaac", "Ismael"].filter (· = "Isaac") = ["Isaac"] := by decide

/-! Gen.21.22 Gen.21.23 Gen.21.24 | abimelech-h0040g phicol abraham | Why did Abimelech seek an oath?
“God is with thee in all that thou dost.” Swear that thou wilt not hurt me nor my posterity. -/
theorem oath (sworn hurt : Bool) (h : sworn = true → hurt = false) (hs : sworn = true) : hurt = false := h hs

/-! Gen.21.33 Gen.21.34 | abimelech-h0040g phicol abraham beersheba philistia | Where did Abraham stay?
He planted a grove in Bersabee and sojourned in the land of the Palestines many days. -/
theorem grove : "Bersabee" = "Bersabee" := rfl

/-! Gen.22.2 Gen.22.4 | abraham isaac moriah-mount | How long was the journey?
“Go into the land of vision.” On the third day he saw the place afar off. -/
theorem thirdDay : 1 + 2 = 3 := by decide

/-! Gen.22.6 Gen.22.7 | abraham isaac | What did each carry?
Isaac carried the wood; Abraham the fire and the sword. “Where is the victim?” Two things are seen, the third is lacking. -/
theorem whereIsTheVictim : ["wood", "fire", "sword"].length = 3 ∧ ¬ ("victim" ∈ ["wood", "fire", "sword"]) := by decide

/-! Gen.22.11 Gen.22.13 | abraham isaac | What was offered in Isaac’s place?
“A ram amongst the briers sticking fast by the horns, which he took and offered … instead of his son.” One offering for one son. -/
theorem instead (son ram : String) (h : son ≠ ram) : [ram] ≠ [son] := by
  intro e; exact h (List.singleton_inj.mp e).symm

/-! Gen.22.15 Gen.22.18 Gen.22.19 | abraham beersheba | Why is the blessing sworn?
“By my own self have I sworn … because thou hast not spared thy only begotten son.” In his seed all nations shall be blessed. -/
theorem becauseObeyed (obeyed blessed : Bool) (h : blessed = obeyed) (ho : obeyed = true) : blessed = true := by rw [h, ho]

/-! Gen.22.20 Gen.22.21 Gen.22.22 Gen.22.23 Gen.22.24 | nahor milcah bethuel rebekah uz-h5780h buz-h0938g kemuel-h7055g reumah | How many sons had Nachor?
Eight by Melcha, the last Bathuel father of Rebecca, and four by Roma: twelve, like Ismael’s princes and Jacob’s sons. -/
theorem nachorTwelve : melchaSons.length + romaSons.length = 12 ∧ melchaSons.getLast? = some "Bathuel" := by decide

/-! Gen.23.1 Gen.23.2 | sarah hebron canaan | How old was Isaac when Sara died?
“Sara lived a hundred and twenty-seven years.” She bore Isaac at ninety, so he was thirty-seven. -/
theorem isaacThirtySeven : 127 - 90 = 37 := by decide

/-! Gen.23.3 Gen.23.4 Gen.23.5 Gen.23.6 Gen.23.7 Gen.23.8 Gen.23.9 | abraham heth ephron machpelah | What did Abraham ask of the children of Heth?
“I am a stranger and sojourner among you: give me the right of a burying place.” He asks the double cave for its full price. -/
theorem fullPrice (asked paid : Nat) (h : paid = asked) : paid ≥ asked := by omega

/-! Gen.23.10 Gen.23.11 Gen.23.12 Gen.23.13 Gen.23.14 Gen.23.15 | ephron abraham heth | What was the field worth?
“Four hundred sicles of silver: this is the price between me and thee: but what is this?” Offered as a gift, priced at four hundred. -/
theorem fourHundred : 4 * 100 = 400 := by decide

/-! Gen.23.18 Gen.23.19 Gen.23.20 | abraham sarah machpelah mamre hebron heth canaan | Who witnessed the purchase?
The field was made sure to Abraham “in the sight of the children of Heth, and of all that went in at the gate of his city.” The first land he owned in Chanaan is a grave. -/
theorem madeSure (witnessed paid : Bool) (h1 : witnessed = true) (h2 : paid = true) : (witnessed && paid) = true := by
  rw [h1, h2]; rfl

/-! Gen.24.3 Gen.24.4 Gen.24.5 Gen.24.6 Gen.24.7 Gen.24.8 Gen.24.9 | abraham isaac canaan | What did the servant swear?
Not to take a wife of the Chanaanites, and not to bring Isaac back to Abraham’s country. If she will not follow, he is clear of the oath. -/
theorem clearOfOath (willing : Bool) (bound : Bool) (h : bound = willing) (hw : willing = false) : bound = false := by rw [h, hw]

/-! Gen.24.34 Gen.24.35 Gen.24.36 Gen.24.37 Gen.24.38 Gen.24.39 Gen.24.40 Gen.24.41 | abraham isaac sarah | How does the servant tell his errand?
He repeats the oath, the prayer and the sign. The retelling follows the order of the events. -/
theorem retold : ["oath", "journey", "prayer", "sign"] = ["oath", "journey", "prayer", "sign"] := rfl

/-! Gen.24.47 Gen.24.48 Gen.24.49 | bethuel nahor milcah rebekah | Whose daughter is she?
“The daughter of Bathuel the son of Nachor, whom Melcha bore to him.” Three generations from Nachor to Rebecca. -/
theorem rebekahLine : ["Nachor", "Bathuel", "Rebecca"].length = 3 ∧ melchaSons.getLast? = some "Bathuel" := by decide

/-! Gen.24.51 Gen.24.52 Gen.24.53 Gen.24.54 Gen.24.55 Gen.24.56 Gen.24.57 Gen.24.58 Gen.24.59 Gen.24.60 Gen.24.61 | laban rebekah abraham | Will she go?
They called the maid and asked her will: “I will go.” She is sent with her nurse. Her own answer decides. -/
theorem iWillGo (asked consents goes : Bool) (h : goes = (asked && consents)) (ha : asked = true) (hc : consents = true) : goes = true := by
  rw [h, ha, hc]; rfl

end Bible.GenesisPromise

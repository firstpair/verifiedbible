import Bible.Catalog

namespace Bible.HiddenImages

def marked (k : Catalog.Entry) := if k = Catalog.teraphim then "התרפים" else ""

def joined (k : Catalog.Entry) := if k = Catalog.teraphim then "ותרפים" else ""

/-! Gen.31.19 Gen.31.34 Gen.31.35 | teraphim | What word survives all three stages of Rachel’s concealment in Hebrew?
In Douay the last sentence says only that the search was in vain. In Hebrew the object in the theft and the hiding reappears at the very end of the search. The three windows start with the action in each clause. -/
theorem search :
    let theft := ["ותגנב","רחל","את","התרפים","אשר","לאביה"]
    let hiddenLine := ["לקחה","את","התרפים","ותשמם","בכר","הגמל"]
    let search := ["ויחפש","ולא","מצא","את","התרפים"]
    (theft.drop 2).take 2 = ["את",marked Catalog.teraphim] ∧
      (hiddenLine.drop 1).take 2 = search.drop 3 ∧ search.drop 3 = ["את",marked Catalog.teraphim] := by
  decide

/-! Gen.31.19 Gen.31.34 Gen.31.35 | teraphim laban | Can Laban’s failure to find the stolen objects establish that they were absent?
Rachel’s possession and Laban’s unsuccessful search occur together. Those premises exclude any rule that his search found every stolen object present. -/
theorem searched (stolen here : Catalog.Entry → Prop)
    (found : Talmud.Person → Catalog.Entry → Prop)
    (theft : stolen Catalog.teraphim)
    (hidden : here Catalog.teraphim)
    (missed : ¬ found Catalog.laban Catalog.teraphim) :
    ¬ ∀ o, stolen o → here o → found Catalog.laban o := by
  exact fun h => missed (h _ theft hidden)

/-! Jdg.17.5 Jdg.18.14 Jdg.18.17 Jdg.18.18 Jdg.18.20 | teraphim | What remains together as the inventory of Micah’s house changes?
The pair in the first notice opens the list reported by the spies. The graven image precedes that pair in the two accounts of the seizure. It comes after them when the priest takes the objects, where the molten image drops from the list. Douay alternates theraphim and idols. -/
theorem order :
    let first := ["ephod","theraphim"]
    let report := ["ephod","theraphim","graven","molten"]
    let taking := ["graven","ephod","theraphim","molten"]
    let answer := ["graven","ephod","idols","molten"]
    let priest := ["ephod","idols","graven"]
    let norm := fun (l : List String) => l.map fun w =>
      if w = "theraphim" ∨ w = "idols" then marked Catalog.teraphim else w
    norm first = (norm report).take 2 ∧ norm taking = norm answer ∧
      ((norm taking).drop 1).take 2 = norm first ∧
      norm priest = (norm report).take 3 ∧ "molten" ∉ norm priest := by
  decide

/-! Jdg.17.5 Hos.3.4 | teraphim | Does the last pair in the catalogue of absences match the pair made by Micah?
The last words of the Hebrew catalogue put a privative before the ephod and attach the conjunction to teraphim. The last two terms match what is made in Judges. Douay repeats “without” for each. -/
theorem withoutBoth :
    let made := ["ויעש","אפוד","ותרפים"]
    let close := ["מצבה","ואין","אפוד","ותרפים"]
    close.drop 2 = made.drop 1 ∧ made.drop 1 = ["אפוד",joined Catalog.teraphim] ∧
      close[1]? = some "ואין" := by
  decide

/-! 1Sa.19.12 1Sa.19.13 1Sa.19.16 | teraphim | Which details remain when the messengers come in after David escapes?
Michol puts the image on the bed. The notice of discovery again locates it on the bed and mentions the goat hair. Douay uses a singular image for the Hebrew form in both places. -/
theorem bed :
    let placed := ["ותקח","מיכל","את","התרפים","ותשם","אל","המטה","ואת","כביר","העזים"]
    let seen := ["ויבאו","המלאכים","והנה","התרפים","אל","המטה","וכביר","העזים","מראשתיו"]
    placed[3]? = some (marked Catalog.teraphim) ∧ seen[3]? = placed[3]? ∧
      (placed.drop 5).take 2 = (seen.drop 4).take 2 ∧ placed[9]? = seen[7]? := by
  decide

/-! 1Sa.15.23 2Ki.23.24 Zec.10.2 | teraphim | Does the same Hebrew designation always have the same role in the sentence?
Samuel compares refusal to idol worship. The account of Josias names an object of removal. Zacharias portrays the idols as speaking. In the three excerpts the term follows a conjunction, follows an object marker, or stands before the verb of speech. -/
theorem contexts :
    let samuel := ["ואון","ותרפים","הפצר"]
    let josias := ["ואת","התרפים","ואת","הגללים"]
    let prophet := ["כי","התרפים","דברו","און"]
    samuel[1]? = some (joined Catalog.teraphim) ∧ josias.take 2 = ["ואת",marked Catalog.teraphim] ∧
      (prophet.drop 1).take 2 = [marked Catalog.teraphim,"דברו"] ∧ samuel[1]? ≠ prophet[1]? := by
  decide

/-! Ezk.21.21 Ezk.21.22 | teraphim | Can the three inquiries at the fork be put in one-to-one correspondence with the two roads?
The king of Babylon shuffles arrows, consults images and examines entrails. The Hebrew address is 21:26. Whatever choice of road each procedure might suggest, at least two choices coincide when there are just two roads. -/
theorem fork (arrows entrails : Bool)
    (inquiry : Catalog.Entry → Bool) :
    arrows = inquiry Catalog.teraphim ∨ arrows = entrails ∨ inquiry Catalog.teraphim = entrails := by
  cases arrows <;> cases entrails <;> cases inquiry Catalog.teraphim <;> decide

end Bible.HiddenImages

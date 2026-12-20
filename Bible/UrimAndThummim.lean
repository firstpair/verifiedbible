import Bible.Catalog
import VerifiedTalmud.WhoInquiresOfTheUrim
import VerifiedTalmud.ShameAndSaulAtEndor

namespace Bible.UrimAndThummim

def article (k : Catalog.Entry) :=
    if k = Catalog.urim then "האורים" else if k = Catalog.thummim then "התמים" else ""

def pairedTerms (first second : Catalog.Entry) := ["את", article first, "ואת", article second]

/-! Exo.28.30 Lev.8.8 | urim thummim | Is the order of the two terms the same in the instruction and in the vesting of Aaron?
The Hebrew sequence begins after the word for judgment in the command. In the account of the vesting it ends the verse. Douay gives Doctrine and Truth. Keeping the particles in the comparison tests the order as well as the terms. -/
theorem order :
    let command := ["ונתת","אל","חשן","המשפט","את","האורים","ואת","התמים","והיו","על","לב","אהרן"]
    let vesting := ["וישם","עליו","את","החשן","ויתן","אל","החשן","את","האורים","ואת","התמים"]
    (command.drop 4).take 4 = pairedTerms Catalog.urim Catalog.thummim ∧
      vesting.drop 7 = pairedTerms Catalog.urim Catalog.thummim ∧
      vesting.drop 7 ≠ pairedTerms Catalog.thummim Catalog.urim := by
  decide

def possessive (k : Catalog.Entry) :=
    if k = Catalog.urim then "ואוריך" else if k = Catalog.thummim then "תמיך" else ""

/-! Exo.28.30 Deu.33.8 | urim thummim | What changes in the blessing of Levi before the waters of contradiction?
The possessive forms put Thummim first. In Douay the pair becomes perfection and doctrine. The reversal occurs before the two descriptions of testing. The Hebrew selection keeps the words for testing and the waters in place. -/
theorem blessing :
    let verse := ["וללוי","אמר","תמיך","ואוריך","לאיש","חסידך","אשר","נסיתו","במסה","תריבהו","על","מי","מריבה"]
    (verse.drop 2).take 2 = ([Catalog.urim,Catalog.thummim].reverse.map possessive) ∧
      verse[8]? = some "במסה" ∧ verse.drop 11 = ["מי","מריבה"] := by
  decide

/-! Num.27.18 Num.27.21 | urim eleazar | Who consults for Joshua, and which requests go through that priest in the discussion?
The appointment names Joshua. The consultation names Eleazar and the Hebrew phrase ends with Urim. The three numbered cases in the discussion are the king, the priest anointed for war and the Sanhedrin. The private case, numbered zero, is excluded. -/
theorem askers (n : Nat) :
    ((Talmud.WhoInquiresOfTheUrim.words.drop 22).take 1 = [article Catalog.urim] ∧
       Talmud.WhoInquiresOfTheUrim.inquiresThrough 0 = none ∧
       Talmud.WhoInquiresOfTheUrim.inquiresThrough n = some Catalog.eleazar) ↔
      1 ≤ n ∧ n ≤ 3 := by
  have word : (Talmud.WhoInquiresOfTheUrim.words.drop 22).take 1 = [article Catalog.urim] := by decide
  rw [and_iff_right word, and_iff_right Talmud.WhoInquiresOfTheUrim.consequence.2.2.2]
  unfold Talmud.WhoInquiresOfTheUrim.inquiresThrough
  split <;> simp_all <;> decide

/-! Num.27.21 1Sa.28.6 | saul urim | Does authorization to inquire guarantee a reply?
Eleazar is to consult for Joshua. The account of Saul reports an inquiry without an answer. In a model with that failed request there can be no universal implication from inquiry to answer, even if another request receives one. -/
theorem permission (asks answered : Talmud.Person → Catalog.Entry → Prop)
    (request : asks Catalog.saul Catalog.urim)
    (silence : ¬ answered Catalog.saul Catalog.urim) :
    ¬ (∀ p, asks p Catalog.urim → answered p Catalog.urim) := by
  exact fun h => silence (h _ request)

def forms (k : Catalog.Entry) :=
    if k = Catalog.urim then ["אורים","האורים","באורים","לאורים","ואוריך"]
    else if k = Catalog.thummim then ["התמים","תמיך","ולתמים","ותומים"] else []

/-! 1Sa.14.41 1Sa.14.42 | urim | Does the Hebrew line about the selection of Saul and Jonathan spell out Urim?
STEP indexes this request by its subject. Douay gives two alternatives in the prayer for a sign. The shorter Hebrew text has “give tamim” and names the selected pair. The unpointed spelling alone does not settle the interpretation of tamim. -/
theorem sign :
    let line := ["ויאמר","שאול","אל","יהוה","אלהי","ישראל","הבה","תמים","וילכד","יונתן","ושאול","והעם","יצאו"]
    (line.drop 6).take 2 = ["הבה","תמים"] ∧
      (line.drop 9).take 2 = ["יונתן","ושאול"] ∧
      line.any (fun w => (forms Catalog.urim).contains w) = false := by
  decide

/-! 1Sa.28.6 1Sa.28.15 | urim | What drops out when Saul retells his unsuccessful inquiry?
The narrative names dreams, Urim and prophets. Saul mentions the prophets and dreams in his speech to Samuel. The Talmud connects the missing reference to the priests of Nob. The test holds shame fixed and varies the prior act. -/
theorem omission (killed : Bool) :
    ("באורים" ∈ forms Catalog.urim ∧
      Talmud.ShameAndSaulAtEndor.mentionsUrim killed true = false) ↔ killed = true := by
  have h : "באורים" ∈ forms Catalog.urim := by decide
  rw [and_iff_right h]
  obtain ⟨yes,no⟩ := Talmud.ShameAndSaulAtEndor.consequence.2
  cases killed
  · rw [no]
    decide
  · rw [yes]
    decide

/-! Ezr.2.63 Neh.7.65 | urim thummim | Are the closing words of the two rulings on priestly food identical?
The two texts put the same pair in the same order after the expected priest. The second member differs in spelling and in the attached preposition. The final Douay words also differ, “perfect” and “skillful”. -/
theorem awaiting :
    let ezra := ["כהן","לאורים","ולתמים"]
    let nehemiah := ["הכהן","לאורים","ותומים"]
    ezra[1]? = nehemiah[1]? ∧ "לאורים" ∈ forms Catalog.urim ∧
      ezra[2]? ≠ nehemiah[2]? ∧ ["ולתמים","ותומים"].all (forms Catalog.thummim).contains = true := by
  decide

/-! Ezr.2.62 Ezr.2.63 Neh.7.64 Neh.7.65 | urim thummim | Does the ban until a priest stands up grant permission afterward by itself?
The records fail to establish the genealogy. Each governor’s ruling excludes eating until the specified priest is present. A case in which the priest arrives and permission is still withheld satisfies that one direction of the ruling. -/
theorem untilThen (present : Catalog.Entry → Prop)
    (both : present Catalog.urim ∧ present Catalog.thummim) :
    ∃ eats : Prop, (eats → present Catalog.urim ∧ present Catalog.thummim) ∧ ¬ eats ∧ present Catalog.urim ∧ present Catalog.thummim := by
  exact ⟨False, False.elim, id, both⟩

end Bible.UrimAndThummim

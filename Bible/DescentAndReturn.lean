import Bible.Catalog
import VerifiedTalmud.ThreeEntrancesInEruvin
import VerifiedTalmud.SevenNamesOfGehenna

namespace Bible.DescentAndReturn

def term (k : Catalog.Entry) := if k = Catalog.sheol then "שאול" else if k = Catalog.abaddon then "אבדון" else ""

/-! Gen.37.35 Gen.42.38 Gen.44.29 Gen.44.31 Tob.6.15 | sheol | Does the language of descent report a death on each occasion?
Jacob mourns Joseph, fears the loss of Benjamin, and is quoted in the appeal to the ruler. Tobias fears what his own loss would mean for his parents. Conditional descent in grief does not imply that the feared loss has occurred. -/
theorem grief (feared : Prop)
    (descends : Catalog.Entry → Prop)
    (warning : feared → descends Catalog.sheol) : ¬ descends Catalog.sheol → ¬ feared := by
  exact fun safe loss => safe (warning loss)

/-! Num.16.30 Num.16.33 Jon.2.3 | sheol | How can the descent in the desert and the prayer at sea be counted with the third entrance?
The opening of the ground supplies the desert text. The discussion also lists the sea and Jerusalem. For positive counts at each of those three locations a total of three is equivalent to one entrance at each. The quoted descent ends with the directional form of Sheol. -/
theorem entrances (d s c : Nat)
    (desert : 0 < d)
    (sea : 0 < s)
    (city : 0 < c) :
    ((Talmud.ThreeEntrancesInEruvin.words.drop 25).take 2 = ["חיים",term Catalog.sheol ++ "ה"] ∧
      Talmud.ThreeEntrancesInEruvin.entrances d s c) ↔ d+s+c = 3 := by
  rw [and_iff_right (by decide)]
  exact ⟨(Talmud.ThreeEntrancesInEruvin.textualCase d s c).2,
    fun h => (Talmud.ThreeEntrancesInEruvin.consequence d s c).2 h desert sea city⟩

/-! 1Sa.2.6 Tob.13.2 Job.7.9 | sheol | What happens if the cloud simile in Job is read as a universal ban on return?
Job compares descent with the vanishing of a cloud. Anna and Tobias pair bringing down with bringing up. Instantiating the pair for even one person rules out imposing the unrestricted no-return rule across all three speeches. -/
theorem returning (down up : Talmud.Person → Catalog.Entry → Prop)
    (both : ∃ p, down p Catalog.sheol ∧ up p Catalog.sheol) :
    ¬ ∀ p, down p Catalog.sheol → ¬ up p Catalog.sheol := by
  obtain ⟨p,d,u⟩ := both
  exact fun h => h p d u

/-! 1Ki.2.5 1Ki.2.6 1Ki.2.8 1Ki.2.9 | sheol joab shimei | Are the two instructions about old age equally specific?
For Joab David rules out a peaceful descent. For Semei he speaks of blood. If bloodshed excludes peace, the second manner also satisfies the first restriction. Excluding peace alone does not specify bloodshed. -/
theorem peace (blood peace : Talmud.Person → Catalog.Entry → Prop)
    (exclusive : ∀ p, blood p Catalog.sheol → ¬ peace p Catalog.sheol)
    (first : ¬ peace Catalog.joab Catalog.sheol)
    (second : blood Catalog.shimei Catalog.sheol) :
    ¬ peace Catalog.joab Catalog.sheol ∧ ¬ peace Catalog.shimei Catalog.sheol := by
  exact ⟨first,exclusive _ second⟩

/-! Deu.32.22 2Sa.22.5 2Sa.22.6 Job.24.19 | sheol | Do fire, floods and heat connect to the same image in these three passages?
Deuteronomy’s fire burns to the lowest hell. In the song the floods precede cords and snares. Job speaks of snow waters and heat before the reference to sin. The three Douay phrases begin differently even where their common noun is the same. -/
theorem images :
    let noun := fun (k : Catalog.Entry) => if k = Catalog.sheol then "hell" else ""
    let fire := ["the","lowest","hell"]
    let cords := ["cords","of","hell"]
    let heat := ["sin","even","to","hell"]
    [fire,cords,heat].filterMap List.getLast? = List.replicate 3 (noun Catalog.sheol) ∧
      [fire.head?,cords.head?,heat.head?].Nodup := by
  decide

/-! Est.13.7 Job.21.13 | sheol | Does the timetable in the royal order imply that the order was carried out?
The letter projects the deaths of a group in one day. Job describes a descent in a moment after prosperity. Assigning a common deadline to the people in an order supplies no premise that any execution took place. -/
theorem oneDay (ordered : Catalog.Entry → Nat → Nat → Prop)
    (day : Nat)
    (same : ∀ p, ordered Catalog.sheol p day) :
    ∃ actual : Nat → Option Nat, (∀ p, ordered Catalog.sheol p day) ∧ (∀ p, actual p = none) := by
  exact ⟨fun _ => none,same,fun _ => rfl⟩

/-! Job.11.8 Job.14.13 Job.17.13 Job.17.16 | sheol | Can asking to be hidden until the end of wrath specify an endless stay?
The comparison in chapter eleven treats depth as a limit to knowledge. Job then asks for a hiding place and an appointed time. Later the house and bed express waiting, and rest is posed as a question. A finite interval ending at the appointed time does not give a hiding place forever. -/
theorem hope (enters recalled : Catalog.Entry → Nat)
    (later : enters Catalog.sheol < recalled Catalog.sheol) :
    ∃ hidden : Nat → Prop, hidden (enters Catalog.sheol) ∧ ¬ hidden (recalled Catalog.sheol) ∧
      ∀ t, hidden t ↔ enters Catalog.sheol ≤ t ∧ t < recalled Catalog.sheol := by
  refine ⟨fun t => enters Catalog.sheol ≤ t ∧ t < recalled Catalog.sheol,⟨Nat.le_refl _,later⟩,?_,fun _ => Iff.rfl⟩
  omega

/-! Job.26.6 Job.28.22 Job.31.12 Pro.15.11 Pro.27.20 Jon.2.3 | sheol abaddon | How do Sheol and Abaddon enter the count of seven names?
The list cited in the discussion starts with these two words. Job uses a prefix on Abaddon in the pair, then uses it without the prefix beside death and in the description of fire. Proverbs 15 joins the words with a conjunction. Proverbs 27 has differing written forms under the heading destruction. Adding two descriptions does not merge the first two names. -/
theorem destruction (descriptions : Bool) :
    (Talmud.SevenNamesOfGehenna.gehennaNames.take 2 = [term Catalog.sheol,term Catalog.abaddon] ∧
      Talmud.SevenNamesOfGehenna.countNames descriptions = 9) ↔ descriptions = true := by
  rw [and_iff_right (by decide)]
  obtain ⟨seven,nine⟩ := Talmud.SevenNamesOfGehenna.consequence.2
  cases descriptions
  · rw [seven]
    decide
  · rw [nine]
    decide

/-! Job.26.6 Job.28.22 Job.31.12 Pro.15.11 Pro.27.20 | abaddon sheol | Which of the five passages has the unprefixed spelling of Abaddon?
The comparison keeps the two readings printed in the Hebrew line of Proverbs 27. Neither of them has the exact final letters of the form in Proverbs 15. The Hebrew in Job 28 and 31 has the bare word. -/
theorem forms :
    let job := [["ערום","שאול","נגדו","ואין","כסות","לאבדון"],["אבדון","ומות","אמרו"],
      ["כי","אש","היא","עד","אבדון","תאכל"]]
    let sayings := [["שאול","ואבדון","נגד","יהוה"],["שאול","ואבדה","ואבדו","לא","תשבענה"]]
    job.map (fun line => line.count (term Catalog.abaddon)) = [0,1,1] ∧
      job.head?.map List.getLast? = some (some ("ל" ++ term Catalog.abaddon)) ∧
      sayings.map List.head? = [some (term Catalog.sheol),some (term Catalog.sheol)] ∧
      sayings.map (fun line => line.count ("ו" ++ term Catalog.abaddon)) = [1,0] := by
  decide

/-! Job.33.18 Job.33.22 Job.33.24 Job.33.28 Job.33.30 | sheol abaddon | Does the English word destruction in Job 33 require the name Abaddon?
The five Hebrew forms here contain שחת with either of two prefixes or none. Douay alternates corruption and destruction. The fifth and first use the same form. None matches the unprefixed Abaddon in Job 28. -/
theorem pit :
    let words := ["שחת","לשחת","שחת","בשחת","שחת"]
    let pit := fun (k : Catalog.Entry) => if k = Catalog.sheol then "שחת" else ""
    words.count (pit Catalog.sheol) = 3 ∧ words.eraseDups.length = 3 ∧
      words.head? = words.getLast? ∧ term Catalog.abaddon ∉ words := by
  decide

/-! Psa.93.17 Psa.113.25 | sheol | What word stands behind hell in the two Douay Psalms?
The aligned Hebrew lines are Psalm 94:17 and 115:17. Both use דומה. One speaker would nearly have dwelt there. The other line mentions those going down. Neither Hebrew line contains the exact form שאול. -/
theorem silence :
    let helper := ["לולי","יהוה","עזרתה","לי","כמעט","שכנה","דומה","נפשי"]
    let praise := ["לא","המתים","יהללו","יה","ולא","כל","ירדי","דומה"]
    helper[6]? = praise.getLast? ∧ praise.getLast? = some "דומה" ∧
      term Catalog.sheol ∉ (helper ++ praise) := by
  decide

/-! Pro.1.12 Pro.2.18 Pro.5.5 Pro.7.27 Pro.9.18 | sheol | Which of the warnings link the house or its guests to the final destination?
The first invitation speaks of swallowing a victim alive. The later warnings describe paths, feet and steps, then the way from a house and the fate of its guests. In a model where steps follow that path and the path leads to the depths, the destination follows for every guest who takes it. -/
theorem paths (guest follows : Talmud.Person → Prop)
    (leads : Talmud.Person → Catalog.Entry → Prop)
    (onPath : ∀ p, guest p → follows p)
    (endOfPath : ∀ p, follows p → leads p Catalog.sheol) :
    ∀ p, guest p → leads p Catalog.sheol := by
  exact fun p h => endOfPath _ (onPath p h)

/-! Pro.15.24 Pro.23.14 Ecc.9.3 Ecc.9.10 | sheol | Do the instructions to turn aside or deliver a person imply that no one ever dies?
The upward path and deliverance concern avoiding a danger. Ecclesiastes speaks of an eventual common destination and the need to work now. Avoiding an immediate descent is compatible with a later one. This comparison distinguishes times and makes no claim about the person’s final state. -/
theorem escape (now later : Nat)
    (lt : now < later) :
    ∃ reaches : Nat → Catalog.Entry → Prop, ¬ reaches now Catalog.sheol ∧ reaches later Catalog.sheol := by
  exact ⟨fun t _ => t = later,Nat.ne_of_lt lt,rfl⟩

/-! Pro.27.20 Pro.30.15 Pro.30.16 | sheol abaddon | How many of the four things that never say enough occur in the earlier pair?
The first passage couples hell and destruction in the comparison with the eyes. The later list adds the womb, the earth unsatisfied with water and fire. The two lists share just the first member. -/
theorem thirst :
    let pair : List (Sum Catalog.Entry String) := [.inl Catalog.sheol,.inl Catalog.abaddon]
    let four : List (Sum Catalog.Entry String) := [.inl Catalog.sheol,.inr "womb",.inr "earth",.inr "fire"]
    four.length = 4 ∧ four.Nodup ∧ pair.filter four.contains = [.inl Catalog.sheol] := by
  decide

end Bible.DescentAndReturn

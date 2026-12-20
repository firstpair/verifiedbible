import Bible.Catalog
import VerifiedTalmud.ChosenToStandNotToSit
import VerifiedTalmud.UnderTheElaTreeInEitam

namespace Bible.DutiesOfIsrael

open Talmud

/-! Deu.10.19 Deu.15.12 Deu.15.13 Deu.15.14 Deu.15.15 | egypt hebrews | What duties draw on the experience in Egypt?
Having lived as strangers is given as a reason to love strangers. Release from bondage is recalled when a Hebrew completes six years. For a man or a woman in that case, merely ending the term would leave the duty to supply gifts unmet. -/
theorem strangers (alien freed : Catalog.Entry → Prop)
    (love : Prop)
    (release supply : Catalog.Entry → Nat → Prop)
    (former : alien Catalog.egypt)
    (rescue : freed Catalog.egypt)
    (imitate : alien Catalog.egypt → love)
    (send : freed Catalog.egypt → release Catalog.hebrews (6+1) ∧ supply Catalog.hebrews (6+1)) :
    love ∧ release Catalog.hebrews 7 ∧ supply Catalog.hebrews 7 := by
  exact ⟨imitate former,send rescue⟩

/-! Deu.13.5 Deu.13.6 Deu.13.7 Deu.13.8 Deu.13.9 Deu.13.10 Deu.13.11 Deu.21.18 Deu.21.19 Deu.21.20 Deu.21.21 | egypt israel | What purpose recurs in two different judgments?
The enticement case twice cites the departure from Egypt as a reason for loyalty. The case of the disobedient son has a different setting. Each gives the same public aim of fear on hearing. The aim alone supplies no premise that fear occurred. -/
theorem hearing (source : Catalog.Entry)
    (exodus : source = Catalog.egypt)
    (first second : Talmud.Person → Prop)
    (fear : Talmud.Person → Prop)
    (enticement : source = Catalog.egypt → ∀ p,first p ↔ (p = Catalog.israel ∧ fear p))
    (son : ∀ p,second p ↔ (p = Catalog.israel ∧ fear p)) :
    first = second ∧ (first Catalog.israel ↔ fear Catalog.israel) := by
  constructor
  · funext p
    exact propext ((enticement exodus p).trans (son p).symm)
  · simp only [enticement exodus, true_and]

/-! Deu.14.27 Deu.14.28 Deu.14.29 Deu.18.1 | tribe-levi israel | Can the absence of a territorial share exclude the Levite from the local tithe?
The absence of a share with Israel is precisely the reason given for including the Levite with the other recipients in the third year. The tithe and landed inheritance have different rules. -/
theorem thirdYear (land : Catalog.Entry → Talmud.Person → Prop)
    (eat : Catalog.Entry → Nat → Prop)
    (none : ¬ land Catalog.«tribe-levi» Catalog.israel)
    (grant : ∀ t,¬ land t Catalog.israel → eat t 3) :
    eat Catalog.«tribe-levi» 3 ∧ ¬ (∀ t,eat t 3 → land t Catalog.israel) := by
  exact ⟨grant _ none,fun h => none (h _ (grant _ none))⟩

/-! Deu.17.2 Deu.17.3 Deu.17.4 Deu.17.5 Deu.17.6 | israel | Can a report by itself meet the evidentiary conditions?
For the charge in Israel, distinguish a report, diligent inquiry confirming the charge and the number of witnesses. Even a report confirmed on inquiry fails the stipulated test if just one witness stands. -/
theorem inquiry (told checked : Talmud.Person → Prop)
    (count : Talmud.Person → Nat)
    (report : told Catalog.israel)
    (trueCase : checked Catalog.israel) :
    ((told Catalog.israel ∧ checked Catalog.israel ∧ 2 ≤ count Catalog.israel) ↔ 2 ≤ count Catalog.israel) ∧
  (count Catalog.israel = 1 → ¬ (told Catalog.israel ∧ checked Catalog.israel ∧ 2 ≤ count Catalog.israel)) := by
  simp [report,trueCase]
  omega

/-! Deu.17.18 Deu.17.19 Deu.17.20 | israel tribe-levi | Whose exemplar reaches the king through his own copy?
For the king over Israel, take the priestly exemplar of the tribe of Levi as the source. If the copy preserves the text and he reads that copy each day of his reign, the contents he reads agree with the exemplar throughout. -/
theorem king (Text : Type)
    (exemplar : Catalog.Entry → Text)
    (copy : Talmud.Person → Text)
    (faithful : copy Catalog.israel = exemplar Catalog.«tribe-levi»)
    (day : Nat → Prop)
    (reads : Nat → Text)
    (daily : ∀ d,day d → reads d = copy Catalog.israel) :
    ∀ d,day d → reads d = exemplar Catalog.«tribe-levi» := by
  exact fun d h => (daily d h).trans faithful

/-! Deu.18.6 Deu.18.7 Deu.18.8 | tribe-levi israel | Does a family holding at home reduce a visiting Levite’s portion?
The Levite who comes from an Israelite town to serve receives an equal food portion. Taking the separate family holding as additional, the combined amount exceeds the common portion exactly when that holding is positive. -/
theorem shares (portion : Catalog.Entry → Talmud.Person → Nat)
    (common family : Nat)
    (equal : portion Catalog.«tribe-levi» Catalog.israel = common) :
    common < portion Catalog.«tribe-levi» Catalog.israel + family ↔ 0 < family := by
  omega

/-! Deu.18.5 Deu.18.6 Deu.18.7 | tribe-levi | What does the discussion require for the priestly service described as standing?
The priestly case in the discussion of service by members of Levi tests two conditions. A standing posture alone leaves the question of office open. -/
theorem standing (valid : Catalog.Entry → Bool → Bool → Prop)
    (rule : ∀ s p,valid Catalog.«tribe-levi» s p ↔ ChosenToStandNotToSit.serviceValid s p = true)
    (s p : Bool) : valid Catalog.«tribe-levi» s p ↔ s = true ∧ p = true := by
  exact (rule s p).trans (ChosenToStandNotToSit.consequence s p).2

/-! Deu.18.15 Deu.18.16 Deu.18.17 Deu.18.18 | sinai | How can the people decline the voice at Horeb and still hear words?
The request concerns direct hearing and seeing the fire. The proposed answer is speech through a prophet. In a case where this answer is heard and the request granted, the two modes of hearing are distinguishable. -/
theorem assembly (direct fire mediated : Catalog.Entry → Prop)
    (asked : ¬ direct Catalog.sinai ∧ ¬ fire Catalog.sinai)
    (answer : mediated Catalog.sinai) : ¬ (∀ p,mediated p → direct p ∨ fire p) := by
  intro h
  exact (h _ answer).elim asked.1 asked.2

/-! Deu.21.1 Deu.21.2 Deu.21.3 Deu.21.4 Deu.21.5 Deu.21.6 Deu.21.7 Deu.21.8 Deu.21.9 | levi israel | For whom is the petition made when the priests attend?
The priests are sons of Levi who attend the proceeding. The prayer seeks release from bloodguilt for Israel. Index attendance by ancestry and the petition by its beneficiary, then trace the release to the beneficiary. -/
theorem innocent (attend : Talmud.Person → Prop)
    (forWhom : Talmud.Person)
    (priests : attend Catalog.levi)
    (prayer : forWhom = Catalog.israel)
    (released : Talmud.Person → Prop)
    (answer : attend Catalog.levi → released forWhom) :
    released Catalog.israel ∧ forWhom ≠ Catalog.levi := by
  rw [← prayer]
  exact ⟨answer priests,prayer ▸ (by decide : Catalog.israel ≠ Catalog.levi)⟩

/-! Deu.22.13 Deu.22.14 Deu.22.15 Deu.22.16 Deu.22.17 Deu.22.18 Deu.22.19 Deu.22.20 Deu.22.21 Deu.22.22 | israel | Can the two outcomes for a contested accusation be merged?
The fine of a hundred and the ban on divorce belong to a refuted charge. The opposite finding has a different consequence in Israel. The next case explicitly concerns two offenders and is recorded separately. -/
theorem charges (trueCharge : Talmud.Person → Prop)
    (fine : Talmud.Person → Nat)
    (barred other : Talmud.Person → Prop)
    (falseCase : ¬ trueCharge Catalog.israel → fine Catalog.israel = 100 ∧ barred Catalog.israel)
    (opposite : other Catalog.israel ↔ trueCharge Catalog.israel)
    (found : ¬ other Catalog.israel)
    (pair : Talmud.Person → Nat)
    (next : pair Catalog.israel = 2) :
    fine Catalog.israel = 100 ∧ barred Catalog.israel ∧ pair Catalog.israel = 2 := by
  obtain ⟨a,b⟩ := falseCase (fun h => found (opposite.mpr h))
  exact ⟨a,b,next⟩

/-! Deu.23.3 Deu.23.4 Deu.23.5 Neh.13.1 Neh.13.2 | ammon moab egypt pethor balaam beor mesopotamia syria | Do the two descriptions of Balaam’s origin change the person hired?
The passage about Ammon and Moab recalls the refusal of provisions after the departure from Egypt. The Hebrew names Pethor in Aram Naharaim. The Douay gives Mesopotamia in Syria. Both descriptions identify Balaam son of Beor. The intended curse became a blessing. -/
theorem hired (refused : Catalog.Entry → Catalog.Entry → Prop)
    (road : ∀ p,p ∈ [Catalog.ammon,Catalog.moab] → refused p Catalog.egypt)
    (hebrew : Catalog.Entry → Talmud.Person × Talmud.Person)
    (douay : Catalog.Entry → Catalog.Entry → Talmud.Person × Talmud.Person)
    (city : hebrew Catalog.pethor = (Catalog.balaam,Catalog.beor))
    (region : douay Catalog.mesopotamia Catalog.syria = (Catalog.balaam,Catalog.beor))
    (blessing : Talmud.Person → Prop)
    (reversal : blessing Catalog.balaam) :
    refused Catalog.ammon Catalog.egypt ∧ refused Catalog.moab Catalog.egypt ∧
  hebrew Catalog.pethor = douay Catalog.mesopotamia Catalog.syria ∧ blessing (hebrew Catalog.pethor).1 := by
  rw [city,region]
  exact ⟨road _ (by decide),road _ (by decide),rfl,reversal⟩

/-! Deu.24.17 Deu.24.18 Deu.24.19 Deu.24.20 Deu.24.21 Deu.24.22 | egypt | How many returns to the harvest does the passage forbid?
Memory of bondage in Egypt frames the rule about justice and the rules for the field, olive tree and vineyard. If the instruction is kept in all three, the owner makes no second gathering in any of them. -/
theorem harvest (remember : Catalog.Entry → Prop)
    (memory : remember Catalog.egypt)
    (justice : Prop)
    (sheaves olives clusters : Nat)
    (conduct : remember Catalog.egypt → justice ∧ sheaves = 0 ∧ olives = 0 ∧ clusters = 0) :
    justice ∧ sheaves + olives + clusters = 0 := by
  obtain ⟨h,rfl,rfl,rfl⟩ := conduct memory
  exact ⟨h,rfl⟩

/-! Deu.25.5 Deu.25.6 Deu.25.7 Deu.25.8 Deu.25.9 Deu.25.10 | israel | Which name is at issue before and after the refusal?
The proposed marriage would preserve the brother’s name in Israel. Once the refusal stands, the public designation concerns the house of the unshod. In a case governed by these alternatives, the second designation selects the refusal branch. -/
theorem name (declines : Prop)
    (preserved unshod : Talmud.Person → Prop)
    (marriage : preserved Catalog.israel ↔ ¬ declines)
    (designation : unshod Catalog.israel ↔ declines) :
    unshod Catalog.israel ↔ ¬ preserved Catalog.israel := by
  rw [marriage,designation]
  exact ⟨fun h hn => hn h,fun h => Classical.byContradiction h⟩

/-! Deu.25.8 Deu.25.9 Deu.25.10 | israel | Who besides the judges says the words about the house of the unshod?
Apply the two views of the response in Israel to a person standing by who is not a judge. Rabbi Yehuda includes that person. -/
theorem response (recites : Talmud.Person → Bool → Prop)
    (model : ∀ y,recites Catalog.israel y ↔ UnderTheElaTreeInEitam.recites false y = true)
    (y : Bool) : recites Catalog.israel y ↔ y = true := by
  rw [model]
  cases y
  · rw [(UnderTheElaTreeInEitam.consequence false).2.2.1]
  · rw [(UnderTheElaTreeInEitam.consequence true).2.1]

/-! Deu.25.17 Deu.25.18 Deu.25.19 | amalek egypt | Does the command to erase a name require forgetting the attack?
Amalec struck the weary at the rear on the way out of Egypt. One instruction concerns preserving memory of that event, the other concerns the name once rest is given. Under both instructions, the duties coexist after rest. -/
theorem remember (remember : Catalog.Entry → Catalog.Entry → Prop)
    (erase : Catalog.Entry → Prop)
    (rest : Prop)
    (now : remember Catalog.amalek Catalog.egypt)
    (later : rest → erase Catalog.amalek) :
    (rest → remember Catalog.amalek Catalog.egypt ∧ erase Catalog.amalek) ∧
  (rest → ¬ (erase Catalog.amalek → ¬ remember Catalog.amalek Catalog.egypt)) := by
  exact ⟨fun h => ⟨now,later h⟩,fun h conflict => conflict (later h) now⟩

/-! Deu.20.1 Deu.20.2 Deu.20.3 Deu.20.4 | egypt | What reason for courage remains when the other army is larger?
The encouragement recalls rescue from Egypt and the promise of aid. An enemy with more men is an explicit case in which courage is called for. Numerical superiority cannot be a necessary condition for that instruction. -/
theorem outnumbered (us them : Nat)
    (larger : us < them)
    (rescued : Catalog.Entry → Prop)
    (memory : rescued Catalog.egypt)
    (aid courage : Prop)
    (present : aid)
    (command : rescued Catalog.egypt → aid → us < them → courage) :
    courage ∧ ¬ (courage → them ≤ us) := by
  exact ⟨command memory present larger,fun h => Nat.not_le_of_lt larger (h (command memory present larger))⟩

end Bible.DutiesOfIsrael

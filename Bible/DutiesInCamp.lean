import Bible.Catalog
import Bible.NumbersRebellion
import VerifiedTalmud.ThreeCampsForTheImpure
import VerifiedTalmud.WaterTestsOnlyACleanHusband
import VerifiedTalmud.ArkSongAndDebir
import VerifiedTalmud.PresenceCountLacksOne
import VerifiedTalmud.KalVachomer

namespace Bible.DutiesInCamp

open Talmud

/-! Num.3.5 Num.3.6 Num.3.7 Num.3.8 Num.3.9 Num.3.10 Num.3.11 Num.3.12 Num.3.13 Num.3.14 | moses sinai-wilderness israel egypt levi aaron | Does the transfer to Aaron authorize every Levite to serve as priest?
The instruction in Sinai recalls the firstborn in Egypt and dedicates the Levites of Israel in their place. Distinguish the gift of the Levites to Aaron from the separate restriction of priestly service to his household. -/
theorem service (speaks : Talmud.Person → Catalog.Entry → Prop)
    (word : speaks Catalog.moses Catalog.«sinai-wilderness»)
    (remembers : Talmud.Person → Catalog.Entry → Prop)
    (past : remembers Catalog.israel Catalog.egypt)
    (assigned : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (gift : assigned Catalog.israel Catalog.levi Catalog.aaron)
    (household priest : Talmud.Person → Talmud.Person → Prop)
    (limit : ∀ p, priest p Catalog.israel → household p Catalog.aaron)
    (other : Talmud.Person)
    (outside : ¬ household other Catalog.aaron) :
    speaks Catalog.moses Catalog.«sinai-wilderness» ∧ remembers Catalog.israel Catalog.egypt ∧
  assigned Catalog.israel Catalog.levi Catalog.aaron ∧ ¬ priest other Catalog.israel := by
  exact ⟨word,past,gift,fun h => outside (limit other h)⟩

/-! Num.3.17 Num.3.18 Num.3.19 Num.3.20 Num.3.21 Num.3.22 Num.3.23 Num.3.24 Num.3.25 Num.3.26 Num.3.27 Num.3.28 Num.3.29 Num.3.30 Num.3.31 Num.3.32 Num.3.33 Num.3.34 Num.3.35 | gershon libni shimei-h8096g kohath amram izhar hebron-h2275b uzziel merari mahli mushi eliasaph-h0460h lael elizaphan zuriel abihail-h0032g eleazar aaron | Which of the three chiefs has a father named among the eight founders?
Compare the fathers of the princes with the two sons of Gerson, four of Caath and two of Merari. Only Oziel, the father of Elisaphan, belongs to both lists. Eleazar son of Aaron has a separate charge over the guards. -/
theorem watch (houses : Talmud.Person → List Talmud.Person)
    (g : houses Catalog.gershon = [Catalog.libni,Catalog.«shimei-h8096g»])
    (k : houses Catalog.kohath = [Catalog.amram,Catalog.izhar,Catalog.«hebron-h2275b»,Catalog.uzziel])
    (m : houses Catalog.merari = [Catalog.mahli,Catalog.mushi])
    (chiefs : List (Talmud.Person × Talmud.Person))
    (named : chiefs = [(Catalog.«eliasaph-h0460h»,Catalog.lael),(Catalog.elizaphan,Catalog.uzziel),(Catalog.zuriel,Catalog.«abihail-h0032g»)])
    (overseer : Talmud.Person × Talmud.Person)
    (guard : overseer = (Catalog.eleazar,Catalog.aaron)) :
    let families := houses Catalog.gershon ++ houses Catalog.kohath ++ houses Catalog.merari
  families.length = 8 ∧ families.Nodup ∧
  chiefs.filter (fun c => families.contains c.2) = [(Catalog.elizaphan,Catalog.uzziel)] ∧
  overseer.1 ∉ chiefs.map Prod.fst := by
  rw [g,k,m,named,guard]
  decide

/-! Num.3.23 Num.3.24 Num.3.29 Num.3.30 Num.3.35 Num.3.38 Num.4.34 Num.4.35 Num.4.36 Num.4.37 Num.4.38 Num.4.39 Num.4.40 Num.4.41 Num.4.42 Num.4.43 Num.4.44 Num.4.45 Num.4.46 Num.4.47 Num.4.48 Num.4.49 | gershon kohath merari aaron moses israel levi | Who occupies the fourth side of the tent?
Gerson, Caath and Merari occupy west, south and north. Moses and Aaron occupy the east with their sons. The later service roll drawn up with the princes of Israel totals the three Levite divisions only. -/
theorem east (posts : Talmud.Person → String)
    (g : posts Catalog.gershon = "west")
    (k : posts Catalog.kohath = "south")
    (m : posts Catalog.merari = "north")
    (a : posts Catalog.aaron = "east")
    (b : posts Catalog.moses = posts Catalog.aaron)
    (count : Talmud.Person → Talmud.Person → Nat)
    (men : count Catalog.israel Catalog.levi = 2750 + 2630 + 3200) :
    posts Catalog.moses ∉ [posts Catalog.gershon, posts Catalog.kohath, posts Catalog.merari] ∧
  count Catalog.israel Catalog.levi = 8580 := by
  rw [b,a,g,k,m,men]
  decide

/-! Num.5.1 Num.5.2 Num.5.3 Num.5.4 | moses israel | Does naming three conditions settle the number of camps?
Moses gives Israel a command concerning three forms of impurity. The count of those conditions matches the number of camps in the alternative to Rabbi Yehuda’s reading. His reading distinguishes two camps. -/
theorem sendOut (command : Talmud.Person → Talmud.Person → List String)
    (rule : command Catalog.moses Catalog.israel = ["leprosy","discharge","contact with the dead"])
    (yehuda : Bool) :
    ThreeCampsForTheImpure.campsFor yehuda = (command Catalog.moses Catalog.israel).length ↔ yehuda = false := by
  rw [rule]
  cases yehuda
  · exact iff_of_true ((ThreeCampsForTheImpure.consequence _).2 rfl).symm rfl
  · exact iff_of_false (fun h => absurd ((ThreeCampsForTheImpure.textualCase _).2 h) (by decide)) (by decide)

/-! Num.5.5 Num.5.6 Num.5.7 Num.5.8 Num.5.9 Num.5.10 | moses israel | How much is restored when the principal is a multiple of five?
The rule given to Israel through Moses adds one fifth to the principal. Work in units small enough to express the fifth. The change of recipient when there is no claimant leaves the amount unchanged. -/
theorem reparation (principal fifth : Nat)
    (parts : principal = 5 * fifth)
    (due : Talmud.Person → Talmud.Person → Bool → Nat)
    (rule : ∀ claimant, due Catalog.moses Catalog.israel claimant = principal + fifth) :
    due Catalog.moses Catalog.israel true = 6 * fifth ∧ due Catalog.moses Catalog.israel true = due Catalog.moses Catalog.israel false := by
  rw [rule,rule]
  omega

/-! Num.5.11 Num.5.12 Num.5.13 Num.5.14 Num.5.15 Num.5.29 Num.5.30 Num.5.31 | moses israel | Is suspicion alone enough to apply the test in this reading?
The case presented through Moses to Israel concerns a wife. On the stated reading for a married couple the husband’s own conduct is also a condition. The conclusion concerns the procedure alone. -/
theorem suspicion (eligible : Talmud.Person → Talmud.Person → Bool → Prop)
    (reading : ∀ c, eligible Catalog.moses Catalog.israel c ↔ WaterTestsOnlyACleanHusband.drinks false c = true)
    (clean : Bool) : eligible Catalog.moses Catalog.israel clean ↔ clean = true := by
  rw [reading]
  cases clean
  · rw [WaterTestsOnlyACleanHusband.consequence.2.1]
  · rw [WaterTestsOnlyACleanHusband.consequence.2.2]

/-! Num.6.13 Num.6.14 Num.6.15 Num.6.16 Num.6.17 Num.6.18 Num.6.19 Num.6.20 Num.6.21 | nazirites | Can the fixed offering alone cover a further gift promised in the vow?
The Nazarite’s further promise is added to the prescribed offerings. Count gifts in the same units on both sides. Equality with the fixed portion then forces the additional count to be zero. -/
theorem vow (fixed promised : Nat)
    (total : Catalog.Entry → Nat)
    (vow : total Catalog.nazirites = fixed + promised) :
    total Catalog.nazirites = fixed ↔ promised = 0 := by
  omega

/-! Num.10.33 Num.10.34 Num.10.35 Num.10.36 | moses israel | Which of the two sayings of Moses is attached to departure?
The first invocation accompanies the lifting of the ark and the return to Israel accompanies its rest. Identify the setting out with the flag in the discussion of the ark’s song. -/
theorem ark (settingOut : Bool)
    (invocation : Talmud.Person → Talmud.Person → Bool → String)
    (order : ∀ b, invocation Catalog.moses Catalog.israel b = if b then "Arise" else "Return") :
    ArkSongAndDebir.attachedHere settingOut = true ↔ invocation Catalog.moses Catalog.israel settingOut = "Arise" := by
  rw [(ArkSongAndDebir.textualCase settingOut).2,order]
  cases settingOut <;> decide

/-! Num.10.36 | israel | How many do the two thousands and two myriads make?
The Douay rendering gives a multitude. The Talmud reads the Hebrew plurals for Israel’s host numerically. At that threshold the addition of a single person to a group one short completes the count. -/
theorem returnToHost (required : Talmud.Person → Nat)
    (words : required Catalog.israel = 2 * 1000 + 2 * 10000)
    (present : Nat) : present + 1 = required Catalog.israel ↔ present = 21999 := by
  rw [(PresenceCountLacksOne.textualCase _).2 words]
  exact ⟨fun h => ((PresenceCountLacksOne.consequence present).2 h).2, fun h => by omega⟩

/-! Num.11.10 Num.11.11 Num.11.12 Num.11.13 Num.11.14 Num.11.15 Num.11.18 Num.11.19 Num.11.20 Num.11.21 Num.11.22 Num.11.23 | moses | What demand does Moses see in a month of meat?
Moses hears the weeping and gives a rounded figure of six hundred thousand footmen. At one portion per footman per day even twenty-eight days would require at least sixteen million eight hundred thousand portions. This lower bound assumes the duration and ration explicitly. -/
theorem meat (footmen : Talmud.Person → Nat)
    (reported : footmen Catalog.moses = 600000)
    (days : Nat)
    (month : 28 ≤ days) : 16800000 ≤ days * footmen Catalog.moses := by
  rw [reported]
  omega

/-! Num.12.13 Num.12.14 Num.12.15 | moses miriam | What limits the wait before the camp moves on?
The answer to Moses sets seven days outside the camp for Mary. At the first day of eligibility for return the two calculations with the principle of dayo agree. Actual departure still awaits her return. -/
theorem wait (wait : Talmud.Person → Talmud.Person → Nat)
    (answer : wait Catalog.moses Catalog.miriam = 7)
    (days : Nat) :
    wait Catalog.moses Catalog.miriam ≤ days ↔ KalVachomer.sages KalVachomer.miriam ≤ days ∧
  KalVachomer.tarfon KalVachomer.miriam ≤ days := by
  obtain ⟨s,t⟩ := KalVachomer.miriam_seven_days
  rw [s,t,answer]
  simp

/-! Num.18.1 Num.18.2 Num.18.3 Num.18.4 Num.18.5 Num.18.6 Num.18.7 Num.18.8 Num.18.9 Num.18.10 Num.18.11 Num.18.12 Num.18.13 Num.18.14 Num.18.15 Num.18.16 Num.18.17 Num.18.18 Num.18.19 Num.18.20 Num.18.21 Num.18.22 Num.18.23 | levi aaron israel tribe-levi | Does assisting Aaron give a Levite the same access as a priest?
The Levites assist Aaron in the service assigned for Israel. The passage still bars a Levite helper from the priestly vessels. In the three-level model that highest access requires priestly status. -/
theorem priesthood (help : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (work : help Catalog.levi Catalog.aaron Catalog.israel)
    (member : Talmud.Person → Catalog.Entry → Bool)
    (enrolled : member Catalog.levi Catalog.«tribe-levi» = true)
    (priest : Bool) :
    help Catalog.levi Catalog.aaron Catalog.israel ∧ NumbersRebellion.access false (member Catalog.levi Catalog.«tribe-levi») = 1 ∧ (NumbersRebellion.access priest true = 2 ↔ priest = true) := by
  rw [enrolled]
  exact ⟨work,rfl,NumbersRebellion.vessels priest true⟩

end Bible.DutiesInCamp

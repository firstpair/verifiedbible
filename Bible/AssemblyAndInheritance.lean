import Bible.Catalog
import VerifiedTalmud.LeviteHousesInheritedByAnIsraelite

namespace Bible.AssemblyAndInheritance

open Talmud

/-! Lev.23.1 Lev.23.2 Lev.23.9 Lev.23.10 Lev.23.23 Lev.23.24 Lev.23.25 Lev.23.26 Lev.23.27 Lev.23.33 Lev.23.34 Lev.23.42 Lev.23.43 Lev.23.44 | moses israel | Are the several notices of speech in the calendar separate public recitals?
Five introductions name Moses. The closing notice gathers the feasts in one report to Israel. Compare the number of introductions with that single closing notice, leaving the number of occasions on which he taught open. -/
theorem feasts (opens : Talmud.Person → List Nat)
    (atVerses : opens Catalog.moses = [1,9,23,26,33])
    (closing : Talmud.Person → Talmud.Person → Nat)
    (last : closing Catalog.moses Catalog.israel = 44) :
    (opens Catalog.moses).Nodup ∧ (opens Catalog.moses).length = 5 ∧ ∀ v ∈ opens Catalog.moses, v < closing Catalog.moses Catalog.israel := by
  rw [atVerses,last]
  decide

/-! Lev.23.34 Lev.23.35 Lev.23.36 Lev.23.39 Lev.23.40 Lev.23.41 Lev.23.42 Lev.23.43 | israel egypt | Does the concluding assembly add a day to the stated time in booths?
The booths recall Israel’s journey from Egypt. Count seven days of dwelling from the fifteenth. The eighth-day assembly falls on the day after the last of those seven. -/
theorem booths (remembers : Talmud.Person → Catalog.Entry → Prop)
    (memory : remembers Catalog.israel Catalog.egypt)
    (start last meeting : Talmud.Person → Nat)
    (a : start Catalog.israel = 15)
    (b : last Catalog.israel + 1 = start Catalog.israel + 7)
    (c : meeting Catalog.israel = start Catalog.israel + 7) :
    remembers Catalog.israel Catalog.egypt ∧ last Catalog.israel = 21 ∧ meeting Catalog.israel = last Catalog.israel + 1 := by
  exact ⟨memory,by omega,by omega⟩

/-! Lev.24.1 Lev.24.2 Lev.24.3 Lev.24.4 Lev.24.5 Lev.24.6 Lev.24.7 Lev.24.8 Lev.24.9 | israel moses aaron | How often is the bread changed compared with the tending of the lamp?
Moses asks Israel for oil and Aaron tends the lamp through the night. Each sabbath the two rows of six loaves are renewed. Over complete weeks, relate the number of nightly services to the number of fresh loaves. -/
theorem lampAndBread (supply : Talmud.Person → Talmud.Person → Prop)
    (oil : supply Catalog.israel Catalog.moses)
    (nights bread : Talmud.Person → Nat)
    (weeks : Nat)
    (lamp : nights Catalog.aaron = 7 * weeks)
    (table : bread Catalog.israel = 2 * 6 * weeks) :
    supply Catalog.israel Catalog.moses ∧ 12 * nights Catalog.aaron = 7 * bread Catalog.israel ∧ bread Catalog.israel % 12 = 0 := by
  exact ⟨oil,by omega,by omega⟩

/-! Lev.24.10 Lev.24.11 Lev.24.12 | shelomith-h8019b dibri israel egypt tribe-dan dan moses | Whose lineage does the account give in the camp dispute?
The man’s father is Egyptian. His mother is Salumith of Israel, daughter of Dabri of the tribe of Dan. The name in the parenthesis belongs to the woman. The son brought to Moses remains unnamed in this report. -/
theorem mother (mother : Nat → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (country : Nat → Catalog.Entry)
    (tribe : Talmud.Person → Catalog.Entry)
    (people : Talmud.Person → Talmud.Person)
    (district : Catalog.Entry → Catalog.Entry)
    (before : Nat → Talmud.Person)
    (x : Nat)
    (woman : mother x = Catalog.«shelomith-h8019b»)
    (line : father Catalog.«shelomith-h8019b» = Catalog.dibri)
    (kin : people Catalog.«shelomith-h8019b» = Catalog.israel)
    (paternal : country x = Catalog.egypt)
    (house : tribe Catalog.«shelomith-h8019b» = Catalog.«tribe-dan»)
    (dan : district Catalog.«tribe-dan» = Catalog.dan)
    (case : before x = Catalog.moses) :
    father (mother x) = Catalog.dibri ∧ people (mother x) = Catalog.israel ∧ district (tribe (mother x)) = Catalog.dan ∧ country x ≠ Catalog.dan ∧ before x ≠ mother x := by
  rw [woman,line,kin,paternal,house,dan,case]
  decide

/-! Lev.24.13 Lev.24.14 Lev.24.15 Lev.24.16 Lev.24.22 Lev.24.23 | moses israel | Does the instruction Moses gives Israel distinguish the native from the stranger in this case?
Read the single rule in verse twenty-two as equality of the two decisions on a fixed fact pattern. Changing only residence status cannot reverse the outcome. -/
theorem oneRule (tell : Talmud.Person → Talmud.Person → Prop)
    (word : tell Catalog.moses Catalog.israel)
    (result : Bool → Bool)
    (one : tell Catalog.moses Catalog.israel → result true = result false) :
    ∀ a b, result a = result b := by
  intro a b
  cases a <;> cases b <;> simp [one word]

/-! Lev.25.1 Lev.25.2 Lev.25.3 Lev.25.4 Lev.25.8 Lev.25.9 Lev.25.10 | moses sinai israel | How many ordinary years of sowing fit before the jubilee?
Moses receives the land rule for Israel at Sinai. Seven complete cycles of six years of sowing and one year of rest give forty-two sowing years before the fiftieth year. -/
theorem sabbaths (receives : Talmud.Person → Catalog.Entry → Prop)
    (law : receives Catalog.moses Catalog.sinai)
    (sow rest : Talmud.Person → Nat)
    (seven : rest Catalog.israel = 7)
    (six : sow Catalog.israel = 6 * rest Catalog.israel) :
    receives Catalog.moses Catalog.sinai ∧ sow Catalog.israel = 42 ∧ sow Catalog.israel + rest Catalog.israel + 1 = 50 := by
  exact ⟨law,by omega,by omega⟩

/-! Lev.25.29 Lev.25.30 Lev.25.31 Lev.25.32 Lev.25.33 Lev.25.34 | levi israel | When does the city of a Levite house suffice for its redemption rule?
The houses have a continuing right of redemption. Arakhin asks about a house inherited by an Israelite. For property in a Levite city the Sages apply the rule. In Rabbi’s reading agreement then requires that the owner also be a Levite. -/
theorem leviteHouse (owner : Talmud.Person → Talmud.Person → Bool)
    (city : Talmud.Person → Bool)
    (site : city Catalog.levi = true) :
    LeviteHousesInheritedByAnIsraelite.appliesTo true (owner Catalog.israel Catalog.levi) (city Catalog.levi) = LeviteHousesInheritedByAnIsraelite.appliesTo false (owner Catalog.israel Catalog.levi) (city Catalog.levi) ↔ owner Catalog.israel Catalog.levi = true := by
  rw [site]
  change LeviteHousesInheritedByAnIsraelite.appliesTo true _ true = true ↔ _
  rw [(LeviteHousesInheritedByAnIsraelite.textualCase _ _).2]
  simp

/-! Lev.25.35 Lev.25.36 Lev.25.37 Lev.25.38 Lev.25.39 Lev.25.40 Lev.25.41 Lev.25.42 Lev.25.43 Lev.25.46 Lev.25.54 Lev.25.55 Lev.26.13 | israel egypt canaan | How does the reference to Egypt limit a claim of permanent service?
The departure from Egypt and the gift of Chanaan are recalled before the case of an impoverished brother. Under the rule for a member of Israel, the jubilee puts a bound on the term even if no earlier redemption occurs. -/
theorem servitude (journey : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (memory : journey Catalog.israel = (Catalog.egypt,Catalog.canaan))
    (sale release jubilee : Nat)
    (before : sale ≤ release)
    (limit : release ≤ jubilee) :
    (journey Catalog.israel).1 ≠ (journey Catalog.israel).2 ∧ sale + (release - sale) ≤ jubilee := by
  rw [memory]
  exact ⟨by decide,by omega⟩

/-! Lev.26.33 Lev.26.38 Lev.26.42 Lev.26.43 Lev.26.44 Lev.26.45 | israel isaac abraham gentile egypt | Does scattering among the nations reverse the order of the patriarchs in the covenant formula?
The text names Jacob, Isaac and Abraham, reversing the customary order from Abraham to Jacob. It then recalls the departure from Egypt in view of the nations. The reversal preserves the three distinct names. -/
theorem remembrance (recited : List Talmud.Person)
    (word : recited = [Catalog.israel,Catalog.isaac,Catalog.abraham])
    (scattered : Talmud.Person → Catalog.Entry → Prop)
    (exile : scattered Catalog.israel Catalog.gentile)
    (witness : Catalog.Entry → Catalog.Entry → Prop)
    (seen : witness Catalog.gentile Catalog.egypt) :
    recited.reverse = [Catalog.abraham,Catalog.isaac,Catalog.israel] ∧ recited.Nodup ∧ scattered Catalog.israel Catalog.gentile ∧ witness Catalog.gentile Catalog.egypt := by
  rw [word]
  exact ⟨by decide,by decide,exile,seen⟩

/-! Lev.26.45 Lev.27.1 Lev.27.2 Lev.27.34 | moses israel sinai | Is the conclusion about the vows addressed through a different mediator?
Douay combines the promise of remembrance and the Sinai formula in one verse. Hebrew and Russian put the formula in verse forty-six. Compare the two concluding formulas of chapters twenty-six and twenty-seven, with the new speech on vows between them. -/
theorem sameMediator (channel : Nat → Talmud.Person × Talmud.Person × Catalog.Entry)
    (first : channel 26 = (Catalog.moses,Catalog.israel,Catalog.sinai))
    (second : channel 27 = (Catalog.moses,Catalog.israel,Catalog.sinai))
    (vows : Talmud.Person → Talmud.Person → Prop)
    (law : vows Catalog.moses Catalog.israel) :
    channel 26 = channel 27 ∧ vows (channel 26).1 (channel 27).2.1 := by
  rw [first,second]
  exact ⟨rfl,law⟩

end Bible.AssemblyAndInheritance

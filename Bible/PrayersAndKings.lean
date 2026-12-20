import Bible.Catalog
import VerifiedTalmud.FacingJerusalemAndPrayingEarly
import VerifiedTalmud.ShushanGateAndTheFearOfKingship
import VerifiedTalmud.DespisingTheWatersOfShiloah

namespace Bible.PrayersAndKings

open Talmud

/-! 1Ki.8.22 1Ki.8.44 1Ki.8.48 | solomon jerusalem | Which of the three starting positions gives the city as the direction of prayer?
Solomon’s prayer names the chosen city and the house. The cited discussion distinguishes the land, Jerusalem and the sanctuary as successive directions, numbered zero to two. For a geographically consistent starting point the middle case is exactly someone in the land but outside the city. -/
theorem city (land city : Bool)
    (inside : city = true → land = true)
    (chosen : Talmud.Person → Catalog.Entry)
    (dedication : chosen Catalog.solomon = Catalog.jerusalem) :
    (FacingJerusalemAndPrayingEarly.focusToward land city = 1 ∧ chosen Catalog.solomon = Catalog.jerusalem ∧ (FacingJerusalemAndPrayingEarly.paragraph9.drop 35).take 4 = ["דרך","העיר","אשר","בחרת"]) ↔ land = true ∧ city = false := by
  obtain ⟨a,b,c⟩ := FacingJerusalemAndPrayingEarly.textualCase.2
  have phrase : (FacingJerusalemAndPrayingEarly.paragraph9.drop 35).take 4 = ["דרך","העיר","אשר","בחרת"] := by decide
  rw [dedication,phrase]
  cases land <;> cases city
  · rw [a]; decide
  · exact (Bool.false_ne_true (inside rfl)).elim
  · rw [b]; decide
  · rw [c]; decide

/-! 1Ki.18.45 1Ki.18.46 | elijah ahab jezreel | Does running before Achab require a favorable moral judgment about him?
Elias runs ahead of Achab to Jezrahel. The discussion of respect for kingship identifies both men and quotes the run. With either moral assessment the test for honor turns on whether the person is a king. -/
theorem beforeAhab (wicked royal : Bool)
    (ranBefore : Talmud.Person → Talmud.Person → Catalog.Entry)
    (event : ranBefore Catalog.elijah Catalog.ahab = Catalog.jezreel) :
    (ShushanGateAndTheFearOfKingship.inPassage Catalog.elijah = true ∧ ShushanGateAndTheFearOfKingship.inPassage Catalog.ahab = true ∧ (ShushanGateAndTheFearOfKingship.words.drop 60).take 5 = ["וירץ","לפני","אחאב","עד","באכה"] ∧ ranBefore Catalog.elijah Catalog.ahab = Catalog.jezreel ∧ ShushanGateAndTheFearOfKingship.honorKing wicked royal = true) ↔ royal = true := by
  obtain ⟨w,h,_⟩ := ShushanGateAndTheFearOfKingship.consequence wicked
  constructor
  · intro claim; exact claim.2.2.2.2
  · rintro rfl
    exact ⟨w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2,event,h⟩

/-! 2Ki.18.17 2Ki.18.25 Isa.8.6 2Ki.16.5 | pekah remaliah shelah-h7975a rezin assyria rabshakeh | How does the reading of Siloe qualify the Assyrian envoy’s claim?
Rabsaces claims a mandate to destroy. The discussion places that speech beside the rejected waters of Siloe and the preference for Rasin and Phacee son of Romelia. Its test requires both conditions. Quoting the envoy does not by itself establish his claim. -/
theorem quietWaters (despised preferred : Bool)
    (father : Talmud.Person → Talmud.Person)
    (leaders : Catalog.Entry → Talmud.Person × Talmud.Person)
    (line : father Catalog.pekah = Catalog.remaliah)
    (contrast : leaders Catalog.«shelah-h7975a» = (Catalog.rezin,Catalog.pekah))
    (envoy : Catalog.Entry → Talmud.Person)
    (voice : envoy Catalog.assyria = Catalog.rabshakeh) :
    (DespisingTheWatersOfShiloah.inPassage (leaders Catalog.«shelah-h7975a»).2 = true ∧ father (leaders Catalog.«shelah-h7975a»).2 = Catalog.remaliah ∧ envoy Catalog.assyria = Catalog.rabshakeh ∧ (DespisingTheWatersOfShiloah.paragraph4.drop 13).take 4 = ["עליתי","על","המקום","הזה"] ∧ DespisingTheWatersOfShiloah.invited despised preferred = true) ↔ despised = true ∧ preferred = true := by
  obtain ⟨w,both,first⟩ := DespisingTheWatersOfShiloah.textualCase preferred
  have cond : DespisingTheWatersOfShiloah.invited despised preferred = true ↔ despised = true ∧ preferred = true := by
    cases despised
    · rw [first]; simp
    · cases preferred
      · rw [(DespisingTheWatersOfShiloah.consequence true).2]; decide
      · rw [both]; decide
  rw [contrast,cond]
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨w.2.2.1,line,voice,by decide,h⟩⟩

end Bible.PrayersAndKings

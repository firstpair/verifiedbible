import VerifiedTalmud.MolekhDilemmasOfRavAshi
import VerifiedTalmud.FalseOathReachesTheFamily
import VerifiedTalmud.StrangulationAndTheExcludedMinor
import VerifiedTalmud.WhomDidHeWorshipAndForewarning
import VerifiedTalmud.MaternalBrothersWifeRemainsForbidden
import VerifiedTalmud.UllaOnTheInitialStageFromTheTorah
import VerifiedTalmud.CreepingThingsOliveOrLentil
import VerifiedTalmud.PearlAndShard
import VerifiedTalmud.ScholarTakesFirst

import VerifiedTalmud.DaughterOfARapedWomanBurned
import VerifiedTalmud.RabbiAmmiAndTheSackOfDinars
import VerifiedTalmud.WealthOfTheHighPriest
import VerifiedTalmud.YehudaAndTheFiveSharedDuties
import VerifiedTalmud.HighPriestAndTheBier
import VerifiedTalmud.PartOfTheMoneyLikeAllOfIt
import VerifiedTalmud.ConvertBornInHolinessToPriesthood
import VerifiedTalmud.BlemishesOfPriestAndBeast

namespace Bible.PriestlyAgreements
open Talmud Talmud.Catalog

/-! Lev.20.2 Lev.20.3 Lev.20.4 | molech | Does “of his seed” reach beyond his own child?
Douay twice says “given of his seed” to Moloch. The baraita reads the repeated expression to include a son’s or daughter’s child. Liability then fails only when the one handed over is neither a child nor a grandchild. -/
theorem seed (child grandchild : Bool) :
    MolekhDilemmasOfRavAshi.liableMolekh child grandchild = false ↔ child = false ∧ grandchild = false :=
  (MolekhDilemmasOfRavAshi.consequence child grandchild).2

/-! Lev.20.5 | molech | Does setting the face against the kindred also cut them off?
The verse sets the face against the man and his kindred, but names for cutting off him and those who consented with him. Rabbi limits the cutting off to the sinner. Under that reading, family membership does not affect the outcome. -/
theorem kindred (sinner inFamily : Bool) :
    FalseOathReachesTheFamily.cutOff sinner inFamily = true ↔ sinner = true := by
  cases sinner
  · exact ⟨fun h => absurd h (by rw [(FalseOathReachesTheFamily.consequence inFamily).2.1]; decide), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => (FalseOathReachesTheFamily.consequence inFamily).2.2⟩

/-! Lev.20.10 |  | Whom does “any man” with “the wife of another” cover?
The baraita reads “a man” to exclude a minor and “the wife of a man” to exclude the wife of a minor. Both conditions are needed for the penalty Douay states for adulterer and adulteress. -/
theorem adultery (adult marriedToAdult : Bool) :
    StrangulationAndTheExcludedMinor.liableForAdultery adult marriedToAdult = true ↔ adult = true ∧ marriedToAdult = true :=
  (StrangulationAndTheExcludedMinor.consequence adult marriedToAdult).2

/-! Lev.20.17 |  | Why does the verse mention seeing?
Douay keeps both sides: he sees her nakedness and she beholds his. Ulla reads the seeing as the reason being shown to him, that is, a warning. Punishment then requires both the warning and the act. -/
theorem seeing (forewarned committed : Bool) :
    WhomDidHeWorshipAndForewarning.liableAfterWarning forewarned committed = true ↔ forewarned = true ∧ committed = true :=
  (WhomDidHeWorshipAndForewarning.consequence forewarned committed).2

/-! Lev.20.21 |  | Does the levirate exception extend to a brother by the mother?
The verse forbids the brother’s wife. The exception applies only to a paternal brother who died without children. The Hebrew words “she is” keep the maternal brother’s wife under the prohibition, so she is permitted exactly when both conditions hold. -/
theorem brothersWife (paternal childless : Bool) :
    MaternalBrothersWifeRemainsForbidden.permitted paternal childless = true ↔ paternal = true ∧ childless = true := by
  cases paternal
  · rw [(MaternalBrothersWifeRemainsForbidden.consequence childless).2]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  · rw [(MaternalBrothersWifeRemainsForbidden.textualCase childless).2]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-! Lev.20.18 Lev.20.21 |  | Which verse establishes the initial stage for every forbidden union?
Douay 20:18 speaks of uncovering and opening the fountain. Ulla derives the initial stage from it. Since the menstruant case alone can be distinguished, the brother’s wife in 20:21 is also brought in. Either source then suffices. -/
theorem uncover (niddah brothersWife : Bool) :
    UllaOnTheInitialStageFromTheTorah.initialCounts niddah brothersWife = true ↔ niddah = true ∨ brothersWife = true := by
  obtain ⟨_, first, second, neither⟩ := UllaOnTheInitialStageFromTheTorah.textualCase niddah brothersWife
  cases niddah <;> cases brothersWife
  · exact ⟨fun h => absurd h (by rw [neither]; decide), fun h => by cases h <;> contradiction⟩
  · exact ⟨fun _ => .inr rfl, fun _ => second⟩
  · exact ⟨fun _ => .inl rfl, fun _ => first⟩
  · exact ⟨fun _ => .inl rfl, fun _ => first⟩

/-! Lev.20.25 Lev.11.29 Lev.11.31 |  | Which measure applies to the creeping things Douay calls unclean?
The resolution applies Rav’s olive-bulk while the creature is alive and the lentil-bulk to the dead. Under this model, the smaller measure applies exactly to a dead creature. -/
theorem creeping (dead : Bool) : CreepingThingsOliveOrLentil.measure dead = 1 ↔ dead = true := by
  cases dead
  · rw [CreepingThingsOliveOrLentil.textualCase.2]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => CreepingThingsOliveOrLentil.consequence.2.1⟩

/-! Lev.21.7 |  | Does “put away from her husband” need a complete divorce?
Rav calls the derivation a pearl: even the trace of a bill of divorce, which leaves her bound to her husband, disqualifies her for a priest. Either a full divorce or that trace makes her unfit. -/
theorem putAway (fullDivorce traceOnly : Bool) :
    PearlAndShard.unfit fullDivorce traceOnly = true ↔ fullDivorce = true ∨ traceOnly = true := by
  obtain ⟨_, trace, neither⟩ := PearlAndShard.consequence fullDivorce
  cases fullDivorce <;> cases traceOnly
  · exact ⟨fun h => absurd h (by rw [neither]; decide), fun h => by cases h <;> contradiction⟩
  · exact ⟨fun _ => .inr rfl, fun _ => trace⟩
  · exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => .inl rfl, fun _ => trace⟩

/-! Lev.21.8 2Sa.8.18 | david | When does a scholar take precedence?
Douay ends 21:8 with the call to be holy. The Talmud reads the verse to give the priest precedence and extends it through 2 Kings 8:18, where David’s sons are called priests. Precedence fails only when the person is neither a scholar nor a priest. -/
theorem precedence (scholar priest : Bool) :
    ScholarTakesFirst.goesFirst scholar priest = false ↔ scholar = false ∧ priest = false :=
  (ScholarTakesFirst.textualCase scholar priest).2.2

/-! Lev.21.9 |  | Is a verse needed for the daughter born of a rape?
The verse names the priest’s daughter. No explicit verse names a man’s daughter born of a rape. In that case the punishment needs a derivation exactly when no explicit verse covers it. -/
theorem derived (explicit : Bool) :
    DaughterOfARapedWomanBurned.needsVerse explicit true = true ↔ explicit = false :=
  (DaughterOfARapedWomanBurned.textualCase explicit).2

/-! Lev.21.9 |  | Who is burned when “she dishonour the name of her father”?
Abaye contrasts the priest’s daughter, who profanes her father, with a daughter her father profanes. The man is burned only in the second case, when he is her father. -/
theorem dishonour (isFather profanesFather : Bool) :
    DaughterOfARapedWomanBurned.manBurned isFather profanesFather = true ↔ isFather = true ∧ profanesFather = false := by
  obtain ⟨_, father, notHim⟩ := DaughterOfARapedWomanBurned.consequence isFather
  cases profanesFather
  · cases isFather
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => father⟩
  · rw [notHim]; exact ⟨fun h => (nomatch h), fun h => (nomatch h.2)⟩

/-! Lev.21.10 |  | May a distinguished person take for himself?
Douay calls the high priest “the greatest among his brethren.” The Talmud first answers that Rabbi Ammi took the coins for the poor. It then makes a distinguished person an exception, using the high priest’s greatness. Either ground permits acquisition. -/
theorem greatest (forThePoor distinguished : Bool) :
    RabbiAmmiAndTheSackOfDinars.mayAcquire forThePoor distinguished = true ↔ forThePoor = true ∨ distinguished = true := by
  obtain ⟨_, poor, neither⟩ := RabbiAmmiAndTheSackOfDinars.textualCase distinguished
  cases forThePoor
  · cases distinguished
    · exact ⟨fun h => absurd h (by rw [neither]; decide), fun h => by cases h <;> contradiction⟩
    · exact ⟨fun _ => .inr rfl, fun _ => (RabbiAmmiAndTheSackOfDinars.consequence false).2⟩
  · exact ⟨fun _ => .inl rfl, fun _ => poor⟩

/-! Lev.21.10 |  | When could the greatest among his brethren lack learning?
The four respects of greatness are strength, beauty, wisdom and wealth. Rav Yosef assigns the unlearned high priest to the Second Temple, when the office could be bought. The model requires both conditions. -/
theorem wealth (secondTemple appointedForMoney : Bool) :
    WealthOfTheHighPriest.mayBeUnlearned secondTemple appointedForMoney = true ↔ secondTemple = true ∧ appointedForMoney = true :=
  (WealthOfTheHighPriest.consequence secondTemple appointedForMoney).2

/-! Lev.21.10 Lev.21.11 Lev.21.13 Lev.21.14 |  | Where do the two lists of the high priest’s restrictions differ?
Rabbi Yehuda and the Rabbis share five restrictions: uncovering the head, rending garments, defilement for relatives and both marriage rules. They differ only on the return from exile. Two such lists match exactly when they agree on that point. -/
theorem fiveShared (returns returns' : Bool) :
    YehudaAndTheFiveSharedDuties.shared returns = YehudaAndTheFiveSharedDuties.shared returns' ↔ returns = returns' := by
  have differ := YehudaAndTheFiveSharedDuties.textualCase.2.1
  cases returns <;> cases returns'
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h.symm differ, fun h => (nomatch h)⟩
  · exact ⟨fun h => absurd h differ, fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! Lev.21.12 |  | May the high priest follow the bier to the city gate?
Douay says he shall not go out of the holy places. Rabbi Yehuda reads this to keep him inside the Sanctuary, while the first view allows him to go to the city gate. The model lets him leave only under the first view with the gate in question. -/
theorem holyPlaces (yehudaView toCityGate : Bool) :
    HighPriestAndTheBier.leavesTemple yehudaView toCityGate = true ↔ yehudaView = false ∧ toCityGate = true := by
  cases yehudaView
  · rw [(HighPriestAndTheBier.textualCase toCityGate).2]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  · rw [(HighPriestAndTheBier.consequence toCityGate).2]; exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩

/-! Lev.21.13 |  | Is a grown woman still a virgin for the high priest?
Rabbi Meir excludes her because her signs of virginity are no longer complete. Rabbi Elazar and Rabbi Shimon permit her, treating part as the whole. She is fit when either she is not grown or the principle applies. -/
theorem virgin (grown partLikeWhole : Bool) :
    PartOfTheMoneyLikeAllOfIt.fitForHighPriest grown partLikeWhole = true ↔ (grown = true → partLikeWhole = true) := by
  obtain ⟨_, meir, others, young⟩ := PartOfTheMoneyLikeAllOfIt.consequence
  cases grown <;> cases partLikeWhole
  · exact ⟨fun _ h => (nomatch h), fun _ => young⟩
  · exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · rw [meir]; exact ⟨fun h => (nomatch h), fun h => h rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ => others⟩

/-! Lev.21.14 |  | Does a convert’s daughter born in holiness qualify?
Douay closes with “a maid of his own people.” The discussion admits a daughter of converts conceived after conversion and still requires virginity. For her, fitness turns on that condition alone. -/
theorem ownPeople (virgin : Bool) :
    ConvertBornInHolinessToPriesthood.fitForHighPriest true virgin = true ↔ virgin = true := by
  rw [(ConvertBornInHolinessToPriesthood.textualCase virgin).2]

/-! Lev.21.14 Deu.23.3 |  | When is a daughter of two peoples in question?
The discussion turns to an Ammonite who married an Israelite woman, since an Ammonite couple would be like converts. The case arises exactly when the mother is an Israelite. -/
theorem twoPeoples (motherIsraelite : Bool) :
    ConvertBornInHolinessToPriesthood.fromTwoPeoples true motherIsraelite = true ↔ motherIsraelite = true := by
  rw [(ConvertBornInHolinessToPriesthood.consequence motherIsraelite).2]

/-! Lev.21.17 Lev.21.21 | aaron | Who counts as “of the seed of Aaron”?
Rabbi Yoḥanan reads the phrase as someone equal to Aaron’s seed, so blemishes that disfigure a person disqualify. A priest is fit to serve exactly when he is of that seed and resembles it. -/
theorem seedOfAaron (ofAaronsSeed resemblesSeed : Bool) :
    BlemishesOfPriestAndBeast.fitPriest ofAaronsSeed resemblesSeed = true ↔ ofAaronsSeed = true ∧ resemblesSeed = true :=
  (BlemishesOfPriestAndBeast.consequence ofAaronsSeed resemblesSeed).2

/-! Lev.21.20 Lev.22.22 |  | Why can the blemishes of a beast not supply those of a priest?
Both lists mention blindness, a broken limb and scurf. The derivation from animals fails because they are themselves offered on the altar and a priest is not. A refutation needs a feature shared by the sources and absent from the target. -/
theorem lists (shareFeature targetLacks : Bool) :
    BlemishesOfPriestAndBeast.refuted shareFeature targetLacks = true ↔ shareFeature = true ∧ targetLacks = true :=
  (BlemishesOfPriestAndBeast.textualCase shareFeature targetLacks).2

end Bible.PriestlyAgreements

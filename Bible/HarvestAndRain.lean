import Bible.Catalog

namespace Bible.HarvestAndRain

/-! Deu.25.13 Deu.25.14 Deu.25.15 Deu.25.16 |  | Can a larger and a smaller weight both represent the same standard?
The passage requires a single just measure. If a pair of weights of different sizes each claimed to equal that measure, equality would contradict their difference. -/
theorem weights (small large standard : Nat) (gap : small < large) :
    ¬ (small = standard ∧ large = standard) := by
  omega

/-! Deu.26.5 Deu.26.9 Deu.26.10 Deu.26.11 |  | Why does the recital end with a basket and a shared feast?
The speaker recalls receiving the land and offers its first fruits. The household is also asked to share its rejoicing with the Levite and the stranger. Taking both instructions together leaves neither guest out. -/
theorem guests (land gift levite stranger : Prop) (received : land)
    (offer : land → gift) (feast : land → levite ∧ stranger) :
    gift ∧ ¬ (¬ levite ∨ ¬ stranger) := by
  obtain ⟨l,s⟩ := feast received
  exact ⟨offer received,fun h => h.elim (fun no => no l) (fun no => no s)⟩

/-! Deu.26.12 Deu.26.13 |  | Can a household truthfully make the declaration while leaving one recipient out?
The declaration names four recipients. If all four shares are required, withholding any one prevents the household from making the complete claim. -/
theorem shares (levite stranger orphan widow : Prop) :
    (¬ levite ∨ ¬ stranger ∨ ¬ orphan ∨ ¬ widow) →
      ¬ (levite ∧ stranger ∧ orphan ∧ widow) := by
  rintro h ⟨a,b,c,d⟩
  rcases h with e | e | e | e
  · exact e a
  · exact e b
  · exact e c
  · exact e d

/-! Deu.28.1 Deu.28.2 Deu.28.9 Deu.28.13 Deu.28.14 |  | Which condition joins the opening promises?
The promises of blessing, consecration and standing each appeal to faithful observance. Taking that condition in the full sense, including walking in the commanded ways, gives all three conclusions together. -/
theorem promises (observe blessed holy raised : Prop)
    (first : observe → blessed) (second : observe → holy) (third : observe → raised) :
    observe → blessed ∧ holy ∧ raised :=
  fun h => ⟨first h,second h,third h⟩

/-! Deu.28.12 Deu.28.23 Deu.28.24 |  | How does the image of dust reverse the promise of rain?
The two descriptions concern the same land and season. If the promised season supplies rain and the warning replaces that rain with dust, the two descriptions cannot both apply to that season. -/
theorem season (promise warning rain : Prop)
    (supply : promise → rain) (dust : warning → ¬ rain) :
    ¬ (promise ∧ warning) :=
  fun both => dust both.2 (supply both.1)

/-! Deu.28.15 Deu.28.27 Deu.28.45 |  | How does the list of afflictions relate to the opening warning?
The warning introduces a list and the closing verse repeats its condition. Treating the unhealed affliction as one item gives a consequence within that warning. This implication makes no inference about the conduct of a particular sick person. -/
theorem list (disobey warning affliction : Prop)
    (opening : disobey → warning) (item : warning → affliction) :
    disobey → affliction :=
  fun h => item (opening h)

/-! Deu.28.38 Deu.28.39 Deu.28.40 |  | Does doing the work ensure a harvest?
The warning places planting beside loss of the crop. One worked vineyard with no grapes to gather is enough to refute an unconditional guarantee of fruit for every cultivated field. -/
theorem vineyard {Field : Type} (worked yields : Field → Prop) (vine : Field)
    (labor : worked vine) (loss : ¬ yields vine) :
    ¬ (∀ f, worked f → yields f) :=
  fun claim => loss (claim vine labor)

/-! Deu.28.47 Deu.28.48 |  | What does thirst add to the reversal of abundance?
The passage contrasts abundance with a list of distinct needs. In the scene of deprivation, supplying food alone would still leave the stated lack of water unresolved. -/
theorem thirst (food water : Prop) (lack : ¬ water) :
    food → ¬ (food ∧ water) :=
  fun _ supplied => lack supplied.2

/-! Deu.28.53 Deu.28.54 Deu.28.55 |  | What explains the collapse of sharing in the warning?
The text connects extreme deprivation to a failure of generosity even within a household. In the narrated case the person previously known for gentleness withholds food. That case challenges an unconditional inference from gentleness to sharing. -/
theorem scarcity (gentle scarcity sharesFood : Prop)
    (character : gentle) (extreme : scarcity) (account : scarcity → ¬ sharesFood) :
    ¬ (gentle → sharesFood) :=
  fun rule => account extreme (rule character)

/-! Deu.28.45 Deu.28.58 Deu.28.62 |  | What makes the change from many to few a decrease?
The passage attributes the loss to failure to heed the law. Under that condition the surviving number falls below the earlier multitude, so at least one person is missing from the count. -/
theorem remnant (before afterCount : Nat) (ignored : Prop)
    (warning : ignored → afterCount < before) (failed : ignored) :
    0 < before - afterCount := by
  have := warning failed
  omega

/-! Deu.28.68 Deu.17.16 | israel egypt | What makes the voyage to Egypt a reversal?
The earlier rule forbids the king to send the people back to Egypt to acquire more horses. The warning envisions Israel carried back by ship. Distinguish a ban on a ruler’s action from a claim about which destinations are possible. -/
theorem voyage (forbidden : Talmud.Person → Catalog.Entry → Prop)
    (rule : forbidden Catalog.israel Catalog.egypt)
    (possible : Talmud.Person → Catalog.Entry → String → Prop)
    (scene : possible Catalog.israel Catalog.egypt "ship") :
    ¬ (∀ land, forbidden Catalog.israel land → ∀ means, ¬ possible Catalog.israel land means) := by
  exact fun excludes => excludes Catalog.egypt rule "ship" scene

end Bible.HarvestAndRain

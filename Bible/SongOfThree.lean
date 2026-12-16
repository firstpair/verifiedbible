import Bible.Catalog

namespace Bible.SongOfThree

/-! Dan.1.6 Dan.1.7 Dan.3.12 Dan.3.88 Dan.3.93 Dan.3.97 | hananiah mishael azariah | Why do the three names in the song differ from the three called out by the king?
Resolve Sidrach, Misach and Abdenago to Hananiah, Mishael and Azariah using the naming scene. The song places Azariah second. The two lists are permutations of three distinct people. -/
theorem names  : [Catalog.hananiah, Catalog.mishael, Catalog.azariah].Perm
    [Catalog.hananiah, Catalog.azariah, Catalog.mishael] ∧
    [Catalog.hananiah, Catalog.mishael, Catalog.azariah].Nodup := by
  exact ⟨List.Perm.cons _ (List.Perm.swap _ _ []), by decide⟩

/-! Dan.3.1 Dan.3.2 Dan.3.3 Dan.3.4 Dan.3.5 Dan.3.6 Dan.3.7 Dan.3.8 Dan.3.9 Dan.3.10 Dan.3.11 | nebuchadnezzar | Does the order to bow mean that every listener obeys?
The herald addresses all listeners. One listener who refuses is enough to distinguish the announced rule from the observed response. -/
theorem summons {Person : Type} (heard bows : Person → Prop) (w : Person) (attends : heard w)
    (refusal : ¬ bows w) : ¬ ∀ x, heard x → bows x := by
  exact fun universal => refusal (universal w attends)

/-! Dan.3.14 Dan.3.15 Dan.3.16 Dan.3.17 Dan.3.18 | hananiah mishael azariah | Does the answer depend on knowing that rescue will occur?
The three affirm the power to deliver and state their refusal even if no rescue occurs. Combine the refusal in both possible cases without deriving actual rescue from ability. -/
theorem resolve (rescued bows : Prop) (yes : rescued → ¬ bows) (no : ¬ rescued → ¬ bows) : ¬ bows := by
  exact fun b => no (fun h => yes h b) b

/-! Dan.3.19 Dan.3.20 Dan.3.21 Dan.3.22 Dan.3.23 Dan.3.24 Dan.3.46 Dan.3.47 Dan.3.48 Dan.3.49 Dan.3.50 Dan.3.94 | hananiah mishael azariah | Can the report about people near the furnace be applied unchanged to those inside?
The narrative describes harm near the furnace and preservation in its midst. Since the outcomes differ, a single uniform outcome for both positions cannot represent the account. -/
theorem heat {Place : Type} (hurt : Place → Prop) (near within : Place)
    (a : hurt near) (b : ¬ hurt within) : near ≠ within ∧ ¬ (∀ x, hurt x) := by
  exact ⟨fun eq => b (eq ▸ a), fun all => b (all within)⟩

/-! Dan.3.25 Dan.3.26 Dan.3.27 Dan.3.28 Dan.3.29 Dan.3.30 Dan.3.31 Dan.3.32 Dan.3.33 Dan.3.34 Dan.3.35 Dan.3.36 Dan.3.37 Dan.3.43 Dan.3.44 Dan.3.45 | azariah abraham isaac jerusalem | How can Azariah admit fault and still appeal to mercy?
The plea invokes the promise to the ancestors. If that promise supplies a reason to petition even after wrongdoing, innocence is not a necessary condition for making this petition. -/
theorem mercy (innocent promise plead : Prop) (fault : ¬ innocent) (given : promise)
    (appeal : promise → plead) : ¬ (plead → innocent) := by
  exact fun required => fault (required (appeal given))

/-! Dan.3.38 Dan.3.39 Dan.3.40 Dan.3.41 Dan.3.42 | azariah | How is a petition possible when offerings are unavailable?
Azariah asks for a contrite heart to be accepted like an offering. Under the proposed comparison, an inward offering remains possible even in the absence of the usual means. This models the request. -/
theorem offering (usual contrite : Prop) (absent : ¬ usual) : (usual ∨ contrite) ↔ contrite := by
  exact ⟨fun h => h.resolve_left absent, Or.inr⟩

/-! Dan.3.51 Dan.3.52 Dan.3.53 Dan.3.54 Dan.3.55 Dan.3.56 Dan.3.88 Dan.3.89 Dan.3.90 | hananiah mishael azariah | Does singing with one voice reduce the number of singers?
Model one refrain sung by the three named participants. The list of performances has three entries and the list of distinct refrains has one. -/
theorem voices  : let chorus := [Catalog.hananiah, Catalog.azariah, Catalog.mishael].map (fun _ => "bless")
    chorus.length = 3 ∧ chorus.eraseDups.length = 1 := by
  decide

/-! Dan.3.57 Dan.3.58 Dan.3.59 Dan.3.60 Dan.3.61 Dan.3.62 Dan.3.63 Dan.3.64 Dan.3.65 Dan.3.74 Dan.3.75 Dan.3.76 | hananiah mishael azariah | Why can a call to all works include waters above the heavens and plants on earth?
Take the opening invitation as a universal statement and the named examples as instances. The model concerns who is addressed, without assuming a physical account of the sky. -/
theorem allWorks {Work : Type} (called : Work → Prop) (waters plants : Work) (all : ∀ w, called w) :
    called waters ∧ called plants := by
  exact ⟨all waters, all plants⟩

/-! Dan.3.66 Dan.3.67 Dan.3.68 Dan.3.69 Dan.3.70 Dan.3.71 Dan.3.72 Dan.3.73 | hananiah mishael azariah | Does addressing cold and heat require that they occur at the same moment?
The invitations cover both conditions. A model with cold on one day and heat on another satisfies the two invitations while never combining the conditions at a single time. -/
theorem opposites  : (∃ t : Bool, t = false) ∧ (∃ t : Bool, t = true) ∧ ¬ (∃ t : Bool, t = false ∧ t = true) := by
  decide

inductive Address where
  | springs | seasAndRivers | aquaticLife | birds | landAnimals | people
  deriving DecidableEq

def sequence := [Address.springs, .seasAndRivers, .aquaticLife, .birds, .landAnimals, .people]

/-! Dan.3.77 Dan.3.78 Dan.3.79 Dan.3.80 Dan.3.81 Dan.3.82 | hananiah mishael azariah | Where do the moving creatures of the waters enter the song?
Take one entry per verse, keeping seas and rivers together. The appeal to aquatic life comes immediately after those waters and immediately before the birds. The list then moves to animals on land and people. -/
theorem waters  : (sequence.drop 1).take 3 = [.seasAndRivers, .aquaticLife, .birds] ∧
    sequence.head? = some .springs ∧ sequence.getLast? = some .people := by
  decide

/-! Dan.3.82 Dan.3.83 Dan.3.84 Dan.3.85 Dan.3.86 Dan.3.87 Dan.3.88 | hananiah mishael azariah | Must the groups addressed after humanity be additional populations?
A call addressed to all people can include the later named groups. Assuming the priests belong to that wider class, the general invitation already reaches every priest. -/
theorem groups {Person : Type} (human priest invited : Person → Prop)
    (all : ∀ p, human p → invited p) (sub : ∀ p, priest p → human p) : ∀ p, priest p → invited p := by
  exact fun p h => all p (sub p h)

/-! Dan.3.93 Dan.3.94 Dan.3.95 Dan.3.96 Dan.3.97 Dan.3.98 Dan.3.99 Dan.3.100 | nebuchadnezzar hananiah mishael azariah | What evidence does the gathering have for the king’s report?
The observers inspect bodies, clothing and even the absence of a smell. Compare the joint testimony with a weaker claim about clothing alone. Knowing that a garment is intact cannot supply a missing observation about the body. -/
theorem report (body garment smell : Prop) (cloth : garment) (odor : smell) :
    (body ∧ garment ∧ smell) ↔ body := by
  exact ⟨And.left, fun b => ⟨b, cloth, odor⟩⟩

end Bible.SongOfThree

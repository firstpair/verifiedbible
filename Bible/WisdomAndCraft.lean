import Bible.Catalog

namespace Bible.WisdomAndCraft

/-! Wis.13.1 Wis.13.2 Wis.13.3 Wis.13.4 Wis.13.5 Wis.13.6 Wis.13.7 Wis.13.8 Wis.13.9 |  | How can the seekers be less to blame yet still answerable?
The passage gives weight to the desire to find God among visible works. It also argues that the capacity to judge the world gives grounds to recognise its maker. Less blame need not mean no blame. A positive lesser value satisfies both judgments. -/
theorem twoVerdicts (seeker other : Nat)
    (remaining : 0 < seeker)
    (less : seeker < other) : seeker ≠ 0 ∧ 2 ≤ other := by
  omega

/-! Wis.13.10 Wis.13.11 Wis.13.12 Wis.13.13 Wis.13.14 |  | How much of the carpenter’s tree remains for the image?
The worker first chooses useful wood for a vessel and burns chips for cooking. The crooked remainder becomes the image. If the three allocations exhaust the tree and both earlier uses are positive, the image uses at least two units less than the full tree. -/
theorem scraps (tree vessel fuel image : Nat)
    (allocation : tree = vessel + fuel + image)
    (first : 0 < vessel)
    (second : 0 < fuel) : image = tree - vessel - fuel ∧ image + 2 ≤ tree := by
  omega

/-! Wis.13.13 Wis.13.14 Wis.13.15 Wis.13.16 Wis.13.17 Wis.13.18 Wis.13.19 |  | What does fastening the image to a wall reveal about the later request for help?
The maker fastens the carving because it cannot prevent its own fall. He then asks it for life, health and a good journey. The journey request to something unable to walk is a concrete instance of requesting a capacity the object lacks. -/
theorem ironFastening (asks canDo : String → Prop)
    (travel : asks "walk" ∧ ¬ canDo "walk")
    (health : asks "heal" ∧ ¬ canDo "heal") :
    ¬ (∀ task, asks task → canDo task) ∧ ∃ a b, a ≠ b ∧ asks a ∧ asks b := by
  exact ⟨fun h => travel.2 (h _ travel.1),"walk","heal",by decide,travel.1,health.1⟩

/-! Wis.13.19 Wis.14.1 Wis.14.2 Wis.14.3 Wis.14.4 Wis.14.5 Wis.14.6 Wis.14.7 Wis.10.4 |  | Why does a successful voyage fail to settle which object deserves the sailor’s trust?
The sailor petitions a carving weaker than his craft. The passage credits the workman for construction and providence for guidance, recalling Noe’s vessel. A successful passage with a powerless image therefore fits the stated account. -/
theorem twoPiecesOfWood (vessel carving : Nat)
    (built guided rescued imageHelps : Prop)
    (weaker : carving < vessel)
    (passage : built → guided → rescued)
    (crossing : built ∧ guided)
    (inert : ¬ imageHelps) : vessel ≠ carving ∧ rescued ∧ ¬ (rescued → imageHelps) := by
  exact ⟨Nat.ne_of_gt weaker,passage crossing.1 crossing.2,fun h => inert (h (passage crossing.1 crossing.2))⟩

/-! Wis.14.7 Wis.14.8 Wis.14.9 Wis.14.10 Wis.14.11 |  | Can the material alone distinguish blessed wood from a condemned image?
One piece of wood carries a person to safety, while another is called a god and judged with its maker. Assigning a common material to opposite evaluations rules out any classification using material alone. -/
theorem material (material : Bool → Nat)
    (praiseworthy : Bool → Prop)
    (wood : material true = material false)
    (vessel : praiseworthy true)
    (image : ¬ praiseworthy false) :
    ¬ ∃ classify : Nat → Prop, ∀ x, praiseworthy x ↔ classify (material x) := by
  rintro ⟨f,h⟩
  have v := (h true).mp vessel
  rw [wood] at v
  exact image ((h false).mpr v)

/-! Wis.14.12 Wis.14.13 Wis.14.14 Wis.14.15 Wis.14.16 |  | How does a private memorial become an obligation in the account?
A father loses a son, fashions an image, establishes rites and sees the practice pass into custom. Later command makes it law. The claim that such worship had a beginning is compatible with its later force as an inherited rule. -/
theorem memorialToLaw (death carving rites decree : Nat)
    (grief : death < carving)
    (practice : carving < rites)
    (custom : rites < decree) : 3 ≤ decree - death ∧ death < decree := by
  omega

/-! Wis.14.15 Wis.14.16 Wis.14.17 Wis.14.18 Wis.14.19 Wis.14.20 Wis.14.21 |  | Why can distance from a king and grief over a child have a common result?
One image is made after bereavement. The other makes a distant ruler present to subjects, with the artist’s skill intensifying the impression. Each route can end in giving a human image a divine name. Neither affection nor political loyalty need be present in both cases. -/
theorem twoOrigins (grief distance skill memorial likeness worship : Prop)
    (son : grief → memorial)
    (king : distance → skill → likeness)
    (rites : memorial → worship)
    (crowd : likeness → worship) : grief ∨ distance ∧ skill → worship := by
  grind

/-! Wis.14.22 Wis.14.23 Wis.14.24 Wis.14.25 Wis.14.26 Wis.14.27 Wis.14.28 |  | How does the inventory of wrongs challenge the speakers’ use of “peace”?
The text reports a declaration of peace alongside murder, theft and infidelity. If peace excludes those acts, the inventory refutes the report’s adequacy. It takes only one confirmed violation to reach that result. -/
theorem wordPeace (calledPeace peace murder theft perjury : Prop)
    (meaning : peace → ¬ (murder ∨ theft ∨ perjury))
    (record : calledPeace ∧ (murder ∨ theft ∨ perjury)) : ¬ (calledPeace → peace) := by
  grind

/-! Wis.14.28 Wis.14.29 Wis.14.30 Wis.14.31 |  | Why can a false oath incur judgment even if the invoked image has no power?
The swearer relies on the image’s lack of life. The closing explanation assigns punishment to justice and identifies two faults, false worship and dishonest swearing. A powerless image therefore supplies no inference to immunity. -/
theorem oath (power relies swears judged : Prop)
    (lifeless : ¬ power)
    (twoFaults : relies ∧ swears)
    (justice : relies → swears → judged) : judged ∧ ¬ (¬ power → ¬ judged) := by
  grind

/-! Wis.15.1 Wis.15.2 Wis.15.3 |  | What survives the division between sinning and refraining from sin?
The prayer claims belonging in the first case and knowledge of belonging in the second. When knowledge entails the thing known, either branch yields belonging. The result does not license either course of conduct. -/
theorem bothBranches (sins belongs knows : Prop)
    (one : sins → belongs)
    (other : ¬ sins → knows)
    (knowledge : knows → belongs) : belongs := by
  by_cases h : sins
  · exact one h
  · exact knowledge (other h)

/-! Wis.15.4 Wis.15.5 Wis.15.6 Wis.15.14 Wis.15.15 Wis.15.16 Wis.15.17 |  | Why can the author rank a mortal above the thing he worships?
The painted object can attract desire but cannot see, breathe or hear. The maker has at least lived whereas the image never has. Even a short life gives a strict difference on the chosen measure. -/
theorem makerAndImage (life : Bool → Nat)
    (maker : 0 < life true)
    (figure : life false = 0) : life false < life true ∧ life true ≠ life false := by
  omega

/-! Wis.15.7 Wis.15.8 |  | Does clay determine the purpose of a vessel?
The potter assigns opposite uses to two vessels from the same earth, then makes an image from that material. If use were a function of clay alone, the first two vessels would have the same use. -/
theorem sameClay (clay : Nat → Nat)
    (clean : Nat → Prop)
    (same : clay 0 = clay 1)
    (vessels : clean 0 ∧ ¬ clean 1) : ¬ ∃ f : Nat → Prop, ∀ x, clean x ↔ f (clay x) := by
  rintro ⟨f,h⟩
  have a := (h 0).mp vessels.1
  rw [same] at a
  exact vessels.2 ((h 1).mpr a)

/-! Wis.15.8 Wis.15.9 Wis.15.10 Wis.15.11 Wis.15.12 Wis.15.13 |  | What limits the potter’s pursuit of profit?
The maker competes with metalworkers and treats gain as his business. He is himself made of earth and his borrowed life must be returned. If the return has a fixed time, every period of trade must finish within the same finite allowance. -/
theorem borrowedBreath (birth trade lifeEnd : Nat)
    (begun : birth ≤ trade)
    (limited : trade < lifeEnd) : lifeEnd - trade ≤ lifeEnd - birth ∧ 0 < lifeEnd - trade := by
  omega

/-! Wis.15.14 Wis.15.15 Wis.15.16 Wis.15.17 Wis.15.18 Wis.15.19 |  | Does ranking an animal above a lifeless image make the animal worthy of worship?
The closing comparison places a living creature above an insensible object while withholding praise from the creatures under discussion. Relative superiority and fitness for worship can come apart in that very comparison. -/
theorem livingCreature (value : Bool → Nat)
    (worthy : Bool → Prop)
    (rank : value false < value true)
    (withheld : ¬ worthy true) : ¬ ∀ x y, value x < value y → worthy y := by
  exact fun h => withheld (h _ _ rank)

end Bible.WisdomAndCraft

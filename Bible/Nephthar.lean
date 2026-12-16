import Bible.Catalog

namespace Bible.Nephthar

/-! 2Ma.1.18 2Ma.1.19 2Ma.1.20 | nephthar nehemiah persia | Do the reports of a dry pit and thick water contradict one another?
The priests hide the fire and a later generation returns to the site. If a single place is dry at one observation and wet at another, the observations cannot have been simultaneous. -/
theorem pit (water : Nat → Prop) (hidden returned : Nat) (a : ¬ water hidden)
    (b : water returned) (later : hidden ≤ returned) : hidden < returned := by
  have apart : hidden ≠ returned := fun h => a (h ▸ b)
  omega

/-! 2Ma.1.20 2Ma.1.21 2Ma.1.22 2Ma.1.23 | nehemiah jonathan-prayer | Which earlier event does the report of the sun presuppose?
The narrative orders finding the water, bringing it to Nehemias and seeing the sun emerge. Knowing that order does not by itself identify a physical cause. -/
theorem order (found brought sun : Nat) (a : found < brought) (b : brought ≤ sun) :
    found < sun ∧ sun - found = (brought - found) + (sun - brought) := by
  omega

/-! 2Ma.1.23 2Ma.1.24 2Ma.1.25 2Ma.1.26 2Ma.1.27 2Ma.1.28 2Ma.1.29 2Ma.1.30 | nehemiah jonathan-prayer israel moses | Does a prayer for the whole people exclude those in exile?
The prayer includes the scattered people explicitly. If every scattered member belongs to the people and all the people are included in the petition, none of those members is excluded. -/
theorem prayer {Person : Type} (scattered people included : Person → Prop)
    (members : ∀ x, scattered x → people x) (petition : ∀ x, people x → included x) :
    ¬ ∃ x, scattered x ∧ ¬ included x := by
  rintro ⟨x,h,n⟩
  exact n (petition x (members x h))

/-! 2Ma.1.21 2Ma.1.30 2Ma.1.31 2Ma.1.32 | nehemiah nephthar | What can be inferred from the water left over?
The two uses are distinct. Under a fixed supply, a positive remainder after the first use means strictly less than the whole was used at first. -/
theorem remainder (supply first left : Nat) (balance : supply = first + left) :
    0 < left ↔ first < supply := by
  omega

/-! 2Ma.1.33 2Ma.1.34 2Ma.1.35 | persia nehemiah | Does the public report precede the king’s gifts?
The account places an examination between hearing and distributing the gifts. The two intervals sum to the total delay, even if their durations are unknown. -/
theorem investigation (report examine gifts : Nat) (a : report ≤ examine) (b : examine < gifts) :
    report < gifts ∧ gifts - report = examine - report + (gifts - examine) := by
  omega

/-! 2Ma.1.36 | nephthar nehemiah | How many places are implied by Nephthar and Nephi?
The letter explicitly gives a second form for the same place. The names differ, but replacing one label by the other preserves the directory identity. -/
theorem names (identify : String → Catalog.Entry)
    (a : identify "Nephthar" = Catalog.nephthar) (b : identify "Nephi" = Catalog.nephthar) :
    "Nephthar" ≠ "Nephi" ∧ identify "Nephthar" = identify "Nephi" := by
  exact ⟨by decide,a.trans b.symm⟩

/-! 2Ma.4.19 2Ma.4.20 2Ma.4.21 | joppa jerusalem ptolemee-egypt | Does the journey through Joppe identify the destination with the port?
The account moves from the report about galleys to a journey through Joppe to Jerusalem. The port and the end of that journey have different keys. -/
theorem port (port finalCity : Catalog.Entry) (a : port = Catalog.joppa)
    (b : finalCity = Catalog.jerusalem) : port ≠ finalCity := by
  subst port
  subst finalCity
  decide

/-! 2Ma.8.9 2Ma.8.10 2Ma.8.11 2Ma.8.12 2Ma.8.34 2Ma.8.35 2Ma.8.36 | nicanor-ma romans | Does announcing a plan to pay the tribute establish payment?
The word sent to the coastal cities expresses Nicanor’s intention. The account of his return supplies the contrary outcome. An announcement therefore cannot serve as a receipt. -/
theorem expectation (promised paid : Prop) (announcement : promised) (failure : ¬ paid) :
    ¬ (promised → paid) := by
  exact fun h => failure (h announcement)

/-! 2Ma.9.7 2Ma.9.8 2Ma.9.9 | antiochus-illustrious | What force does the reference to the waves have?
The narrator contrasts a claim to control the sea with the need for others to carry the king. If the claim implied complete independence, the reported dependence would refute it. -/
theorem waves (control independent : Prop) (inference : control → independent)
    (carried : ¬ independent) : ¬ control := by
  exact fun h => carried (inference h)

/-! 2Ma.12.3 2Ma.12.4 2Ma.12.5 2Ma.12.6 2Ma.12.7 2Ma.12.8 2Ma.12.9 | joppa jabneel jamnites | Does the second harbour report establish a second completed incident at sea?
The account distinguishes the deed at Joppe from an intention reported at Jamnia. Even granting both statements leaves open whether the second intention was carried out. -/
theorem harbours (firstDeed secondPlan : Prop) (a : firstDeed) (b : secondPlan) :
    ∃ secondDeed : Prop, firstDeed ∧ secondPlan ∧ ¬ secondDeed := by
  exact ⟨False,a,b,id⟩

/-! 2Ma.12.13 2Ma.12.14 2Ma.12.15 2Ma.12.16 | casphin | Can the reported breadth determine the size of the neighbouring pool?
The text gives a breadth of two furlongs. Even in a rectangular model, two different positive lengths produce different areas at that breadth. The shape of the actual pool is unspecified. -/
theorem pool (a b : Nat) (lengths : 0 < a ∧ a < b) : 0 < 2 * a ∧ 2 * a < 2 * b := by
  omega

/-! 2Ma.12.40 2Ma.12.41 2Ma.12.42 2Ma.12.43 | jabneel machabeus | What assumption connects the discovery with the collection?
The account identifies objects associated with Jamnia, interprets the discovery, and describes a collection. A conclusion about the purpose of the collection requires the stated intermediate interpretation. -/
theorem finding (found interpreted collection : Prop) (a : found → interpreted)
    (b : interpreted → collection) : ¬ collection → ¬ found := by
  exact fun n h => n (b (a h))

/-! 2Ma.14.45 | razias-ma | Does the word stream always indicate a watercourse?
The verse uses stream for a flow of blood. Treating this example as a figurative occurrence refutes the rule that every occurrence identifies a river. -/
theorem stream {Verse : Type} (stream river : Verse → Prop) (v : Verse) (word : stream v)
    (context : ¬ river v) : ¬ ∀ x, stream x → river x := by
  exact fun rule => context (rule v word)

/-! 2Ma.15.38 2Ma.15.39 2Ma.15.40 | nicanor-ma | How does the writer use the image of wine and water?
The writer compares variation in drink with variation in style. A sequence containing both elements cannot consist exclusively of repetitions of either one. This formalizes the literary comparison. -/
theorem ending (sequence : List Bool) (water : false ∈ sequence) (wine : true ∈ sequence) :
    ¬ ∃ one, ∀ x ∈ sequence, x = one := by
  rintro ⟨one,all⟩
  exact Bool.false_ne_true ((all false water).trans (all true wine).symm)

end Bible.Nephthar

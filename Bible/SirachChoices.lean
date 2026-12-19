import Bible.Catalog

namespace Bible.SirachChoices

/-! Sir.13.1 Sir.13.2 Sir.13.3 Sir.13.4 Sir.13.5 Sir.13.6 Sir.13.7 Sir.13.8 |  | What does the pairing of an earthen pot with a kettle illustrate about a collision?
Pitch and pride introduce the danger of association. A collision with a stronger vessel can break the earthen pot. The examples of a patron using up a poorer companion give the risk a direction. If the weaker party breaks and the other remains sound, their exposure to contact was mutual while the damage was unequal. -/
theorem earthenPot (touch : Nat → Nat → Prop)
    (broken : Nat → Prop)
    (clay kettle : Nat)
    (strike : touch clay kettle)
    (symm : ∀ x y, touch x y → touch y x)
    (impact : broken clay ∧ ¬ broken kettle) :
    ∃ x y, touch x y ∧ touch y x ∧ broken x ∧ ¬ broken y := by
  exact ⟨_,_,strike,symm _ _ strike,impact⟩

/-! Sir.13.9 Sir.13.10 Sir.13.11 Sir.13.12 Sir.13.13 |  | Can withdrawing after an invitation be reconciled with staying near enough to be remembered?
Humility before God is distinguished from making oneself an easy victim. In approaching a mighty host the guest should avoid both intrusion and disappearance. In a discrete ordering a middle position exists exactly when the two limits leave space for it. -/
theorem invitation (intrusive forgotten : Nat) :
    (∃ d, intrusive < d ∧ d < forgotten) ↔ intrusive + 2 ≤ forgotten := by
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · intro h
    exact ⟨intrusive+1,by omega,by omega⟩

/-! Sir.13.14 Sir.13.15 Sir.13.16 Sir.13.17 Sir.13.18 |  | How can many words from a powerful host pose a danger to the guest?
The host can use conversation to sift the guest and store a damaging reply. The warning to attend to what one hears, wake and seek help follows. If each usable accusation requires a stored reply, saying nothing that can be stored blocks that particular route to accusation. -/
theorem storedWords (said stored used : Nat → Prop)
    (source : ∀ w, stored w → said w)
    (charge : ∀ w, used w → stored w) : ¬ (∃ w, said w) → ¬ (∃ w, used w) := by
  grind

/-! Sir.13.19 Sir.13.20 Sir.13.21 Sir.13.22 Sir.13.23 Sir.13.24 |  | What would follow if the wolf and lamb cannot be companions in the proposed analogy?
Like is said to seek like. The wolf and lamb are followed by the lion and wild ass, an image of predation across ranks. On a reading that makes fellowship of sinner and just require the first pair’s fellowship, the exclusion carries across just that conditional. -/
theorem predator (wolfWithLamb sinnerWithJust : Prop)
    (analogy : sinnerWithJust → wolfWithLamb)
    (limit : ¬ wolfWithLamb) : ¬ sinnerWithJust := by
  grind

/-! Sir.13.25 Sir.13.26 Sir.13.27 Sir.13.28 Sir.13.29 Sir.13.30 |  | Can the audience’s praise serve as a test of wise speech?
Helpers defend the proud words of the wealthy, yet the poor man speaks wisely and finds no place. The later qualification about wealth and conscience prevents making wealth itself the verdict. The two responses defeat recognition as a necessary and sufficient test if the first speech lacks wisdom. -/
theorem twoSpeakers (wise acclaimed : Nat → Prop)
    (rich poor : Nat)
    (first : acclaimed rich ∧ ¬ wise rich)
    (second : wise poor ∧ ¬ acclaimed poor) :
    rich ≠ poor ∧ ¬ (∀ p, wise p → acclaimed p) ∧ ¬ (∀ p, acclaimed p → wise p) := by
  grind

/-! Sir.13.31 Sir.13.32 Sir.14.1 Sir.14.2 |  | Which conditions for happiness concern what the face alone cannot settle?
A changed face is difficult to read. The new blessings refer to speech, remorse, sadness and persistence in hope. If the hearer can establish both pairs independently, each blessing applies without any premise about the expression on a face. -/
theorem hope (slips regrets sad hopes first second : Prop)
    (speech : ¬ slips ∧ ¬ regrets → first)
    (mind : ¬ sad ∧ hopes → second) : hopes → ¬ (slips ∨ regrets ∨ sad) → first ∧ second := by
  grind

/-! Sir.14.3 Sir.14.4 Sir.14.5 Sir.14.6 Sir.14.7 Sir.14.8 Sir.14.9 Sir.14.10 |  | What is the paradox of the person who collects wealth at his own expense?
He stores it for another to squander and takes no pleasure in it himself. Envy directs the eye away and keeps it unsatisfied. If the spendthrift enjoys the hoard, the deprived collector and its enjoying beneficiary must be distinct. -/
theorem hoard (gathers enjoys : Nat → Prop)
    (owner other : Nat)
    (privation : gathers owner ∧ ¬ enjoys owner)
    (benefit : enjoys other) : owner ≠ other ∧ ¬ ∀ p, gathers p → enjoys p := by
  grind

/-! Sir.14.11 Sir.14.12 Sir.14.13 Sir.14.14 Sir.14.15 Sir.14.16 Sir.14.17 |  | What deadline unites kindness to a friend and doing justice?
The chapter urges enjoying a good day, giving to the poor within one’s ability and acting before leaving goods to others. Both the gift to a friend and the work of justice belong before death. Even their later date has to meet that deadline. -/
theorem whileAble (gift justice death : Nat)
    (friend : gift < death)
    (work : justice < death) : max gift justice + 1 ≤ death := by
  omega

/-! Sir.14.18 Sir.14.19 Sir.14.20 Sir.14.21 |  | Does the succession of leaves require the same worker to continue forever?
Leaves fall while others grow. The text pairs the end of a corruptible work with its maker’s passing, then adds honour for the maker of an excellent work. A new living generation at the earlier worker’s death can keep the family present without keeping that worker alive. -/
theorem leaves (alive : Nat → Nat → Prop)
    (old young date : Nat)
    (gone : ¬ alive old date)
    (birth : alive young date) : old ≠ young ∧ ∃ p, alive p date := by
  grind

/-! Sir.14.22 Sir.14.23 Sir.14.24 Sir.14.25 Sir.14.26 Sir.14.27 |  | Whose shelter follows from the seeker pitching a tent near wisdom?
The pupil moves from meditation and listening at the door to fixing a tent to the house. The lodging gives protection from heat. The image explicitly brings the children beneath the branches as well. Protection need not stop at the person who sought it. -/
theorem shelter (camps covered : Nat → Prop)
    (child : Nat → Nat → Prop)
    (shelter : ∀ p, camps p → covered p)
    (family : ∀ p c, camps p → child p c → covered c) :
    ∀ p c, camps p ∧ child p c → covered p ∧ covered c := by
  grind

/-! Sir.15.1 Sir.15.2 Sir.15.3 Sir.15.4 Sir.15.5 Sir.15.6 |  | Which public consequences follow the domestic images of wisdom’s welcome?
The just take hold of wisdom. She is pictured as mother and bride who feeds and gives drink, then raises the pupil among neighbours and opens the mouth in the assembly. Someone denied both public effects cannot have completed this entire sequence. -/
theorem welcome (just holds raised speaks : Prop)
    (beginning : just → holds)
    (welcome : holds → raised ∧ speaks) : just → raised ∧ speaks := by
  grind

/-! Sir.15.7 Sir.15.8 Sir.15.9 Sir.15.10 Sir.15.11 Sir.15.12 Sir.15.13 |  | How does the reply to the proposed excuse bear on deliberately loving error?
Folly and lying are contrasted with truthful speech and fitting praise. The excuses shift responsibility for error to God. The stated aversion to error makes love of it incompatible with fear of God, even where a person voices praise. -/
theorem excuse (fears lovesError praises : Prop)
    (aversion : fears → ¬ lovesError) : praises ∧ lovesError → ¬ fears := by
  grind

/-! Sir.15.14 Sir.15.15 Sir.15.16 Sir.15.17 Sir.15.18 |  | What does it mean for either of the offered alternatives to be given according to choice?
Counsel and commandments precede the paired images of water and fire, life and death. Model the two alternatives by a type with two constructors. A rule returning each chosen alternative determines the whole function on that type. -/
theorem choice (grant : Bool → Bool)
    (one : grant true = true)
    (other : grant false = false) : grant = id := by
  funext a
  cases a
  · exact other
  · exact one

/-! Sir.15.19 Sir.15.20 Sir.15.21 Sir.15.22 |  | How does the author distinguish knowledge of an act from permission for it?
The Lord sees all works. The same passage denies a command or license to sin. Given any wicked act, its being known cannot suffice to infer authorization by either route. -/
theorem permission (known wicked commanded licensed : Nat → Prop)
    (sight : ∀ a, known a)
    (limit : ∀ a, wicked a → ¬ commanded a ∧ ¬ licensed a)
    (caseOfError : ∃ a, wicked a) : ¬ ∀ a, known a → commanded a ∨ licensed a := by
  grind

/-! Sir.16.1 Sir.16.2 Sir.16.3 Sir.16.4 Sir.16.5 Sir.16.6 |  | What test of value is excluded by the comparison between one child and a thousand?
The author values one who fears God above a thousand who lack that fear and compares a wise inhabitant with a desolate tribe. The stated preference directly contradicts a ranking in which every greater count must be better. -/
theorem oneAndMany (worth : Nat → Nat)
    (preference : worth 1000 < worth 1) : ¬ ∀ m n, m < n → worth m < worth n := by
  intro h
  have e := h 1 1000 (by decide)
  omega

/-! Sir.16.7 Sir.16.8 Sir.16.9 Sir.16.10 Sir.16.11 Gen.19.15 Gen.19.16 Gen.19.24 Gen.19.25 | lot sodom | Does destruction of the place where Lot stayed entail his own destruction?
The examples of giants, a proud settlement and the great company on foot concern groups. Sirach identifies one site by its sojourner. Genesis supplies the place and the escort outside. The two accounts together give a counterexample to applying a city’s fate to every former resident. -/
theorem lotAndTown (lodged : Talmud.Person → Catalog.Entry → Prop)
    (destroyed : Catalog.Entry → Prop)
    (escaped : Talmud.Person → Prop)
    (sojourn : lodged Catalog.lot Catalog.sodom)
    (judgment : destroyed Catalog.sodom)
    (escort : escaped Catalog.lot) : ¬ ∀ p t, lodged p t → destroyed t → ¬ escaped p := by
  exact fun h => h _ _ sojourn judgment escort

/-! Sir.16.12 Sir.16.13 Sir.16.14 Sir.16.15 |  | Why does the capacity to forgive leave room for correction?
Mercy and wrath are ascribed to the same agent. Judgment turns on works, distinguishing the robber and the one showing mercy. If a robber does face correction, the power to forgive cannot imply the universal absence of correction. -/
theorem twoPowers (canForgive : Prop)
    (robs corrected : Nat → Prop)
    (mercy : canForgive)
    (judgment : ∀ p, robs p → corrected p)
    (caseOfRobbery : ∃ p, robs p) : ¬ (canForgive → ∀ p, ¬ corrected p) := by
  grind

/-! Sir.16.16 Sir.16.17 Sir.16.18 Sir.16.19 Sir.16.20 Sir.16.21 Sir.16.22 Sir.16.23 |  | Why does an immense creation fail as an argument for being overlooked?
The questioner expects a multitude to hide one person. The response moves through mountains and the deep to the claim that every heart is understood. Hidden storms and hidden works concern the limits of the observer. Any proposed crowd of people with one unknown heart contradicts the universal claim. -/
theorem crowd (knowsHeart : Nat → Prop)
    (sight : ∀ p, knowsHeart p) : ∀ crowd : List Nat, ¬ ∃ p ∈ crowd, ¬ knowsHeart p := by
  exact fun _ ⟨p,_,h⟩ => h (sight p)

/-! Sir.16.24 Sir.16.25 Sir.16.26 Sir.16.27 Sir.16.28 Sir.16.29 Sir.16.30 Sir.16.31 |  | How does the instruction about order connect distinct tasks with uninterrupted work?
The son is asked to listen to an account of creation, its enduring tasks and the earth filled with life. If the works keep to their assigned parts and no two have the same part, neither can occupy the other’s assignment. -/
theorem bounds (assigned active : Nat → Nat)
    (distinct : ∀ x y, assigned x = assigned y → x = y)
    (kept : ∀ x, active x = assigned x) : ∀ x y, x ≠ y → active x ≠ assigned y := by
  grind

/-! Sir.17.1 Sir.17.2 Sir.17.3 Sir.17.4 Sir.17.5 |  | What limit does the creation account place beside the authority given to humanity?
Humans are formed from earth, given a companion and faculties, and set over animals. Their days are numbered and their return to earth is stated. Dominion during life therefore supplies no proof of unlimited days. -/
theorem dominion (rules lives : Nat → Prop)
    (now limit : Nat)
    (authority : rules now)
    (term : ∀ t, limit ≤ t → ¬ lives t) : ¬ ∀ d, rules d → ∀ t, d ≤ t → lives t := by
  intro h
  exact term (max now limit) (by omega) (h now authority _ (by omega))

/-! Sir.17.6 Sir.17.7 Sir.17.8 Sir.17.9 Sir.17.10 Sir.17.11 Sir.17.12 |  | Who receives the charge concerning a neighbour?
Instruction begins with knowledge of good and evil, moves to the ability to praise and then to the law and covenant. The final command concerns every hearer. Two neighbours among the hearers each receive it, even where only one first speaks. -/
theorem bothHearers (hears charged : Nat → Prop)
    (each : ∀ p, hears p → charged p) : ∀ a b, hears a ∧ hears b → charged a ∧ charged b := by
  grind

/-! Sir.17.13 Sir.17.14 Sir.17.15 Sir.17.16 Sir.17.17 Sir.17.18 Sir.17.19 | israel | Does the description of Israel as a special portion exempt its members from scrutiny?
Rulers are set over nations and Israel is called God’s portion. Both the works of the people and the alms of the individual remain in view for repayment. The ancestor key here identifies a house. No work by a member is hidden under the stated universal rule. -/
theorem portion (portion : Talmud.Person → Prop)
    (member : Talmud.Person → Nat → Prop)
    (work : Nat → Nat → Prop)
    (seen : Nat → Prop)
    (chosen : portion Catalog.israel)
    (eyes : ∀ p x a, portion p → member p x → work x a → seen a) :
    ¬ ∃ x a, member Catalog.israel x ∧ work x a ∧ ¬ seen a := by
  grind

/-! Sir.17.20 Sir.17.21 Sir.17.22 Sir.17.23 Sir.17.24 Sir.17.25 Sir.17.26 Sir.17.27 Sir.17.28 |  | Why is a call to return followed by urgency about giving thanks?
The penitent is given a path of justice and told to pray and leave injustice. The following summons to praise locates that act among the living. A plan which reserves all thanksgiving until death cannot meet the call for an actual act of praise. -/
theorem timeToPraise (praises : Nat → Prop)
    (death : Nat)
    (condition : ∀ d, praises d → d < death)
    (delay : ∀ d, praises d → death ≤ d) : ¬ ∃ d, praises d := by
  rintro ⟨d,p⟩
  exact Nat.not_lt_of_ge (delay d p) (condition d p)

/-! Sir.17.29 Sir.17.30 Sir.17.31 |  | Why mention an eclipse when speaking about human limits?
Even the sun, presented as unsurpassed in brightness, suffers an eclipse. In the closing appeal to mortal beings of earth and ashes, the comparison supplies a counterexample to exemption from interruption merely by excellence. -/
theorem eclipse (brightness : Nat → Nat)
    (eclipsed : Nat → Prop)
    (sun : Nat)
    (brightest : ∀ x, brightness x ≤ brightness sun)
    (event : eclipsed sun) : ¬ ∀ p, (∀ x, brightness x ≤ brightness p) → ¬ eclipsed p := by
  exact fun h => h _ brightest event

/-! Sir.18.1 Sir.18.2 Sir.18.3 Sir.18.4 Sir.18.5 Sir.18.6 |  | Where does the claim that one begins upon finishing leave a proposed complete account?
The questions concern declaring all the works, power and mercy of the creator. Interpret beginning again as finding further work at every proposed stopping point. No numbered stage can then be the last stage with something to declare. -/
theorem unfinished (further : Nat → Prop)
    (renewal : ∀ n, ∃ m, n < m ∧ further m) : ¬ ∃ n, ∀ m, further m → m ≤ n := by
  rintro ⟨n,h⟩
  obtain ⟨m,a,b⟩ := renewal n
  exact Nat.not_le_of_lt a (h m b)

/-! Sir.18.7 Sir.18.8 Sir.18.9 Sir.18.10 Sir.18.11 Sir.18.12 Sir.18.13 Sir.18.14 |  | How do the recipients in the comparison of compassion differ?
The hundred years and drop of sea water introduce the fragility to which patience responds. The text compares a neighbour with all flesh and gives the image of a shepherd correcting the flock. Every neighbour falls within the wider scope. Any person outside the neighbourhood witnesses a strict extension. -/
theorem neighbour (neighbour human shownMercy : Nat → Prop)
    (nearby : ∀ p, neighbour p → human p)
    (allFlesh : ∀ p, human p → shownMercy p)
    (distant : ∃ p, human p ∧ ¬ neighbour p) :
    (∀ p, neighbour p → shownMercy p) ∧ ∃ p, shownMercy p ∧ ¬ neighbour p := by
  grind

/-! Sir.18.15 Sir.18.16 Sir.18.17 Sir.18.18 |  | Does the higher valuation of a good word require withholding the gift?
The author compares a word that relieves grief to dew cooling heat and censures bitter reproach. Both the word and the gift are found together in the just giver. That case excludes any rule making them mutually exclusive. -/
theorem giftAndWord (kind gives : Nat → Prop)
    (exampleOfJustice : ∃ p, kind p ∧ gives p) : ¬ ∀ p, kind p → ¬ gives p := by
  grind

/-! Sir.18.19 Sir.18.20 Sir.18.21 Sir.18.22 Sir.18.23 Sir.18.24 Sir.18.25 Sir.18.26 |  | What common structure do the counsel about judgment and the instruction on prayer share?
Self-examination precedes judgment and preparation precedes prayer, as learning precedes speaking. The warning to remember poverty even in plenty explains the urgency. When prayer itself is before judgment, both preparations must already be past at judgment. -/
theorem preparation (exam preparation prayer judgment : Nat)
    (first : exam < judgment)
    (second : preparation < prayer)
    (before : prayer < judgment) : max preparation exam < judgment := by
  omega

/-! Sir.18.27 Sir.18.28 Sir.18.29 Sir.18.30 Sir.18.31 Sir.18.32 Sir.18.33 Sir.19.1 Sir.19.2 Sir.19.3 |  | How does a feast bought on credit illustrate the warning about small losses?
Prudence in words is followed by conduct, restraint of desire and a warning against borrowing when the purse is empty. The next chapter connects drink and gradual loss. With a fixed positive charge and no repayment, even one more feast strictly increases the amount owed. -/
theorem feast (charge n : Nat)
    (positive : 0 < charge) : n * charge < (n + 1) * charge := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! Sir.19.4 Sir.19.5 Sir.19.6 Sir.19.7 Sir.19.8 Sir.19.9 |  | Why distinguish attentive listening from loyalty?
The passage warns against hasty belief, delight in wrongdoing and repeating a harsh disclosure. A listener may appear to defend the speaker while privately hostile. Being heard and apparently defended therefore fails as a sufficient test of goodwill. -/
theorem confidence (hears defends hostile : Nat → Prop)
    (watcher : ∃ p, hears p ∧ defends p ∧ hostile p) :
    ¬ ∀ p, hears p → defends p → ¬ hostile p := by
  grind

/-! Sir.19.10 Sir.19.11 Sir.19.12 Sir.19.13 Sir.19.14 Sir.19.15 Sir.19.16 Sir.19.17 |  | How does the instruction to let a report die fit the command to question a friend?
The hearer need not spread the report to others. Private admonition leaves room for denial, an unintended slip or an actual fault to correct. Directing the question only to the friend makes it possible to address that friend without circulating the report to anyone else. -/
theorem report (friend : Nat) : ∃ asks : Nat → Prop, asks friend ∧ ∀ p, p ≠ friend → ¬ asks p := by
  exact ⟨(· = friend),rfl,fun _ h => h⟩

/-! Sir.19.18 Sir.19.19 Sir.19.20 Sir.19.21 Sir.19.22 |  | Which kind of skill fails the proposed test of wisdom?
Fear of God and obedience are contrasted with ingenious wrongdoing. The text explicitly allows an unjust form of subtlety. Given that wicked devices are excluded from wisdom, possession of subtlety alone cannot be sufficient. -/
theorem subtlety (subtle unjust wise : Nat → Prop)
    (device : ∃ p, subtle p ∧ unjust p)
    (criterion : ∀ p, unjust p → ¬ wise p) : ¬ ∀ p, subtle p → wise p := by
  grind

/-! Sir.19.23 Sir.19.24 Sir.19.25 Sir.19.26 Sir.19.27 Sir.19.28 |  | What happens to the appearance of humility when the only obstacle to wrongdoing is lack of power?
The appearance of lowliness and observations of dress, gait and laughter belong beside a warning about deceit and false rebuke. In the example where opportunity alone is missing, the same outward submission is compatible with a readiness to act when opportunity arrives. -/
theorem occasion (appearsLowly opportunity doesWrong : Nat → Prop)
    (actor : Nat)
    (display : appearsLowly actor)
    (intent : opportunity actor → doesWrong actor) :
    opportunity actor → ¬ ∀ p, appearsLowly p → ¬ doesWrong p := by
  grind

end Bible.SirachChoices

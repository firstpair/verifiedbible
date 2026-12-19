import Bible.Catalog

namespace Bible.MarkHouse

/-! Mrk.2.1 Mrk.2.2 Mrk.2.3 Mrk.2.4 Mrk.2.5 Mat.9.2 Luk.5.18 Luk.5.19 Luk.5.20 | bearers-of-bed jesus capernaum paralytic-on-bed | Which details are shared when the man on the bed is brought to Jesus?
Matthew has the bed and the faith. Mark locates the return in Capharnaum, counts four bearers and tells how the roof was uncovered. Luke mentions tiles. Keeping the counts optional records what each account supplies. Only a single number survives the removal of the two empty entries. -/
theorem roof (brings : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (trust : Catalog.Entry → Prop)
    (seen : trust Catalog.«bearers-of-bed»)
    (place : town Catalog.jesus = Catalog.capernaum)
    (bed : brings Catalog.«bearers-of-bed» Catalog.«paralytic-on-bed» Catalog.jesus) :
    let counts : List (Option Nat) := [none,some 4,none]
  counts.filterMap id = [4] ∧ ∃ g p, trust g ∧ brings g Catalog.«paralytic-on-bed» p ∧ town p = Catalog.capernaum := by
  exact ⟨rfl,_,_,seen,bed,place⟩

/-! Mrk.2.5 Mrk.2.6 Mrk.2.7 Mrk.2.8 Mrk.2.9 | jesus paralytic-on-bed | Which premise is needed to derive the scribes’ objection from their question?
Jesus addresses the man about forgiveness. The scribes ask who can forgive apart from God. Even granting exclusive authority and construing the speech as a claim to exercise it, the objection needs the further premise that the speaker lacks that authority. -/
theorem thought (claims : Talmud.Person → Talmud.Person → Prop)
    (authorized divine objects : Talmud.Person → Prop)
    (said : claims Catalog.jesus Catalog.«paralytic-on-bed»)
    (alone : ∀ p, authorized p → divine p)
    (rule : ∀ p q, claims p q → ¬ authorized p → objects p) :
    ¬ divine Catalog.jesus → objects Catalog.jesus := by
  intro h
  exact rule _ _ said (fun a => h (alone _ a))

/-! Mrk.2.9 Mrk.2.10 Mrk.2.11 Mrk.2.12 Mat.9.6 Mat.9.7 Luk.5.23 Luk.5.24 Luk.5.25 | paralytic-on-bed jesus | How does the visible command supply the sign offered to the hearers?
The command is to rise, take the bed and go home. The man who was carried now carries the bed. Passing from the public act to the authority to forgive uses the interpretation supplied in the speech. The sight of a man walking alone would leave that step unspecified. -/
theorem walk (rises carries goesHome forgives : Talmud.Person → Prop)
    (rise : rises Catalog.«paralytic-on-bed»)
    (bed : carries Catalog.«paralytic-on-bed»)
    (departure : goesHome Catalog.«paralytic-on-bed»)
    (sign : ∀ p, rises p → carries p → goesHome p → p = Catalog.«paralytic-on-bed» → forgives Catalog.jesus) :
    forgives Catalog.jesus := by
  exact sign _ rise bed departure rfl

/-! Mrk.2.13 Mrk.2.14 Mat.9.9 Luk.5.27 Luk.5.28 | matthew alphaeus jesus | What links the man at the receipt of custom to Matthew’s account?
After teaching by the sea Jesus addresses Levi son of Alpheus, who rises and follows. Matthew names Matthew in the corresponding scene. Under the directory identification the two names lead to a single follower. The parallel actions alone supply no general rule for identifying people. -/
theorem receipt (key : String → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (mark : key "Levi" = Catalog.matthew ∧ father (key "Levi") = Catalog.alphaeus)
    (other : key "Matthew" = Catalog.matthew)
    (response : follows (key "Levi") Catalog.jesus) :
    father (key "Matthew") = Catalog.alphaeus ∧ follows (key "Matthew") Catalog.jesus ∧ key "Matthew" = key "Levi" := by
  grind

/-! Mrk.2.15 Mrk.2.16 Mrk.2.17 | pharisee jesus | How does the comparison with a physician answer the question about company?
The Pharisees ask why Jesus eats with publicans and sinners. Under the comparison, need of a physician supplies a reason for a visit. A restriction to those already well would exclude exactly the sick people used to explain the call. -/
theorem doctor (questions : Catalog.Entry → Talmud.Person → Prop)
    (visits sick : Nat → Prop)
    (asked : questions Catalog.pharisee Catalog.jesus)
    (need : ∃ i, sick i)
    (call : ∀ i, sick i → visits i) :
    questions Catalog.pharisee Catalog.jesus ∧ ¬ (∀ i, visits i → ¬ sick i) := by
  grind

/-! Mrk.2.18 Mrk.2.19 Mrk.2.20 | john pharisee jesus | Can the same companions refrain from fasting and later fast?
The question compares John’s disciples and the Pharisees with the disciples of Jesus. The answer changes the time of the comparison. Presence and removal of the bridegroom give opposite predictions for the companions, so the two occasions cannot coincide. -/
theorem fast (disciples : Talmud.Person → Prop)
    (practice : Catalog.Entry → Prop)
    (disciplesFast : Talmud.Person → Nat → Prop)
    (now later : Nat)
    (others : disciples Catalog.john ∧ practice Catalog.pharisee)
    (withHim : ¬ disciplesFast Catalog.jesus now)
    (taken : disciplesFast Catalog.jesus later) :
    disciples Catalog.john ∧ practice Catalog.pharisee ∧ now ≠ later := by
  grind

/-! Mrk.2.21 Mrk.2.22 |  | Why does replacing just the contents fail in the second illustration?
Raw cloth enlarges the tear in an old garment. New wine in old skins loses both wine and containers. If saving both is required in the wine case and the wine is new, the old container is excluded by either loss. -/
theorem losses (patch oldGarment larger fresh oldSkin wineLost skinLost : Prop)
    (pull : patch ∧ oldGarment → larger)
    (burst : fresh ∧ oldSkin → wineLost ∧ skinLost) :
    patch → ¬ larger → fresh → (¬ wineLost ∨ ¬ skinLost) → ¬ oldGarment ∧ ¬ oldSkin := by
  grind

/-! Mrk.2.23 Mrk.2.24 Mrk.2.25 Mrk.2.26 1Sa.21.1 1Sa.21.2 1Sa.21.3 1Sa.21.4 1Sa.21.5 1Sa.21.6 | pharisee david abiathar ahimelech | Whom does each account name in the episode of David and the loaves?
The sabbath objection of the Pharisees prompts the example of David sharing bread in need. Mark places the event under Abiathar. Samuel names Achimelech as the priest David addresses. Equality of the events alone cannot make a time designation and the identity of the addressee interchangeable. -/
theorem bread (objects : Catalog.Entry → Prop)
    (underPriest addressed : Talmud.Person → Talmud.Person)
    (question : objects Catalog.pharisee)
    (time : underPriest Catalog.david = Catalog.abiathar)
    (met : addressed Catalog.david = Catalog.ahimelech) :
    objects Catalog.pharisee ∧ underPriest Catalog.david ≠ addressed Catalog.david := by
  exact ⟨question,by rw [time,met] <;> decide⟩

/-! Mrk.2.27 Mrk.2.28 |  | What carries the argument from the purpose of the sabbath to authority over it?
Distinguish the one for whose sake a provision is made from the provision itself. Moving from that order to lordship requires the further claim linking the Son of man to what is made for man. Reversing the order removes the stated basis for the inference. -/
theorem purpose (forMan manForSabbath lord : Prop)
    (order : forMan ∧ ¬ manForSabbath)
    (bridge : forMan → lord) : lord ∧ ¬ (forMan → manForSabbath) := by
  grind

/-! Mrk.3.1 Mrk.3.2 Mrk.3.3 Mrk.3.4 Mrk.3.5 Mrk.3.6 | jesus pharisee herodian | Who proposes to destroy after the question about saving life?
The watched act restores a hand. Those watching say nothing when asked to choose good or harm and saving or destroying. The consultation by the Pharisees with the Herodians comes immediately after the restoration. Recording the subjects of the two acts prevents their purposes from being exchanged. -/
theorem watchers (heals : Talmud.Person → Nat)
    (consults : Catalog.Entry → Catalog.Entry → Nat)
    (aimsAtHarm : Catalog.Entry → Catalog.Entry → Prop)
    (later : heals Catalog.jesus < consults Catalog.pharisee Catalog.herodian)
    (plot : aimsAtHarm Catalog.pharisee Catalog.herodian) :
    ∃ partner, aimsAtHarm Catalog.pharisee partner ∧ heals Catalog.jesus < consults Catalog.pharisee partner := by
  exact ⟨_,plot,later⟩

/-! Mrk.3.7 Mrk.3.8 Mrk.3.9 Mrk.3.10 | jesus galilee judea jerusalem idumea jordan tyre sidon | How many geographical references explain the request for a small ship?
The crowd by the sea is described with seven geographical markers. For the people from beyond the Jordan, the river marks a boundary. Tyre and Sidon stand for surrounding districts. The ship is to be ready against the press of the crowd. Its availability does not entail a departure. -/
theorem littleShip (asks sails : Talmud.Person → Prop)
    (request : asks Catalog.jesus) :
    let places := [Catalog.galilee,Catalog.judea,Catalog.jerusalem,Catalog.idumea,Catalog.jordan,Catalog.tyre,Catalog.sidon]
  places.Nodup ∧ places.length = 7 ∧ places.drop 5 = [Catalog.tyre,Catalog.sidon] ∧ (asks Catalog.jesus ∧ ¬ sails Catalog.jesus ↔ ¬ sails Catalog.jesus) := by
  exact ⟨by decide,rfl,rfl,by simp [request]⟩

/-! Mrk.3.11 Mrk.3.12 |  | Does recognizing a speaker confer permission to announce him?
The spirits fall before Jesus and address him as Son of God. The ensuing prohibition restricts making him known. Recognition and authorization separate even for the very witnesses who spoke. -/
theorem disclosure (know speak mayTell : Prop)
    (confession : know ∧ speak)
    (charge : ¬ mayTell) : ¬ (know ∧ speak → mayTell) := by
  grind

def called : List Talmud.Person :=
  [Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.andrew,Catalog.«philip-g5376g»,Catalog.bartholomew,
   Catalog.matthew,Catalog.thomas,Catalog.«james-g2385h»,Catalog.«judas-g2455g»,Catalog.«simon-g4613g»,Catalog.judas]

/-! Mrk.3.13 Mrk.3.14 Mrk.3.15 Mrk.3.16 Mrk.3.17 Mrk.3.18 Mrk.3.19 | james zebedee john-g2491h james-g2385h alphaeus simon-g4613g zealot peter andrew philip-g5376g bartholomew matthew thomas judas-g2455g judas | Which names distinguish the twelve despite repeated personal names?
The call binds companionship to being sent. Simon receives the name Peter. The sons of Zebedee are named together. A second James is distinguished by Alpheus and the other Simon by his epithet. Thaddeus and the last man, Judas Iscariot, have different keys. The list has twelve entries without a repeated identity. -/
theorem twelve (son : Talmud.Person → Talmud.Person → Prop)
    (epithet : Talmud.Person → Catalog.Entry)
    (brothers : son Catalog.james Catalog.zebedee ∧ son Catalog.«john-g2491h» Catalog.zebedee)
    (second : son Catalog.«james-g2385h» Catalog.alphaeus)
    (other : epithet Catalog.«simon-g4613g» = Catalog.zealot) :
    called.length = 12 ∧ called.Nodup ∧ called.take 3 = [Catalog.peter,Catalog.james,Catalog.«john-g2491h»] ∧
  called.drop 3 = [Catalog.andrew,Catalog.«philip-g5376g»,Catalog.bartholomew,Catalog.matthew,Catalog.thomas,Catalog.«james-g2385h»,Catalog.«judas-g2455g»,Catalog.«simon-g4613g»,Catalog.judas] ∧
  (∀ p ∈ (called.drop 1).take 2, son p Catalog.zebedee) ∧ son Catalog.«james-g2385h» Catalog.alphaeus ∧ epithet Catalog.«simon-g4613g» = Catalog.zealot := by
  exact ⟨rfl,by decide,rfl,rfl,by simp [called,brothers.1,brothers.2],second,other⟩

/-! Mrk.3.20 Mrk.3.21 Mrk.3.22 Mrk.3.23 | jerusalem | Do the friends and the scribes give the same account of the crowded house?
The crowd prevents a meal. His friends speak of madness. The scribes from Jerusalem give an account of the power used in casting out spirits. Representing the reports by their actual contents leaves two different claims even if both groups dispute his conduct. -/
theorem charges (report : Catalog.Entry → String)
    (friends : String)
    (first : friends = "mad")
    (second : report Catalog.jerusalem = "by the prince of devils") :
    friends ≠ report Catalog.jerusalem := by
  rw [first,second]
  decide

/-! Mrk.3.23 Mrk.3.24 Mrk.3.25 Mrk.3.26 Mrk.3.27 | satan | What does the strong man add to the argument about a divided house?
The analogy of kingdom and house rules out a stable power casting itself down. Taking goods from another’s house requires the previous binding of its defender. Inferring a prior restraint from plunder does not require the defender to have attacked himself. -/
theorem standing (expels divided stands : Catalog.Entry → Prop)
    (plunder bound : Nat)
    (self : expels Catalog.satan → divided Catalog.satan)
    (division : divided Catalog.satan → ¬ stands Catalog.satan)
    (entry : bound < plunder) :
    stands Catalog.satan → ¬ expels Catalog.satan ∧ bound + 1 ≤ plunder := by
  grind

/-! Mrk.3.28 Mrk.3.29 Mrk.3.30 |  | Why can the broad assurance about forgiveness not include the case immediately singled out?
The warning follows the attribution to an unclean spirit. Treat the explicit exception as a restriction on the general assurance. With that restriction, exclusion and forgiveness for the other cases can hold together. An unrestricted universal and the warning would conflict whenever the exception occurs. -/
theorem exception (offence exception forgiven : Nat → Prop)
    (general : ∀ i, offence i → ¬ exception i → forgiven i)
    (warning : ∀ i, exception i → ¬ forgiven i) :
    ∀ i, offence i → (forgiven i ↔ ¬ exception i) := by
  grind

/-! Mrk.3.31 Mrk.3.32 Mrk.3.33 Mrk.3.34 Mrk.3.35 |  | Must someone be outside calling to count as kin in the answer?
His mother and brethren are outside. The gesture turns to the seated people around him. One seated person doing the will of God suffices as a counterexample to a rule limiting kinship in the answer to the callers. -/
theorem kin (outside obeys kin : Nat → Prop)
    (seated : ∃ i, ¬ outside i ∧ obeys i)
    (answer : ∀ i, obeys i → kin i) : ¬ ∀ i, kin i → outside i := by
  grind

end Bible.MarkHouse

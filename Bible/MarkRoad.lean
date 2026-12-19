import Bible.Catalog

namespace Bible.MarkRoad

/-! Mrk.10.1 Mrk.10.2 Mrk.10.3 Mrk.10.4 Mrk.10.5 | jordan judea pharisee jesus moses | Did the answer to the question beyond the Jordan require anyone to issue a bill of divorce?
At the approach to Judea the Pharisees ask about lawfulness. Jesus asks what Moses commanded and the reply speaks of permission. A system allowing both issuing and refraining models permission without obligation. The further explanation about hardness of heart concerns why the provision was given. -/
theorem river (route : Catalog.Entry → Catalog.Entry → Prop)
    (questions cites : Catalog.Entry → Talmud.Person → Prop)
    (allowed : Bool → Prop)
    (region : route Catalog.jordan Catalog.judea)
    (asked : questions Catalog.pharisee Catalog.jesus)
    (reply : cites Catalog.pharisee Catalog.moses)
    (permitted : allowed true)
    (alternative : allowed false) :
    route Catalog.jordan Catalog.judea ∧ questions Catalog.pharisee Catalog.jesus ∧ cites Catalog.pharisee Catalog.moses ∧ allowed true ∧ ¬ (∀ b, allowed b → b = true) := by
  grind

/-! Mrk.10.6 Mrk.10.7 Mrk.10.8 Mrk.10.9 Gen.1.27 Gen.2.24 |  | Can two distinct people be described as one flesh without changing the count of people?
The reply looks to creation, leaving father and mother and cleaving to a wife. A pair can have one union and two distinct members. The prohibition on separation then concerns the union. It does not assert that the spouses are identical. -/
theorem union (a b : Nat)
    (union : Nat → Nat)
    (two : a ≠ b)
    (one : union a = union b) : [a,b].Nodup ∧ ¬ Function.Injective union := by
  constructor
  · simp [two]
  · exact fun h => two (h one)

/-! Mrk.10.10 Mrk.10.11 Mrk.10.12 |  | What stays the same when the question is resumed in the house?
The sayings reverse the spouses in the example of dismissal followed by another marriage. Treating those two acts as the joint premise yields the same conclusion in either direction. The argument makes no inference from dismissal alone. -/
theorem again (leaves remarries adultery : Bool → Prop)
    (husband : leaves true → remarries true → adultery true)
    (wife : leaves false → remarries false → adultery false) :
    ∀ b, ¬ adultery b → leaves b → ¬ remarries b := by
  intro b
  cases b <;> grind

/-! Mrk.10.13 Mrk.10.14 Mrk.10.15 Mrk.10.16 | jesus | How are the children who come and those who would enter the kingdom related in the answer?
The disciples rebuke the people bringing children. Jesus permits the children to come and blesses them. He also makes receiving the kingdom as a child necessary for entrance. The necessary condition applies to the prospective entrant, even when that person is an adult. -/
theorem children (blesses : Talmud.Person → Prop)
    (asChild enters : Nat → Prop)
    (embrace : blesses Catalog.jesus)
    (warning : ∀ p, ¬ asChild p → ¬ enters p) :
    blesses Catalog.jesus ∧ (∀ p, enters p → asChild p) := by
  grind

/-! Mrk.10.17 Mrk.10.18 Mrk.10.19 Mrk.10.20 | jesus | Which duties stand behind the man’s claim of observance from youth?
Jesus responds to the question about eternal life by asking about goodness and then naming duties. The list in Mark has a separate prohibition of fraud. Deleting that one item leaves five of six, ending with honour to parents. The man’s claim about the whole list therefore includes that last duty. -/
theorem commands (teaches : Talmud.Person → Prop)
    (keeps : String → Prop)
    (said : teaches Catalog.jesus)
    (claim : ∀ x ∈ ["adultery","killing","theft","false witness","fraud","honour to parents"], keeps x) :
    let list := ["adultery","killing","theft","false witness","fraud","honour to parents"]
  teaches Catalog.jesus ∧ (list.erase "fraud").length = 5 ∧ keeps "fraud" ∧ keeps "honour to parents" := by
  exact ⟨said,by decide,claim _ (by decide),claim _ (by decide)⟩

/-! Mrk.10.20 Mrk.10.21 Mrk.10.22 | jesus | How can the profession of observance coexist with one thing lacking?
Jesus calls the man to sell, give to the poor and follow him. The man departs sorrowfully. Under the reading that he declines to follow, the earlier claim about the commandments cannot suffice for acceptance of the whole later invitation. -/
theorem lack (asks : Talmud.Person → Prop)
    (observes sells gives follows : Prop)
    (invitation : asks Catalog.jesus)
    (claim : observes)
    (leaves : ¬ follows) : asks Catalog.jesus ∧ ¬ (observes → sells ∧ gives ∧ follows) := by
  grind

/-! Mrk.10.23 Mrk.10.24 Mrk.10.25 Mrk.10.26 Mrk.10.27 | jesus | How does the final answer change the question raised by the eye of the needle?
Jesus first speaks about entry for the rich and then about trust in riches. The disciples ask who can be saved. The reply changes the power under consideration. An impossibility for human power and a possibility for God exclude a rule passing every limit of the former to the latter. -/
theorem camel (answers : Talmud.Person → Prop)
    (human divine : Nat → Prop)
    (reply : answers Catalog.jesus)
    (salvation : Nat)
    (limit : ¬ human salvation)
    (possible : divine salvation) : answers Catalog.jesus ∧ ¬ (∀ x, ¬ human x → ¬ divine x) := by
  grind

/-! Mrk.10.28 Mrk.10.29 Mrk.10.30 Mrk.10.31 | peter jesus | What is included in the promise following Peter’s statement about leaving all?
Peter says they have left all and followed. Jesus adds a condition about the reason for leaving. The response includes persecutions in the present and life in the age to come. The promise of a hundredfold return cannot therefore be read as a promise of present immunity. -/
theorem hundred (follows forSake : Talmud.Person → Talmud.Person → Prop)
    (receives persecuted life : Talmud.Person → Prop)
    (left : follows Catalog.peter Catalog.jesus)
    (answer : ∀ p, follows p Catalog.jesus → forSake p Catalog.jesus → receives p ∧ persecuted p ∧ life p) :
    forSake Catalog.peter Catalog.jesus → receives Catalog.peter ∧ life Catalog.peter ∧ ¬ (receives Catalog.peter → ¬ persecuted Catalog.peter) := by
  grind

/-! Mrk.10.32 Mrk.10.33 Mrk.10.34 | jesus jerusalem gentile | Which handover follows the condemnation in the prediction on the road?
Jesus leads the way to Jerusalem and takes the twelve aside. Delivery to the religious authorities comes before the sentence. Handover to the Gentiles, death and the announced rising follow it. Keeping the two transfers separate avoids collapsing the authorities into their recipients. -/
theorem ascent (leads : Talmud.Person → Catalog.Entry → Prop)
    (givenTo : Catalog.Entry → Nat)
    (first sentence death rising : Nat)
    (way : leads Catalog.jesus Catalog.jerusalem)
    (trial : first < sentence ∧ sentence ≤ givenTo Catalog.gentile)
    (endOfStory : givenTo Catalog.gentile < death ∧ death < rising) :
    leads Catalog.jesus Catalog.jerusalem ∧ first < givenTo Catalog.gentile ∧ sentence + 2 ≤ rising := by
  grind

/-! Mrk.10.35 Mrk.10.36 Mrk.10.37 Mrk.10.38 Mrk.10.39 Mrk.10.40 Mrk.10.41 | james zebedee john-g2491h jesus | Does sharing the cup and baptism determine the seats asked for by the two brothers?
James and John ask Jesus for places to his right and left. Both are promised a share in the cup and baptism. Allocation of a place is reserved to preparation. Two opposite assignments remain possible with the same promises to the sons of Zebedee. The ten others complete the twelve. -/
theorem seats (son cup baptism : Talmud.Person → Talmud.Person → Prop)
    (kin : son Catalog.james Catalog.zebedee ∧ son Catalog.«john-g2491h» Catalog.zebedee)
    (answer : ∀ p, son p Catalog.zebedee → cup p Catalog.jesus ∧ baptism p Catalog.jesus) :
    let pair := [Catalog.james,Catalog.«john-g2491h»]
  pair.length + 10 = 12 ∧ pair ≠ pair.reverse ∧
  (∀ p ∈ pair, cup p Catalog.jesus ∧ baptism p Catalog.jesus) ∧ (∀ p ∈ pair.reverse, cup p Catalog.jesus ∧ baptism p Catalog.jesus) := by
  exact ⟨rfl,by decide,by simp [answer _ kin.1,answer _ kin.2],by simp [answer _ kin.1,answer _ kin.2]⟩

/-! Mrk.10.41 Mrk.10.42 Mrk.10.43 Mrk.10.44 Mrk.10.45 | jesus gentile james john-g2491h | What replaces the exercise of power in the instructions to the twelve?
After the ten react to James and John, Jesus describes the rulers of the Gentiles. The answer requires service of all from anyone aspiring to be first. A single member left unserved contradicts that standard. The Son of man’s service supplies the example. -/
theorem service (usesExample : Talmud.Person → Catalog.Entry → Prop)
    (first : Talmud.Person → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (rulers : usesExample Catalog.jesus Catalog.gentile)
    (rule : ∀ p, first p → ∀ q, serves p q) :
    usesExample Catalog.jesus Catalog.gentile ∧ (first Catalog.james → serves Catalog.james Catalog.«john-g2491h») ∧ (¬ serves Catalog.«john-g2491h» Catalog.james → ¬ first Catalog.«john-g2491h») := by
  grind

/-! Mrk.10.46 Mrk.10.47 Mrk.10.48 | bartimaeus jericho timaeus jesus nazareth david | Which two father names occur as Jesus leaves Jericho?
The narrator calls the beggar Bartimeus son of Timeus. Having heard of Jesus of Nazareth he cries out to the son of David, repeating his appeal despite the rebukes. The first relationship identifies the speaker. The second is his address to the passer-by. -/
theorem twoSons (atRoad : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (hearsOf : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (addressesAsSon : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (place : atRoad Catalog.bartimaeus = Catalog.jericho)
    (name : father Catalog.bartimaeus = Catalog.timaeus)
    (news : hearsOf Catalog.bartimaeus Catalog.jesus Catalog.nazareth)
    (cry : addressesAsSon Catalog.bartimaeus Catalog.jesus Catalog.david) :
    ∃ p, atRoad p = Catalog.jericho ∧ father p = Catalog.timaeus ∧ hearsOf p Catalog.jesus Catalog.nazareth ∧ addressesAsSon p Catalog.jesus Catalog.david ∧ father p ≠ Catalog.david := by
  exact ⟨_,place,name,news,cry,by rw [name] <;> decide⟩

/-! Mrk.10.49 Mrk.10.50 Mrk.10.51 Mrk.10.52 Mrk.10.36 Mrk.10.37 | jesus james bartimaeus | How does the repeated question bring out two different requests?
Jesus asks the brothers what they want him to do. He asks Bartimeus the same question after the summons. The brothers ask for places. Bartimeus asks to see, receives sight and follows on the way. A common question therefore leaves its answer open. -/
theorem requests (asks follows : Talmud.Person → Talmud.Person → Prop)
    (wants : Talmud.Person → String)
    (brothers : asks Catalog.jesus Catalog.james ∧ wants Catalog.james = "seat")
    (beggar : asks Catalog.jesus Catalog.bartimaeus ∧ wants Catalog.bartimaeus = "sight")
    (walk : follows Catalog.bartimaeus Catalog.jesus) :
    follows Catalog.bartimaeus Catalog.jesus ∧ ¬ (∀ p q, asks Catalog.jesus p → asks Catalog.jesus q → wants p = wants q) := by
  refine ⟨walk,fun h => ?_⟩
  have eq := h _ _ brothers.1 beggar.1
  rw [brothers.2,beggar.2] at eq
  exact (by decide : "seat" ≠ "sight") eq

end Bible.MarkRoad

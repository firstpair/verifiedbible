import Bible.Catalog

namespace Bible.MatthewQuestions

/-! Mat.22.1 Mat.22.2 Mat.22.3 Mat.22.4 Mat.22.5 Mat.22.6 Mat.22.7 | jesus | Does the king’s second announcement of readiness guarantee attendance?
Jesus describes a wedding feast for the king’s son. Some of those invited go to a farm or business and others attack the messengers. The king acts against the murderers. Even one guest who heard both invitations and left for work rules out an inference from reiterated readiness to universal attendance. -/
theorem invitations (tells : Talmud.Person → Prop)
    (invited reminded attends : Nat → Prop)
    (parable : tells Catalog.jesus)
    (farm : ∃ p, invited p ∧ reminded p ∧ ¬ attends p) :
    tells Catalog.jesus ∧ ¬ ∀ p, invited p ∧ reminded p → attends p := by
  grind

/-! Mat.22.8 Mat.22.9 Mat.22.10 Mat.22.11 Mat.22.12 Mat.22.13 Mat.22.14 |  | Does filling the hall finish the selection of guests?
The highway summons brings in both good and bad. The king then questions a guest without wedding dress and orders him removed. Being among the gathered and being allowed to remain are therefore different tests even when every seat has been filled. -/
theorem garment (gathered clothed stays : Nat → Prop)
    (guest : ∃ p, gathered p ∧ ¬ clothed p)
    (inspection : ∀ p, gathered p → ¬ clothed p → ¬ stays p) : ∃ p, gathered p ∧ ¬ stays p := by
  obtain ⟨p,h,n⟩ := guest
  exact ⟨_,h,inspection p h n⟩

/-! Mat.22.15 Mat.22.16 Mat.22.17 Mat.22.18 Mat.22.19 Mat.22.20 Mat.22.21 Mat.22.22 | pharisee herodian jesus tiberius | How much does the image on the penny settle in the question of tribute?
The Pharisees send disciples with the Herodians to test Jesus. The answer to the question about image and inscription is Caesar. The directory uses Tiberius here. Assigning a coin to Caesar need not assign everything to him, leaving the second part of the reply about what belongs to God intact. -/
theorem image (test : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (image : Talmud.Person → Prop)
    (mission : test Catalog.pharisee Catalog.herodian Catalog.jesus)
    (coin : image Catalog.tiberius) :
    test Catalog.pharisee Catalog.herodian Catalog.jesus ∧ ∃ belongs : Bool → Talmud.Person → Prop, belongs true Catalog.tiberius ∧ ¬ ∀ x, belongs x Catalog.tiberius := by
  exact ⟨mission,fun item p => item = true ∧ image p,⟨rfl,coin⟩,fun h => Bool.noConfusion (h false).1⟩

/-! Mat.22.23 Mat.22.24 Mat.22.25 Mat.22.26 Mat.22.27 Mat.22.28 Mat.22.29 Mat.22.30 | sadducee moses jesus | Does the question about the widow have to be answered by choosing one of seven brothers?
The Sadducees invoke Moses and present seven successive marriages, each followed by death without issue, and the woman’s death last. Jesus challenges the assumption about marriage at the resurrection. On the answer given, none of the seven past relationships requires a new marriage in that setting. -/
theorem sevenBrothers (cite ask : Catalog.Entry → Talmud.Person → Prop)
    (past future : Fin 7 → Prop)
    (law : cite Catalog.sadducee Catalog.moses)
    (question : ask Catalog.sadducee Catalog.jesus)
    (story : ∀ i, past i)
    (reply : ∀ i, ¬ future i) :
    cite Catalog.sadducee Catalog.moses ∧ ask Catalog.sadducee Catalog.jesus ∧ (∀ i, past i) ∧ ¬ ∃ i, future i := by
  grind

/-! Mat.22.31 Mat.22.32 Mat.22.33 Exo.3.6 | moses abraham isaac israel | Which part of the identification at the bush is used in the argument about the living?
The words addressed to Moses name Abraham, Isaac and Jacob. The same three names in that order occur in the reply. Applying its premise about the God of the living to each of the three yields the full conclusion that astonishes the crowd. -/
theorem patriarchs (told named living : Talmud.Person → Prop)
    (bush : told Catalog.moses ∧ named Catalog.abraham ∧ named Catalog.isaac ∧ named Catalog.israel)
    (rule : ∀ p, named p → living p) :
    told Catalog.moses ∧ ∀ p ∈ [Catalog.abraham,Catalog.isaac,Catalog.israel], living p := by
  refine ⟨bush.1,?_⟩
  intro p h
  simp at h
  grind

/-! Mat.22.34 Mat.22.35 Mat.22.36 Mat.22.37 Mat.22.38 Mat.22.39 Mat.22.40 | jesus sadducee pharisee | How many commandments support the conclusion about the law and the prophets?
The Pharisees gather after the exchange with the Sadducees. In answer to the lawyer Jesus speaks of the first commandment with three faculties, heart, soul and mind, then of a second concerning one’s neighbour. The faculties belong to the first and do not turn the two commandments into four. -/
theorem twoCommands (answers : Talmud.Person → Catalog.Entry → Prop)
    (first : answers Catalog.jesus Catalog.sadducee)
    (second : answers Catalog.jesus Catalog.pharisee) :
    let instructions := [("God",["heart","soul","mind"]),("neighbour",["as oneself"])]
  answers Catalog.jesus Catalog.sadducee ∧ answers Catalog.jesus Catalog.pharisee ∧ instructions.length = 2 ∧ instructions.map (fun p => p.2.length) = [3,1] := by
  exact ⟨first,second,rfl,rfl⟩

/-! Mat.22.41 Mat.22.42 Mat.22.43 Mat.22.44 Mat.22.45 Mat.22.46 Psa.109.1 | pharisee jesus david | Which two directions of address lie behind the final question to the Pharisees?
Jesus asks about the sonship of Christ and receives the answer David. He then quotes the psalm where David calls someone Lord. Reading that address as referring to Christ gives a relation back to the same figure. The two predicates run in opposite directions. Treating one as the other would change the question. -/
theorem twoDirections (respond : Catalog.Entry → Talmud.Person → Prop)
    (son callsLord : Talmud.Person → Talmud.Person → Prop)
    (answer : respond Catalog.pharisee Catalog.jesus ∧ son Catalog.jesus Catalog.david)
    (quotation : callsLord Catalog.david Catalog.jesus) :
    respond Catalog.pharisee Catalog.jesus ∧ ∃ a b, a ≠ b ∧ son a b ∧ callsLord b a := by
  exact ⟨answer.1,_,_,by decide,answer.2,quotation⟩

/-! Mat.23.1 Mat.23.2 Mat.23.3 Mat.23.4 | jesus pharisee moses | How can the audience be told to heed a teaching and avoid imitating the teacher?
Jesus speaks about the Pharisees sitting in Moses’ chair. Their words and conduct are distinguished, especially in the burdens laid on others. A command that they give but do not keep separates the two possible rules for their hearers. -/
theorem seat (speaks : Talmud.Person → Prop)
    (seat : Catalog.Entry → Talmud.Person → Prop)
    (says does : Catalog.Entry → Nat → Prop)
    (address : speaks Catalog.jesus ∧ seat Catalog.pharisee Catalog.moses)
    (burden : ∃ x, says Catalog.pharisee x ∧ ¬ does Catalog.pharisee x) :
    speaks Catalog.jesus ∧ seat Catalog.pharisee Catalog.moses ∧ ¬ ∀ x, says Catalog.pharisee x ↔ does Catalog.pharisee x := by
  grind

/-! Mat.23.5 Mat.23.6 Mat.23.7 Mat.23.8 Mat.23.9 Mat.23.10 Mat.23.11 Mat.23.12 | jesus | What makes a public title an unreliable measure of greatness?
Broad phylacteries, long fringes, places of honour and greetings are visible. The instruction names one master, Christ, calls the hearers brethren and makes service a condition of greatness. If someone publicly honoured refuses service, the title cannot be sufficient. -/
theorem titles (master : Talmud.Person → Prop)
    (titled serves great : Nat → Prop)
    (one : master Catalog.jesus)
    (rule : ∀ p, great p → serves p) :
    master Catalog.jesus ∧ ((∃ p, titled p ∧ ¬ serves p) → ¬ ∀ p, titled p → great p) := by
  grind

/-! Mat.23.13 Mat.23.14 Mat.23.15 | pharisee | Can energetic travel on sea and land be read as a guarantee of entry?
The woes address shutting the way, devouring widows’ houses under cover of long prayers and traversing sea and land for a single proselyte. The last example ends with harm to the convert. Even the combination of travel on both routes and gaining a convert fails as a sufficient measure of benefit. -/
theorem seaLand (sea land converts benefits : Catalog.Entry → Prop)
    (journey : sea Catalog.pharisee ∧ land Catalog.pharisee)
    (result : converts Catalog.pharisee ∧ ¬ benefits Catalog.pharisee) :
    ¬ ∀ p, sea p → land p → converts p → benefits p := by
  grind

/-! Mat.23.16 Mat.23.17 Mat.23.18 Mat.23.19 Mat.23.20 Mat.23.21 Mat.23.22 |  | How does the argument from sanctification challenge the proposed ranking of oaths?
The distinction between temple and gold is paired with that between altar and gift. The temple sanctifies its gold and the altar its gift. A rule requiring the sanctifying context to carry at least the weight of what it sanctifies contradicts either ranking in the complaint. The oath by heaven likewise extends to its occupant. -/
theorem oaths (temple gold altar gift : Nat)
    (sanctifies : gold ≤ temple ∧ gift ≤ altar) : ¬ (temple < gold ∨ altar < gift) := by
  omega

/-! Mat.23.23 Mat.23.24 | pharisee | Does the criticism of small tithes instruct the hearer to abandon them?
The Pharisees tithe mint, anise and cummin while leaving judgement, mercy and faith aside. The instruction requires the weightier things without neglecting the others. Under this reading neither the gnat nor the camel illustration warrants exchanging one omission for the other. -/
theorem gnat (small weighty complete : Catalog.Entry → Prop)
    (charge : small Catalog.pharisee ∧ ¬ weighty Catalog.pharisee)
    (rule : ∀ g, complete g ↔ small g ∧ weighty g) :
    ¬ complete Catalog.pharisee ∧ ∀ g, weighty g ∧ ¬ small g → ¬ complete g := by
  grind

/-! Mat.23.25 Mat.23.26 Mat.23.27 Mat.23.28 | pharisee | Why can neither a clean exterior nor a white sepulchre certify the inside?
The cup and dish are clean outside. The tomb appears beautiful despite its contents. The direct application concerns the appearance of justice in the Pharisees. The command to clean within first supplies the other direction of dependence and leaves the proposed converse refuted. -/
theorem cup (outside inside : Catalog.Entry → Prop)
    (report : outside Catalog.pharisee ∧ ¬ inside Catalog.pharisee)
    (first : ∀ p, inside p → outside p) :
    (∀ p, inside p → outside p) ∧ ¬ ∀ p, outside p → inside p := by
  grind

/-! Mat.23.29 Mat.23.30 Mat.23.31 Mat.23.32 Mat.23.33 Mat.23.34 | pharisee | What does building the prophets’ tombs fail to establish?
The builders distance themselves from their fathers’ treatment of the prophets. The response looks ahead to the treatment of messengers now being sent, including prophets, wise men and scribes. A record of honouring past messengers is insufficient to guarantee the safety of later ones. -/
theorem monuments (honours : Catalog.Entry → Prop)
    (persecutes : Catalog.Entry → Nat → Prop)
    (tombs : honours Catalog.pharisee)
    (later : ∃ m, persecutes Catalog.pharisee m) : ¬ ∀ g, honours g → ∀ m, ¬ persecutes g m := by
  grind

/-! Mat.23.34 Mat.23.35 Mat.23.36 2Ch.24.20 2Ch.24.21 | zacharias-matthew barachias-matthew zechariah-h2148w jehoiada abel | Why are the two accounts of a death near the temple linked for comparison with separate father names?
Matthew’s range runs from Abel to Zacharias son of Barachias. Chronicles names Zacharias son of Joiada and locates the stoning in the court. If a directory assigned one father key to each entry, merging the sons would force the two father keys to agree. Keeping separate entries records what the accounts say without deciding the historical identification. -/
theorem patronymics (father : Talmud.Person → Talmud.Person)
    (matthew : father Catalog.«zacharias-matthew» = Catalog.«barachias-matthew»)
    (chronicles : father Catalog.«zechariah-h2148w» = Catalog.jehoiada) :
    [Catalog.abel,Catalog.«zacharias-matthew»].Nodup ∧ father Catalog.«zacharias-matthew» ≠ father Catalog.«zechariah-h2148w» ∧ Catalog.«zacharias-matthew» ≠ Catalog.«zechariah-h2148w» := by
  have h : father Catalog.«zacharias-matthew» ≠ father Catalog.«zechariah-h2148w» := by
    rw [matthew,chronicles]
    decide
  exact ⟨by decide,h,fun eq => h (congrArg father eq)⟩

/-! Mat.23.37 Mat.23.38 Mat.23.39 | jerusalem | Which two wills are distinguished in the lament over Jerusalem?
The speaker repeatedly desires to gather the children as a hen shelters her young, while Jerusalem refuses. Desolation follows. The closing statement gives a boundary on seeing the speaker again. Wanting to gather is insufficient to establish willingness to be gathered. -/
theorem wings (desires willing : Catalog.Entry → Prop)
    (see bless : Prop)
    (lament : desires Catalog.jerusalem ∧ ¬ willing Catalog.jerusalem)
    (limit : see → bless) :
    ¬ (desires Catalog.jerusalem → willing Catalog.jerusalem) ∧ (¬ bless → ¬ see) := by
  grind

end Bible.MatthewQuestions

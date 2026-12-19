import Bible.Catalog

namespace Bible.ApocalypseLetters

/-! Rev.2.1 Rev.2.2 Rev.2.3 Rev.2.4 Rev.2.5 | ephesus | Does perseverance by itself establish that the first charity remains?
Ephesus is commended for patience, for testing claims of apostleship and for enduring. The same letter says it has left its first charity. Taken together these reports rule out a general inference from such perseverance to retaining that charity. -/
theorem firstLove (patient tests retains : Catalog.Entry → Prop)
    (endures : patient Catalog.ephesus)
    (examines : tests Catalog.ephesus)
    (loss : ¬ retains Catalog.ephesus) : ¬ ∀ city, patient city → tests city → retains city := by
  exact fun h => loss (h Catalog.ephesus endures examines)

/-! Rev.2.4 Rev.2.5 |  | Under the warning about the lamp, what can be inferred from its remaining in place?
The consequence threatened in the absence of repentance is removal. Reading that warning as a conditional makes repentance necessary if removal does not occur. It gives no rule that repentance alone restores the first works. -/
theorem lamp (repents removed : Prop)
    (warning : ¬ repents → removed) : ¬ removed → repents := by
  grind

/-! Rev.2.6 Rev.2.14 Rev.2.15 | ephesus nicolaitans pergamum | Do the two references to the Nicolaites make the same claim about their reception?
Ephesus is said to hate their deeds. At Pergamus some hold their doctrine. The second report supplies a local adherent. It does not turn the first report into an accusation against everyone in Ephesus. -/
theorem teaching (rejects : Catalog.Entry → Catalog.Entry → Prop)
    (accepts : Nat → Catalog.Entry → Catalog.Entry → Prop)
    (first : rejects Catalog.ephesus Catalog.nicolaitans)
    (next : ∃ p, accepts p Catalog.pergamum Catalog.nicolaitans) :
    rejects Catalog.ephesus Catalog.nicolaitans ∧ ¬ ∀ p, ¬ accepts p Catalog.pergamum Catalog.nicolaitans := by
  grind

/-! Rev.2.7 Rev.2.11 | paradise-nt | Which two promises apply if the same hearer overcomes?
The first letter speaks of eating from the tree of life in paradise. The second promises exemption from the second death. Applying both promises to an overcomer gives the pair without identifying the tree with the promised exemption. -/
theorem hearers (overcomes hurt : Nat → Prop)
    (eats : Nat → Catalog.Entry → Prop)
    (tree : ∀ x, overcomes x → eats x Catalog.«paradise-nt»)
    (safe : ∀ x, overcomes x → ¬ hurt x) :
    ∀ x, overcomes x → eats x Catalog.«paradise-nt» ∧ ¬ hurt x := by
  exact fun x h => ⟨tree x h,safe x h⟩

/-! Rev.2.8 Rev.2.9 | smyrna | How does the address to Smyrna keep poverty and riches from being treated as exact opposites?
Both descriptions apply to the same church. Equating one with the negation of the other in all cases would contradict this report. The argument requires two predicates but does not assign a monetary value to either. -/
theorem smyrna (poor rich : Catalog.Entry → Prop)
    (lacks : poor Catalog.smyrna)
    (has : rich Catalog.smyrna) : ¬ ∀ city, poor city ↔ ¬ rich city := by
  exact fun rule => (rule Catalog.smyrna).mp lacks has

/-! Rev.2.9 Rev.3.9 | judah | Whose claim is being disputed in the messages to Smyrna and Philadelphia?
The dispute concerns the people described as making a claim in those letters. Put their claim and its denial under the same restriction. Outside that group, the two statements impose no such denial on the descendants of Judah. -/
theorem claim (described : Nat → Prop)
    (claims belongs : Nat → Talmud.Person → Prop)
    (assertion : ∀ x, described x → claims x Catalog.judah)
    (dispute : ∀ x, described x → ¬ belongs x Catalog.judah) :
    (∀ x, described x → claims x Catalog.judah ∧ ¬ belongs x Catalog.judah) ∧ (∀ x, belongs x Catalog.judah → ¬ described x) := by
  exact ⟨fun x d => ⟨assertion x d,dispute x d⟩,fun x h d => dispute x d h⟩

/-! Rev.2.10 Rev.2.11 |  | Does a ten-day trial set a ten-day limit on faithfulness?
Smyrna is told of a ten-day period and called to be faithful until death. With death later than day ten, faithfulness through the trial alone leaves days outside that interval. The dates in the example show why the duration and the condition for the crown must be kept apart. -/
theorem trial :
    ¬ ∀ (faithful : Nat → Prop) (last : Nat), 10 < last → (∀ d, d ≤ 10 → faithful d) → ∀ d, d ≤ last → faithful d := by
  intro universal
  have h := universal (fun d => d ≤ 10) 11 (by decide) (fun _ bounded => bounded) 11 (by decide)
  exact (by decide : ¬ 11 ≤ 10) h

/-! Rev.2.12 Rev.2.13 | antipas pergamum | Which witness ties the account of danger to the letter addressed to Pergamus?
Antipas is called faithful and described as slain among the addressees. His case supplies a witness at Pergamus who was killed there. The letter's praise of those who held fast is compatible with a death among them. -/
theorem antipas (atCity killedAt : Talmud.Person → Catalog.Entry → Prop)
    (faithful : Talmud.Person → Prop)
    (among : atCity Catalog.antipas Catalog.pergamum)
    (death : killedAt Catalog.antipas Catalog.pergamum)
    (testimony : faithful Catalog.antipas) :
    ∃ p, atCity p Catalog.pergamum ∧ faithful p ∧ killedAt p Catalog.pergamum := by
  exact ⟨Catalog.antipas,among,testimony,death⟩

/-! Rev.2.14 Rev.2.15 Rev.2.16 Num.31.16 | balaam balak israel | What roles does the account assign to Balaam, Balac and the children of Israel?
Balaam teaches, Balac receives the instruction and the descendants of Israel are its proposed target. Treating the instruction as directed through a single intermediary yields a chain with Balac in the middle. The letter warns against holding that teaching. -/
theorem balaam (teaches : Talmud.Person → Talmud.Person → Prop)
    (targetPeopleOf : Talmud.Person → Talmud.Person → Prop)
    (lesson : teaches Catalog.balaam Catalog.balak)
    (snare : targetPeopleOf Catalog.balak Catalog.israel) :
    (∃ p, teaches Catalog.balaam p ∧ targetPeopleOf p Catalog.israel) ∧ Catalog.balak ≠ Catalog.balaam := by
  exact ⟨⟨Catalog.balak,lesson,snare⟩,by decide⟩

/-! Rev.2.16 Rev.2.17 |  | What restriction does the new name written on the white counter impose on a second observer?
The recipient is given the counter and the hidden manna. The restriction on knowing the name excludes every person distinct from that recipient. The report does not disclose the name to the reader. -/
theorem counter (recipient : Nat)
    (knows : Nat → Prop)
    (only : ∀ x, knows x → x = recipient) : ∀ x, x ≠ recipient → ¬ knows x := by
  exact fun x other h => other (only x h)

/-! Rev.2.18 Rev.2.19 Rev.2.20 Rev.2.21 | thyatira jezabel-thyatira | Does a report of greater works rule out the complaint against Thyatira?
Later works are said to exceed earlier ones. The same address faults tolerance of Jezabel's teaching. The increase is therefore no guarantee that every practice under review is approved. The directory records the woman in this letter separately from the earlier queen. -/
theorem growth (earlier later : Catalog.Entry → Nat)
    (tolerates : Catalog.Entry → Talmud.Person → Prop)
    (more : earlier Catalog.thyatira < later Catalog.thyatira)
    (complaint : tolerates Catalog.thyatira Catalog.«jezabel-thyatira») :
    ¬ ∀ city, earlier city < later city → ¬ tolerates city Catalog.«jezabel-thyatira» := by
  exact fun h => h Catalog.thyatira more complaint

/-! Rev.2.21 Rev.2.22 Rev.2.23 Rev.2.24 Rev.2.25 | thyatira | To whom is the assurance about no further burden addressed?
The letter gives the associates a conditional warning about their deeds. It describes others in Thyatira by the absence of the teaching and of experience of the depths. The assurance applies to a member satisfying those tests alongside a call to keep what is already held. -/
theorem burden (inCity : Nat → Catalog.Entry → Prop)
    (doctrine depths extra hold : Nat → Prop)
    (rest : ∀ x, inCity x Catalog.thyatira → ¬ doctrine x → ¬ depths x → ¬ extra x ∧ hold x)
    (x : Nat)
    (there : inCity x Catalog.thyatira)
    (burden : extra x) : doctrine x ∨ depths x := by
  grind

/-! Rev.2.25 Rev.2.26 Rev.2.27 Rev.2.28 Rev.2.29 |  | What must accompany overcoming in the promise about the nations?
The instruction to hold fast gives a duration, and the promise adds keeping the works to the end. If the authority and the star are promised on those conditions, failure of either promised result excludes the conjunction. This does not pick which condition is missing. -/
theorem authority (wins keeps rules star : Prop)
    (promise : wins ∧ keeps → rules ∧ star) : ¬ rules ∨ ¬ star → ¬ (wins ∧ keeps) := by
  grind

end Bible.ApocalypseLetters

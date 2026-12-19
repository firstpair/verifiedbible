import Bible.Catalog

namespace Bible.ActsPisidia

/-! Act.13.16 Act.13.17 Act.13.18 Act.13.19 Act.13.20 | paul israel egypt canaan samuel | How does Paul order the earlier history before the kings?
Addressing Israel and those who fear God, Paul recalls the departure from Egypt, forty years in the wilderness, the removal of seven nations in Chanaan, the allotment and the judges up to Samuel. The expression about four hundred and fifty years is approximate. The sequence can be checked without fixing the starting point of that period. -/
theorem periods (addresses : Talmud.Person → Talmud.Person → Prop)
    (exit allot : Catalog.Entry → Nat)
    (judgesUntil : Talmud.Person → Nat)
    (desert nations : Nat)
    (call : addresses Catalog.paul Catalog.israel)
    (counts : desert = 40 ∧ nations = 7)
    (sequence : exit Catalog.egypt + desert ≤ allot Catalog.canaan ∧ allot Catalog.canaan < judgesUntil Catalog.samuel) :
    addresses Catalog.paul Catalog.israel ∧ nations = 7 ∧ exit Catalog.egypt + 40 < judgesUntil Catalog.samuel := by
  exact ⟨call,counts.2,by omega⟩

/-! Act.13.20 Act.13.21 Act.13.22 Act.13.23 | saul kish tribe-benjamin benjamin david jesse jesus israel | How does the promise trace one line through the change of kings?
After Samuel the people ask for a king. The speech gives Saul son of Cis of Benjamin forty years, then names David son of Jesse. It places Jesus in David’s seed as the promised saviour for Israel. The immediate fathers and the ancestor named in the promise fill different positions. -/
theorem kings (father promisedLine sentTo : Talmud.Person → Talmud.Person)
    (tribe : Talmud.Person → Catalog.Entry)
    (namedFor : Catalog.Entry → Talmud.Person)
    (years : Talmud.Person → Nat)
    (first : father Catalog.saul = Catalog.kish ∧ tribe Catalog.saul = Catalog.«tribe-benjamin» ∧ namedFor Catalog.«tribe-benjamin» = Catalog.benjamin)
    (duration : years Catalog.saul = 40)
    (next : father Catalog.david = Catalog.jesse)
    (promise : promisedLine Catalog.jesus = Catalog.david ∧ sentTo Catalog.jesus = Catalog.israel) :
    namedFor (tribe Catalog.saul) = Catalog.benjamin ∧ years Catalog.saul = 40 ∧ father (promisedLine Catalog.jesus) = Catalog.jesse ∧ father Catalog.saul ≠ father Catalog.david ∧ sentTo Catalog.jesus = Catalog.israel := by
  rw [first.2.1,promise.1,first.1,next]
  exact ⟨first.2.2,duration,rfl,by decide,promise.2⟩

/-! Act.13.23 Act.13.24 Act.13.25 Act.13.26 | john israel jesus paul abraham | What does John’s earlier baptism establish about the order of speakers?
John preaches baptism of repentance to Israel before the promised saviour’s coming. He denies being the expected one and speaks of one coming after him. Paul then addresses Abraham’s stock and those who fear God. Earlier appearance is compatible with John denying the identification. -/
theorem before (toPeople addressesStock : Talmud.Person → Talmud.Person → Prop)
    (appears : Talmud.Person → Nat)
    (expected : Talmud.Person → Prop)
    (preaching : toPeople Catalog.john Catalog.israel)
    (order : appears Catalog.john < appears Catalog.jesus)
    (denial : ¬ expected Catalog.john)
    (call : addressesStock Catalog.paul Catalog.abraham) :
    toPeople Catalog.john Catalog.israel ∧ addressesStock Catalog.paul Catalog.abraham ∧ ¬ ∀ p, appears p < appears Catalog.jesus → expected p := by
  grind

/-! Act.13.27 Act.13.28 Act.13.29 | jerusalem pilate | What inference from weekly reading does Paul’s accusation exclude?
Paul says the Jerusalem rulers fulfil the prophetic words in judging without recognizing what they hear each sabbath. Finding no cause of death, they nevertheless ask Pilate to have him killed. The account ends in burial. Reading and even fulfilling those words are therefore compatible with failure to recognize them. -/
theorem fulfilled (reads understands fulfils : Catalog.Entry → Prop)
    (asked : Talmud.Person → Prop)
    (read : reads Catalog.jerusalem)
    (charge : ¬ understands Catalog.jerusalem ∧ fulfils Catalog.jerusalem)
    (demand : asked Catalog.pilate) :
    asked Catalog.pilate ∧ ¬ ∀ c, reads c → fulfils c → understands c := by
  grind

/-! Act.13.30 Act.13.31 Act.13.32 Act.13.33 Psa.2.7 | galilee jerusalem jesus | Does the third day count the duration of testimony?
Paul distinguishes the third day of the raising from the many days of appearances to companions who came up from Galilee to Jerusalem. Those companions are witnesses now. In declaring fulfilment for the children Paul quotes the second psalm about the Son. A day of raising and a span of sightings serve different chronological functions. -/
theorem days (raisedDay firstSeen lastSeen : Talmud.Person → Nat)
    (travel : Catalog.Entry → Catalog.Entry → Prop)
    (route : travel Catalog.galilee Catalog.jerusalem)
    (day : raisedDay Catalog.jesus = 3)
    (sightings : raisedDay Catalog.jesus ≤ firstSeen Catalog.jesus ∧ firstSeen Catalog.jesus < lastSeen Catalog.jesus) :
    travel Catalog.galilee Catalog.jerusalem ∧ 3 < lastSeen Catalog.jesus := by
  exact ⟨route,by omega⟩

/-! Act.13.33 Act.13.34 Act.13.35 Act.13.36 Act.13.37 Psa.15.10 | david jesus | Why does Paul distinguish David from the one who sees no corruption?
The argument moves from the faithful promises of David to the assurance about the holy one. Paul explicitly grants that David served his generation, died and saw corruption. He denies the last predicate of the one raised. No single referent can satisfy both descriptions. -/
theorem corruption (corrupt served raised : Talmud.Person → Prop)
    (ancestor : served Catalog.david ∧ corrupt Catalog.david)
    (son : raised Catalog.jesus ∧ ¬ corrupt Catalog.jesus) :
    served Catalog.david ∧ raised Catalog.jesus ∧ ¬ ∃ p, p = Catalog.david ∧ ¬ corrupt p := by
  grind

/-! Act.13.38 Act.13.39 Act.13.40 Act.13.41 | moses | Does a general promise to believers remove the warning to hearers?
Forgiveness is preached through him. Paul contrasts justification for everyone who believes with the limits of the law of Moses. The warning that some will refuse even when told prevents replacing belief by mere hearing in the argument. The two conditions are kept separate. -/
theorem warning (hears believes justified : Nat → Prop)
    (lawOf : Talmud.Person → Nat → Prop)
    (limit : ∃ p, ¬ lawOf Catalog.moses p)
    (word : ∀ p, believes p → justified p)
    (warning : ∃ p, hears p ∧ ¬ believes p) :
    (∃ p, ¬ lawOf Catalog.moses p) ∧ (∀ p, believes p → justified p) ∧ ¬ (∀ p, hears p → believes p) := by
  grind

/-! Act.13.42 Act.13.43 Act.13.44 Act.13.45 | judah paul barnabas | Can a single reaction be assigned to everyone in the synagogue story?
An invitation to return follows the speech. Many Jews and strangers follow Paul and Barnabas and are encouraged to persevere. On the next sabbath almost the whole city gathers and opponents contradict Paul. Following and contradicting are both reported among Jewish hearers. A blanket denial of either misses one report. -/
theorem twoSabbaths (among follows contradicts : Talmud.Person → Nat → Prop)
    (first : ∃ p, among Catalog.judah p ∧ follows Catalog.paul p ∧ follows Catalog.barnabas p)
    (second : ∃ p, among Catalog.judah p ∧ contradicts Catalog.paul p) :
    ¬ (∀ p, among Catalog.judah p → ¬ follows Catalog.barnabas p) ∧ ¬ (∀ p, among Catalog.judah p → ¬ contradicts Catalog.paul p) := by
  grind

/-! Act.13.46 Act.13.47 Act.13.48 Act.13.49 Isa.49.6 | paul gentile barnabas | Does priority in hearing imply exclusivity?
Paul and Barnabas affirm that the word had to be spoken first to those before them. On rejection they turn to the Gentiles and cite the command about light to the end of the earth. The Gentiles rejoice and belief is reported among those ordained to life. An order of address permits a second audience. -/
theorem light (turns : Talmud.Person → Catalog.Entry → Prop)
    (glad : Catalog.Entry → Prop)
    (first next : Nat)
    (both : turns Catalog.paul Catalog.gentile ∧ turns Catalog.barnabas Catalog.gentile)
    (order : first < next)
    (response : glad Catalog.gentile) :
    first ≠ next ∧ ∃ g, turns Catalog.paul g ∧ turns Catalog.barnabas g ∧ glad g := by
  exact ⟨by omega,Catalog.gentile,both.1,both.2,response⟩

/-! Act.13.49 Act.13.50 Act.13.51 Act.13.52 | judah paul barnabas iconium | Does expulsion reverse the report about the word spreading?
The word spreads through the region. Opposition stirred up among leading people expels Paul and Barnabas, who shake off the dust and go to Iconium. Joy among the disciples is still reported. The expulsion of the two speakers and the state of the disciples are independent observations. -/
theorem expulsion (oppositionAmong expelled : Talmud.Person → Prop)
    (destination : Talmud.Person → Catalog.Entry)
    (spread joy : Prop)
    (cause : oppositionAmong Catalog.judah)
    (pair : expelled Catalog.paul ∧ expelled Catalog.barnabas)
    (next : destination Catalog.paul = Catalog.iconium ∧ destination Catalog.barnabas = Catalog.iconium)
    (effect : spread ∧ joy) :
    oppositionAmong Catalog.judah ∧ destination Catalog.paul = destination Catalog.barnabas ∧ spread ∧ ¬ (expelled Catalog.paul ∧ expelled Catalog.barnabas → ¬ joy) := by
  grind

end Bible.ActsPisidia

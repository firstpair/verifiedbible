import Bible.Catalog

namespace Bible.MatthewTwelve

def apostles : List Talmud.Person :=
  [Catalog.peter,Catalog.andrew,Catalog.james,Catalog.«john-g2491h»,Catalog.«philip-g5376g»,Catalog.bartholomew,
   Catalog.thomas,Catalog.matthew,Catalog.«james-g2385h»,Catalog.«judas-g2455g»,Catalog.«simon-g4613g»,Catalog.judas]

/-! Mat.10.1 Mat.10.2 Mat.10.3 Mat.10.4 Mat.10.5 | jesus peter andrew james john-g2491h philip-g5376g bartholomew thomas matthew james-g2385h judas-g2455g simon-g4613g judas | Do the verse divisions in all five editions give the same twelve people in the same order?
Jesus sends the twelve to whom he has granted authority over spirits and illness. English, Latin and Italian group the list as two, eight and two. Greek and Russian put the sons of Zebedee in verse 2 and give four, six and two. Concatenating either division gives the same twelve distinct directory identities. Thaddeus occupies the tenth place. -/
theorem roster (sends : Talmud.Person → List Talmud.Person → Prop)
    (commission : sends Catalog.jesus apostles) :
    let firstPair := [Catalog.peter,Catalog.andrew]
  let sons := [Catalog.james,Catalog.«john-g2491h»]
  let six := [Catalog.«philip-g5376g»,Catalog.bartholomew,Catalog.thomas,Catalog.matthew,Catalog.«james-g2385h»,Catalog.«judas-g2455g»]
  let lastPair := [Catalog.«simon-g4613g»,Catalog.judas]
  let west := [firstPair,sons ++ six,lastPair]
  let east := [firstPair ++ sons,six,lastPair]
  sends Catalog.jesus west.flatten ∧ west.flatten = east.flatten ∧ east.flatten = apostles ∧
  west.map List.length = [2,8,2] ∧ east.map List.length = [4,6,2] ∧ apostles.length = 12 ∧ apostles.Nodup := by
  exact ⟨commission,rfl,rfl,rfl,rfl,rfl,by decide⟩

/-! Mat.10.2 Mat.10.3 Mat.10.4 | james zebedee james-g2385h alphaeus simon-g4613g zealot peter judas | How does the list distinguish the two Jameses and the two Simons?
The fathers named with James are Zebedee and Alpheus. The first Simon is Peter, the second is called the Cananean, linked to Zealot in the index. Both pairs occupy different positions. The trait identifying Judas Iscariot applies to the final entry. -/
theorem namesakes (father : Talmud.Person → Talmud.Person)
    (epithet : Talmud.Person → Catalog.Entry)
    (one : father Catalog.james = Catalog.zebedee)
    (two : father Catalog.«james-g2385h» = Catalog.alphaeus)
    (title : epithet Catalog.«simon-g4613g» = Catalog.zealot) :
    apostles.filter [Catalog.james,Catalog.«james-g2385h»].contains = [Catalog.james,Catalog.«james-g2385h»] ∧
  father Catalog.james ≠ father Catalog.«james-g2385h» ∧ apostles.head? = some Catalog.peter ∧
  (apostles.drop 10).head?.map epithet = some Catalog.zealot ∧ apostles.getLast? = some Catalog.judas := by
  refine ⟨by decide,?_,rfl,?_,rfl⟩
  · rw [one,two]
    decide
  · exact congrArg some title

/-! Mat.10.5 Mat.10.6 Mat.10.7 Mat.10.8 | jesus israel gentile samaria | How does this sending limit the route without limiting the kinds of help offered?
The initial direction sends the twelve to the lost sheep of Israel and excludes Gentile paths and Samaritan towns. They proclaim the kingdom and freely offer four kinds of help. Under instructions to give freely, none of those tasks is a basis for demanding payment. -/
theorem mission (sends : Talmud.Person → Talmud.Person → Prop)
    (avoid : Catalog.Entry → Prop)
    (fee : String → Nat)
    (route : sends Catalog.jesus Catalog.israel ∧ avoid Catalog.gentile ∧ avoid Catalog.samaria)
    (free : ∀ work ∈ ["heal","raise","cleanse","expel"], fee work = 0) :
    sends Catalog.jesus Catalog.israel ∧ avoid Catalog.gentile ∧ avoid Catalog.samaria ∧ fee "heal" + fee "raise" + fee "cleanse" + fee "expel" = 0 := by
  refine ⟨route.1,route.2.1,route.2.2,?_⟩
  simp at free
  simp [free.1,free.2.1,free.2.2.1,free.2.2.2]

/-! Mat.10.9 Mat.10.10 Mat.10.11 Mat.10.12 Mat.10.13 |  | Does travelling without provisions remove the distinction between prospective hosts?
The labourer is worthy of food despite carrying neither money nor a second coat. In each town the visitors seek a worthy host and remain there. The peace in their greeting rests on a worthy house or returns. With mutually exclusive outcomes the resting of peace identifies the worthy case. -/
theorem house (worthy rests returns : Prop)
    (welcome : worthy → rests)
    (decline : ¬ worthy → returns)
    (onlyOne : ¬ (rests ∧ returns)) : (worthy ↔ rests) ∧ (¬ worthy ↔ returns) := by
  grind

/-! Mat.10.14 Mat.10.15 | sodom gomorrah | Which place has the stricter comparison after a town refuses the message?
Leaving and shaking off the dust follows rejection. Judgement is described as more tolerable for Sodom and Gomorrha. Represent severity by increasing numbers. Even the greater of the two comparison values is then below the value for the refusing city. -/
theorem dust (severity : Catalog.Entry → Nat)
    (city : Catalog.Entry)
    (one : severity Catalog.sodom < severity city)
    (two : severity Catalog.gomorrah < severity city) :
    max (severity Catalog.sodom) (severity Catalog.gomorrah) < severity city := by
  omega

/-! Mat.10.16 Mat.10.17 Mat.10.18 Mat.10.19 Mat.10.20 | gentile | Can compulsory appearances become occasions of testimony?
The sheep among wolves must combine prudence with simplicity. Delivery to councils, governors and kings brings testimony even to the Gentiles. Help in speaking is promised for the hour of delivery, so lack of advance preparation cannot alone exclude that testimony. -/
theorem testimony (delivered supplied prepared : Prop)
    (witness : Catalog.Entry → Prop)
    (hour : delivered → supplied)
    (hearing : delivered ∧ supplied → witness Catalog.gentile) :
    delivered ∧ ¬ prepared → witness Catalog.gentile := by
  grind

/-! Mat.10.21 Mat.10.22 Mat.10.23 | israel | Does flight to another city exclude endurance?
Family betrayal and hatred are followed by an assurance to the one enduring to the end. Persecution in one city directs a move to another before the cities of Israel have been exhausted. Endurance is compatible with a change of place in a model keeping both instructions. -/
theorem flee (cities : Talmud.Person → Nat)
    (visited : Nat)
    (more : visited < cities Catalog.israel) :
    ∃ stays endures saved : Prop, ¬ stays ∧ endures ∧ (endures → saved) ∧ visited + 1 ≤ cities Catalog.israel := by
  exact ⟨False,True,True,id,trivial,id,more⟩

/-! Mat.10.24 Mat.10.25 Mat.10.26 Mat.10.27 |  | What transition do the commands about darkness and the ear prescribe?
The household can expect the insult levelled at its master. Yet what is covered will be disclosed. Both examples of private instruction, hearing in the dark and hearing in the ear, have public destinations. A policy of keeping all such words private is incompatible with carrying out the commands. -/
theorem rooftops (dark ear light roof : Nat → Prop)
    (speak : ∀ w, dark w → light w)
    (proclaim : ∀ w, ear w → roof w) : ∀ w, dark w ∨ ear w → ¬ (¬ light w ∧ ¬ roof w) := by
  grind

/-! Mat.10.28 Mat.10.29 Mat.10.30 Mat.10.31 Luk.12.6 Luk.12.7 |  | What changes if the two sparrow prices are compared at two farthings?
Matthew gives two sparrows for a farthing. Luke gives five for two. Repeating the first purchase twice would give one fewer bird than the second quotation. In both sayings the argument about fear concerns care for each bird and even the hairs of the head, independently of the difference in price. -/
theorem sparrows (matthew luke : Nat)
    (pair : matthew = 2)
    (five : luke = 5) : 2 * matthew + 1 = luke ∧ ¬ 2 * matthew = luke := by
  omega

/-! Mat.10.32 Mat.10.33 |  | What follows if the responses before the Father exclude one another?
Public acknowledgement and denial each have a corresponding answer before the Father. Under exclusivity of those answers, the same case cannot meet both public descriptions. Silence is left outside this inference. -/
theorem acknowledge (confess deny confessed denied : Prop)
    (first : confess → confessed)
    (second : deny → denied)
    (exclusive : ¬ (confessed ∧ denied)) : ¬ (confess ∧ deny) := by
  grind

/-! Mat.10.34 Mat.10.35 Mat.10.36 |  | How can hostility occur inside a household in all three examples?
The saying contrasts peace and the sword. It places a son against his father, a daughter against her mother and a daughter in law against her mother in law. Each ordered pair spans generations. The third passes through marriage. -/
theorem division :
    let pairs := [("son","father"),("daughter","mother"),("daughter in law","mother in law")]
  (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup ∧ pairs.length = 3 ∧ pairs.getLast? = some ("daughter in law","mother in law") := by
  decide

/-! Mat.10.37 Mat.10.38 Mat.10.39 |  | What do the negative tests of worth require together?
Greater love for parent or child and failure to take up the cross disqualify. The saying about finding life by losing it for the speaker’s sake adds a different conditional. Combine its positive conclusion with the necessary conditions for worth without reversing any of them. -/
theorem worth (parentFirst childFirst cross worthy loseForMe find : Prop)
    (family : parentFirst ∨ childFirst → ¬ worthy)
    (follow : ¬ cross → ¬ worthy)
    (life : loseForMe → find) :
    worthy ∧ loseForMe → ¬ parentFirst ∧ ¬ childFirst ∧ cross ∧ find := by
  grind

/-! Mat.10.40 Mat.10.41 Mat.10.42 |  | How far can a welcome travel, and how small can the gift be?
Receiving a messenger extends through the one represented to the sender. A prophet and a just man illustrate reward keyed to the reason for welcome. A cup of cold water given to a little one as a disciple suffices for the promise. The chain of welcome and the promise each keep their own condition. -/
theorem reception (messenger master sender cup asDisciple reward : Prop)
    (first : messenger → master)
    (second : master → sender)
    (gift : cup ∧ asDisciple → reward) : messenger ∧ cup ∧ asDisciple → sender ∧ reward := by
  grind

/-! Mat.11.1 Mat.11.2 Mat.11.3 Mat.11.4 Mat.11.5 Mat.11.6 | john jesus | How many signs are the two messengers to report to John?
Jesus goes on teaching after instructing the twelve. John, hearing in prison of Christ’s works, sends two disciples. The answer directs them to report six kinds of observation. The final blessing for one who takes no offence is distinct from the six signs. -/
theorem message (sends : Talmud.Person → Talmud.Person → Nat)
    (pair : sends Catalog.john Catalog.jesus = 2) :
    let report := ["sight","walking","cleansing","hearing","raised dead","good news to the poor"]
  report.Nodup ∧ report.length = 3 * sends Catalog.john Catalog.jesus ∧ "blessing" ∉ report := by
  rw [pair]
  decide

/-! Mat.11.7 Mat.11.8 Mat.11.9 Mat.11.10 | jesus john | Who hears the description of John as a messenger preparing the way?
After the messengers leave, Jesus questions the crowd about a reed, soft clothing and a prophet. The citation about the forerunner belongs to this address. Under the recorded order that address cannot be part of the earlier reply delivered before departure. -/
theorem departure (answers describes : Talmud.Person → Talmud.Person → Nat)
    (departure : Nat)
    (reply : answers Catalog.jesus Catalog.john < departure)
    (crowd : departure ≤ describes Catalog.jesus Catalog.john) :
    answers Catalog.jesus Catalog.john < describes Catalog.jesus Catalog.john := by
  omega

/-! Mat.11.11 | john | How do the two comparisons of greatness restrict the domain of the first?
No greater figure than John has arisen among those described as born of women. The lesser one in the kingdom is said to be greater than John. If both clauses used an identical unrestricted ranking, the latter comparison would violate the former. This locates the need to attend to their scopes. -/
theorem domains (rank : Talmud.Person → Nat)
    (compared : Talmud.Person → Prop)
    (first : ∀ p, compared p → rank p ≤ rank Catalog.john)
    (p : Talmud.Person)
    (second : rank Catalog.john < rank p) : ¬ compared p := by
  grind

/-! Mat.11.12 Mat.11.13 Mat.11.14 Mat.11.15 | john elijah | Which name marks the endpoint of prophecy and the start of the period described?
John marks both the limit of the prophets and law and the beginning of the period in which the kingdom suffers violence. The invitation to hear the identification with Elias is conditional. Treat the identification as the role assigned to John while keeping the two person keys distinct. -/
theorem threshold (limit since : Talmud.Person)
    (role : Talmud.Person → Talmud.Person → Prop)
    (receive : Prop)
    (past : limit = Catalog.john)
    (present : since = Catalog.john)
    (hear : receive → role Catalog.john Catalog.elijah) :
    limit = since ∧ (receive → role since Catalog.elijah) ∧ since ≠ Catalog.elijah := by
  rw [past,present]
  exact ⟨rfl,hear,by decide⟩

/-! Mat.11.16 Mat.11.17 Mat.11.18 Mat.11.19 | john jesus | Can a change in eating practice answer the complaint of this generation?
The children’s music gets neither the dance nor the mourning they ask for. John’s abstention prompts one accusation and the Son of man’s participation prompts another. With the two responses fixed, no choice between these practices guarantees freedom from complaint. -/
theorem children (eats accused : Talmud.Person → Prop)
    (one : ¬ eats Catalog.john ∧ accused Catalog.john)
    (two : eats Catalog.jesus ∧ accused Catalog.jesus) :
    ∀ mode : Prop, ∃ p, (eats p ↔ mode) ∧ accused p := by
  intro mode
  by_cases h : mode
  · exact ⟨_,iff_of_true two.1 h,two.2⟩
  · exact ⟨_,iff_of_false one.1 h,one.2⟩

/-! Mat.11.20 Mat.11.21 Mat.11.22 | chorazin bethsaida tyre sidon | How does the counterfactual about Tyre and Sidon differ from the report about Corozain and Bethsaida?
The cities that saw the works are reproached for failing to repent. The coastal pair are described under the supposition that they had received those works. Keep that supposition explicit. The contrast in response can then be proved without claiming the same works were actually performed in both pairs. -/
theorem coastalCities (repented wouldRepent : Catalog.Entry → Prop)
    (report : ¬ repented Catalog.chorazin ∧ ¬ repented Catalog.bethsaida)
    (comparison : wouldRepent Catalog.tyre ∧ wouldRepent Catalog.sidon) :
    ∀ p ∈ [Catalog.chorazin,Catalog.bethsaida], ∀ q ∈ [Catalog.tyre,Catalog.sidon], ¬ (repented p ↔ wouldRepent q) := by
  simp [report.1,report.2,comparison.1,comparison.2]

/-! Mat.11.23 Mat.11.24 | sodom capernaum | Does “perhaps” about Sodom’s survival make the judgement comparison uncertain too?
The reversal of Capharnaum’s exaltation leads to a qualified statement about what Sodom might have done under other circumstances. The separate comparison of judgement is direct. Its strict order can be retained under either assignment to the hypothetical survival. -/
theorem perhaps (severity : Catalog.Entry → Nat)
    (judgement : severity Catalog.sodom < severity Catalog.capernaum) :
    ∀ remains : Prop, (remains ∨ ¬ remains) ∧ ¬ severity Catalog.capernaum ≤ severity Catalog.sodom := by
  grind

/-! Mat.11.25 Mat.11.26 Mat.11.27 | jesus | Who is the explicitly included exception to an exclusive description of knowledge of the Father?
Jesus gives thanks for what is disclosed to little ones. The description of the Son’s knowledge also makes room for a person to whom the Son reveals the Father. A person distinct from the Son who knows the Father must therefore fall under the second alternative. -/
theorem revelation (knows : Talmud.Person → Prop)
    (reveals : Talmud.Person → Talmud.Person → Prop)
    (only : ∀ p, knows p → p = Catalog.jesus ∨ reveals Catalog.jesus p) :
    ∀ p, p ≠ Catalog.jesus → ¬ reveals Catalog.jesus p → ¬ knows p := by
  grind

/-! Mat.11.28 Mat.11.29 Mat.11.30 |  | Does taking up the yoke exclude finding rest?
The invitation addresses those who labour under a burden. They are to come, take the yoke and learn. Meekness and humility are given as the model. A hearer who follows these instructions supplies a case where the promised rest and carrying the yoke belong together. -/
theorem rest (come take learn rest : Prop)
    (response : come ∧ take ∧ learn)
    (promise : come → take → learn → rest) : rest ∧ ¬ (take → ¬ rest) := by
  grind

end Bible.MatthewTwelve

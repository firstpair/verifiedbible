import Bible.Catalog

namespace Bible.PsalmsPraise

/-! Psa.56.8 Psa.56.9 Psa.56.10 Psa.56.11 Psa.56.12 Psa.107.1 Psa.107.2 Psa.107.3 Psa.107.4 Psa.107.5 Psa.107.6 Psa.107.7 | david | Which elements of the dawn song reappear before the appeal for rescue?
The two songs for David share a ready heart, awakening harp and psaltery, praise among peoples and exaltation over the earth. In the later song a plea for the beloved follows. A common opening of praise can be recognized without treating the rest of each song as identical. -/
theorem earlySong (sings : Talmud.Person → Nat → Prop)
    (harp praise rescue : Nat → Prop)
    (earlier : sings Catalog.david 56 ∧ harp 56 ∧ praise 56)
    (later : sings Catalog.david 107 ∧ harp 107 ∧ praise 107 ∧ rescue 107) :
    ∃ a b, a < b ∧ (sings Catalog.david a ∧ harp a ∧ praise a) ∧ (sings Catalog.david b ∧ harp b ∧ praise b ∧ rescue b) := by
  exact ⟨56,107,by decide,earlier,later⟩

/-! Psa.59.8 Psa.59.9 Psa.107.7 Psa.107.8 Psa.107.9 | shechem succoth gilead manasseh ephraim judah | What is repeated in the oracle about measuring land?
Both songs move from the appeal to the right hand to division at Sichem and measurement of the valley indexed as Succoth. Galaad and Manasses are claimed. Ephraim and Juda supply the images of strength and kingship. The sequence of roles can be recovered from either report. -/
theorem sameSurvey (survey : Nat → Catalog.Entry → Catalog.Entry → Catalog.Entry → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (twice : ∀ n ∈ [59,107], survey n Catalog.shechem Catalog.succoth Catalog.gilead Catalog.manasseh Catalog.ephraim Catalog.judah) :
    ∃ a b c x y z, survey 59 a b c x y z ∧ survey 107 a b c x y z := by
  exact ⟨_,_,_,_,_,_,twice 59 (by simp),twice 107 (by simp)⟩

/-! Psa.59.10 Psa.59.11 Psa.59.12 Psa.59.13 Psa.59.14 Psa.107.10 Psa.107.11 Psa.107.12 Psa.107.13 Psa.107.14 | moab edom philistia | What changes in the line about foreigners while the question about Edom remains?
Moab and the shoe stretched over Edom recur. The foreigners, indexed with Philistia, are described as subject in one song and as friends in the other. Both ask who will lead into Edom and both appeal beyond human help. Friendship and subjection are separate predicates. -/
theorem aliens (vessel asksGuide : Nat → Catalog.Entry → Prop)
    (subject friends : Catalog.Entry → Prop)
    (shared : ∀ n ∈ [59,107], vessel n Catalog.moab ∧ asksGuide n Catalog.edom)
    (first : subject Catalog.philistia)
    (second : friends Catalog.philistia) :
    ∃ region, subject region ∧ friends region ∧ (vessel 59 Catalog.moab ∧ asksGuide 59 Catalog.edom) ∧ (vessel 107 Catalog.moab ∧ asksGuide 107 Catalog.edom) := by
  exact ⟨_,first,second,shared 59 (by simp),shared 107 (by simp)⟩

/-! Psa.108.1 Psa.108.2 Psa.108.3 Psa.108.4 Psa.108.5 | david | What two actions meet the hostile speech in the prayer for David?
Deceitful speech and hatred are described as a return for love and good. The speaker gives himself to prayer amid the hostility. The account refutes a guarantee of reciprocal love without claiming that the response to hatred has to be hatred. -/
theorem repayment (loves hatedBy praysAmid : Talmud.Person → Nat → Prop)
    (party : Nat)
    (gift : loves Catalog.david party)
    (returning : hatedBy Catalog.david party)
    (response : praysAmid Catalog.david party) :
    praysAmid Catalog.david party ∧ ¬ ∀ p, loves Catalog.david p → ¬ hatedBy Catalog.david p := by
  grind

/-! Psa.108.6 Psa.108.7 Psa.108.8 Psa.108.9 Psa.108.10 Psa.108.11 Psa.108.12 Psa.108.13 |  | What continues when another takes the office?
The imprecation seeks condemnation, few days, transfer of office and hardship for the household. A transfer to another presupposes an office that can be associated with two different holders at different times. It does not require extinction of the office along with the holder’s name. -/
theorem another (holds : Nat → Nat → Prop)
    (first second old new : Nat)
    (transfer : old ≠ new ∧ holds old first ∧ holds new second)
    (afterward : first < second) : ∃ a b t u, a ≠ b ∧ t < u ∧ holds a t ∧ holds b u := by
  exact ⟨_,_,_,_,transfer.1,afterward,transfer.2⟩

/-! Psa.108.13 Psa.108.14 Psa.108.15 Psa.108.16 Psa.108.17 Psa.108.18 Psa.108.19 Psa.108.20 |  | What does the clothing image add to the comparison with water and oil?
The petition about remembrance is followed by the charge of pursuing the poor. The curse loved by the pursuer enters like water and oil, and covers him like clothing. An account limiting it to the outside loses one of the paired images. -/
theorem curse (loved enters surrounds : Prop)
    (choice : loved)
    (water : loved → enters)
    (garment : loved → surrounds) : enters ∧ surrounds ∧ ¬ (surrounds → ¬ enters) := by
  grind

/-! Psa.108.20 Psa.108.21 Psa.108.22 Psa.108.23 Psa.108.24 Psa.108.25 Psa.108.26 Psa.108.27 |  | Why ask that the persecutors recognize the source of help?
The singer’s weakness shows in fasting and failing knees. Those shaking their heads have seen his condition. He asks to be saved and for them to know whose hand accomplished it. Seeing weakness is distinguished from later recognizing rescue. -/
theorem recognition (witness knowsSource : Nat → Prop)
    (help : Prop)
    (petition : help → ∀ p, witness p → knowsSource p) :
    (∃ p, witness p ∧ ¬ knowsSource p) → ¬ help := by
  grind

/-! Psa.108.6 Psa.108.26 Psa.108.27 Psa.108.28 Psa.108.29 Psa.108.30 Psa.108.31 |  | Who stands at the right hand at the two ends of the complaint?
The earlier imprecation asks for an accuser at the adversary’s right. In the closing thanks a defender stands at the poor man’s right to save him. One position in the image supports different functions and those functions need not belong to the same figure. -/
theorem rightHands (standsBy : Nat → Nat → Prop)
    (accuses saves : Nat → Prop)
    (foe poor accuser defender : Nat)
    (charge : standsBy accuser foe ∧ accuses accuser)
    (thanks : standsBy defender poor ∧ saves defender)
    (apart : ¬ saves accuser) :
    ∃ a b, a ≠ b ∧ (standsBy a foe ∧ accuses a) ∧ (standsBy b poor ∧ saves b) := by
  exact ⟨accuser,defender,fun h => apart (h.symm ▸ thanks.2),charge,thanks⟩

/-! Psa.109.1 Psa.109.2 Psa.109.3 Psa.109.4 | david jerusalem melchizedek | Which description identifies the order of the priesthood?
The David heading in the parallel accompanies the speech about the right hand. The sceptre goes out from Sion. The oath names the order of Melchisedech. The seated figure receives the oath, and naming an order does not require identifying the recipient with the one for whom it is named. -/
theorem office (songOf : Talmud.Person → Nat → Prop)
    (sceptreFrom : Catalog.Entry → Nat → Prop)
    (priestOfOrder : Nat → Talmud.Person → Prop)
    (song recipient : Nat)
    (heading : songOf Catalog.david song)
    (royal : sceptreFrom Catalog.jerusalem recipient)
    (oath : priestOfOrder recipient Catalog.melchizedek) :
    songOf Catalog.david song ∧ ∃ p, sceptreFrom Catalog.jerusalem p ∧ priestOfOrder p Catalog.melchizedek := by
  exact ⟨heading,_,royal,oath⟩

/-! Psa.109.4 Psa.109.5 Psa.109.6 Psa.109.7 |  | Which act immediately precedes the lifting of the head?
The oath about priesthood is followed by judgment among kings and nations. Drinking from the torrent on the way is then given as the reason for lifting the head. The local sequence places the drink between the judgment scene and the closing gesture. -/
theorem torrent (judgment drink rise : Nat)
    (road : judgment < drink)
    (thenRise : rise = drink + 1) : judgment + 1 < rise ∧ rise - 1 = drink := by
  omega

/-! Psa.110.1 Psa.110.2 Psa.110.3 Psa.110.4 Psa.110.5 Psa.110.6 |  | What concrete instance of remembrance appears among the great works?
The singer praises with a whole heart in the congregation. A memorial of wonders is followed by food for those who fear and remembrance of covenant. The provision names beneficiaries within the general account of works. -/
theorem memorial (fears fed : Nat → Prop)
    (members : ∃ p, fears p)
    (gift : ∀ p, fears p → fed p) : ∃ p, fed p ∧ fears p := by
  grind

/-! Psa.110.6 Psa.110.7 Psa.110.8 Psa.110.9 Psa.110.10 |  | Does the conclusion about wisdom end with a statement of fear alone?
The works of truth and judgment lead to enduring commandments and redemption. Fear is called the beginning of wisdom and good understanding is assigned to those who act. The second statement is a condition on practice. Its converse requires another premise. -/
theorem beginning (practises understands : Nat → Prop)
    (rule : ∀ p, practises p → understands p) : ∀ p, ¬ understands p → ¬ practises p := by
  grind

/-! Psa.110.10 Psa.111.1 Psa.111.2 Psa.111.3 Psa.111.4 Psa.111.5 Psa.111.6 |  | How does the next song give a human example of the preceding conclusion?
The close of the first song links understanding to practice. The second blesses the one who fears, delights in commandments, shows mercy and lends with judgment. When lending in this way counts as practice, the preceding rule applies to the lender. -/
theorem neighbouringSongs (lends practises understands : Nat → Prop)
    (caseOf : ∀ p, lends p → practises p)
    (wisdom : ∀ p, practises p → understands p) : ∀ p, lends p → understands p := by
  exact fun p h => wisdom p (caseOf p h)

/-! Psa.111.5 Psa.111.6 Psa.111.7 Psa.111.8 Psa.111.9 Psa.111.10 |  | What does the promise about bad news say about the hearer?
The lender is remembered and described as firm in hope. The saying concerns fear on hearing evil. A report can be received by a steadfast person who does not fear it. The wicked react with anger when the giver is exalted. -/
theorem news : ∃ hears steady fears : Prop, hears ∧ steady ∧ (steady → ¬ fears) ∧ ¬ fears := by
  exact ⟨True,True,False,trivial,trivial,fun _ => id,id⟩

/-! Psa.112.1 Psa.112.2 Psa.112.3 Psa.112.4 Psa.112.5 Psa.112.6 Psa.112.7 Psa.112.8 Psa.112.9 |  | Does dwelling on high limit concern to those already exalted?
Praise extends from sunrise to sunset. The one above the heavens looks on low things, seats the poor among princes and gives a home to the childless woman. The change in the poor person’s position supplies a witness who was not originally among princes. -/
theorem highAndLow (poor seated : Nat → Nat → Prop)
    (before afterTime : Nat)
    (change : ∃ p, poor p before ∧ ¬ seated p before ∧ seated p afterTime) :
    ∃ p, poor p before ∧ seated p afterTime ∧ before ≠ afterTime := by
  grind

/-! Psa.113.1 Psa.113.2 Psa.113.3 Psa.113.4 Psa.113.5 | israel egypt judea judah jordan | What changes when Israel leaves Egypt?
The house of Jacob comes out from a foreign people. Judea becomes the sanctuary, with Judah in the Hebrew line, and Israel the dominion. The sea flees and Jordan turns back. The following question addresses the same river already mentioned. -/
theorem departure (leaves : Talmud.Person → Catalog.Entry → Prop)
    (sanctuary reversed questioned : Catalog.Entry → Prop)
    (house : Talmud.Person → Prop)
    (exodus : leaves Catalog.israel Catalog.egypt)
    (place : sanctuary Catalog.judea ∧ house Catalog.judah)
    (water : reversed Catalog.jordan ∧ questioned Catalog.jordan) :
    ∃ land stream, leaves Catalog.israel land ∧ (sanctuary Catalog.judea ∧ house Catalog.judah) ∧ (reversed stream ∧ questioned stream) ∧ land ≠ stream := by
  exact ⟨_,_,exodus,place,water,by decide⟩

/-! Psa.113.3 Psa.113.4 Psa.113.5 Psa.113.6 Psa.113.7 Psa.113.8 | israel jordan | What does the reply about the God of Jacob add to the list of movements?
Questions repeat the flight of the sea, reversal of Jordan and skipping mountains. The answer invokes the presence before which the earth moves and which makes pools from rock. A single proposed cause can thus account for both removal and provision of water. -/
theorem why (presenceOfGodOf : Talmud.Person → Prop)
    (turns : Catalog.Entry → Prop)
    (rockFlows : Prop)
    (river : presenceOfGodOf Catalog.israel → turns Catalog.jordan)
    (stone : presenceOfGodOf Catalog.israel → rockFlows) :
    ¬ (turns Catalog.jordan ∧ rockFlows) → ¬ presenceOfGodOf Catalog.israel := by
  grind

/-! Psa.113.8 Psa.113.9 Psa.113.10 Psa.113.11 Psa.113.12 |  | Where does the address change after the water from stone?
The appeal shifts to giving glory to the divine name. A question from the nations is answered by the freedom of God in heaven. Human hands, by contrast, make silver and gold images. The ability to make an image cannot be attributed to the image on that ground. -/
theorem hands (madeBy : Nat → Nat → Prop)
    (hand idol : Nat)
    (fabrication : madeBy idol hand)
    (noSelf : ∀ p, ¬ madeBy p p) : idol ≠ hand := by
  grind

/-! Psa.113.12 Psa.113.13 Psa.113.14 Psa.113.15 Psa.113.16 |  | How many separate attributions of a bodily part fail to establish its function?
Mouth, eyes, ears, nose, hands and feet are named, yet speaking, seeing, hearing, smelling, feeling and walking are denied. Taking those six pairs together gives a failure of the inference for each part. The closing warning concerns those who make and trust the images. -/
theorem faculties (hasPart functions : Fin 6 → Prop)
    (parts : ∀ i, hasPart i)
    (inert : ∀ i, ¬ functions i) : ∀ i, ¬ (hasPart i → functions i) := by
  exact fun i h => inert i (h (parts i))

/-! Psa.113.16 Psa.113.17 Psa.113.18 Psa.113.19 Psa.113.20 Psa.113.21 Psa.113.22 | israel aaron | Which two houses are repeated in both the hope and the blessing?
Those trusting images are followed by Israel, the house of Aaron and those who fear. Both named houses are first described as hoping and then as blessed. A single pair witnesses the two lists, which also include little and great. -/
theorem houses (hopes blessed : Talmud.Person → Prop)
    (trust : hopes Catalog.israel ∧ hopes Catalog.aaron)
    (gift : blessed Catalog.israel ∧ blessed Catalog.aaron) :
    ∃ p q, p ≠ q ∧ (hopes p ∧ blessed p) ∧ (hopes q ∧ blessed q) := by
  exact ⟨Catalog.israel,Catalog.aaron,by decide,⟨trust.1,gift.1⟩,trust.2,gift.2⟩

/-! Psa.113.22 Psa.113.23 Psa.113.24 Psa.113.25 Psa.113.26 |  | Which speakers carry forward the promised blessing of the maker of heaven and earth?
After blessing parents and children, the song distinguishes the heavens from the earth given to human beings. It excludes the dead from praise and identifies a living company who blesses. A member of the latter company falls outside the former. -/
theorem living (dead praises : Nat → Prop)
    (silence : ∀ p, dead p → ¬ praises p)
    (company : ∃ p, praises p) : ∃ p, ¬ dead p ∧ praises p := by
  grind

/-! Psa.114.1 Psa.114.2 Psa.114.3 Psa.114.4 Psa.114.5 Psa.114.6 |  | Why can the general claim about guarding little ones be applied to the speaker?
A previous hearing encourages another call amid the perils of death. Mercy and justice are followed by the assurance concerning little ones. The singer expressly puts himself among them. This supplies the premise for applying the assurance. -/
theorem little (little guarded : Nat → Prop)
    (me : Nat)
    (rule : ∀ p, little p → guarded p)
    (confession : little me) : ∃ p, p = me ∧ little p ∧ guarded p := by
  exact ⟨_,rfl,confession,rule _ confession⟩

/-! Psa.114.6 Psa.114.7 Psa.114.8 Psa.114.9 |  | How does the appeal to return to rest distinguish soul, eyes and feet?
A soul spared from death, eyes from tears and feet from falling give three reasons for rest in the land of the living. A continued fall or continued weeping would contradict the corresponding part of that description even if life were spared. -/
theorem threeRescues (dead weeps falls : Prop)
    (rescue : ¬ dead ∧ ¬ weeps ∧ ¬ falls) : ¬ (dead ∨ weeps ∨ falls) := by
  grind

/-! Psa.115.1 Psa.115.2 Psa.115.3 Psa.115.4 Psa.115.5 Psa.115.6 |  | What does the speaker propose to give in return for benefits received?
A question about repayment follows belief, speech and humiliation. The reply includes taking a chalice, calling on the name and paying vows publicly. The first act is itself a reception, so a test excluding all receiving would reject part of the answer. -/
theorem chalice (response takesCup calls pays : Prop)
    (acts : response → takesCup ∧ calls ∧ pays) : ¬ takesCup ∨ ¬ pays → ¬ response := by
  grind

/-! Psa.115.5 Psa.115.6 Psa.115.7 Psa.115.8 Psa.115.9 Psa.115.10 | jerusalem | Where is the public payment of vows finally placed?
The servant recalls broken bonds and offers praise. The second pledge to pay in view of all the people adds the courts of the house in Jerusalem. The public and local descriptions thus apply to one proposed payment. -/
theorem courts (paymentAt : Nat → Catalog.Entry → Prop)
    (publicVow praise : Nat → Prop)
    (act : Nat)
    (pledge : publicVow act ∧ praise act)
    (place : paymentAt act Catalog.jerusalem) :
    ∃ v, paymentAt v Catalog.jerusalem ∧ publicVow v ∧ praise v := by
  exact ⟨_,place,pledge⟩

/-! Psa.116.1 Psa.116.2 |  | Does the first-person reference in the reason narrow the summons?
The appeal is to all nations and peoples. Mercy shown to us and truth enduring forever are given as reasons. The narrower designation of beneficiaries leaves the scope of the command universal. -/
theorem allPeople (amongUs called : Nat → Prop)
    (appeal : ∀ n, called n)
    (others : ∃ n, ¬ amongUs n) : ∃ n, called n ∧ ¬ amongUs n := by
  grind

/-! Psa.117.1 Psa.117.2 Psa.117.3 Psa.117.4 Psa.117.5 | israel aaron | Which answer is common to both named houses and everyone who fears?
After an opening acknowledgment of goodness the song calls Israel, the house of Aaron and all who fear to proclaim enduring mercy. The trouble and hearing then give a personal occasion. The two named responses are instances of the same refrain. -/
theorem refrain (says : Talmud.Person → Nat → Prop)
    (fears : Talmud.Person → Prop)
    (mercy : Nat)
    (first : says Catalog.israel mercy)
    (second : says Catalog.aaron mercy)
    (allFearers : ∀ p, fears p → says p mercy) :
    ∃ answer, says Catalog.israel answer ∧ says Catalog.aaron answer ∧ ∀ p, fears p → says p answer := by
  exact ⟨_,first,second,allFearers⟩

/-! Psa.117.5 Psa.117.6 Psa.117.7 Psa.117.8 Psa.117.9 Psa.117.10 Psa.117.11 Psa.117.12 |  | Do the two comparisons rank princes against other people?
Confidence in the Lord is preferred both to confidence in a person and to confidence in princes. Encirclement by the nations illustrates the need for help. Two rankings with a common superior leave the relation of the two lower ranks open. -/
theorem princes (ordinary royal : Nat) : ∃ highest, ordinary < highest ∧ royal < highest := by
  exact ⟨ordinary+royal+1,by omega,by omega⟩

/-! Psa.117.10 Psa.117.11 Psa.117.12 Psa.117.13 Psa.117.14 Psa.117.15 Psa.117.16 Psa.117.17 Psa.117.18 |  | Does being chastised imply being given over to death?
After the repeated account of encirclement the singer is pushed toward a fall but supported. Songs of salvation accompany the declaration of life. Chastisement is affirmed even as death is denied, separating correction from destruction. -/
theorem pushed (chastised dead declares : Prop)
    (correction : chastised)
    (spared : ¬ dead)
    (vow : ¬ dead → declares) : declares ∧ ¬ (chastised → dead) := by
  grind

/-! Psa.117.17 Psa.117.18 Psa.117.19 Psa.117.20 Psa.117.21 Psa.117.22 Psa.117.23 Psa.117.24 |  | Does the corner receive a replacement for the stone the builders rejected?
Entry through the gate of justice leads to thanks. The builders’ rejected stone itself becomes the head of the corner. The repeated subject supplies one object with both histories and defeats a restriction to stones originally accepted. -/
theorem stone (rejected head : Nat → Prop)
    (stone : Nat)
    (past : rejected stone)
    (change : head stone) : ∃ s, rejected s ∧ head s ∧ ¬ (∀ t, head t → ¬ rejected t) := by
  exact ⟨_,past,change,fun h => h _ change past⟩

/-! Psa.117.24 Psa.117.25 Psa.117.26 Psa.117.27 Psa.117.28 Psa.117.29 |  | Who receives the blessing in the procession toward the altar?
The day of rejoicing includes a plea for success. Blessing goes from the house to the one who comes in the name. A feast reaches the altar before praise returns to the opening mercy. Membership in the procession is distinct from the condition under which the greeting is spoken. -/
theorem arrival (comesInName blessed : Nat → Prop)
    (greeting : ∀ p, comesInName p → blessed p) : ¬ ∃ p, comesInName p ∧ ¬ blessed p := by
  grind

end Bible.PsalmsPraise

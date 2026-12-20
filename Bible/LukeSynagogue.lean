import Bible.Catalog

namespace Bible.LukeSynagogue

/-! Luk.4.1 Luk.4.2 Luk.4.3 Luk.4.4 Deu.8.3 | jesus jordan | Is hunger after the forty days enough to settle the challenge about the stone?
Jesus returns from the Jordan and fasts. The challenge treats turning a stone to bread as a test of sonship. The reply from Deuteronomy distinguishes the need for food from a claim that bread alone sustains life. An instance of hunger can coexist with denial of that stronger claim. -/
theorem bread (returns : Talmud.Person → Catalog.Entry → Prop)
    (hungry breadAlone : Talmud.Person → Prop)
    (river : returns Catalog.jesus Catalog.jordan)
    (afterFast : hungry Catalog.jesus)
    (reply : ¬ breadAlone Catalog.jesus) :
    returns Catalog.jesus Catalog.jordan ∧ ¬ (∀ p, hungry p → breadAlone p) := by
  grind

/-! Luk.4.5 Luk.4.6 Luk.4.7 Luk.4.8 Deu.6.13 | jesus | Does the offer of the kingdoms make accepting its condition consistent with the quoted command?
On the mountain the offer is conditional upon adoration of the speaker. Jesus answers with exclusive service. The condition could be sufficient to secure the kingdoms and still exclude that service. Nothing here rules out possession by some other means. -/
theorem offer (accepts exclusive : Talmud.Person → Prop)
    (given : Prop)
    (offer : accepts Catalog.jesus → given)
    (condition : accepts Catalog.jesus → ¬ exclusive Catalog.jesus)
    (answer : exclusive Catalog.jesus) :
    (accepts Catalog.jesus → given ∧ ¬ exclusive Catalog.jesus) ∧ ¬ accepts Catalog.jesus := by
  exact ⟨fun h => ⟨offer h,condition h⟩,fun h => condition h answer⟩

/-! Luk.4.9 Luk.4.10 Luk.4.11 Luk.4.12 Luk.4.13 Psa.90.11 Psa.90.12 Deu.6.16 | jesus jerusalem | What prevents the promise of protection from authorizing a deliberate test?
In Jerusalem words from the Psalm about angels bearing someone up support a challenge to jump. Jesus replies from the prohibition of testing God. The premise that this jump would be a test places it under that prohibition even in a model that grants protection. The departure is described as temporary. -/
theorem pinnacle (takenTo : Talmud.Person → Catalog.Entry → Prop)
    (jump test guarded : Prop)
    (place : takenTo Catalog.jesus Catalog.jerusalem)
    (promise : jump → guarded)
    (challenge : jump → test)
    (answer : ¬ test) :
    takenTo Catalog.jesus Catalog.jerusalem ∧ (jump → guarded ∧ test) ∧ ¬ jump := by
  exact ⟨place,fun h => ⟨promise h,challenge h⟩,fun h => answer (challenge h)⟩

/-! Luk.4.14 Luk.4.15 Luk.4.16 Luk.4.17 Luk.4.18 Luk.4.19 Luk.4.20 Luk.4.21 Isa.61.1 Isa.61.2 | jesus nazareth galilee isaiah | What intervenes between receiving the book of Isaias and announcing fulfilment?
Jesus returns to Galilee and stands to read in Nazareth. The reading names the poor, the contrite, captives and the blind. He returns the book and sits. The claim of fulfilment is addressed to those who have just heard the reading. The sequence distinguishes the reading from his ensuing comment. -/
theorem reader (town : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (receives : Talmud.Person → Talmud.Person → Nat)
    (read closed sat speaks : Nat)
    (home : town Catalog.jesus = Catalog.nazareth ∧ region Catalog.nazareth = Catalog.galilee)
    (scroll : receives Catalog.jesus Catalog.isaiah < read)
    (order : read < closed ∧ closed ≤ sat ∧ sat < speaks) :
    region (town Catalog.jesus) = Catalog.galilee ∧ receives Catalog.jesus Catalog.isaiah + 3 ≤ speaks := by
  exact ⟨by rw [home.1,home.2],by omega⟩

/-! Luk.4.21 Luk.4.22 Luk.4.23 Luk.4.24 | jesus joseph-g2501g capernaum nazareth | Do the reports from Capharnaum guarantee the same reception at home?
The hearers wonder at the words, identify Jesus by Joseph and are expected to request the works heard of elsewhere. The proverb about a prophet in his own country separates knowledge of his family and acceptance of his claim. Those facts alone cannot supply a rule of acceptance. -/
theorem hometown (knownAsSon : Talmud.Person → Talmud.Person → Prop)
    (news welcome : Catalog.Entry → Prop)
    (question : knownAsSon Catalog.jesus Catalog.«joseph-g2501g»)
    (away : news Catalog.capernaum)
    (home : ¬ welcome Catalog.nazareth) :
    ¬ (knownAsSon Catalog.jesus Catalog.«joseph-g2501g» ∧ news Catalog.capernaum → welcome Catalog.nazareth) := by
  grind

/-! Luk.4.25 Luk.4.26 1Ki.17.8 1Ki.17.9 1Ki.17.10 Jas.5.17 | israel elijah widow-zarephath zarephath sidon | How long is the drought, and which widow receives Elias?
Luke and James give three years and six months. Luke identifies the widow by her town. The command in Kings places her in that same town. The contrast with the widows in Israel does not supply a total number of people who suffered hunger. -/
theorem widow (sent : Talmud.Person → Talmud.Person → Prop)
    (home : Talmud.Person → Catalog.Entry)
    (district : Catalog.Entry → Catalog.Entry)
    (widows : Talmud.Person → Nat)
    (many : 1 < widows Catalog.israel)
    (mission : sent Catalog.elijah Catalog.«widow-zarephath»)
    (town : home Catalog.«widow-zarephath» = Catalog.zarephath)
    (place : district Catalog.zarephath = Catalog.sidon)
    (years months : Nat)
    (period : years = 3 ∧ months = 6) :
    1 < widows Catalog.israel ∧ (∃ woman, sent Catalog.elijah woman ∧ district (home woman) = Catalog.sidon) ∧ years * 12 + months = 42 := by
  exact ⟨many,⟨_,mission,by rw [town,place]⟩,by omega⟩

/-! Luk.4.27 2Ki.5.10 2Ki.5.14 | israel elisha naaman syria jordan | Which river belongs to the second example even though Luke here gives only Naaman’s origin?
The next comparison names Eliseus, many lepers in Israel and Naaman the Syrian. The account in Kings locates the washing in the Jordan and gives the count of seven. The region attached to the person and the river attached to the action answer different questions. -/
theorem river (many : Talmud.Person → Prop)
    (directs : Talmud.Person → Talmud.Person → Prop)
    (origin : Talmud.Person → Catalog.Entry)
    (washings : Talmud.Person → Catalog.Entry → Nat)
    (contrast : many Catalog.israel)
    (word : directs Catalog.elisha Catalog.naaman)
    (home : origin Catalog.naaman = Catalog.syria)
    (action : washings Catalog.naaman Catalog.jordan = 7) :
    many Catalog.israel ∧ ∃ p, directs Catalog.elisha p ∧ origin p = Catalog.syria ∧ washings p Catalog.jordan = 7 ∧ origin p ≠ Catalog.jordan := by
  exact ⟨contrast,_,word,home,action,by rw [home] <;> decide⟩

/-! Luk.4.28 Luk.4.29 Luk.4.30 Luk.4.31 Luk.4.32 | jesus capernaum galilee | How does leaving the city differ from the outcome the crowd sought?
Those in the synagogue force Jesus to the edge of the hill. He passes through them and goes on to teach in Capharnaum of Galilee. Reaching the intended site under compulsion is compatible with avoiding the intended fall and resuming teaching elsewhere. -/
theorem edge (edge falls : Talmud.Person → Prop)
    (teaches : Talmud.Person → Catalog.Entry → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (forced : edge Catalog.jesus)
    (escaped : ¬ falls Catalog.jesus)
    (next : teaches Catalog.jesus Catalog.capernaum)
    (city : region Catalog.capernaum = Catalog.galilee) :
    (∃ c, teaches Catalog.jesus c ∧ region c = Catalog.galilee) ∧ ¬ (∀ p, edge p → falls p) := by
  exact ⟨⟨_,next,city⟩,fun h => escaped (h _ forced)⟩

/-! Luk.4.33 Luk.4.34 Luk.4.35 Luk.4.36 Luk.4.37 | jesus nazareth man-in-synagogue | How does the cry in the synagogue differ from the conclusion of the witnesses?
Jesus is addressed by the name of Nazareth. The cry anticipates destruction, but after the rebuke the man thrown into the midst is unharmed. The bystanders speak about authority over the unclean spirit. In particular the man can be thrown down without injury. -/
theorem unhurt (fromTown : Talmud.Person → Catalog.Entry)
    (delivers : Talmud.Person → Talmud.Person → Prop)
    (thrown injured : Talmud.Person → Prop)
    (address : fromTown Catalog.jesus = Catalog.nazareth)
    (command : delivers Catalog.jesus Catalog.«man-in-synagogue»)
    (result : thrown Catalog.«man-in-synagogue» ∧ ¬ injured Catalog.«man-in-synagogue») :
    fromTown Catalog.jesus = Catalog.nazareth ∧ ∃ p, delivers Catalog.jesus p ∧ thrown p ∧ ¬ injured p := by
  exact ⟨address,_,command,result⟩

/-! Luk.4.38 Luk.4.39 | motherinlaw-of-peter peter jesus | How do the roles at Simon’s house change after the fever leaves?
Others appeal to Jesus for Simon’s mother-in-law. He commands the fever. The woman rises and serves those present. The person for whom help was requested becomes the one offering service in the same household. -/
theorem service (kin helpedBy : Talmud.Person → Talmud.Person → Prop)
    (serves : Talmud.Person → Prop)
    (family : kin Catalog.«motherinlaw-of-peter» Catalog.peter)
    (healing : helpedBy Catalog.«motherinlaw-of-peter» Catalog.jesus)
    (result : serves Catalog.«motherinlaw-of-peter») :
    ∃ p, kin p Catalog.peter ∧ helpedBy p Catalog.jesus ∧ serves p := by
  exact ⟨_,family,healing,result⟩

/-! Luk.4.40 Luk.4.41 Luk.4.42 Luk.4.43 Luk.4.44 | jesus galilee | Does receiving everyone brought at sunset require staying with that crowd the next day?
The individual healings at sunset and the prohibition on the spirits speaking precede the withdrawal. At daybreak the crowd tries to keep Jesus there. He gives his mission to other cities as the reason to go. The closing line places the preaching in Galilee. -/
theorem elsewhere (brought healed : Nat → Prop)
    (stays : Talmud.Person → Prop)
    (preaches : Talmud.Person → Catalog.Entry → Prop)
    (evening : ∀ i, brought i → healed i)
    (day : ¬ stays Catalog.jesus)
    (route : preaches Catalog.jesus Catalog.galilee) :
    preaches Catalog.jesus Catalog.galilee ∧ ¬ ((∀ i, brought i → healed i) → stays Catalog.jesus) := by
  grind

end Bible.LukeSynagogue

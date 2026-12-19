import Bible.Catalog

namespace Bible.IsaiahWitnesses

/-! Isa.40.1 Isa.40.2 Isa.40.3 Isa.40.4 Isa.40.5 | jerusalem | What is levelled in the preparation for the coming glory?
Comfort is addressed to Jerusalem. Valleys rise and the heights come down. If both reach the same grade between them, the amount raised and the amount cut together account for the original difference of height. -/
theorem prepare (comfort : Catalog.Entry → Prop)
    (word : comfort Catalog.jerusalem)
    (low grade high : Nat)
    (level : low ≤ grade ∧ grade ≤ high) :
    comfort Catalog.jerusalem ∧ (grade - low) + (high - grade) = high - low := by
  exact ⟨word,by omega⟩

/-! Isa.40.6 Isa.40.7 Isa.40.8 |  | Why is the falling flower an inadequate measure of the duration of the word?
The cry likens flesh to grass and its glory to the flower. The word endures after the flower falls. At any such time the two no longer have the same survival condition. -/
theorem grass (flower word : Nat → Prop)
    (fall : ∃ t, ¬ flower t)
    (endures : ∀ t, word t) : ¬ (∀ t, flower t ↔ word t) := by
  grind

/-! Isa.40.9 Isa.40.10 Isa.40.11 | jerusalem judah | Do the words of power exclude the shepherd’s care of the weakest?
The good news goes to Jerusalem and to the cities of Juda. The arm that comes in strength is also the arm gathering lambs. When the same herald announces both, the two qualities cannot be treated as mutually exclusive. -/
theorem flock (herald : Catalog.Entry → Talmud.Person → Nat → Prop)
    (strong gathers : Nat → Prop)
    (news : ∃ p, herald Catalog.jerusalem Catalog.judah p ∧ strong p ∧ gathers p) :
    ¬ (∀ p, herald Catalog.jerusalem Catalog.judah p → strong p → ¬ gathers p) := by
  grind

/-! Isa.40.12 Isa.40.13 Isa.40.14 Isa.40.15 Isa.40.16 Isa.40.17 | gentile lebanon | How can something be weighed and still be inadequate for the stated purpose?
The questions about measures and counsel lead to the nations as a drop or a grain. Even Libanus lacks enough fuel and animals for the offering. If the whole supply falls short, every smaller contribution falls short as well. -/
theorem measure (drop : Catalog.Entry → Prop)
    (fuel : Catalog.Entry → Nat)
    (required : Nat)
    (small : drop Catalog.gentile)
    (short : fuel Catalog.lebanon < required) :
    drop Catalog.gentile ∧ ∀ n, n ≤ fuel Catalog.lebanon → n < required := by
  exact ⟨small,fun _ h => Nat.lt_of_le_of_lt h short⟩

/-! Isa.40.18 Isa.40.19 Isa.40.20 Isa.40.21 Isa.40.22 Isa.40.23 Isa.40.24 |  | What does the workman achieve by fastening the image?
The craftsman chooses durable wood and secures the object against movement. The creator spreads the heavens and removes the powerful like stubble. Stability obtained through the craftsman cannot establish independence from all makers. -/
theorem workman (fixed made independent : Nat → Prop)
    (image : ∃ x, fixed x ∧ made x)
    (dependence : ∀ x, made x → ¬ independent x) : ¬ (∀ x, fixed x → independent x) := by
  grind

/-! Isa.40.25 Isa.40.26 Isa.40.27 | israel | What premise connects the complete roll of the heavenly host to Jacob’s complaint?
Each of the host is named and none is missing. Jacob nevertheless speaks of a hidden way. To apply the first statement to the second one needs a principle extending knowledge from that roll to the people’s way. The two domains alone permit a counterexample. -/
theorem host (star named : Nat → Prop)
    (roll : ∀ p, star p → named p) :
    (∀ p, star p → named p) ∧ ∃ knownWay : Talmud.Person → Prop, ¬ knownWay Catalog.israel := by
  exact ⟨roll,fun _ => False,id⟩

/-! Isa.40.28 Isa.40.29 Isa.40.30 Isa.40.31 |  | Does youth by itself have the guarantee assigned to hope?
The creator gives strength to the weary. Young people can faint while those who hope renew their strength. Where the promise excludes fainting on the journey, a fainting youth disproves the implication from youth alone to the response described. -/
theorem strength (young faints hopes : Nat → Prop)
    (fall : ∃ p, young p ∧ faints p)
    (promise : ∀ p, hopes p → ¬ faints p) : ∃ p, young p ∧ ¬ hopes p := by
  grind

/-! Isa.41.1 Isa.41.2 Isa.41.3 Isa.41.4 |  | Does the call for silence in the islands forbid speaking at the hearing?
The summons calls for silence, renewed strength, then approach and speech in judgment. The questions about the one raised in the east follow. A period of silence before speaking fulfils the sequence without requiring permanent silence. -/
theorem silence (approach speech : Nat)
    (before : 0 < approach ∧ approach ≤ speech) :
    ∃ silent : Nat → Prop, silent 0 ∧ (∀ t, t < approach → silent t) ∧ ¬ silent speech := by
  exact ⟨fun t => t < approach,before.1,fun _ h => h,Nat.not_lt.mpr before.2⟩

/-! Isa.41.5 Isa.41.6 Isa.41.7 |  | What qualification belongs to the claim that the image cannot move?
The islands fear and neighbours encourage each other. Several crafts are joined and the object is fastened with nails. A claim of stability conditional on that fastening is compatible with movement once the nails are gone. -/
theorem nails :
    ∃ fastened still : Bool → Prop, (∀ t, fastened t → still t) ∧ fastened true ∧ ¬ still false := by
  exact ⟨fun t => t = true,fun t => t = true,fun _ h => h,rfl,by decide⟩

/-! Isa.41.8 Isa.41.9 Isa.41.10 Isa.41.11 Isa.41.12 Isa.41.13 | israel abraham | To whom is the promise of assistance addressed after Abraham is named?
Israel is addressed as Jacob and as the seed of Abraham the friend. The chosen servant is taken by the hand and the adversaries will no longer be found. The promise to a descendant preserves the earlier relation to the friend. -/
theorem friend (seedOf : Talmud.Person → Talmud.Person → Prop)
    (friend chosen aided : Talmud.Person → Prop)
    (kin : seedOf Catalog.israel Catalog.abraham ∧ friend Catalog.abraham)
    (servant : chosen Catalog.israel)
    (hand : ∀ p, chosen p → aided p) : ∃ p q, seedOf p q ∧ friend q ∧ aided p ∧ p ≠ q := by
  exact ⟨_,_,kin.1,kin.2,hand _ servant,by decide⟩

/-! Isa.41.14 Isa.41.15 Isa.41.16 | israel | Does the description of Jacob as weak prevent his use as a threshing instrument?
The address begins with the worm of Jacob and proceeds to a new implement with teeth. The one helped is the one who threshes, fans and rejoices. Weakness at the opening is therefore no bar to later action under the promise. -/
theorem wain (weak helped threshes : Talmud.Person → Prop)
    (start : weak Catalog.israel)
    (help : helped Catalog.israel)
    (change : ∀ p, helped p → threshes p) : ¬ (∀ p, weak p → ¬ threshes p) := by
  grind

/-! Isa.41.17 Isa.41.18 Isa.41.19 Isa.41.20 | israel | How many kinds of trees accompany the transformation of the dry ground?
The God of Israel answers those seeking water. Rivers, fountains and streams are followed by four names in the wilderness and three in the desert. Seven distinct English labels are counted, with no identification of botanical species. -/
theorem planting (answersGodOf : Talmud.Person → Prop)
    (heard : answersGodOf Catalog.israel) :
    let first := ["cedar","thorn","myrtle","olive"]
  let second := ["fir","elm","box"]
  answersGodOf Catalog.israel ∧ (first ++ second).length = 7 ∧ (first ++ second).Nodup := by
  exact ⟨heard,rfl,by decide⟩

/-! Isa.41.21 Isa.41.22 Isa.41.23 Isa.41.24 | israel | What kind of report could meet the challenge of the King of Jacob?
The challenge demands a declaration of things to come so that the outcome can be checked. For an event already past when it is reported, even a true description fails the timing condition for a prediction. -/
theorem prediction (challengeOf : Talmud.Person → Prop)
    (king : challengeOf Catalog.israel)
    (report event : Nat)
    (foretells : Prop)
    (test : foretells → report < event) :
    challengeOf Catalog.israel ∧ (event ≤ report → ¬ foretells) := by
  exact ⟨king,fun h f => Nat.not_lt.mpr h (test f)⟩

/-! Isa.41.25 Isa.41.26 Isa.41.27 Isa.41.28 Isa.41.29 | jerusalem | How can a herald reach Jerusalem if no answerer was found?
The arrival of the one raised up leads to a search for a prior declaration among the challenged speakers. A messenger is given to Jerusalem. The denial concerning the challenged group therefore need not extend to every possible speaker. -/
theorem announcer (challenged answers : Nat → Prop)
    (sentTo : Nat → Catalog.Entry → Prop)
    (none : ∀ p, challenged p → ¬ answers p)
    (herald : ∃ p, sentTo p Catalog.jerusalem ∧ answers p) :
    ∃ p, sentTo p Catalog.jerusalem ∧ ¬ challenged p := by
  grind

/-! Isa.42.1 Isa.42.2 Isa.42.3 Isa.42.4 | gentile | What form of force does the servant’s mission exclude?
The servant is to bring judgment to the Gentiles while sparing the bruised reed and the smoking flax. The islands await his law. The combination excludes a necessity of breaking the weak in order to establish judgment. -/
theorem reed (judgment : Catalog.Entry → Prop)
    (breaks quenches waits : Prop)
    (mission : judgment Catalog.gentile)
    (gentle : ¬ breaks ∧ ¬ quenches)
    (islands : waits) : waits ∧ ¬ (judgment Catalog.gentile → breaks ∨ quenches) := by
  grind

/-! Isa.42.5 Isa.42.6 Isa.42.7 Isa.42.8 Isa.42.9 | gentile | What makes the announcement of new things a different claim from the report of earlier things?
The giver of breath calls the servant a light to the Gentiles and speaks of opening eyes and prisons. Earlier things have come to pass. The new are announced before they spring forth. That difference orders the events on either side of the announcement. -/
theorem light (lightTo : Catalog.Entry → Prop)
    (call : lightTo Catalog.gentile)
    (earlier speech later : Nat)
    (past : earlier ≤ speech)
    (new : speech < later) : lightTo Catalog.gentile ∧ earlier < later := by
  exact ⟨call,by omega⟩

/-! Isa.42.10 Isa.42.11 Isa.42.12 | kedar sela | Does the new song belong only to those who go down to the sea?
The invocation of sailors and islanders expands to the desert, the people of Cedar and the inhabitants of Petra. Under a reading with at least one inland addressee, a maritime audience alone cannot exhaust the invitation. -/
theorem singers (ofHouse : Nat → Talmud.Person → Prop)
    (inhabits : Nat → Catalog.Entry → Prop)
    (called sailor : Nat → Prop)
    (invitation : ∀ p, ofHouse p Catalog.kedar ∨ inhabits p Catalog.sela → called p)
    (inland : ∃ p, (ofHouse p Catalog.kedar ∨ inhabits p Catalog.sela) ∧ ¬ sailor p) :
    ¬ (∀ p, called p → sailor p) := by
  grind

/-! Isa.42.13 Isa.42.14 Isa.42.15 Isa.42.16 Isa.42.17 |  | Can the promise of guidance depend on the traveller knowing the route beforehand?
A long silence ends. Rivers become islands and pools dry up. The blind are to be led by a way they do not know, with darkness turned to light. Their promised guidance supplies a case where prior familiarity is unnecessary. -/
theorem newPath (guided familiar : Nat → Prop)
    (led : ∃ p, guided p ∧ ¬ familiar p) : ¬ (∀ p, guided p → familiar p) := by
  grind

/-! Isa.42.18 Isa.42.19 Isa.42.20 Isa.42.21 |  | Is seeing many things equivalent to attending to them?
The servant is called blind and deaf even as the questions speak of seeing many things and having open ears. One instance of seeing without observing distinguishes the senses in which the words are being used. -/
theorem observing (sees observes : Nat → Prop)
    (missed : ∃ thing, sees thing ∧ ¬ observes thing) :
    ¬ (∀ thing, sees thing ↔ observes thing) := by
  grind

/-! Isa.42.22 Isa.42.23 Isa.42.24 Isa.42.25 | israel | What fails to follow from suffering the effects of the fire?
There is no one to say “Restore.” The explanation recalls Jacob’s refusal to hear. Fire surrounds Israel without producing understanding. The final observation rules out a universal inference from undergoing punishment to understanding it. -/
theorem spoiled (robbed burns understands : Talmud.Person → Prop)
    (loss : robbed Catalog.israel)
    (fire : burns Catalog.israel)
    (endState : ¬ understands Catalog.israel) : ¬ (∀ p, robbed p → burns p → understands p) := by
  grind

/-! Isa.43.1 Isa.43.2 Isa.43.3 Isa.43.4 | israel egypt cush seba-h5434h | What protection is offered to the people called by name?
Jacob is addressed as Israel. Rivers are not to cover the people and fire is not to burn them. Egypt, Ethiopia and Saba are named in the ransom comparison. The promises have content during passage even when passage itself is dangerous. -/
theorem passage (called : Talmud.Person → Prop)
    (givenFor : Catalog.Entry → Talmud.Person → Prop)
    (crosses covered walks burns : Talmud.Person → Prop)
    (name : called Catalog.israel)
    (ransom : ∀ c ∈ [Catalog.egypt,Catalog.cush,Catalog.«seba-h5434h»], givenFor c Catalog.israel)
    (river : crosses Catalog.israel → ¬ covered Catalog.israel)
    (flame : walks Catalog.israel → ¬ burns Catalog.israel) :
    called Catalog.israel ∧ givenFor Catalog.«seba-h5434h» Catalog.israel ∧ (crosses Catalog.israel ∧ walks Catalog.israel → ¬ (covered Catalog.israel ∨ burns Catalog.israel)) := by
  exact ⟨name,ransom _ (by simp),by grind⟩

/-! Isa.43.5 Isa.43.6 Isa.43.7 |  | Can a direction be missing from the order to gather the children?
East and west open the promise. North is told to give up and south to withhold no one. Coding the two axes and their two ends separately shows that each of the four cases is addressed. -/
theorem quarters (gather : Bool → Bool → Prop)
    (eastWest : gather false false ∧ gather false true)
    (northSouth : gather true false ∧ gather true true) : ∀ axis side, gather axis side := by
  intro a b
  cases a <;> cases b <;> grind

/-! Isa.43.8 Isa.43.9 Isa.43.10 Isa.43.11 Isa.43.12 Isa.43.13 |  | Does the plurality of witnesses entail a plurality of saviours?
The nations are asked for witnesses, and the chosen audience is addressed in the plural. The testimony itself asserts a single saviour. Any two persons satisfying the same exclusive description must coincide even if different witnesses testify to them. -/
theorem witness (saviour : Nat → Prop)
    (sole : Nat)
    (exclusion : ∀ p, saviour p → p = sole) : ∀ a b, saviour a → saviour b → a = b := by
  exact fun _ _ ha hb => (exclusion _ ha).trans (exclusion _ hb).symm

/-! Isa.43.14 Isa.43.15 Isa.43.16 Isa.43.17 | babylon israel chaldea | Can the Chaldeans’ pride in their ships establish mastery over the passage?
The saying addressed to Israel places the lowering of the Chaldeans in the mission to Babylon. The next image is the path through mighty waters and the extinguished chariot force. Boasting in ships supplies no immunity from the announced lowering. -/
theorem ships (sentFor : Catalog.Entry → Talmud.Person → Prop)
    (boasts broughtDown : Catalog.Entry → Prop)
    (mission : sentFor Catalog.babylon Catalog.israel)
    (fleet : boasts Catalog.chaldea ∧ broughtDown Catalog.chaldea) :
    sentFor Catalog.babylon Catalog.israel ∧ ¬ (∀ c, boasts c → ¬ broughtDown c) := by
  grind

/-! Isa.43.16 Isa.43.17 Isa.43.18 Isa.43.19 Isa.43.20 Isa.43.21 |  | What changes places between the old passage and the new work?
The earlier image locates the way in water. The new work gives a way and rivers in the wilderness for the chosen people to drink. If the old and new images have different settings, a road in each does not identify the two events. -/
theorem twoWays (sea desert : Nat)
    (road streams : Nat → Prop)
    (apart : sea ≠ desert)
    (old : road sea)
    (new : road desert ∧ streams desert) : ∃ a b, a ≠ b ∧ road a ∧ road b ∧ streams b := by
  exact ⟨_,_,apart,old,new⟩

/-! Isa.43.21 Isa.43.22 Isa.43.23 Isa.43.24 Isa.43.25 | israel | Is payment with sweet cane the stated reason for forgiveness?
The people were formed for praise. Jacob has not called, bought sweet cane or supplied the offerings. The following declaration of blotting out sin for the speaker’s own sake can apply despite the missing purchase. -/
theorem blotting (paid called forgiven : Talmud.Person → Prop)
    (charge : ¬ paid Catalog.israel ∧ ¬ called Catalog.israel)
    (promise : forgiven Catalog.israel) : ¬ (∀ p, forgiven p → paid p ∨ called p) := by
  grind

/-! Isa.43.26 Isa.43.27 Isa.43.28 | israel | Why does an appeal to the first father and teachers fail as proof of a faultless record?
The challenge invites a plea of justification. The answer names a fault of the first father, transgression by teachers and reproach for Israel. Neither collective title supplies a universal guarantee of innocence. -/
theorem pleading (father teachers fault : Nat → Prop)
    (reproach : Talmud.Person → Prop)
    (first : ∃ p, father p ∧ fault p)
    (guides : ∃ q, teachers q ∧ fault q)
    (result : reproach Catalog.israel) :
    reproach Catalog.israel ∧ ¬ (∀ p, father p → ¬ fault p) ∧ ¬ (∀ q, teachers q → ¬ fault q) := by
  grind

/-! Isa.44.1 Isa.44.2 Isa.44.3 Isa.44.4 Isa.44.5 | israel | Does the name written by hand identify a different people from the name spoken?
The blessing on descendants is likened to water for dry ground and willows beside streams. One calls himself by Jacob and another writes a dedication and takes the name Israel. The index links both forms to one ancestor, leaving the speakers distinct. -/
theorem subscribe (names : Nat → Talmud.Person → Prop)
    (writes : Nat → Prop)
    (spoken signed : Nat)
    (two : spoken ≠ signed)
    (call : names spoken Catalog.israel)
    (hand : writes signed ∧ names signed Catalog.israel) :
    ∃ p q h, p ≠ q ∧ names p h ∧ names q h ∧ writes q := by
  exact ⟨_,_,_,two,call,hand.2,hand.1⟩

/-! Isa.44.6 Isa.44.7 Isa.44.8 | israel | How does the claim about the first and the last govern the call for a rival?
The king and redeemer of Israel challenges another to declare the future. The associated claim excludes any second god. A rival would have to be both different and a member of the class declared unique. -/
theorem firstLast (kingOf : Nat → Talmud.Person → Prop)
    (god : Nat → Prop)
    (speaker : Nat)
    (king : kingOf speaker Catalog.israel)
    (only : ∀ x, god x → x = speaker) :
    kingOf speaker Catalog.israel ∧ ¬ ∃ x, god x ∧ x ≠ speaker := by
  grind

/-! Isa.44.9 Isa.44.10 Isa.44.11 Isa.44.12 Isa.44.13 |  | What need of the maker remains while he shapes the image?
The challenge concerns what an image can profit. The smith grows hungry and weary without water as the carpenter lays out the human figure. If completion of a work required unbroken strength, the interval of exhaustion would defeat that condition. -/
theorem smith (working weary : Nat → Prop)
    (smith : ∃ t, working t ∧ weary t) : ¬ (∀ t, working t → ¬ weary t) := by
  grind

/-! Isa.44.14 Isa.44.15 Isa.44.16 Isa.44.17 |  | What does the division of the tree imply about the material left for the image?
The tree nourished by rain yields wood for warmth and food. Its residue is carved and worshipped. In a division between wood burned and wood kept, burning a positive part leaves less than the whole available to the carver. -/
theorem wood (tree fuel image : Nat)
    (splitWood : tree = fuel + image)
    (burned : 0 < fuel) : image = tree - fuel ∧ image < tree := by
  omega

/-! Isa.44.17 Isa.44.18 Isa.44.19 Isa.44.20 |  | What reflection about the ashes is missing from the prayer to the carving?
The maker has used part of the tree for fire and calls the rest his god. The speaker faults him for failing to trace both portions to a common source. Carving one portion changes its use while the recorded source remains common. -/
theorem residue (grewOn : Nat → Nat)
    (fuel carving tree : Nat)
    (part : grewOn fuel = tree)
    (rest : grewOn carving = tree) : grewOn fuel = grewOn carving := by
  exact part.trans rest.symm

/-! Isa.44.21 Isa.44.22 Isa.44.23 | israel | Which event is given as the reason to return?
Israel is urged to remember. Iniquity is likened to a cloud that has been removed and redemption is given as the ground for return. A command issued after that removal need not make prior obedience a condition of it. -/
theorem cloud (redeems callsBack : Talmud.Person → Nat)
    (already : redeems Catalog.israel < callsBack Catalog.israel) :
    ¬ callsBack Catalog.israel ≤ redeems Catalog.israel := by
  omega

/-! Isa.44.24 Isa.44.25 Isa.44.26 Isa.44.27 Isa.44.28 | jerusalem judah cyrus | Where do the announcements to Jerusalem and to Cyrus meet?
The maker frustrates diviners and confirms the servant’s word. The cities of Juda and Jerusalem are to be built and the rivers dried up. Cyrus is called shepherd in the announcement about rebuilding. The city, its region and the commissioned person have different roles. -/
theorem shepherd (inLand : Catalog.Entry → Talmud.Person → Prop)
    (assigned : Talmud.Person → Catalog.Entry → Prop)
    (built : Catalog.Entry → Prop)
    (town : inLand Catalog.jerusalem Catalog.judah)
    (task : assigned Catalog.cyrus Catalog.jerusalem)
    (result : built Catalog.jerusalem) :
    ∃ c, assigned Catalog.cyrus c ∧ inLand c Catalog.judah ∧ built c := by
  exact ⟨_,task,town,result⟩

/-! Isa.45.1 Isa.45.2 Isa.45.3 Isa.45.4 Isa.45.5 | cyrus israel | Does Cyrus already know the one who calls him by name?
Doors and treasures open to Cyrus for the sake of Jacob. The call is made while the addressee does not know the caller. The aim of later recognition cannot be made a precondition of the earlier naming. -/
theorem called (calledFor : Talmud.Person → Talmud.Person → Prop)
    (knew : Talmud.Person → Prop)
    (task : calledFor Catalog.cyrus Catalog.israel)
    (ignorance : ¬ knew Catalog.cyrus) : ¬ (∀ p h, calledFor p h → knew p) := by
  grind

/-! Isa.45.5 Isa.45.6 Isa.45.7 Isa.45.8 |  | Do opposite effects require different makers in the declaration about light and darkness?
Light and darkness, peace and calamity are placed under one speaker before the invocation of dew and rain. Assigning the two members of a pair to one maker contradicts a rule demanding distinct makers for every opposition. -/
theorem sources (makes : Nat → Bool → Prop)
    (speaker : Nat)
    (both : makes speaker true ∧ makes speaker false) :
    ¬ (∀ a b, makes a true → makes b false → a ≠ b) := by
  grind

/-! Isa.45.9 Isa.45.10 Isa.45.11 Isa.45.12 Isa.45.13 | israel | What is excluded as the price of release?
The images of the potter and the parents introduce the word of the maker of Israel. The one raised up is to build the city and release captives without ransom or presents. Payment of either kind therefore cannot be necessary for every release. -/
theorem ransom (makerOf : Talmud.Person → Prop)
    (released ransom gift : Prop)
    (source : makerOf Catalog.israel)
    (freedom : released ∧ ¬ ransom ∧ ¬ gift) :
    makerOf Catalog.israel ∧ ¬ (released → ransom ∨ gift) := by
  grind

/-! Isa.45.14 Isa.45.15 Isa.45.16 Isa.45.17 | egypt cush sheba-h7614g israel | Does the name “hidden” exclude the declaration that salvation has reached Israel?
The labour of Egypt, the merchandise of Ethiopia and the Sabaim feature in the recognition of God. The address to the hidden saviour stands beside the lasting salvation of Israel. A rule excluding salvation wherever there is concealment would fail here. -/
theorem hiddenGod (labour trade : Catalog.Entry → Prop)
    (peopleOf : Talmud.Person → Prop)
    (hidden : Prop)
    (rescued : Talmud.Person → Prop)
    (procession : labour Catalog.egypt ∧ trade Catalog.cush ∧ peopleOf Catalog.«sheba-h7614g»)
    (account : hidden ∧ rescued Catalog.israel) :
    labour Catalog.egypt ∧ trade Catalog.cush ∧ peopleOf Catalog.«sheba-h7614g» ∧ ¬ (hidden → ¬ rescued Catalog.israel) := by
  grind

/-! Isa.45.18 Isa.45.19 Isa.45.20 Isa.45.21 Isa.45.22 | israel gentile | How far does the invitation to turn extend beyond Jacob?
The creator declares that he has not spoken in secret to Jacob. The survivors among the Gentiles are called to assemble, and all the ends of the earth are invited. One who belongs to those survivors cannot be excluded on grounds of distance alone. -/
theorem ends (addressed : Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (ends invited : Nat → Prop)
    (word : addressed Catalog.israel)
    (world : ∀ p, ends p → invited p) :
    addressed Catalog.israel ∧ ¬ ∃ p, among p Catalog.gentile ∧ ends p ∧ ¬ invited p := by
  grind

/-! Isa.45.23 Isa.45.24 Isa.45.25 Isa.45.26 | israel | What follows for the seed of Israel from the two universal expressions in the oath?
Every knee bows and every tongue swears. The last line speaks separately about the seed of Israel being justified. Applying the universal claims to this group supplies both actions for each member without restricting the wider oath to the group. -/
theorem oath (ofHouse : Nat → Talmud.Person → Prop)
    (bows swears justified : Nat → Prop)
    (knees : ∀ p, bows p)
    (tongues : ∀ p, swears p)
    (endLine : ∀ p, ofHouse p Catalog.israel → justified p) :
    ∀ p, ofHouse p Catalog.israel → bows p ∧ swears p ∧ justified p := by
  exact fun p h => ⟨knees p,tongues p,endLine p h⟩

end Bible.IsaiahWitnesses

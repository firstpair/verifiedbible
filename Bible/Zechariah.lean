import Bible.PropheticWaters

namespace Bible.Zechariah

/-! Zec.7.1 Zec.7.2 Zec.7.3 Zec.7.4 Zec.7.5 Zec.7.6 Zec.7.7 | zechariah-h2148v darius | Does a long history of fasting answer the question about its purpose?
The delegation asks about keeping a fast. The reply asks for whom it was kept. Two practices can run for equally many years while differing in purpose, so duration alone cannot recover the intention. -/
theorem fast {Practice : Type} (years : Practice → Nat) (forGod : Practice → Prop)
    (a b : Practice) (same : years a = years b) (yes : forGod a) (no : ¬ forGod b) :
    ¬ ∀ x y, years x = years y → (forGod x ↔ forGod y) :=
  fun rule => no ((rule a b same).mp yes)

/-! Zec.7.8 Zec.7.9 Zec.7.10 | zechariah-h2148v | Can an accurate judgment excuse oppression of a stranger?
The instruction joins true judgment and mercy to prohibitions on oppression. Harming any of the protected groups violates the combined instruction even where a decision was accurate. -/
theorem stranger (just merciful oppresses : Prop) (harm : oppresses) :
    ¬ (just ∧ merciful ∧ ¬ oppresses) :=
  fun all => all.2.2 harm

/-! Zec.7.11 Zec.7.12 Zec.7.13 Zec.7.14 | zechariah-h2148v | Why does the answer to a cry echo the earlier refusal to listen?
The people turn away when called. The oracle links that refusal to the later unanswered cry. Given both the rule and the refusal, the fact of crying later supplies no guarantee of being heard. -/
theorem refusal (listened cried heard : Prop) (closed : ¬ listened) (appeal : cried)
    (answer : ¬ listened → ¬ heard) : ¬ (cried → heard) :=
  fun rule => answer closed (rule appeal)

/-! Zec.8.1 Zec.8.2 Zec.8.3 Zec.8.4 Zec.8.5 Zec.8.6 | zechariah-h2148v jerusalem | Whose estimate of difficulty is being questioned?
The vision places old people and playing children in the streets. A task can seem difficult to the remnant without being difficult for God. The objection would require an additional rule transferring the judgment between observers. -/
theorem difficulty (human divine : Prop) (wonder : human) :
    (human → divine) ↔ divine :=
  ⟨fun rule => rule wonder, fun h _ => h⟩

/-! Zec.8.7 Zec.8.8 Zec.8.9 Zec.8.10 Zec.8.11 Zec.8.12 Zec.8.13 | zechariah-h2148v jerusalem | How can the earlier lack of wages and the promised harvest both hold?
The speaker distinguishes the former days of insecurity from the new treatment of the remnant. Under a reading of the new days as secure, the earlier and later reports cannot describe the same time. -/
theorem peace (secure : Nat → Prop) (before after : Nat)
    (unrest : ¬ secure before) (newSeed : secure after) : before ≠ after :=
  fun same => unrest (same.symm ▸ newSeed)

/-! Zec.8.14 Zec.8.15 Zec.8.16 Zec.8.17 | zechariah-h2148v jerusalem | Which practices conflict with the call for truthful judgment?
The promise of good is followed by duties at the gates and a warning against evil designs and false oaths. Either violation rules out keeping the entire instruction. -/
theorem gates (truth peace plots lies : Prop) (breach : plots ∨ lies) :
    ¬ (truth ∧ peace ∧ ¬ plots ∧ ¬ lies) :=
  fun h => breach.elim h.2.2.1 h.2.2.2

/-! Zec.8.18 Zec.8.19 | zechariah-h2148v | Which fasts are named in the promise of joy?
The prophet names the fourth, fifth, seventh and tenth months. The consistency check excludes a repeated month in that list and records that the four occasions span six steps in month numbering. -/
theorem fasts :
    ([4,5,7,10] : List Nat).Nodup ∧ ([4,5,7,10] : List Nat).length = 4 ∧
    (10 : Nat) - 4 = 6 := by decide

/-! Zec.8.20 Zec.8.21 Zec.8.22 Zec.8.23 | zechariah-h2148v jerusalem | Does ten people from many languages mean ten people per language?
The scene gives the size of a group holding one garment. If a group of ten divides into at least two nonempty language groups, no single part can already contain all ten. -/
theorem languages (first others : Nat) (group : first + others = 10)
    (many : 0 < first ∧ 0 < others) : first < 10 ∧ others < 10 := by
  omega

/-! Zec.9.1 Zec.9.2 Zec.9.3 Zec.9.4 | zechariah-h2148v tyre sidon | What does Tyre’s loss at sea show about accumulated wealth?
The oracle names the coastal cities and describes Tyre piling up silver and gold before its power is struck at sea. Even a fortified city with wealth can serve as a counterexample to a guarantee of security based on both. -/
theorem tyre {City : Type} (rich fortified safe : City → Prop) (t : City)
    (wealth : rich t) (walls : fortified t) (loss : ¬ safe t) :
    ¬ ∀ c, rich c → fortified c → safe c :=
  fun rule => loss (rule t wealth walls)

/-! Zec.9.5 Zec.9.6 Zec.9.7 Zec.9.8 | zechariah-h2148v | Does the fear of the coastal cities imply that nobody remains?
The fall of an expected support brings fear. The promise of a remnant supplies a witness against reading that fear as the disappearance of everyone. -/
theorem remnant {Person : Type} (remains : Person → Prop) (fear : Prop)
    (alarm : fear) (witness : ∃ p, remains p) :
    ¬ (fear → ∀ p, ¬ remains p) := by
  obtain ⟨p,h⟩ := witness
  exact fun rule => rule alarm p h

/-! Zec.9.9 Zec.9.10 | zechariah-h2148v jerusalem | Does the king’s humble arrival restrict the reach of the proclamation?
The king enters humbly, yet the message of peace reaches nations and the dominion extends from sea to sea. This conjunction defeats a rule that humility rules out wide authority. -/
theorem seas (humble wide : Prop) (arrival : humble) (extent : wide) :
    ¬ (humble → ¬ wide) :=
  fun rule => rule arrival extent

/-! Zec.9.11 Zec.9.12 | zechariah-h2148v | Is leaving the waterless pit the same event as receiving a double return?
Release and the announcement of restoration are distinct claims. For any positive initial share, a doubled share exceeds it by exactly that original amount. The promise leaves the unit and date unspecified. -/
theorem pit (share restored : Nat) (positive : 0 < share) (twice : restored = 2 * share) :
    share < restored ∧ restored - share = share := by
  omega

/-! Zec.9.13 Zec.9.14 Zec.9.15 Zec.9.16 Zec.9.17 | zechariah-h2148v | How do the flock and the stones belong to one description?
The account of protection moves from a storm to a rescued flock and lifted stones. If the two images describe the people just saved, the shared subject supports both comparisons. Counting the images as separate populations would double count that subject. -/
theorem images {Group : Type} (flock stones saved : Group → Prop) (people : Group)
    (rescue : saved people) (a : saved people → flock people)
    (b : saved people → stones people) : ∃ g, flock g ∧ stones g :=
  ⟨people,a rescue,b rescue⟩

/-! Zec.10.1 Zec.10.2 | zechariah-h2148v | Why ask for rain instead of relying on the household images?
The appeal names a giver of rain, then describes unreliable answers. A single misleading answer rules out a claim that the source always gives sound counsel. -/
theorem rain {Answer : Type} (fromImage trueAnswer : Answer → Prop)
    (misled : ∃ a, fromImage a ∧ ¬ trueAnswer a) :
    ¬ ∀ a, fromImage a → trueAnswer a := by
  obtain ⟨a,h,n⟩ := misled
  exact fun all => n (all a h)

/-! Zec.10.3 Zec.10.4 Zec.10.5 Zec.10.6 Zec.10.7 | zechariah-h2148v | Can judgment of shepherds coexist with care for their flock?
The oracle directs anger at the shepherds while promising care to the people. A person under a failed shepherd’s care need not share that shepherd’s verdict. -/
theorem shepherds {Person : Type} (judged : Person → Prop) (leader member : Person)
    (charge : judged leader) (spared : ¬ judged member) :
    leader ≠ member ∧ ¬ (judged leader → judged member) :=
  ⟨fun same => spared (same ▸ charge), fun rule => spared (rule charge)⟩

/-! Zec.10.8 Zec.10.9 Zec.10.10 Zec.10.11 Zec.10.12 | zechariah-h2148v egypt assyria | Can scattering among distant peoples be permanent under the return promise?
The promise of gathering includes people in distant countries and describes a way through the sea. A single scattered family that returns overturns a universal claim that distance makes return impossible. -/
theorem crossing {Family : Type} (scattered remembered returns : Family → Prop)
    (far : ∃ f, scattered f ∧ remembered f) (promise : ∀ f, remembered f → returns f) :
    ¬ ∀ f, scattered f → ¬ returns f := by
  obtain ⟨f,s,r⟩ := far
  exact fun rule => rule f s (promise f r)

/-! Zec.11.1 Zec.11.2 Zec.11.3 | zechariah-h2148v lebanon jordan | Why does the fall of a cedar prompt the smaller trees to lament?
The lament passes from cedars to lesser trees and from pastures to the Jordan. The inference from greater to lesser needs a comparison of endurance. If the same force exceeds even the greater capacity, it exceeds the lesser one. -/
theorem cedar (fir cedar force : Nat) (order : fir ≤ cedar) (fallen : cedar < force) :
    fir < force :=
  Nat.lt_of_le_of_lt order fallen

/-! Zec.11.4 Zec.11.5 Zec.11.6 Zec.11.7 Zec.11.8 Zec.11.9 | zechariah-h2148v | Does a shepherd’s profit establish the welfare of the flock?
The sellers describe themselves as rich while the flock suffers. That pair of observations excludes a general rule treating profit to the seller as sufficient evidence of care for the flock. -/
theorem profit (gain cared : Prop) (rich : gain) (neglect : ¬ cared) : ¬ (gain → cared) :=
  fun rule => neglect (rule rich)

/-! Zec.11.10 Zec.11.11 Zec.11.12 Zec.11.13 Zec.11.14 | zechariah-h2148v | Should the two references to thirty pieces of silver be added?
The wages are weighed and then the same payment is disposed of. With thirty received and all thirty handed on, the balance is zero. Adding both entries would count the same silver twice as income. -/
theorem wages (received passed : Nat) (price : received = 30) (same : passed = received) :
    received - passed = 0 ∧ received + passed = 60 ∧ received ≠ 60 := by
  omega

/-! Zec.11.15 Zec.11.16 Zec.11.17 | zechariah-h2148v | Which omission is enough to show that the shepherd fails?
The description names several neglected duties. On a standard requiring both seeking the lost and caring for the injured, failure to do either already violates that standard. -/
theorem neglect (seeks heals : Prop) (failure : ¬ seeks ∨ ¬ heals) :
    ¬ (seeks ∧ heals) :=
  fun h => failure.elim (fun n => n h.1) (fun n => n h.2)

/-! Zec.12.1 Zec.12.2 Zec.12.3 | zechariah-h2148v jerusalem | Does gathering around Jerusalem entail lifting the burdensome stone?
The oracle names all those gathered and warns about those who lift. The conditional warning applies to a participant once the additional act is established. If a gathered person remains unhurt under that rule, that person did not lift. -/
theorem burden {Person : Type} (gathered lifts hurt : Person → Prop)
    (warning : ∀ p, lifts p → hurt p) (p : Person) (present : gathered p)
    (safe : ¬ hurt p) : gathered p ∧ ¬ lifts p :=
  ⟨present,fun h => safe (warning p h)⟩

/-! Zec.12.4 Zec.12.5 Zec.12.6 Zec.12.7 Zec.12.8 Zec.12.9 | zechariah-h2148v jerusalem david | Why include the tents of Judah in the account of deliverance?
The stated purpose is to prevent boasting by Jerusalem and David’s house. If the tents also receive deliverance, a claim that every beneficiary belongs exclusively to the city fails on a beneficiary outside it. -/
theorem tents {House : Type} (city saved : House → Prop) (tent : House)
    (outside : ¬ city tent) (help : saved tent) :
    ¬ ∀ h, saved h → city h :=
  fun only => outside (only tent help)

/-! Zec.12.10 Zec.12.11 Zec.12.12 Zec.12.13 Zec.12.14 | zechariah-h2148v jerusalem david | Does mourning in separate families mean the lament is confined to one family?
The text names several houses and adds the rest. Two distinct families taking part already rule out a unique mourning family, even if each gathers separately. -/
theorem families {House : Type} (mourns : House → Prop) (a b : House)
    (two : a ≠ b) (first : mourns a) (second : mourns b) :
    ¬ ∃ h, ∀ x, mourns x → x = h := by
  rintro ⟨h,only⟩
  exact two ((only a first).trans (only b second).symm)

/-! Zec.13.1 Zec.13.2 Zec.13.3 | zechariah-h2148v jerusalem david | Does opening a fountain for cleansing remove the warning about falsehood?
The fountain is promised to the household and city. A warning against speaking falsely follows. If the warning applies to every false claim, being within reach of the fountain supplies no exception. -/
theorem fountain {Person : Type} (access falsely warned : Person → Prop)
    (rule : ∀ p, falsely p → warned p) :
    ∀ p, access p ∧ falsely p → warned p :=
  fun p h => rule p h.2

/-! Zec.13.4 Zec.13.5 Zec.13.6 | zechariah-h2148v | Does denying a prophetic role by itself settle a question about the wounds?
The exchange includes a denial and a separate explanation. If two speakers can make the same denial while giving different accounts of their wounds, the denial alone does not identify the account. -/
theorem denial {Speaker Reason : Type} (denies : Speaker → Prop) (account : Speaker → Reason)
    (a b : Speaker) (one : denies a) (two : denies b) (different : account a ≠ account b) :
    ¬ ∃ r, ∀ p, denies p → account p = r := by
  rintro ⟨r,all⟩
  exact different ((all a one).trans (all b two).symm)

/-! Zec.13.7 Zec.13.8 Zec.13.9 | zechariah-h2148v | How does the third that remains relate to the two parts lost?
The scattered flock is followed by an image of three parts and the refining of the remaining third. Model equal whole shares. The loss must be twice the remainder and together they exhaust the original number. -/
theorem third (total lost kept : Nat) (parts : total = 3 * kept)
    (account : lost + kept = total) : lost = 2 * kept ∧ 3 * lost = 2 * total := by
  omega

/-! Zec.14.1 Zec.14.2 | zechariah-h2148v jerusalem | Does half the city going into exile mean the whole city is emptied?
Assume a positive population and two equal groups accounting for everyone. Then at least one person stays and at least one goes. The statement gives no census figure. -/
theorem halfCity (total gone stay : Nat) (positive : 0 < total)
    (split : gone + stay = total) (equal : gone = stay) :
    0 < gone ∧ 0 < stay ∧ gone < total := by
  omega

/-! Zec.14.3 Zec.14.4 Zec.14.5 | zechariah-h2148v jerusalem | What makes the new valley a possible route of escape?
The mountain divides and the people flee by the valley. The division has to open a continuous route, and the people must have access to it. Under both premises an accessible route exists. -/
theorem valley {Way : Type} (openWay accessible : Way → Prop) (v : Way)
    (divided : openWay v) (access : accessible v) :
    ∃ w, openWay w ∧ accessible w :=
  ⟨v,divided,access⟩

/-! Zec.14.6 Zec.14.7 | zechariah-h2148v | What does light at evening imply about the usual classification?
The day is described in exceptional terms. If an evening is light, then a rule placing every evening in darkness has an exception. -/
theorem evening {Time : Type} (late light : Time → Prop) (t : Time)
    (dusk : late t) (bright : light t) : ¬ ∀ x, late x → ¬ light x :=
  fun rule => rule t dusk bright

/-! Zec.14.8 | zechariah-h2148v jerusalem | Do equal shares toward the two seas force the same flow in summer and winter?
Apply the equal-division theorem once per season. Seasonal totals match exactly when the eastern shares match. The verse supplies no fixed volume. A seasonal difference is compatible with a perfect split in both seasons. -/
theorem seasons (se sw we ww summer winter : Nat)
    (s : se + sw = summer ∧ se = sw) (w : we + ww = winter ∧ we = ww) :
    summer = winter ↔ se = we := by
  have a := (Bible.PropheticWaters.halves se sw summer).mp s
  have b := (Bible.PropheticWaters.halves we ww winter).mp w
  omega

/-! Zec.14.9 Zec.14.10 Zec.14.11 | zechariah-h2148v jerusalem | How can a local description and a universal claim both apply?
The text speaks of kingship over all the earth, then of particular limits and inhabitants of Jerusalem. If the city falls within that domain, the universal claim includes it without reducing the domain to the city. -/
theorem reign {Place : Type} (earth city ruled : Place → Prop)
    (part : ∀ p, city p → earth p) (all : ∀ p, earth p → ruled p) :
    ∀ p, city p → ruled p :=
  fun p h => all p (part p h)

/-! Zec.14.12 Zec.14.13 Zec.14.14 Zec.14.15 | zechariah-h2148v jerusalem | Does judgment on those who came against the city imply judgment on every nation?
The warning concerns participants. To infer the same result for all nations one must also establish participation or another ground for each. An unaffected nonparticipant blocks the broader inference. -/
theorem scope {Nation : Type} (came affected : Nation → Prop)
    (rule : ∀ n, came n → affected n) (n : Nation) (spared : ¬ affected n) :
    ¬ came n ∧ ¬ ∀ x, affected x :=
  ⟨fun h => spared (rule n h),fun all => spared (all n)⟩

/-! Zec.14.16 Zec.14.17 Zec.14.18 Zec.14.19 | zechariah-h2148v jerusalem egypt | If a family has rain, what follows under the stated warning?
For the families covered by the rain warning, absence from the festival implies no rain. Its contrapositive gives attendance from rain. The separate wording about Egypt requires care before applying this particular consequence there. -/
theorem rainWarning (go rain : Prop) (warning : ¬ go → ¬ rain) : rain → go :=
  fun wet => Classical.byContradiction fun away => warning away wet

/-! Zec.14.20 Zec.14.21 | zechariah-h2148v jerusalem | Which vessels are covered by the closing promise?
The description passes from vessels in the house to every pot in Jerusalem and Judah. A pot within either named area is covered by that statement, even if it is outside the temple. -/
theorem vessels {Pot : Type} (city judah holy : Pot → Prop)
    (all : ∀ p, city p ∨ judah p → holy p) (p : Pot) (inCity : city p) : holy p :=
  all p (.inl inCity)
end Bible.Zechariah

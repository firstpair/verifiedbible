import Bible.Catalog

namespace Bible.BaruchExile

/-! Bar.1.1 Bar.1.2 Bar.1.3 Bar.1.4 | baruch neriah maasias-baruch sedecias-baruch sedei-baruch helcias-baruch babylon chaldea jerusalem sedi-river | How many generations does the introduction name?
The book written in Babylonia dates the burning of Jerusalem and describes the reading by the river Sedi. Its opening genealogy runs from Baruch back through five fathers, including a Sedecias in the family line. -/
theorem ancestry : [Catalog.baruch,Catalog.neriah,Catalog.«maasias-baruch»,Catalog.«sedecias-baruch»,Catalog.«sedei-baruch»,Catalog.«helcias-baruch»].eraseDups.length = 6 := by
  decide

/-! Bar.1.3 Bar.1.6 Bar.1.7 Bar.1.8 Bar.1.9 | jehoiachin jehoiakim joakim-priest helcias-joakim salom-joakim jerusalem zedekiah josiah nebuchadnezzar | Which Joakim receives the collection?
The reading names the father of Jechonias. The collection goes to the priest in Jerusalem, whose father is Helcias and grandfather Salom. The return of the vessels and the deportation of Jechonias place the gift in context. -/
theorem collection (receives : Talmud.Person → Prop)
    (priest : receives Catalog.«joakim-priest») : ∃ p, receives p ∧ p ≠ Catalog.jehoiakim ∧ p ≠ Catalog.jehoiachin := by
  exact ⟨_,priest,by decide,by decide⟩

/-! Bar.1.1 Bar.1.7 Bar.1.8 | helcias-baruch helcias-joakim sedecias-baruch zedekiah sivan | Which names recur in different family settings?
Helcias appears in both lineages. Sedecias appears in the opening lineage and again as the king responsible for vessels due back in Sivan. The index keeps these roles separate without inferring an identity from spelling. -/
theorem roles : Catalog.«helcias-baruch» ≠ Catalog.«helcias-joakim» ∧ Catalog.«sedecias-baruch» ≠ Catalog.zedekiah := by
  decide

/-! Bar.1.6 Bar.1.7 Bar.1.10 | jerusalem | Can the collection exceed the contributors’ combined means?
The money sent for offerings is collected according to each person’s power. In a two-contributor model, each contribution bounded by its donor’s means yields the corresponding bound on the sum. -/
theorem means (a b x y : Nat)
    (first : a ≤ x)
    (second : b ≤ y) : a + b ≤ x + y := by
  omega

/-! Bar.1.11 Bar.1.12 Bar.1.13 Bar.1.14 | nebuchadnezzar belshazzar babylon | Does the request for prayer stop with the two rulers?
The senders ask for the lives of Nabuchodonosor and Balthasar, then ask for prayer for themselves and a public reading. Their own petition adds a third request beyond the pair of names. -/
theorem prayer (asked : String → Prop)
    (king : asked Catalog.nebuchadnezzar.slug)
    (son : asked Catalog.belshazzar.slug)
    (senders : asked "senders") : asked Catalog.nebuchadnezzar.slug ∧ asked Catalog.belshazzar.slug ∧ ∃ x, asked x ∧ x ∉ [Catalog.nebuchadnezzar.slug,Catalog.belshazzar.slug] := by
  exact ⟨king,son,_,senders,by decide⟩

/-! Bar.1.15 Bar.1.16 Bar.1.17 Bar.1.18 Bar.2.5 Bar.2.6 Bar.2.7 | judah jerusalem | How does the confession distribute justice and shame?
The opening confession includes rulers, priests, prophets and ancestors. The repetition after the account of subjection again assigns justice to the Lord and shame to the speakers. The same pair holds at both points. -/
theorem confession (justice shame : Nat → Prop)
    (first : justice 1 ∧ shame 1)
    (second : justice 2 ∧ shame 2) : ∀ n, n = 1 ∨ n = 2 → justice n ∧ shame n := by
  intro n h; rcases h with rfl|rfl <;> assumption

/-! Bar.1.19 Bar.1.20 Bar.1.21 Bar.1.22 Bar.2.1 Bar.2.2 Bar.2.3 Bar.2.4 | egypt moses israel | Which warning is read as fulfilled?
The recollection reaches back to the departure from Egypt. Persistent refusal to listen is followed by the disasters foretold through Moses, including hunger within families and subjection to neighbouring kings. Under the warning both consequences follow together. -/
theorem warning (refusal hunger subjection : Prop)
    (word : refusal → hunger ∧ subjection)
    (conduct : refusal) : ¬(¬hunger ∨ ¬subjection) := by
  exact fun h => h.elim (fun n => n (word conduct).1) (fun n => n (word conduct).2)

/-! Bar.2.8 Bar.2.9 Bar.2.10 Bar.2.11 Bar.2.12 Bar.2.13 Bar.2.14 Bar.2.15 Bar.2.16 | israel egypt | Does the present plea contradict the earlier failure to pray?
The speakers confess that they failed to entreat the Lord and disobeyed. After recalling Egypt and the remnant they now ask to be heard. The two reports concern different moments. -/
theorem plea (pray : Nat → Prop) (thenDay today : Nat)
    (before : ¬pray thenDay)
    (now : pray today) : thenDay ≠ today := by
  intro h; subst today; exact before now

/-! Bar.2.17 Bar.2.18 Bar.2.19 Bar.2.20 |  | Can a sorrowful soul still give glory?
The prayer distinguishes a living soul bowed down by hunger from the dead who give no glory. The plea also disclaims reliance on ancestral merit. Giving glory excludes membership in the first verse’s class of the dead. -/
theorem glory (dead praise : Nat → Prop)
    (silence : ∀ p, dead p → ¬praise p)
    (soul : ∃ p, praise p) : ∃ p, praise p ∧ ¬dead p := by
  obtain ⟨p,h⟩ := soul; exact ⟨p,h,fun d => silence p d h⟩

/-! Bar.2.21 Bar.2.22 Bar.2.23 Bar.2.24 Bar.2.25 Bar.2.26 | babylon judah jerusalem | How do the two branches of the warning determine residence?
Service to the king of Babylon carries a promise of remaining. Refusal leads to departure and silent cities. The confession of disobedience and the description of desolation apply the second branch. -/
theorem remain (serve stay : Prop)
    (promise : serve → stay)
    (threat : ¬serve → ¬stay) : stay ↔ serve := by
  exact ⟨fun h => Classical.byContradiction fun n => threat n h,promise⟩

/-! Bar.2.27 Bar.2.28 Bar.2.29 Bar.2.30 Bar.2.31 Bar.2.32 Bar.2.33 | moses | Does a refusal before exile rule out hearing in exile?
The word through Moses foresees a reduced population among the nations. The same people later receive ears to hear and remember their ancestors’ deeds. The change defeats a rule extending the earlier refusal indefinitely. -/
theorem ears (hear : Nat → Prop)
    (before : ¬hear 0)
    (after : hear 1) : ¬(¬hear 0 → ∀ n, ¬hear n) := by
  exact fun h => h before 1 after

/-! Bar.2.34 Bar.2.35 | abraham isaac israel | How many names accompany the oath behind the return?
The oath names Abraham, Isaac and Jacob. The final covenant promises permanence for the returned people. The directory uses Israel for Jacob, so counting the later form again would add no fourth patriarch. -/
theorem oath : [Catalog.abraham,Catalog.isaac,Catalog.israel,Catalog.israel].eraseDups.length = 3 := by
  decide

/-! Bar.3.1 Bar.3.2 Bar.3.3 Bar.3.4 Bar.3.5 Bar.3.6 Bar.3.7 Bar.3.8 | israel | Is remembering the name possible while captivity continues?
The petition for mercy recalls the fathers’ sins and speaks of praise in captivity. Remembering the name thus cannot by itself show that exile has ended. -/
theorem exile (remember captive : Prop)
    (name : remember)
    (still : captive) : ¬(remember → ¬captive) := by
  exact fun h => h name still

/-! Bar.3.9 Bar.3.10 Bar.3.11 Bar.3.12 Bar.3.13 Bar.3.14 Bar.3.15 | israel | What inference does the question about exile invite?
Israel is asked why it has grown old abroad. The answer speaks of abandoning the fountain of wisdom and says that walking in the way would have brought peace. Absence of peace under that condition rules out walking in it. -/
theorem peace (walk peace : Prop)
    (way : walk → peace)
    (unrest : ¬peace) : ¬walk := by
  exact fun h => unrest (way h)

/-! Bar.3.16 Bar.3.17 Bar.3.18 Bar.3.19 Bar.3.20 Bar.3.21 Bar.3.22 Bar.3.23 | canaan teman-h8487h hagar merrha-place | Does an active search establish possession of wisdom?
Princes and hoarders pass away, young successors miss the path and the search extends to Chanaan and Theman. The merchants of Merrha are among seekers who fail to find the way. -/
theorem merchants (seek know : Catalog.Entry → Prop)
    (trade : seek Catalog.«merrha-place»)
    (lost : ¬know Catalog.«merrha-place») : ¬(∀ p, seek p → know p) := by
  exact fun h => lost (h _ trade)

/-! Bar.3.24 Bar.3.25 Bar.3.26 Bar.3.27 Bar.3.28 | israel | Does renown among the giants guarantee wisdom?
The scale of God’s house introduces the mighty giants. They lacked wisdom and perished. Even one such figure excludes a general implication from might to wisdom. -/
theorem giants (mighty wise : Nat → Prop)
    (giant : ∃ p, mighty p ∧ ¬wise p) : ¬(∀ p, mighty p → wise p) := by
  obtain ⟨p,m,n⟩ := giant; exact fun h => n (h p m)

/-! Bar.3.29 Bar.3.30 Bar.3.31 Bar.3.32 Bar.3.33 Bar.3.36 Bar.3.37 Bar.3.38 | israel | Does finding wisdom require a human voyage across the sea?
The questions about ascending and crossing the sea precede the description of the one who sends the light. The gift to Jacob supplies a route to knowledge even when neither human expedition succeeds. -/
theorem voyage (ascend cross gift know : Prop)
    (sky : ¬ascend)
    (sea : ¬cross)
    (given : gift)
    (learn : gift → know) : know ∧ ¬(ascend ∨ cross) := by
  exact ⟨learn given,fun h => h.elim sky sea⟩

/-! Bar.4.1 Bar.4.2 Bar.4.3 Bar.4.4 | israel | Can the same person keep and forsake the law in the stated contrast?
The book associates keeping with life and forsaking with death before calling Jacob to return. Taking the two outcomes as incompatible excludes simultaneous fulfilment of both conditions. -/
theorem law (keep forsake live : Prop)
    (life : keep → live)
    (death : forsake → ¬live) : ¬(keep ∧ forsake) := by
  exact fun h => death h.2 (life h.1)

/-! Bar.4.5 Bar.4.6 Bar.4.7 Bar.4.8 Bar.4.9 | israel jerusalem | Does being sold entail destruction?
The word of comfort distinguishes the reason for being handed over from an intention to destroy. The account of forgetting the one who nourished them and grieving Jerusalem supplies the charge. -/
theorem sold (sold destruction : Prop)
    (exile : sold)
    (comfort : ¬destruction) : ¬(sold → destruction) := by
  exact fun h => comfort (h exile)

/-! Bar.4.10 Bar.4.11 Bar.4.12 Bar.4.13 Bar.4.14 Bar.4.15 Bar.4.16 Bar.4.23 Bar.4.24 | jerusalem | What will the same neighbours witness twice?
Jerusalem calls neighbours to consider the captivity, describing children sent away in mourning and a nation sparing neither age nor youth. The later promise makes those witnesses observers of deliverance too. -/
theorem neighbours (saw willSee : Nat → Prop)
    (report : ∃ n, saw n)
    (promise : ∀ n, saw n → willSee n) : ∃ n, saw n ∧ willSee n := by
  obtain ⟨n,h⟩ := report; exact ⟨n,h,promise n h⟩

/-! Bar.4.17 Bar.4.18 Bar.4.19 Bar.4.20 Bar.4.21 Bar.4.22 Bar.4.25 Bar.4.26 Bar.4.27 Bar.4.28 Bar.4.29 | jerusalem | How much greater is the search after returning?
The mother describes her inability to help, puts on mourning and urges patience on rough paths. The appeal to seek ten times as much implies a strict increase for a positive starting measure. -/
theorem tenfold (before after : Nat)
    (effort : 0 < before)
    (returning : after = 10 * before) : before < after ∧ after - before = 9 * before := by
  omega

/-! Bar.4.30 Bar.4.31 Bar.4.32 Bar.4.33 Bar.4.34 Bar.4.35 | jerusalem | What reverses for the city that rejoiced over Jerusalem?
Comfort for Jerusalem accompanies the warning to the hostile city. Its joy at another’s fall is followed by the loss of its own rejoicing. Past joy gives no guarantee of permanent joy. -/
theorem rejoicing (joy : Nat → Prop)
    (ruin : joy 0)
    (fire : ¬joy 1) : ¬(∀ n, joy n → joy (n+1)) := by
  exact fun h => fire (h 0 ruin)

/-! Bar.4.36 Bar.4.37 Bar.5.1 Bar.5.2 Bar.5.3 Bar.5.4 Bar.5.5 Bar.5.6 | jerusalem | Which direction does Jerusalem face before and after the change of garments?
The call to look east frames the change from mourning to honour and the new name. Both calls point east even though the children gather from sunrise to sunset. -/
theorem east (look : Nat → String)
    (first : look 4 = "east")
    (second : look 5 = "east") : look 4 = look 5 := by
  exact first.trans second.symm

/-! Bar.5.7 Bar.5.8 Bar.5.9 | israel | What happens to the difference in elevation on the homeward road?
Mountains come down and valleys rise to a common level. The trees give shade as Israel returns. The descent and ascent together span the original difference in height. -/
theorem level (valley road peak : Int)
    (low : valley ≤ road)
    (high : road ≤ peak) : 0 ≤ peak-road ∧ 0 ≤ road-valley ∧ peak-valley = (peak-road) + (road-valley) := by
  omega

/-! Bar.6.1 Bar.6.2 Bar.6.3 Bar.6.4 Bar.6.5 Bar.6.6 | babylon nebuchadnezzar | Does the multitude around the images determine whom the captives should worship?
The captives face seven generations in Babylon and a procession with crowds before and behind. The instruction to reserve worship for the Lord rules out following the crowd into worship of any other object. -/
theorem procession (worship : Nat → Prop) (lord image : Nat)
    (only : ∀ p, worship p → p = lord)
    (different : image ≠ lord) : ¬worship image := by
  exact fun h => different (only _ h)

/-! Bar.6.7 Bar.6.8 Bar.6.9 Bar.6.10 Bar.6.11 Bar.6.12 Bar.6.23 Bar.6.24 |  | Does precious material guarantee a living speaker?
The polished tongue cannot speak. Crowns and clothing can be taken away and gold needs cleaning. The high price of a breathless object supplies a counterexample to inferring life from cost. -/
theorem gold (cost : Nat → Nat)
    (breath : Nat → Prop)
    (image : Nat)
    (price : 0 < cost image)
    (lifeless : ¬breath image) : ¬(∀ x, 0 < cost x → breath x) := by
  exact fun h => lifeless (h image price)

/-! Bar.6.13 Bar.6.14 Bar.6.15 Bar.6.54 Bar.6.55 Bar.6.56 Bar.6.57 |  | What does possession of a weapon fail to prove?
Sceptre, sword and axe suggest power. The later examples of fire, war and theft test the ability to defend oneself. A bearer unable to resist robbery defeats a general rule from armament to safety. -/
theorem weapon (armed fireproof secure : Prop)
    (sword : armed)
    (robbers : ¬secure) : ¬(armed → fireproof ∧ secure) := by
  exact fun h => robbers (h sword).2

/-! Bar.6.16 Bar.6.17 Bar.6.18 Bar.6.19 Bar.6.20 Bar.6.21 Bar.6.22 |  | Why do the lamps fail as evidence of sight?
Dust, guards, candles, smoke and birds surround the images. Lighting many lamps before eyes that cannot see gives a positive count of lamps alongside absence of sight. -/
theorem lamps (count : Nat)
    (see : Prop)
    (many : 1 < count)
    (blind : ¬see) : ¬(0 < count → see) := by
  intro h; exact blind (h (by omega))

/-! Bar.6.25 Bar.6.26 |  | Can a change of position prove independent movement?
Carriers move the images on their shoulders. A fallen image requires another to set it upright. Movement under assistance supplies no inference to unaided movement. -/
theorem carried (moved independent : Prop)
    (carriers : moved)
    (fall : ¬independent) : ¬(moved → independent) := by
  exact fun h => fall (h carriers)

/-! Bar.6.27 Bar.6.28 Bar.6.29 Bar.6.30 Bar.6.31 Bar.6.32 Bar.6.33 Bar.6.34 |  | Can an image enforce a vow when its own gifts are diverted?
The passage describes the handling of offerings and garments by priests before denying the images power to repay good or evil or demand an unfulfilled vow. Both proposed remedies fail. -/
theorem vow (reward punish demand : Prop)
    (good : ¬reward)
    (evil : ¬punish)
    (vow : ¬demand) : ¬((reward ∨ punish) ∨ demand) := by
  exact fun h => h.elim (fun r => r.elim good evil) vow

/-! Bar.6.35 Bar.6.36 Bar.6.37 Bar.6.38 Bar.6.39 Bar.6.40 Bar.6.41 | bel chaldea | Does bringing a person unable to speak to Bel supply a speaker?
The list of missing powers includes rescuing, restoring sight and helping vulnerable people. The example of an appeal to Bel turns on the inability of the image itself to speak. A rule requiring that capacity would exclude it as a giver of speech. -/
theorem speech (speaks grants : String → Prop)
    (silent : ¬speaks Catalog.bel.slug)
    (need : ∀ p, grants p → speaks p) : ¬grants Catalog.bel.slug := by
  exact fun h => silent (need _ h)

/-! Bar.6.42 Bar.6.43 Bar.6.44 Bar.6.45 Bar.6.46 Bar.6.47 Bar.6.48 Bar.6.49 |  | Who must arrange shelter in wartime?
The account of practices around the images gives way to their dependence on craftsmen. When war comes the priests must find a hiding place. Dependence on rescue conflicts with the proposed test of self-deliverance. -/
theorem shelter (god saves : Nat → Prop)
    (test : ∀ p, god p → saves p)
    (helpless : ∃ p, ¬saves p) : ∃ p, ¬god p := by
  obtain ⟨p,h⟩ := helpless; exact ⟨p,fun g => h (test p g)⟩

/-! Bar.6.50 Bar.6.51 Bar.6.52 Bar.6.53 Bar.6.59 Bar.6.60 Bar.6.61 Bar.6.62 Bar.6.63 Bar.6.64 |  | Can the images give rain as the clouds obey a command?
The images cannot install a king, give rain or settle a case. The comparison turns to the obedience of sun, lightning, clouds and fire. If commanding rain entails being able to give it, the images fail that test. -/
theorem rain (command give : Prop)
    (requiresRain : command → give)
    (unable : ¬give) : ¬command := by
  exact fun h => unable (requiresRain h)

/-! Bar.6.58 Bar.6.65 Bar.6.66 Bar.6.67 Bar.6.68 |  | Which useful things outrank the images in the comparisons?
A king, household vessel and door each serve a purpose. After the denial of blessing and heavenly signs, even an animal able to take cover is preferred. The four comparisons have distinct subjects. -/
theorem useful : ["king","vessel","door","beast"].eraseDups.length = 4 := by
  decide

/-! Bar.6.69 Bar.6.70 Bar.6.71 Bar.6.72 |  | How does the conclusion contrast the just person with a decaying image?
The scarecrow and thorn comparisons precede moth-eaten garments and the reproach of the consumed images. The final sentence places the just person without idols far from that reproach. The two descriptions cannot apply to one subject under that contrast. -/
theorem reproach (shame : Nat → Prop) (image just : Nat)
    (decay : shame image)
    (free : ¬shame just) : image ≠ just := by
  intro h; subst image; exact free decay

end Bible.BaruchExile

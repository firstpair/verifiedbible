import Bible.Catalog

namespace Bible.WisdomAndMemory

/-! Wis.7.1 Wis.7.2 Wis.7.3 Wis.7.4 Wis.7.5 Wis.7.6 |  | What exception does the king’s account of his infancy exclude?
The speaker recalls gestation, first breath, crying and swaddling. He then extends the claim about a common beginning to every king and a common end to everyone. Royal rank cannot furnish an exception to either rule. -/
theorem commonEntrance (king human commonBirth mortal : Nat → Prop)
    (men : ∀ x, king x → human x)
    (entrance : ∀ x, king x → commonBirth x)
    (exitRule : ∀ x, human x → mortal x) : ¬ ∃ x, king x ∧ (¬ commonBirth x ∨ ¬ mortal x) := by
  rintro ⟨x,k,h⟩
  exact h.elim (fun b => b (entrance x k)) (fun m => m (exitRule x (men x k)))

/-! Wis.7.7 Wis.7.8 Wis.7.9 Wis.7.10 Wis.7.11 Wis.7.12 Wis.7.13 Wis.7.14 |  | How can the speaker choose wisdom above wealth before knowing that wisdom brings wealth?
The king places the prayer and the choice first. The goods arrive with wisdom and he recognises their source later. A preference made before recognition cannot require that recognition as prior information. -/
theorem orderOfDiscovery (choice receipt discovery : Nat)
    (ordering : choice ≤ receipt)
    (delay : receipt < discovery) : choice < discovery ∧ ¬ (discovery ≤ choice) := by
  omega

/-! Wis.7.13 Wis.7.14 Wis.7.15 Wis.7.16 Wis.6.24 Wis.6.25 Wis.6.26 |  | What makes sharing knowledge consistent with retaining it?
The speaker receives understanding and communicates it freely. The previous address treats many wise people as a benefit. A teacher can give the same lesson to a second person while both retain it, increasing the number of possessors by one. -/
theorem noEnvy :
    ∃ before after : Bool → Prop, before true ∧ ¬ before false ∧ after false ∧ (∀ x, before x → after x) ∧ before ≠ after := by
  refine ⟨fun x => x = true,fun _ => True,rfl,by decide,trivial,fun _ _ => trivial,?_⟩
  intro h
  have e := congrFun h false
  exact Bool.false_ne_true (e.mpr trivial)

/-! Wis.7.17 Wis.7.18 Wis.7.19 Wis.7.20 Wis.7.21 |  | Which two examples defeat a restriction of the gift to the observable sky?
The list includes cycles of time and positions of stars, then moves to creatures, winds, human reasoning, plants and roots. Human thought and the powers of roots both lie outside an inventory restricted to stars. -/
theorem scopeOfKnowledge (taught celestial : String → Prop)
    (mind : taught "reasoning" ∧ ¬ celestial "reasoning")
    (plant : taught "roots" ∧ ¬ celestial "roots") :
    ∃ x y, x ≠ y ∧ taught x ∧ taught y ∧ ¬ celestial x ∧ ¬ celestial y := by
  exact ⟨"reasoning","roots",by decide,mind.1,plant.1,mind.2,plant.2⟩

/-! Wis.7.22 Wis.7.23 Wis.7.24 Wis.7.25 Wis.7.26 Wis.7.27 Wis.8.1 |  | How can wisdom remain one while renewing many things?
The description calls the spirit one and manifold. One enduring agent can act on distinct recipients. A function assigning the same source to both recipients witnesses common agency without identifying those renewed. -/
theorem oneAndMany : ∃ source : Bool → Nat, (∀ x y, source x = source y) ∧ ∃ a b, a ≠ b ∧ source a = source b := by
  exact ⟨fun _ => 0,fun _ _ => rfl,true,false,by decide,rfl⟩

/-! Wis.7.24 Wis.7.25 Wis.7.26 Wis.7.27 Wis.7.28 Wis.7.29 Wis.7.30 |  | What distinguishes wisdom from the light whose brightness she reflects?
The unspotted mirror and the brightness of light convey purity. Night follows ordinary light, while evil is said never to overcome wisdom. Modelling each as resistance to interruption, one instance of darkness suffices to distinguish the two. -/
theorem lightAndNight (daylight wisdom : Nat → Prop)
    (night : ∃ t, ¬ daylight t)
    (enduring : ∀ t, wisdom t) : daylight ≠ wisdom := by
  obtain ⟨t,n⟩ := night
  exact fun e => n (e.symm ▸ enduring t)

/-! Wis.7.27 Wis.7.28 Wis.8.2 Wis.8.3 Wis.8.4 |  | Which direction of implication does the word “none but” support?
Wisdom enters holy souls and makes friends of God. The next line requires dwelling with wisdom of anyone loved by God. If friendship implies that love, a friend cannot lack this dwelling. The argument needs no converse of the restriction. -/
theorem dwelling (holy friend loved dwells : Prop)
    (renewal : holy → friend)
    (bond : friend → loved)
    (only : loved → dwells) : ¬ dwells → ¬ friend ∧ ¬ holy := by
  grind

/-! Wis.8.4 Wis.8.5 Wis.8.6 Wis.8.7 Wis.8.8 Wis.8.9 |  | How does the argument give a lover of justice more than one reason for seeking wisdom?
After considering wealth and skill, the author names temperance, prudence, justice and fortitude together. Even removing the virtue that prompted the question leaves three other teachings in the stated order. -/
theorem fourVirtues :
    (["temperance","prudence","justice","fortitude"].erase "justice") = ["temperance","prudence","fortitude"] := by
  decide

/-! Wis.8.8 Wis.8.9 Wis.8.10 Wis.8.11 Wis.8.12 |  | Why need youth disqualify no one from being heard among elders?
The speaker expects wisdom to give skill in judgment. Princes and elders are pictured waiting during his silence and attending to his words. One young person receiving both forms of attention defeats an age-only rule. -/
theorem hearingTheYoung (young wise swift heard awaited : Nat → Prop)
    (seeker : ∃ x, young x ∧ wise x)
    (judgment : ∀ x, wise x → swift x)
    (response : ∀ x, swift x → heard x ∧ awaited x) :
    ¬ ∀ x, heard x ∧ awaited x → ¬ young x := by
  obtain ⟨x,y,w⟩ := seeker
  exact fun h => h x (response x (judgment x w)) y

/-! Wis.8.9 Wis.8.13 Wis.8.14 Wis.8.15 Wis.8.16 Wis.8.17 Wis.8.18 |  | Why does the king wish to bring wisdom home even after public success?
Enduring memory, government and military courage are public benefits. Relief in grief and joy at home are promised in private. A wish to receive both classes of gifts can therefore be met by one companion. -/
theorem publicAndPrivate (companion orders comforts remembered glad : Prop)
    (people : companion → orders)
    (memory : companion → remembered)
    (grief : companion → comforts)
    (home : companion → glad) : companion → (orders ∧ remembered) ∧ (comforts ∧ glad) := by
  grind

/-! Wis.8.19 Wis.8.20 Wis.8.21 Wis.9.1 Wis.9.2 Wis.9.3 Wis.9.4 Wis.9.5 Wis.9.6 |  | Why does the speaker still ask for wisdom after describing his natural gifts?
He recalls a good beginning but treats self-command as a gift. The prayer goes further and allows even human excellence to count for nothing without wisdom. An excellent person who counts for something must therefore have wisdom on the prayer’s terms. -/
theorem needForGift (excellent wisdom counts continent gift : Prop)
    (condition : excellent → ¬ wisdom → ¬ counts)
    (source : continent → gift) : excellent ∧ counts ∧ continent → wisdom ∧ gift := by
  grind

/-! Wis.9.1 Wis.9.2 Wis.9.3 Wis.9.4 Wis.9.7 Wis.9.8 Wis.9.9 Wis.9.10 Wis.9.11 Wis.9.12 |  | How is the prayer for a companion related to the two royal commissions?
The king must judge and build. Wisdom knows the original works and the right commandments. The prayer asks for her presence in both tasks so that the work will be acceptable and the government just. The promises apply jointly if she is sent and guides him. -/
theorem buildingAndRuling (sent guides acceptable justRule worthy : Prop)
    (presence : sent → guides)
    (temple : guides → acceptable)
    (people : guides → justRule)
    (throne : acceptable → justRule → worthy) : sent → worthy ∧ (acceptable ∧ justRule) := by
  grind

/-! Wis.9.13 Wis.9.14 Wis.9.15 Wis.9.16 Wis.9.17 Wis.9.18 Wis.9.19 |  | What makes the move from earthly to heavenly inquiry depend on a gift?
The burdened mind struggles even with visible matters. The prayer then says that knowledge of the divine counsel requires wisdom and the Spirit from above. If either is absent, the necessary condition fails even for a successful observer of earthly things. -/
theorem harderInquiry (earthly counsel wisdom spirit : Prop)
    (requirement : counsel → wisdom ∧ spirit) : earthly ∧ (¬ wisdom ∨ ¬ spirit) → ¬ counsel := by
  grind

/-! Wis.9.5 Wis.9.6 Wis.9.7 Wis.9.8 Wis.9.12 1Ki.3.5 1Ki.3.6 1Ki.3.7 1Ki.3.8 1Ki.3.9 1Ki.5.5 | solomon david | Which king’s story supplies the setting of the prayer?
The speaker calls himself an inexperienced judge chosen in his father’s place and charged with a temple. In Kings, Solomon asks for judgment after succeeding David and recalls the commission to build. These shared features support the directory’s literary identification without deciding who composed the book. -/
theorem royalVoice (succeeds : Talmud.Person → Talmud.Person → Prop)
    (asksToJudge buildsTemple : Talmud.Person → Prop)
    (succession : succeeds Catalog.solomon Catalog.david)
    (request : asksToJudge Catalog.solomon)
    (work : buildsTemple Catalog.solomon) :
    ∃ king, succeeds king Catalog.david ∧ asksToJudge king ∧ buildsTemple king ∧ king ≠ Catalog.david := by
  exact ⟨_,succession,request,work,by decide⟩

/-! Wis.10.1 Wis.10.2 Wis.10.3 Wis.10.4 Gen.1.26 Gen.2.7 Gen.4.8 Gen.7.7 | adam cain abel noah | How many different roles occur before the story of the nations?
The first formed human, the angry brother, the victim and the just man saved on wood correspond in Genesis to Adam, Cain, Abel and Noe. The first and last receive help in different ways. Neither can be substituted for the killer or his victim in this reading. -/
theorem firstFamily (formed preserved : Talmud.Person → Prop)
    (killed : Talmud.Person → Talmud.Person → Prop)
    (first : formed Catalog.adam)
    (guard : preserved Catalog.adam)
    (brothers : killed Catalog.cain Catalog.abel)
    (ark : preserved Catalog.noah) :
    ∃ a b c d, formed a ∧ preserved a ∧ killed b c ∧ preserved d ∧ [a,b,c,d].Nodup := by
  exact ⟨_,_,_,_,first,guard,brothers,ark,by decide⟩

/-! Wis.10.5 Gen.22.9 Gen.22.10 Gen.22.11 Gen.22.12 | abraham isaac | Which two people does the reference to compassion for a son connect?
The account praises steadfastness. The Genesis scene names Abraham and Isaac and ends with a command to spare the boy. On that identification the father’s ordeal and the son’s survival belong to one episode. -/
theorem theSon (father : Talmud.Person → Talmud.Person → Prop)
    (tested spared : Talmud.Person → Prop)
    (kin : father Catalog.abraham Catalog.isaac)
    (trial : tested Catalog.abraham)
    (interruption : spared Catalog.isaac) : ∃ a b, a ≠ b ∧ father a b ∧ tested a ∧ spared b := by
  exact ⟨Catalog.abraham,Catalog.isaac,by decide,kin,trial,interruption⟩

/-! Wis.10.6 Wis.10.7 Wis.10.8 Wis.10.9 Gen.19.15 Gen.19.16 Gen.19.17 Gen.19.24 Gen.19.25 Gen.19.26 | lot a-wife-of-lot | Can the memorial of salt stand for the person who escaped the fire?
The departure from Pentapolis and the standing pillar are adjacent in the summary. Genesis distinguishes Lot, brought out before the fire, from his wife who looks back. The two outcomes belong to different members of the same household. -/
theorem salt (household : Talmud.Person → Talmud.Person → Prop)
    (escaped pillar : Talmud.Person → Prop)
    (pair : household Catalog.lot Catalog.«a-wife-of-lot»)
    (flight : escaped Catalog.lot)
    (memorial : pillar Catalog.«a-wife-of-lot») :
    ∃ a b, household a b ∧ escaped a ∧ pillar b ∧ a ≠ b := by
  exact ⟨_,_,pair,flight,memorial,by decide⟩

/-! Wis.10.10 Wis.10.11 Wis.10.12 Gen.27.41 Gen.27.42 Gen.27.43 Gen.28.12 Gen.31.7 Gen.32.24 Gen.32.25 Gen.32.26 Gen.32.27 Gen.32.28 | israel esau laban | How does the description connect flight, disputed wages and a night of wrestling?
Genesis gives Jacob as the traveller who escapes Esau’s anger, serves Laban and struggles until daybreak. The catalogue uses Israel for this Jacob. The three experiences share one traveller even though the brother and employer are different people. -/
theorem journeyHome (flees serves : Talmud.Person → Talmud.Person → Prop)
    (wrestles : Talmud.Person → Prop)
    (flight : flees Catalog.israel Catalog.esau)
    (work : serves Catalog.israel Catalog.laban)
    (conflict : wrestles Catalog.israel) :
    ∃ x y z, flees x y ∧ serves x z ∧ wrestles x ∧ y ≠ z := by
  exact ⟨_,_,_,flight,work,conflict,by decide⟩

/-! Wis.10.13 Wis.10.14 Gen.37.23 Gen.37.24 Gen.37.28 Gen.39.20 Gen.39.21 Gen.41.40 Gen.41.41 Gen.41.42 | joseph | How can one person be both sold and placed over the land?
Wisdom compresses the pit, imprisonment and authority into two verses. Genesis follows Joseph across all three. The order makes his authority a reversal of his earlier position and allows one continuous account of help. -/
theorem pitAndSceptre (stage : Talmud.Person → Nat → Prop)
    (pit prison power : Nat)
    (events : stage Catalog.joseph pit ∧ stage Catalog.joseph prison ∧ stage Catalog.joseph power)
    (early : pit < prison)
    (later : prison < power) : ∃ p, stage p pit ∧ stage p power ∧ pit + 2 ≤ power := by
  exact ⟨_,events.1,events.2.2,by omega⟩

/-! Wis.10.15 Wis.10.16 Wis.10.17 Wis.10.18 Wis.10.19 Wis.10.20 Wis.10.21 Exo.3.9 Exo.3.10 Exo.13.21 Exo.14.21 Exo.14.22 Exo.14.27 Exo.14.28 Exo.15.1 | moses red-sea | How does the servant’s confrontation with kings lead to the song at the sea?
Exodus places Moses at the departure from Egypt and among the singers after the crossing. Wisdom names the Red Sea and contrasts the people’s passage with the enemy’s drowning. The same servant and the same water link the commission, passage and song. -/
theorem servantAndSea (leadsThrough : Talmud.Person → Catalog.Entry → Prop)
    (commissioned sings : Talmud.Person → Prop)
    (enemyLost : Catalog.Entry → Prop)
    (call : commissioned Catalog.moses)
    (crossing : leadsThrough Catalog.moses Catalog.«red-sea»)
    (returnWater : enemyLost Catalog.«red-sea»)
    (canticle : sings Catalog.moses) :
    ∃ p sea, commissioned p ∧ leadsThrough p sea ∧ enemyLost sea ∧ sings p := by
  exact ⟨_,_,call,crossing,returnWater,canticle⟩

/-! Wis.11.1 Wis.11.2 Wis.11.3 Wis.11.4 Wis.11.5 Wis.11.6 Wis.11.7 Wis.11.8 Wis.11.9 Exo.17.5 Exo.17.6 | moses israel | Does crossing the sea imply that the travellers already have water to drink?
The company pitches its tents in the wilderness and asks for water. The prophet is associated with the rock at Horeb, and the beneficiaries are named as the children of Israel. The drink given there meets a need after the crossing. A company that has already crossed can still be thirsty. -/
theorem thirstInTheDesert (crossed thirsty calls : Prop)
    (strikes houseDrinks : Talmud.Person → Prop)
    (journey : crossed ∧ thirsty)
    (appeal : thirsty → calls)
    (rock : strikes Catalog.moses)
    (supply : calls → strikes Catalog.moses → houseDrinks Catalog.israel) :
    houseDrinks Catalog.israel ∧ ¬ (crossed → ¬ thirsty) := by
  grind

/-! Wis.11.5 Wis.11.6 Wis.11.7 Wis.11.8 Wis.11.9 Wis.11.10 Wis.11.11 Wis.11.12 Wis.11.13 Wis.11.14 Wis.11.15 |  | Why can someone absent from the second event suffer its effects?
The first group remembers the loss of drink and later hears of the other group’s refreshment. The report and memory supply two sources of grief. The change from scorn to admiration for Moses also depends on learning the outcome. Presence at the rock is unnecessary for that reasoning. -/
theorem heardFromAfar (present remembers hears grieves admires : Prop)
    (absent : ¬ present)
    (memory : remembers)
    (report : hears)
    (doubleLoss : remembers → hears → grieves)
    (reversal : hears → admires) : grieves ∧ admires ∧ ¬ (grieves → present) := by
  grind

/-! Wis.11.16 Wis.11.17 Wis.11.18 Wis.11.19 Wis.11.20 Wis.11.21 Wis.12.23 Wis.12.24 Wis.12.25 Wis.12.26 Wis.12.27 |  | How is the instrument of punishment tied to the earlier error?
Creatures treated as gods become instruments of punishment. The later account adds that suffering by those very creatures led to recognition of the God once denied. One creature occupying both roles is enough to refute the claim that the two classes must be disjoint. -/
theorem sameInstrument (worshipped harms : Nat → Prop)
    (recognises : Prop)
    (correspondence : ∃ x, worshipped x ∧ harms x)
    (lesson : ∀ x, worshipped x → harms x → recognises) :
    recognises ∧ ¬ (∀ x, worshipped x → ¬ harms x) := by
  obtain ⟨x,w,h⟩ := correspondence
  exact ⟨lesson x w h,fun rule => rule x w h⟩

/-! Wis.11.18 Wis.11.19 Wis.11.20 Wis.11.21 Wis.11.22 Wis.11.23 Wis.11.24 |  | Does choosing a measured response imply inability to act at once?
The list of possible beasts culminates in the possibility of a single blast. Measure, number and weight describe the chosen response. Power and restraint coexist in the author’s account, so a limit on the action cannot establish a limit on the capacity. -/
theorem measure (possible chosen : Nat → Prop)
    (immediate measured : Nat)
    (alternatives : possible immediate ∧ possible measured)
    (decision : chosen measured ∧ ¬ chosen immediate) :
    immediate ≠ measured ∧ ¬ (∀ x, possible x → chosen x) := by
  exact ⟨fun e => decision.2 (e.symm ▸ decision.1),fun h => decision.2 (h _ alternatives.1)⟩

/-! Wis.11.24 Wis.11.25 Wis.11.26 Wis.11.27 Wis.12.1 Wis.12.2 |  | What does the continued existence of an erring creature imply in the appeal for mercy?
The text asks how anything could endure unless willed and preserved. It also connects creation with love. Taken together these premises permit correction by degrees alongside continued preservation. -/
theorem preservation (endures willed called created loved errs corrected : Nat → Prop)
    (support : ∀ x, endures x → willed x ∧ called x)
    (care : ∀ x, created x → loved x)
    (discipline : ∀ x, errs x → corrected x) :
    ∀ x, created x → endures x → errs x → loved x ∧ called x ∧ corrected x := by
  exact fun x c e f => ⟨care x c,(support x e).2,discipline x f⟩

/-! Wis.12.3 Wis.12.4 Wis.12.5 Wis.12.6 Wis.12.7 Wis.12.8 Wis.12.9 Wis.12.10 Wis.12.11 |  | What does gradual judgment provide even if a change of mind never occurs?
The account names grave offences and insists that immediate destruction was possible. The delay leaves time to turn. Whether the opportunity is used is a separate claim. A positive interval with no change is consistent with both assertions. -/
theorem timeToChange (warning judgment : Nat)
    (changed : Prop)
    (gradual : warning < judgment)
    (unchanged : ¬ changed) : 0 < judgment - warning ∧ ¬ (warning < judgment → changed) := by
  exact ⟨Nat.sub_pos_of_lt gradual,fun h => unchanged (h gradual)⟩

/-! Wis.12.11 Wis.12.12 Wis.12.13 Wis.12.14 Wis.12.15 Wis.12.16 Wis.12.17 Wis.12.18 |  | Does absence of a higher tribunal make condemnation of the undeserving consistent with the prayer?
The prayer denies any superior judge or rival king. It also states that justice excludes condemning someone who deserves no punishment. Even if there is no appeal, that second commitment still rules out wrongful condemnation. -/
theorem powerAndJustice (condemned deserves canAppeal : Nat → Prop)
    (supreme : ∀ x, ¬ canAppeal x)
    (justice : ∀ x, ¬ deserves x → ¬ condemned x) :
    ∀ x, condemned x → deserves x ∧ ¬ canAppeal x := by
  intro x c
  exact ⟨Classical.byContradiction fun n => justice x n c,supreme x⟩

/-! Wis.12.18 Wis.12.19 Wis.12.20 Wis.12.21 Wis.12.22 |  | How does patience with enemies become a ground of hope for the children?
The writer reasons from time allowed to enemies to at least as much consideration for the people of the covenant. With that comparison explicit, any positive opportunity for the former implies a positive opportunity for the latter. This is the pattern judges are asked to remember. -/
theorem measuredJudgment (enemies children : Nat)
    (delay : 0 < enemies)
    (comparison : enemies ≤ children) : 0 < children ∧ ¬ (children = 0) := by
  omega

/-! Wis.12.23 Wis.12.24 Wis.12.25 Wis.12.26 Wis.12.27 |  | Does recognising the true God at the last stage establish that the earlier warnings produced amendment?
The account distinguishes early mockery and rebuke from a later judgment by the things once worshipped. Those who failed to change earlier finally recognise the one they denied. The sequence supplies recognition alongside prior refusal. -/
theorem lateRecognition (amended severe recognised : Prop)
    (failure : ¬ amended)
    (judgment : ¬ amended → severe)
    (endState : severe → recognised) : recognised ∧ ¬ (recognised → amended) := by
  grind

end Bible.WisdomAndMemory

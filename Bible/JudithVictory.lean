import Bible.Catalog

namespace Bible.JudithVictory

/-! Jdt.9.1 Jdt.9.2 Jdt.9.3 Jdt.9.4 Jdt.9.5 Jdt.9.6 | judith-douay egyptians assyria | Which earlier rescue does the widow invoke against the Assyrian camp?
After the appeal to the God of Simeon, Judith recalls the Egyptians pursuing with chariots. The two camps play distinct roles in the comparison, one remembered and one present. -/
theorem simeon (prays : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (comparison : prays Catalog.«judith-douay» Catalog.egyptians Catalog.assyria) :
    ∃ earlier, earlier ≠ Catalog.assyria ∧ prays Catalog.«judith-douay» earlier Catalog.assyria := by
  exact ⟨Catalog.egyptians,by decide,comparison⟩

/-! Jdt.9.6 Jdt.9.7 Jdt.9.8 Jdt.9.9 Jdt.9.10 | egyptians | What does the drowning of the pursuers show about trust in numbers?
Judith recalls an armed force overwhelmed by water. The remembered event refutes a general guarantee of safety for a numerous army. Her plea for the same result in the present is a request. -/
theorem overwhelmed (trusts submerged safe : Catalog.Entry → Prop)
    (chariots : trusts Catalog.egyptians)
    (waters : submerged Catalog.egyptians)
    (loss : ∀ p, submerged p → ¬ safe p) :
    ¬ ∀ p, trusts p → safe p := by
  exact fun guarantee => loss _ waters (guarantee _ chariots)

/-! Jdt.9.11 Jdt.9.12 Jdt.9.13 Jdt.9.14 Jdt.9.15 Jdt.9.16 Jdt.9.17 Jdt.9.18 Jdt.9.19 |  | What distinguishes the two appeals to power in Judith’s prayer?
Judith describes the prayer of the meek as acceptable and the pride of armed strength as unacceptable. Under that contrast the two kinds of appeal cannot coincide. -/
theorem notMultitude (Appeal : Type)
    (meek boast : Appeal)
    (pleasing : Appeal → Prop)
    (prayer : pleasing meek)
    (pride : ¬ pleasing boast) :
    meek ≠ boast := by
  exact fun h => pride (h ▸ prayer)

/-! Jdt.10.1 Jdt.10.2 Jdt.10.3 Jdt.10.4 Jdt.10.5 Jdt.10.6 Jdt.10.7 Jdt.10.8 Jdt.10.9 Jdt.10.10 | ozias-bethulia judith-douay jerusalem | What goes through the gate with Judith and her maid?
Ozias lets the pair pass with a blessing for Jerusalem. Of the six provisions placed with the maid, wine and oil are named with their vessels, leaving four other items. -/
theorem carried (letsPass : Talmud.Person → Talmud.Person → Prop)
    (blessing : Talmud.Person → Catalog.Entry → Prop)
    (gate : letsPass Catalog.«ozias-bethulia» Catalog.«judith-douay»)
    (hope : blessing Catalog.«ozias-bethulia» Catalog.jerusalem)
    (goods : List String)
    (packing : goods = ["wine","oil","parched corn","dry figs","bread","cheese"]) :
    (∃ p, letsPass p Catalog.«judith-douay» ∧ blessing p Catalog.jerusalem) ∧ goods.Nodup ∧ (goods.drop 2).length = 4 := by
  rw [packing]
  exact ⟨⟨_,gate,hope⟩,by decide,rfl⟩

/-! Jdt.10.11 Jdt.10.12 Jdt.10.13 Jdt.10.14 Jdt.10.15 Jdt.10.16 | judith-douay holofernes assyria | Did the watch take Judith to the person she said she sought?
Judith tells the Assyrian watch that she is fleeing the Hebrews and asks to see Holofernes. The escort reaches the stated destination. This comparison requires no assumption about her actual allegiance. -/
theorem fled (requested : Talmud.Person → Talmud.Person)
    (escortedTo : Catalog.Entry → Talmud.Person → Talmud.Person)
    (claim : requested Catalog.«judith-douay» = Catalog.holofernes)
    (escort : escortedTo Catalog.assyria Catalog.«judith-douay» = Catalog.holofernes) :
    escortedTo Catalog.assyria Catalog.«judith-douay» = requested Catalog.«judith-douay» := by
  exact escort.trans claim.symm

/-! Jdt.10.17 Jdt.10.18 Jdt.10.19 Jdt.10.20 | judith-douay holofernes | Who authorises the servants to lift Judith up?
Judith bows before Holofernes. The servants’ action in raising her follows the order of the same man who saw her arrive. -/
theorem caught (bows orders : Talmud.Person → Talmud.Person → Prop)
    (lifted : Talmud.Person → Prop)
    (obeisance : bows Catalog.«judith-douay» Catalog.holofernes)
    (instruction : orders Catalog.holofernes Catalog.«judith-douay»)
    (obedience : ∀ p, orders Catalog.holofernes p → lifted p) :
    ∃ p, bows p Catalog.holofernes ∧ lifted p := by
  exact ⟨_,obeisance,obedience _ instruction⟩

/-! Jdt.11.1 Jdt.11.2 Jdt.11.3 Jdt.11.4 Jdt.11.5 Jdt.11.6 Jdt.11.7 Jdt.11.8 | nabuchodonosor-judith holofernes achior-judith judith-douay | What can be inferred from the assurance about service to the king?
Holofernes tells Judith that he has never harmed anyone willing to serve Nabuchodonosor. If the treatment of Achior counts as harm, the claim excludes him from that class. The assurance protects Judith on the same stated condition. -/
theorem promise (willing harmed : Talmud.Person → Talmud.Person → Prop)
    (assurance : ∀ p, willing p Catalog.«nabuchodonosor-judith» → ¬ harmed Catalog.holofernes p) :
    (harmed Catalog.holofernes Catalog.«achior-judith» → ¬ willing Catalog.«achior-judith» Catalog.«nabuchodonosor-judith») ∧
    (willing Catalog.«judith-douay» Catalog.«nabuchodonosor-judith» → ¬ harmed Catalog.holofernes Catalog.«judith-douay») ∧
    ¬ ∀ w h : Prop, (w → ¬ h) → ¬ h → w := by
  exact ⟨fun h w => assurance _ w h, assurance _, fun f => f False False (fun w => w.elim) id⟩

/-! Jdt.11.9 Jdt.11.10 Jdt.11.11 Jdt.11.12 Jdt.11.13 Jdt.11.14 Jdt.11.15 Jdt.11.16 Jdt.11.17 | israel jerusalem | Does the reported intention to consume sacred food establish that the act took place?
Judith tells Holofernes that in the drought Israel intends to consume consecrated corn, wine and oil. Her promised route through Jerusalem depends on a further report. An intention alone does not supply the act needed for the prediction. -/
theorem meant (plans acts : Talmud.Person → Prop)
    (route : Catalog.Entry → Prop)
    (forecast : acts Catalog.israel → route Catalog.jerusalem)
    (intention : plans Catalog.israel) :
    (¬ route Catalog.jerusalem → ¬ acts Catalog.israel) ∧ plans Catalog.israel ∧ ¬ ∀ p a r : Prop, p → (a → r) → r := by
  exact ⟨fun n h => n (forecast h), intention, fun f => f True False False trivial id⟩

/-! Jdt.11.18 Jdt.11.19 Jdt.11.20 Jdt.11.21 | holofernes judith-douay nabuchodonosor-judith | Which two promises are conditional on the delivery of the people?
Holofernes links both his own profession of worship and Judith’s advancement in the king’s house to fulfilment of the promise. Failure of either consequence would defeat the condition if he kept his word. -/
theorem noneSuch (delivered : Prop)
    (worship : Talmud.Person → Prop)
    (honoured : Talmud.Person → Talmud.Person → Prop)
    (offer : delivered → worship Catalog.holofernes ∧ honoured Catalog.«judith-douay» Catalog.«nabuchodonosor-judith») :
    ¬ worship Catalog.holofernes ∨ ¬ honoured Catalog.«judith-douay» Catalog.«nabuchodonosor-judith» → ¬ delivered := by
  grind

/-! Jdt.12.1 Jdt.12.2 Jdt.12.3 Jdt.12.4 | holofernes judith-douay | Is exhaustion of the food Judith brought a necessary step before her plan succeeds?
Holofernes asks about supplies. Judith answers that her purpose will be accomplished by the time her own food is gone. On her prediction, while the purpose is unfinished, provisions remain. -/
theorem ownMeat (finished spent : Talmud.Person → Nat)
    (asked : Talmud.Person → Talmud.Person → Prop)
    (question : asked Catalog.holofernes Catalog.«judith-douay»)
    (prediction : finished Catalog.«judith-douay» ≤ spent Catalog.«judith-douay») :
    ∃ p, asked Catalog.holofernes p ∧ ∀ t, t < finished p → t < spent p := by
  exact ⟨_,question,fun t h => Nat.lt_of_lt_of_le h prediction⟩

/-! Jdt.12.5 Jdt.12.6 Jdt.12.7 Jdt.12.8 Jdt.12.9 Jdt.12.10 | judith-douay bethulia israel | In what order do the visits to the valley fountain and the evening meal occur?
The leave covers three days. Judith washes in the valley of Bethulia, prays for Israel as she ascends and later eats in the tent. A fourth day lies outside that permission. -/
theorem threeNights (leave : Talmud.Person → Nat)
    (wash : Talmud.Person → Catalog.Entry → Nat)
    (pray : Talmud.Person → Talmud.Person → Nat)
    (meal : Talmud.Person → Nat)
    (days : leave Catalog.«judith-douay» = 3)
    (ascent : wash Catalog.«judith-douay» Catalog.bethulia < pray Catalog.«judith-douay» Catalog.israel)
    (evening : pray Catalog.«judith-douay» Catalog.israel < meal Catalog.«judith-douay») :
    wash Catalog.«judith-douay» Catalog.bethulia < meal Catalog.«judith-douay» ∧ ¬ 4 ≤ leave Catalog.«judith-douay» := by
  omega

/-! Jdt.12.10 Jdt.12.11 Jdt.12.12 Jdt.12.13 Jdt.12.14 Jdt.12.15 Jdt.12.16 Jdt.12.17 Jdt.12.18 Jdt.12.19 Jdt.12.20 | assyria holofernes vagao-judith judith-douay | How does the fourth-day invitation reach Judith?
The Assyrian commander sends Vagao. Vagao invites Judith on his behalf. Although she joins the supper, what she consumes is still prepared by her maid. -/
theorem fourthDay (commands : Catalog.Entry → Talmud.Person)
    (sends invites : Talmud.Person → Talmud.Person → Nat → Prop)
    (general : commands Catalog.assyria = Catalog.holofernes)
    (order : sends Catalog.holofernes Catalog.«vagao-judith» 4)
    (message : invites Catalog.«vagao-judith» Catalog.«judith-douay» 4) :
    ∃ messenger day, sends (commands Catalog.assyria) messenger day ∧ invites messenger Catalog.«judith-douay» day ∧ 3 < day ∧ messenger ≠ Catalog.holofernes := by
  rw [general]
  exact ⟨_,_,order,message,by decide,by decide⟩

/-! Jdt.13.1 Jdt.13.2 Jdt.13.3 Jdt.13.4 Jdt.13.5 Jdt.13.6 Jdt.13.7 | judith-douay holofernes israel jerusalem vagao-judith | In what sense can Judith be alone while Holofernes is still in the chamber?
Vagao has gone out, the maid keeps watch outside and Holofernes sleeps. Of the two people left inside, Judith is the only one awake to pray for Jerusalem and Israel. -/
theorem alone (inside : List Talmud.Person)
    (awake : Talmud.Person → Bool)
    (prays : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (room : inside = [Catalog.«judith-douay»,Catalog.holofernes])
    (watch : awake Catalog.«judith-douay» = true)
    (asleep : awake Catalog.holofernes = false)
    (petition : prays Catalog.«judith-douay» Catalog.israel Catalog.jerusalem) :
    Catalog.«vagao-judith» ∉ inside ∧ inside.length = 2 ∧
    ∃ p, inside.filter awake = [p] ∧ prays p Catalog.israel Catalog.jerusalem := by
  rw [room]
  refine ⟨by decide,rfl,_,?_,petition⟩
  simp [watch,asleep]

/-! Jdt.13.8 Jdt.13.9 Jdt.13.10 Jdt.13.11 Jdt.13.12 | judith-douay holofernes | Whose sword is used and when is the head entrusted to the maid?
Judith takes Holofernes’ own sword and strikes twice. The handover to the maid follows both strokes and comes before the pair cross the camp and go round the valley. -/
theorem twice (weapon : Talmud.Person → Talmud.Person)
    (own : weapon Catalog.«judith-douay» = Catalog.holofernes)
    (first second handoff camp gate : Nat)
    (blows : first < second)
    (afterBoth : second < handoff)
    (leave : handoff < camp)
    (valley : camp < gate) :
    weapon Catalog.«judith-douay» ≠ Catalog.«judith-douay» ∧ first + 2 ≤ handoff ∧ second + 3 ≤ gate := by
  rw [own]
  exact ⟨by decide,by omega,by omega⟩

/-! Jdt.13.13 Jdt.13.14 Jdt.13.15 Jdt.13.16 Jdt.13.17 Jdt.13.18 Jdt.13.19 Jdt.13.20 Jdt.13.21 | assyria holofernes judith-douay israel | What connects Judith’s description of the three stages with the evidence she shows Israel?
She says she was kept safe going out, staying and returning. She presents the head of Holofernes, identified as Assyria’s commander, and his canopy on her return. -/
theorem kept (general : Catalog.Entry → Talmud.Person)
    (shows : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (safe : Talmud.Person → Nat → Prop)
    (chief : general Catalog.assyria = Catalog.holofernes)
    (evidence : shows Catalog.«judith-douay» Catalog.israel Catalog.holofernes)
    (testimony : ∀ i, i < 3 → safe Catalog.«judith-douay» i) :
    shows Catalog.«judith-douay» Catalog.israel (general Catalog.assyria) ∧ safe Catalog.«judith-douay» 0 ∧ safe Catalog.«judith-douay» 2 := by
  rw [chief]
  exact ⟨evidence,testimony _ (by decide),testimony _ (by decide)⟩

/-! Jdt.13.22 Jdt.13.23 Jdt.13.24 Jdt.13.25 Jdt.13.26 | israel ozias-bethulia judith-douay | Who pronounces the blessing that the assembly affirms?
Ozias speaks as leader of Israel. The blessing of Judith and the people’s assent refer to the same woman. -/
theorem blessed (leader : Talmud.Person → Talmud.Person)
    (blesses assents : Talmud.Person → Talmud.Person → Prop)
    (office : leader Catalog.israel = Catalog.«ozias-bethulia»)
    (speech : blesses Catalog.«ozias-bethulia» Catalog.«judith-douay»)
    (amen : assents Catalog.israel Catalog.«judith-douay») :
    ∃ p, blesses (leader Catalog.israel) p ∧ assents Catalog.israel p := by
  rw [office]
  exact ⟨_,speech,amen⟩

/-! Jdt.13.27 Jdt.13.28 Jdt.13.29 Jdt.13.30 Jdt.13.31 | holofernes achior-judith judith-douay israel | Which threat is reversed in Achior’s encounter with Judith?
Achior is alive to see the head of Holofernes, the man who threatened him. He recovers from his swoon to bless Judith among the tents of Jacob. -/
theorem believed (threatens shows blesses : Talmud.Person → Talmud.Person → Prop)
    (among : Talmud.Person → Talmud.Person → Prop)
    (words : threatens Catalog.holofernes Catalog.«achior-judith»)
    (witness : shows Catalog.«judith-douay» Catalog.holofernes)
    (response : blesses Catalog.«achior-judith» Catalog.«judith-douay»)
    (setting : among Catalog.«judith-douay» Catalog.israel) :
    ∃ p q, threatens p Catalog.«achior-judith» ∧ shows q p ∧ blesses Catalog.«achior-judith» q ∧ among q Catalog.israel := by
  exact ⟨_,_,words,witness,response,setting⟩

/-! Jdt.14.1 Jdt.14.2 Jdt.14.3 Jdt.14.4 Jdt.14.5 | judith-douay holofernes | How does the feint at sunrise lead to pursuit?
In Judith’s plan the display provokes an alarm, the captains go to Holofernes’ tent and panic follows the discovery. The pursuers wait for observed flight. -/
theorem command (orders : Talmud.Person → Prop)
    (checkedTent : Talmud.Person → Prop)
    (alarm flight observed mayPursue : Prop)
    (plan : orders Catalog.«judith-douay» → alarm)
    (watch : alarm → checkedTent Catalog.holofernes)
    (discovery : checkedTent Catalog.holofernes → flight)
    (report : flight → observed)
    (signal : observed → mayPursue) :
    orders Catalog.«judith-douay» → mayPursue := by
  exact fun h => signal (report (discovery (watch (plan h))))

/-! Jdt.14.6 Jdt.14.7 Jdt.14.8 Jdt.14.9 Jdt.14.10 Jdt.14.11 Jdt.14.12 | achior-judith israel assyria holofernes | Why does the noise outside the door fail to establish that anyone knocked?
After Achior joins Israel and the display begins, the guards try to wake the Assyrian general by noise. The account expressly excludes knocking at this stage. -/
theorem durst (joined : Talmud.Person → Talmud.Person → Prop)
    (chief : Catalog.Entry → Talmud.Person)
    (noise knock : Talmud.Person → Prop)
    (entry : joined Catalog.«achior-judith» Catalog.israel)
    (commander : chief Catalog.assyria = Catalog.holofernes)
    (alarm : noise Catalog.holofernes)
    (fear : ¬ knock Catalog.holofernes) :
    joined Catalog.«achior-judith» Catalog.israel ∧ ¬ (noise (chief Catalog.assyria) → knock (chief Catalog.assyria)) := by
  rw [commander]
  exact ⟨entry,fun h => fear (h alarm)⟩

/-! Jdt.14.13 Jdt.14.14 Jdt.14.15 Jdt.14.16 Jdt.14.17 Jdt.14.18 | assyria nabuchodonosor-judith vagao-judith holofernes judith-douay | What two observations does Vagao make before his public report?
He sees the body of Holofernes and finds Judith missing. Vagao reports the confusion to the Assyrian camp as the work of one woman against the royal house. -/
theorem oneWoman (king : Catalog.Entry → Talmud.Person)
    (sees misses reports : Talmud.Person → Talmud.Person → Prop)
    (court : king Catalog.assyria = Catalog.«nabuchodonosor-judith»)
    (body : sees Catalog.«vagao-judith» Catalog.holofernes)
    (empty : misses Catalog.«vagao-judith» Catalog.«judith-douay»)
    (news : reports Catalog.«vagao-judith» Catalog.«nabuchodonosor-judith») :
    ∃ witness, sees witness Catalog.holofernes ∧ misses witness Catalog.«judith-douay» ∧ reports witness (king Catalog.assyria) := by
  rw [court]
  exact ⟨_,body,empty,news⟩

/-! Jdt.15.1 Jdt.15.2 Jdt.15.3 Jdt.15.4 Jdt.15.5 Jdt.15.6 Jdt.15.7 Jdt.15.8 | holofernes assyria ozias-bethulia bethulia israel | Which side acts together after the flight begins?
The Assyrian camp scatters on the news of Holofernes. Ozias sends messengers from Bethulia and Israel pursues as one body. The contrast rules out attributing the same cohesion to both forces. -/
theorem noStand (news : Talmud.Person → Catalog.Entry → Prop)
    (sends : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (together : Catalog.Entry → Prop)
    (united : Talmud.Person → Prop)
    (alarm : news Catalog.holofernes Catalog.assyria)
    (scattered : news Catalog.holofernes Catalog.assyria → ¬ together Catalog.assyria)
    (call : sends Catalog.«ozias-bethulia» Catalog.bethulia Catalog.israel)
    (response : sends Catalog.«ozias-bethulia» Catalog.bethulia Catalog.israel → united Catalog.israel) :
    united Catalog.israel ∧ ¬ (united Catalog.israel ↔ together Catalog.assyria) := by
  exact ⟨response call, fun eqv => scattered alarm (eqv.mp (response call))⟩

/-! Jdt.15.9 Jdt.15.10 Jdt.15.11 Jdt.15.12 | joachim-judith jerusalem bethulia judith-douay israel | Which two places frame the three acclamations?
Joachim comes from Jerusalem to Bethulia. The visitors name one person, Judith, as Jerusalem’s glory, Israel’s joy and the people’s honour. -/
theorem threeTitles (journey : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (glory : Catalog.Entry → Talmud.Person)
    (joy : Talmud.Person → Talmud.Person)
    (honour : Talmud.Person)
    (visit : journey Catalog.«joachim-judith» = (Catalog.jerusalem,Catalog.bethulia))
    (first : glory Catalog.jerusalem = Catalog.«judith-douay»)
    (second : joy Catalog.israel = Catalog.«judith-douay»)
    (third : honour = Catalog.«judith-douay») :
    (journey Catalog.«joachim-judith»).1 ≠ (journey Catalog.«joachim-judith»).2 ∧
    glory (journey Catalog.«joachim-judith»).1 = joy Catalog.israel ∧ joy Catalog.israel = honour := by
  rw [visit,second,third]
  exact ⟨by decide,first,rfl⟩

/-! Jdt.15.13 Jdt.15.14 Jdt.15.15 | israel assyria holofernes judith-douay | Which of the Assyrian goods are expressly assigned to Judith?
Israel takes nearly the full thirty days to gather the spoils. The allocation requires identification as Holofernes’ own property. Membership in the general spoil alone supplies no such identification. -/
theorem spoil (Item : Type)
    (gathered : Talmud.Person → Catalog.Entry → Item → Prop)
    (owns receives : Talmud.Person → Item → Prop)
    (allocation : ∀ x, gathered Catalog.israel Catalog.assyria x → owns Catalog.holofernes x → receives Catalog.«judith-douay» x) :
    ∀ x, gathered Catalog.israel Catalog.assyria x → ¬ receives Catalog.«judith-douay» x → ¬ owns Catalog.holofernes x := by
  exact fun x found absent own => absent (allocation x found own)

/-! Jdt.16.1 Jdt.16.2 Jdt.16.3 Jdt.16.4 Jdt.16.5 Jdt.16.6 Jdt.16.7 Jdt.16.8 | assyria judith-douay merari-judith | What identifies the woman in the song’s account of the Assyrian defeat?
The song attributes the victory to Judith, daughter of Merari. Substitution of her name identifies the father of the person credited with the defeat. -/
theorem byWoman (victor : Catalog.Entry → Talmud.Person)
    (parent : Talmud.Person → Talmud.Person)
    (credit : victor Catalog.assyria = Catalog.«judith-douay»)
    (line : parent Catalog.«judith-douay» = Catalog.«merari-judith») :
    parent (victor Catalog.assyria) = Catalog.«merari-judith» ∧ victor Catalog.assyria ≠ Catalog.«merari-judith» := by
  rw [credit]
  exact ⟨line,by decide⟩

/-! Jdt.16.9 Jdt.16.10 Jdt.16.11 Jdt.16.12 Jdt.16.13 Jdt.16.14 | israel media assyria | Whose joy and whose alarm are contrasted in the song?
Judith changes her garments to give joy to Israel. Media and the Assyrian camp are named among those alarmed. The two places supply distinct witnesses to the alarm. -/
theorem garments (joy : Talmud.Person → Prop)
    (alarm : Catalog.Entry → Prop)
    (glad : joy Catalog.israel)
    (quaked : alarm Catalog.media)
    (cried : alarm Catalog.assyria) :
    joy Catalog.israel ∧ ∃ p q, alarm p ∧ alarm q ∧ p ≠ q := by
  exact ⟨glad,_,_,quaked,cried,by decide⟩

/-! Jdt.16.15 Jdt.16.16 Jdt.16.17 Jdt.16.18 Jdt.16.19 Jdt.16.20 Jdt.16.21 |  | What distinguishes the promise for those who fear God from its converse?
Alongside the image of the mountains moved with the waters, the song promises greatness to those who fear God. That suffices for the contrapositive. The converse would need another premise. -/
theorem great (fears great : Prop)
    (promise : fears → great) :
    (¬ great → ¬ fears) ∧ ¬ (∀ f g : Prop, (f → g) → g → f) := by
  exact ⟨fun n h => n (promise h), fun h => h False True (fun _ => trivial) trivial⟩

/-! Jdt.16.22 Jdt.16.23 Jdt.16.24 Jdt.16.25 Jdt.16.26 Jdt.16.27 | judith-douay holofernes jerusalem israel bethulia manasses-judith | What follows the offering of the arms and canopy at Jerusalem?
The celebration with Judith lasts three months before the return home. The later notice of honour at Bethulia concerns the same widow of Manasses, celebrated throughout Israel. -/
theorem threeMonths (offers : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (honours : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (widowOf : Talmud.Person → Talmud.Person)
    (start home : Nat)
    (gift : offers Catalog.«judith-douay» Catalog.holofernes Catalog.jerusalem)
    (interval : start + 3 ≤ home)
    (fame : honours Catalog.israel Catalog.«judith-douay» Catalog.bethulia)
    (husband : widowOf Catalog.«judith-douay» = Catalog.«manasses-judith») :
    ∃ p, offers p Catalog.holofernes Catalog.jerusalem ∧ honours Catalog.israel p Catalog.bethulia ∧ widowOf p = Catalog.«manasses-judith» ∧ 2 < home - start := by
  exact ⟨_,gift,fame,husband,by omega⟩

/-! Jdt.16.28 Jdt.16.29 Jdt.16.30 Jdt.16.31 | judith-douay bethulia israel judah | Which intervals close the book and which observance continues?
The account gives 105 years at her husband’s house, burial in Bethulia and seven days of mourning. The later peace of Israel and the Jewish festival are separate notices. The seven days measure mourning alone. -/
theorem age (residenceYears mourningDays : Nat)
    (buried : Talmud.Person → Catalog.Entry)
    (quiet : Talmud.Person → Prop)
    (observes : Talmud.Person → Prop)
    (years : residenceYears = 105)
    (rest : buried Catalog.«judith-douay» = Catalog.bethulia)
    (week : mourningDays = 7)
    (peace : quiet Catalog.israel)
    (festival : observes Catalog.judah) :
    100 < residenceYears ∧ mourningDays = 1 * 7 ∧ ∃ p, buried p = Catalog.bethulia ∧ quiet Catalog.israel ∧ observes Catalog.judah := by
  exact ⟨by omega,by omega,_,rest,peace,festival⟩

end Bible.JudithVictory

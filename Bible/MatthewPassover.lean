import Bible.Catalog

namespace Bible.MatthewPassover

/-! Mat.26.1 Mat.26.2 Mat.26.3 Mat.26.4 Mat.26.5 | jesus caiaphas | How do the announcement of Passover and the council’s preferred timing differ?
Jesus says the feast is two days away and announces his betrayal. Those meeting at the palace of Caiphas plan to seize him by stealth and want to avoid a disturbance during the feast. A plan to avoid that day is a preference and need not determine the actual date of seizure. -/
theorem festival (announces : Talmud.Person → Nat)
    (plot : Talmud.Person → Talmud.Person → Prop)
    (preferred feast today : Nat)
    (days : announces Catalog.jesus = 2 ∧ feast = today + announces Catalog.jesus)
    (council : plot Catalog.caiaphas Catalog.jesus)
    (avoid : preferred ≠ feast) :
    plot Catalog.caiaphas Catalog.jesus ∧ feast = today + 2 ∧ preferred ≠ today + 2 := by
  grind

/-! Mat.26.6 Mat.26.7 Mat.26.8 Mat.26.9 Mat.26.10 Mat.26.11 Mat.26.12 Mat.26.13 | woman-bethany jesus simon bethany | What makes the timing of the woman’s act material at Simon’s house?
At Bethania a woman pours precious ointment on Jesus. The disciples consider the alternative sale for the poor. Jesus relates her act to his burial and speaks of future remembrance. The contrast between continuing opportunity to aid the poor and limited opportunity to anoint him rules out treating the opportunities as interchangeable at every time. -/
theorem ointment (host : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (aid anoint : Nat → Prop)
    (pours : Talmud.Person → Talmud.Person → Prop)
    (action : pours Catalog.«woman-bethany» Catalog.jesus)
    (house : host Catalog.simon Catalog.bethany Catalog.jesus)
    (always : ∀ t, aid t)
    (short : ∃ t, ¬ anoint t) :
    host Catalog.simon Catalog.bethany Catalog.jesus ∧ pours Catalog.«woman-bethany» Catalog.jesus ∧ ∃ t, aid t ∧ ¬ anoint t := by
  obtain ⟨t,h⟩ := short
  exact ⟨house,action,t,always t,h⟩

/-! Mat.26.14 Mat.26.15 Mat.26.16 Mat.26.47 Mat.26.48 Mat.26.49 Mat.26.50 | judas jesus | How does the later sign complete the earlier search for an opportunity?
Judas agrees with the chief priests on thirty pieces of silver and looks for an occasion. Later he comes with the armed party and identifies Jesus by the kiss. The arrest follows the sign. The agreement on the sum precedes the delivery of the person. The timing of payment itself is left open here. -/
theorem bargain (price bargain seeks : Talmud.Person → Nat)
    (kiss : Talmud.Person → Talmud.Person → Nat)
    (held : Talmud.Person → Nat)
    (terms : price Catalog.judas = 30)
    (first : bargain Catalog.judas < seeks Catalog.judas)
    (opportunity : seeks Catalog.judas < kiss Catalog.judas Catalog.jesus)
    (capture : kiss Catalog.judas Catalog.jesus < held Catalog.jesus) :
    ∃ p, price p = 30 ∧ bargain p < kiss p Catalog.jesus ∧ seeks p < held Catalog.jesus := by
  exact ⟨_,terms,by omega,by omega⟩

/-! Mat.26.17 Mat.26.18 Mat.26.19 Mat.26.20 | jesus passover-host | What does the instruction about the house supply before the evening meal?
On the first day of the Azymes the disciples ask where to prepare the pasch. Jesus sends them to a man in the city with a message about his time and his disciples. They prepare as directed. The number twelve at the table describes the company of disciples, leaving the number sent on the errand open. -/
theorem preparation (directs : Talmud.Person → Talmud.Person → Prop)
    (seats : Talmud.Person → Nat)
    (message : directs Catalog.jesus Catalog.«passover-host»)
    (company : seats Catalog.jesus = 12) :
    directs Catalog.jesus Catalog.«passover-host» ∧ ∃ a b, 0 < a ∧ a < b ∧ b < seats Catalog.jesus := by
  exact ⟨message,1,2,by decide,by decide,by omega⟩

/-! Mat.26.20 Mat.26.21 Mat.26.22 Mat.26.23 Mat.26.24 Mat.26.25 | judas jesus | Does asking whether one is the betrayer distinguish the guilty disciple?
At supper one of the twelve is said to be the betrayer. All question Jesus. Judas also asks, addressing him as Rabbi. Asking is therefore compatible with betrayal even if each of the others who asks is innocent. -/
theorem dish (asks betrays : Talmud.Person → Talmud.Person → Prop)
    (exchange : asks Catalog.judas Catalog.jesus ∧ betrays Catalog.judas Catalog.jesus) :
    ¬ ∀ p, asks p Catalog.jesus → ¬ betrays p Catalog.jesus := by
  grind

/-! Mat.26.26 Mat.26.27 Mat.26.28 Mat.26.29 Mat.26.30 | jesus olives-mount | Which actions accompany both the bread and the chalice, and where do the disciples go afterwards?
Jesus takes, blesses, breaks and gives the bread, then takes the chalice, gives thanks and gives it to them. He speaks of his body and of the blood of the covenant, and of drinking anew in the kingdom. After the hymn they leave for Olivet. The two sequences share their first and last actions. -/
theorem supper (leavesFor : Talmud.Person → Catalog.Entry → Prop)
    (hymn : leavesFor Catalog.jesus Catalog.«olives-mount») :
    let bread := ["take","bless","break","give"]
  let chalice := ["take","give thanks","give"]
  leavesFor Catalog.jesus Catalog.«olives-mount» ∧ bread.filter chalice.contains = ["take","give"] ∧ "break" ∉ chalice := by
  exact ⟨hymn,by decide,by decide⟩

/-! Mat.26.31 Mat.26.32 Mat.26.33 Mat.26.34 Mat.26.35 | jesus galilee peter | How can the announcement of dispersal stand beside the promise of reunion?
Jesus quotes the striking of the shepherd and the scattering of the flock that night. He promises to precede the disciples into Galilee after rising. Peter protests, then hears a specific prediction. His denial of any future denial conflicts with the count given by Jesus, independently of the later reunion. -/
theorem promise (precedes : Talmud.Person → Catalog.Entry → Prop)
    (predicts promises : Talmud.Person → Nat)
    (later : precedes Catalog.jesus Catalog.galilee)
    (warning : predicts Catalog.jesus = 3)
    (protest : promises Catalog.peter = 0) :
    precedes Catalog.jesus Catalog.galilee ∧ promises Catalog.peter ≠ predicts Catalog.jesus := by
  exact ⟨later,by omega⟩

/-! Mat.26.36 Mat.26.37 Mat.26.38 | jesus gethsemane zebedee james john-g2491h peter | Which three disciples go farther into Gethsemani?
Jesus leaves some of the disciples sitting and takes Peter and the two sons of Zebedee. Using Matthew’s identification of the brothers gives three distinct companions. Their father’s name locates the pair without making him a fourth watcher. -/
theorem watchers (prays : Talmud.Person → Catalog.Entry → Prop)
    (sons : Talmud.Person → List Talmud.Person)
    (place : prays Catalog.jesus Catalog.gethsemane)
    (pair : sons Catalog.zebedee = [Catalog.james,Catalog.«john-g2491h»]) :
    let watchers := Catalog.peter :: sons Catalog.zebedee
  prays Catalog.jesus Catalog.gethsemane ∧ watchers.length = 3 ∧ watchers.Nodup ∧ Catalog.zebedee ∉ watchers := by
  rw [pair]
  exact ⟨place,rfl,by decide,by decide⟩

/-! Mat.26.39 Mat.26.40 Mat.26.41 Mat.26.42 Mat.26.43 Mat.26.44 Mat.26.45 Mat.26.46 | peter | How many returns expressly report the disciples asleep?
The first prayer asks that the chalice pass subject to the Father’s will. The second and third repeat submission. At the first return Peter is questioned about one hour, and at the second the eyes are heavy. The third return announces the approaching betrayal. An instruction about sleep is distinct from an observation of sleep. -/
theorem prayers (questioned : Talmud.Person → Nat)
    (hour : questioned Catalog.peter = 40) :
    let prayers := [39,42,44]
  let returns := [40,43,45]
  let sleeping := [questioned Catalog.peter,43]
  (prayers.zip returns).all (fun p => p.1 < p.2) ∧ returns.filter sleeping.contains = [40,43] ∧ 45 ∉ sleeping := by
  rw [hour]
  decide

/-! Mat.26.47 Mat.26.48 Mat.26.49 Mat.26.50 | judas jesus | How does the identifying signal specify the person seized?
Judas tells the party to hold the one he kisses. He greets Jesus and kisses him. Under the sign, any proposed target different from Jesus cannot be justified by that same signal when the identified recipient is unique. -/
theorem kiss (recipient : Talmud.Person → Talmud.Person)
    (seized : Talmud.Person → Prop)
    (greeting : recipient Catalog.judas = Catalog.jesus)
    (sign : seized (recipient Catalog.judas)) :
    seized Catalog.jesus ∧ ∀ p, recipient Catalog.judas = p → p = Catalog.jesus := by
  grind

/-! Mat.26.51 Mat.26.52 Mat.26.53 Mat.26.54 Mat.26.55 Mat.26.56 | jesus | Does refusal to call for aid imply a shortage of help?
A companion of Jesus strikes the high priest’s servant. Jesus orders the sword put away and describes more than twelve legions available on request. He invokes fulfilment, contrasts the present armed seizure with teaching openly, and the disciples flee. The amount offered on request is a lower bound on potential aid, independent of a request being made. -/
theorem sword (available : Talmud.Person → Nat)
    (ask : Talmud.Person → Prop)
    (offer : 12 < available Catalog.jesus)
    (restraint : ¬ ask Catalog.jesus) :
    13 ≤ available Catalog.jesus ∧ ¬ (12 < available Catalog.jesus → ask Catalog.jesus) := by
  exact ⟨offer,fun h => restraint (h offer)⟩

/-! Mat.26.57 Mat.26.58 Mat.26.59 Mat.26.60 Mat.26.61 | jesus caiaphas peter | Why does the appearance of witnesses fail to settle their reliability?
Jesus is brought to Caiphas and Peter follows at a distance. The council seeks testimony. The last two report a saying about rebuilding the temple in three days. Matthew explicitly classifies them as false witnesses. Even a pair can fail a test of truthful testimony. -/
theorem witnesses (brought follows : Talmud.Person → Talmud.Person → Prop)
    (witness truthful : Nat → Prop)
    (court : brought Catalog.jesus Catalog.caiaphas ∧ follows Catalog.peter Catalog.jesus)
    (pair : ∃ i j, i ≠ j ∧ witness i ∧ witness j ∧ ¬ truthful i ∧ ¬ truthful j) :
    brought Catalog.jesus Catalog.caiaphas ∧ follows Catalog.peter Catalog.jesus ∧ ¬ ∀ i j, i ≠ j → witness i → witness j → truthful i ∨ truthful j := by
  grind

/-! Mat.26.62 Mat.26.63 Mat.26.64 Mat.26.65 Mat.26.66 Mat.26.67 Mat.26.68 | jesus | How long does the silence of Jesus before the high priest last in the narrative?
The question about the testimony meets silence. The adjuration concerning Christ receives a reply. The high priest tears his garments, the assembly gives its judgement and blows and mockery follow. The initial silence cannot be extended over the whole examination. -/
theorem silence (answers : Talmud.Person → Nat → Prop)
    (accusation : ¬ answers Catalog.jesus 62)
    (adjuration : answers Catalog.jesus 64) :
    ∃ i j, i < j ∧ ¬ answers Catalog.jesus i ∧ answers Catalog.jesus j := by
  exact ⟨62,64,by decide,accusation,adjuration⟩

/-! Mat.26.33 Mat.26.34 Mat.26.35 Mat.26.69 Mat.26.70 Mat.26.71 Mat.26.72 Mat.26.73 Mat.26.74 Mat.26.75 | jesus galilee nazareth peter | How do the exchanges in the court and at the gate compare with the prediction?
A maid refers to Jesus the Galilean, another to Jesus of Nazareth, and the bystanders point to Peter’s speech. Three denials follow at verses 70, 72 and 74. The crow comes immediately after the third, in the same verse. Peter then remembers and weeps. The first two descriptions need not identify two different people. -/
theorem denials (region town : Talmud.Person → Catalog.Entry)
    (warns : Talmud.Person → Talmud.Person → Nat)
    (one : region Catalog.jesus = Catalog.galilee)
    (two : town Catalog.jesus = Catalog.nazareth)
    (word : warns Catalog.jesus Catalog.peter = 3) :
    let denials := [70,72,74]
  region Catalog.jesus = Catalog.galilee ∧ town Catalog.jesus = Catalog.nazareth ∧ denials.length = warns Catalog.jesus Catalog.peter ∧ denials.getLast? = some 74 ∧ denials.all (· < 75) := by
  exact ⟨one,two,word.symm,rfl,by decide⟩

end Bible.MatthewPassover

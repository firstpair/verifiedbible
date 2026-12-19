import Bible.Catalog

namespace Bible.JeremiahDrought

/-! Jer.11.1 Jer.11.2 Jer.11.3 Jer.11.4 Jer.11.5 | jeremiah judah jerusalem israel egypt | Who is bound by the covenant to which the prophet says Amen?
Jeremias is to speak to Juda and Jerusalem. The command to Israel goes back to the deliverance from Egypt and concerns doing what was said. The messenger’s assent cannot by itself establish the hearers’ performance. -/
theorem amen (speaks : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (obligation : Talmud.Person → Catalog.Entry → Prop)
    (heeds assents : Talmud.Person → Prop)
    (word : speaks Catalog.jeremiah Catalog.judah Catalog.jerusalem)
    (bond : obligation Catalog.israel Catalog.egypt)
    (reply : assents Catalog.jeremiah) :
    ¬ heeds Catalog.judah → obligation Catalog.israel Catalog.egypt ∧ ¬ (∀ p x c, speaks p x c ∧ assents p → heeds x) := by
  grind

/-! Jer.11.6 Jer.11.7 Jer.11.8 Jer.11.9 Jer.11.10 | egypt jerusalem judah israel | Why do the repeated warnings from the exodus fail to prove compliance?
In the towns of Juda and streets of Jerusalem the command is proclaimed again. Protest goes back to the departure from Egypt. The return to ancestral wrongdoing reaches both houses despite that history. -/
theorem repeated (warned : Catalog.Entry → Catalog.Entry → Prop)
    (broke : Talmud.Person → Prop)
    (history : warned Catalog.egypt Catalog.jerusalem)
    (charge : broke Catalog.judah ∧ broke Catalog.israel) :
    ¬ (warned Catalog.egypt Catalog.jerusalem → ¬ broke Catalog.judah ∨ ¬ broke Catalog.israel) := by
  grind

/-! Jer.11.11 Jer.11.12 Jer.11.13 Jer.11.14 | judah jerusalem | Which count in Jerusalem determines the number of altars?
The first comparison matches gods to cities of Juda, the second altars to streets of Jerusalem. The calls for help go unanswered. Equality of gods and altars would require a further equality of the two geographic counts. -/
theorem streets (cities gods : Talmud.Person → Nat)
    (streets altars : Catalog.Entry → Nat)
    (first : gods Catalog.judah = cities Catalog.judah)
    (second : altars Catalog.jerusalem = streets Catalog.jerusalem) :
    gods Catalog.judah = altars Catalog.jerusalem ↔ cities Catalog.judah = streets Catalog.jerusalem := by
  grind

/-! Jer.11.15 Jer.11.16 Jer.11.17 | israel judah | Why does the name of a fruitful tree supply no permanent exemption?
The speaker who planted the olive also pronounces judgment. Its fine appearance and burned branches belong to different moments. The two houses are charged with provoking the planter by sacrifice. -/
theorem olive (grows burns : Talmud.Person → Nat)
    (change : ∀ x, grows x < burns x) :
    grows Catalog.israel ≠ burns Catalog.israel ∧ ¬ burns Catalog.judah ≤ grows Catalog.judah := by
  have hi := change Catalog.israel
  have hj := change Catalog.judah
  omega

/-! Jer.11.18 Jer.11.19 Jer.11.20 |  | What changed between the comparison to a meek lamb and the appeal to a judge?
The speaker did not know the plot, then was shown the deeds and entrusted his cause to one who examines the heart. A single undated claim about knowledge would collapse different states. -/
theorem lamb (knows : Nat → Prop)
    (before after : Nat)
    (innocent : ¬ knows before)
    (shown : knows after) : before ≠ after ∧ ¬ (∀ i j, knows i → knows j) := by
  grind

/-! Jer.11.21 Jer.11.22 Jer.11.23 | anathoth | Whose threat is reversed in the sentence on Anathoth?
The men of Anathoth threaten the speaker with death for prophesying. The reply assigns sword and famine to the threatening community, leaving no remnant in the stated visitation. Those two losses already exhaust the count if their disjoint total equals the population. -/
theorem ultimatum (size : Catalog.Entry → Nat)
    (sword famine remains : Nat)
    (partition : sword + famine + remains = size Catalog.anathoth)
    (loss : sword + famine = size Catalog.anathoth) : remains = 0 := by
  omega

/-! Jer.12.1 Jer.12.2 Jer.12.3 Jer.12.4 |  | What inference about the prosperous is challenged even as the speaker admits divine justice?
The wicked have taken root and bear fruit. Nearness in their mouths is paired with remoteness within. The mourning land sharpens the question without requiring that the opening concession be withdrawn. -/
theorem roots (justice thrives speaksNear near : Prop)
    (concession : justice)
    (observation : thrives ∧ speaksNear ∧ ¬ near) :
    justice ∧ ¬ (thrives ∧ speaksNear → near) := by
  grind

/-! Jer.12.5 Jer.12.6 | jordan | Which comparison permits an inference from footmen to horses at the swelling of Jordan?
Fatigue at a lower demand entails insufficiency at a higher one under a common capacity bound. Security in peace by itself gives no corresponding upper bound on danger at the river. Even friendly words at home may mislead. -/
theorem jordan (capacity foot horse peace : Nat)
    (flood : Catalog.Entry → Nat)
    (tired : capacity < foot)
    (harder : foot ≤ horse)
    (secure : peace ≤ capacity)
    (swelling : horse ≤ flood Catalog.jordan) :
    peace < flood Catalog.jordan ∧ capacity < horse := by
  omega

/-! Jer.12.7 Jer.12.8 Jer.12.9 |  | Does the change from lion to speckled bird require a change of subject?
Both images can describe the same inheritance. The wood’s lion cries against the owner, while the bird is encircled by others. A subject that threatens and is threatened fits both directions of the relation. -/
theorem inheritance (attacks : Nat → Nat → Prop)
    (owner land flock : Nat)
    (cry : attacks land owner)
    (surround : attacks flock land) : ∃ x, attacks x owner ∧ attacks flock x := by
  grind

/-! Jer.12.10 Jer.12.11 Jer.12.12 Jer.12.13 |  | What is the wheat yield when the only crop is thorns?
The shepherds trample the vineyard and spoiling reaches every road. Even positive sowing and an abundant total harvest leave a full deficit of wheat if the whole harvest is thorns. -/
theorem thorns (sown wheat thorns total : Nat)
    (effort : 0 < sown)
    (yield : wheat + thorns = total)
    (onlyThorns : total = thorns) : wheat < sown ∧ sown - wheat = sown := by
  omega

/-! Jer.12.14 Jer.12.15 Jer.12.16 Jer.12.17 | israel judah | Does the initial uprooting settle the ultimate status of every neighbour?
The nations touching Israel’s inheritance and Juda taken from their midst are followed by a promise of return. For a neighbour willing to learn the ways of the people, an initial removal and a later place among them are compatible. -/
theorem neighbours (takesFrom : Talmud.Person → Nat → Prop)
    (among : Nat → Talmud.Person → Prop)
    (learns removed : Nat → Prop)
    (n : Nat)
    (touch : takesFrom Catalog.israel n)
    (separated : ¬ among n Catalog.judah)
    (sentence : ∀ x, takesFrom Catalog.israel x → removed x)
    (promise : ∀ x, learns x → among x Catalog.israel) :
    learns n → removed n ∧ among n Catalog.israel ∧ ¬ among n Catalog.judah := by
  grind

/-! Jer.13.1 Jer.13.2 Jer.13.3 Jer.13.4 Jer.13.5 Jer.13.6 Jer.13.7 | euphrates | Does hiding the linen by the Euphrates assert that it was first soaked?
The first order excludes an initial immersion. After wearing it, the prophet hides the girdle in a rock and retrieves it ruined many days later. The chronology with a dry beginning and a ruined end requires no report of an intervening immersion. -/
theorem girdle (hide find : Catalog.Entry → Nat)
    (wear : Nat)
    (wet ruined : Nat → Prop)
    (beginning : ¬ wet wear)
    (order : wear < hide Catalog.euphrates ∧ hide Catalog.euphrates < find Catalog.euphrates)
    (result : ruined (find Catalog.euphrates)) :
    wear + 2 ≤ find Catalog.euphrates ∧ ¬ (ruined (find Catalog.euphrates) → wet wear) := by
  grind

/-! Jer.13.8 Jer.13.9 Jer.13.10 Jer.13.11 | israel judah jerusalem | What part of the girdle analogy concerns attachment and what part concerns decay?
Israel and Juda were bound close like linen about the waist but would not hear. The spoiled girdle illustrates what will happen to the pride of Juda and Jerusalem. The original closeness is therefore an insufficient test of responsiveness. -/
theorem cling (bound hears : Talmud.Person → Prop)
    (decays : String → Prop)
    (attachment : bound Catalog.israel ∧ bound Catalog.judah)
    (silence : ¬ hears Catalog.israel ∧ ¬ hears Catalog.judah)
    (pride : decays Catalog.judah.slug ∧ decays Catalog.jerusalem.slug) :
    decays Catalog.jerusalem.slug ∧ ∃ a b, bound a ∧ bound b ∧ ¬ hears a ∧ ¬ hears b ∧ decays b.slug := by
  exact ⟨pride.2,Catalog.israel,Catalog.judah,attachment.1,attachment.2,silence.1,silence.2,pride.1⟩

/-! Jer.13.12 Jer.13.13 Jer.13.14 | david israel jerusalem | How does the answer shift the domain of the saying about wine?
What sounds like familiar knowledge about jars becomes a sentence on Israel’s inhabitants. Both kings of David’s line and people of Jerusalem fall within its reach, so a person in both classes receives the same predicate from either inclusion. -/
theorem jars (house king : Talmud.Person → Nat → Prop)
    (lives : Catalog.Entry → Nat → Prop)
    (filled : Nat → Prop)
    (royal : ∀ i, king Catalog.david i → house Catalog.israel i)
    (city : ∀ i, lives Catalog.jerusalem i → house Catalog.israel i)
    (wine : ∀ i, house Catalog.israel i → filled i) :
    ∀ i, king Catalog.david i ∨ lives Catalog.jerusalem i → filled i := by
  grind

/-! Jer.13.15 Jer.13.16 Jer.13.17 |  | Can waiting for more light make the command timely?
The warning sets a deadline before darkness overtakes the path. Looking for light after that point misses the deadline. Refusal to hear is followed by secret tears over the captured flock. -/
theorem fallingLight (glory dark waiting : Nat)
    (refuse tears : Prop)
    (late : dark ≤ waiting ∧ waiting ≤ glory)
    (lament : refuse → tears) : refuse → tears ∧ ¬ glory < dark := by
  grind

/-! Jer.13.18 Jer.13.19 Jer.13.20 Jer.13.21 Jer.13.22 | judah negeb | Can closed towns in the south serve as exceptions to the captivity of Juda?
The king and queen lose their crown, the southern towns are shut and the flock is missing. Under the comprehensive wording of the captivity, a Judean resident of one of those towns remains within the claim. -/
theorem shut (resident : Catalog.Entry → Nat → Prop)
    (member : Talmud.Person → Nat → Prop)
    (captive : Nat → Prop)
    (whole : ∀ i, member Catalog.judah i → captive i) :
    ¬ ∃ i, resident Catalog.negeb i ∧ member Catalog.judah i ∧ ¬ captive i := by
  grind

/-! Jer.13.23 Jer.13.24 Jer.13.25 Jer.13.26 Jer.13.27 | cush jerusalem | What logical caution applies to the skin and spots comparisons?
The prophet addresses habitual wrongdoing and the exposure of Jerusalem. The printed conditional puts the imagined changes first. Denying both comparisons alone cannot give the converse implication about changing conduct. The model tests the conditional’s direction. -/
theorem habit :
    ∃ changes : Catalog.Entry → Prop, ∃ spots : Prop, ∃ reforms : Catalog.Entry → Prop, ((changes Catalog.cush ∨ spots) → reforms Catalog.jerusalem) ∧ ¬ changes Catalog.cush ∧ ¬ spots ∧ reforms Catalog.jerusalem := by
  exact ⟨fun _ => False,False,fun _ => True,fun _ => trivial,id,id,trivial⟩

/-! Jer.14.1 Jer.14.2 Jer.14.3 Jer.14.4 | jeremiah judah judea jerusalem | How much water could the servants bring back by increasing the number of empty vessels?
The word about drought comes to Jeremias. Judea mourns and the cry of Jerusalem rises. Using the two place names alongside the heading for Juda, summing any list of empty vessels gives the same result. -/
theorem emptyPots (announces : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (word : announces Catalog.jeremiah Catalog.judah Catalog.judea Catalog.jerusalem)
    (loads : List Nat)
    (dry : ∀ v ∈ loads, v = 0) :
    announces Catalog.jeremiah Catalog.judah Catalog.judea Catalog.jerusalem ∧ loads.sum = 0 := by
  refine ⟨word,?_⟩
  induction loads with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forall_mem_cons] at dry
    simp [dry.1, ih dry.2]

/-! Jer.14.4 Jer.14.5 Jer.14.6 |  | What joins the hind’s abandonment to the wild asses’ failing eyes?
The two animal scenes explicitly cite the same lack of grass. A model with no rain leading to no grass and separate effects on the animals permits both outcomes without making either animal’s condition cause the other. -/
theorem grass (rain grass leaves fails : Prop)
    (drought : ¬ rain → ¬ grass)
    (hind : ¬ grass → leaves)
    (asses : ¬ grass → fails) : ¬ rain → leaves ∧ fails := by
  grind

/-! Jer.14.7 Jer.14.8 Jer.14.9 Jer.14.10 | israel | Does an appeal to the name of Israel’s saviour assert the people’s innocence?
The petition invokes the name and asks why the rescuer seems like a passing guest. It begins with an admission of many lapses. The reply recalls wandering feet. Both sides of the exchange can acknowledge guilt. -/
theorem guest (invokes guilty charged : Talmud.Person → Prop)
    (prayer : invokes Catalog.israel ∧ guilty Catalog.israel)
    (answer : charged Catalog.israel) :
    ¬ (∀ p, invokes p → ¬ guilty p) ∧ charged Catalog.israel := by
  grind

/-! Jer.14.11 Jer.14.12 Jer.14.13 Jer.14.14 Jer.14.15 Jer.14.16 | jerusalem | Who falls under the two calamities that the prophets have denied?
The refusal of intercession is followed by a promise of peace made without commission. The same sword and famine are announced against the speakers and their audience in Jerusalem. Predicted immunity for everyone fails as soon as one of either class suffers. -/
theorem reversal (speaker : Nat → Prop)
    (listener : Catalog.Entry → Nat → Prop)
    (sword famine : Nat → Prop)
    (sentence : ∀ x, speaker x ∨ listener Catalog.jerusalem x → sword x ∨ famine x) :
     (∃ x, speaker x ∨ listener Catalog.jerusalem x) → ¬ ∀ x, ¬ sword x ∧ ¬ famine x := by
  grind

/-! Jer.14.17 Jer.14.18 Jer.14.19 | judah jerusalem | What does the lament find on each side of the city wall?
The eyes are to run with tears. Outside lie those slain by the sword, within those wasted by famine. The question about Juda and Sion follows the failure of the hoped-for time of healing. A move across the wall changes the affliction in view without providing a safe side. -/
theorem insideOutside (sword : Talmud.Person → Prop)
    (famine : Catalog.Entry → Prop)
    (outside : sword Catalog.judah)
    (inside : famine Catalog.jerusalem) :
    ∀ inTown : Bool, if inTown then famine Catalog.jerusalem else sword Catalog.judah := by
  intro b
  cases b <;> simp [outside,inside]

/-! Jer.14.20 Jer.14.21 Jer.14.22 | gentile | What would a single idol able to send rain do to the final appeal?
The confession asks that the covenant be remembered. The rain question denies a power to the graven things of the nations and grounds waiting in the maker of the heavens. One effective image would contradict the universal denial. -/
theorem showers (image : Catalog.Entry → Nat → Prop)
    (rains : Nat → Prop)
    (none : ∀ i, image Catalog.gentile i → ¬ rains i) :
    ¬ ∃ i, rains i ∧ image Catalog.gentile i := by
  grind

/-! Jer.15.1 Jer.15.2 Jer.15.3 | moses samuel | Are the four destinations the same list as the four agents of harm?
Even the imagined intercession of Moses and Samuel does not alter the dispatch. The two fourfold lists following it have exactly one word in common when read as destinations and agents respectively. -/
theorem twoFours :
    let intercessors := [Catalog.moses,Catalog.samuel]
  let fates := ["death","sword","famine","captivity"]
  let agents := ["sword","dogs","fowls","beasts"]
  intercessors.length = 2 ∧ fates.length = agents.length ∧ fates.filter (fun f => agents.contains f) = ["sword"] := by
  exact ⟨rfl,rfl,rfl⟩

/-! Jer.15.4 Jer.15.5 Jer.15.6 Jer.15.7 | hezekiah manasseh-h4519h judah jerusalem | Whose acts are given as a reason for the sentence on Jerusalem?
The king is identified by his father Ezechias and his rule over Juda. The charge concerns what Manasses did in Jerusalem. A patronymic alone gives no license to transfer that charge to Ezechias. -/
theorem manasses (father ruler : Talmud.Person → Talmud.Person → Prop)
    (acts : Talmud.Person → Catalog.Entry → Prop)
    (kin : father Catalog.hezekiah Catalog.«manasseh-h4519h»)
    (throne : ruler Catalog.«manasseh-h4519h» Catalog.judah)
    (cause : acts Catalog.«manasseh-h4519h» Catalog.jerusalem) :
    ¬ acts Catalog.hezekiah Catalog.jerusalem → ¬ ∀ p s, father p s → ruler s Catalog.judah → acts s Catalog.jerusalem → acts p Catalog.jerusalem := by
  grind

/-! Jer.15.8 Jer.15.9 |  | What does the sea sand comparison fix and what remains uncounted?
Widows outnumber sand in the image. The next line tells of one weakened mother of seven. Even on a literal numerical model of the comparison, no single total of widows is selected by the lower bound. -/
theorem widows (sand : Nat) : ∃ a b, sand < a ∧ sand < b ∧ a ≠ b := by
  exact ⟨sand+1,sand+2,by omega⟩

/-! Jer.15.10 Jer.15.11 Jer.15.12 Jer.15.13 Jer.15.14 |  | Which possible source of contention does the speaker rule out?
Cursed by all, he disclaims both lending and borrowing at interest. The assurance of help against an enemy is followed by threatened loss of wealth. Financial dealing is unnecessary to the description of strife. -/
theorem loans (lends borrows cursed helped : Prop)
    (complaint : ¬ lends ∧ ¬ borrows ∧ cursed)
    (assurance : helped) : helped ∧ ¬ (cursed → lends ∨ borrows) := by
  grind

/-! Jer.15.15 Jer.15.16 Jer.15.17 Jer.15.18 |  | Why can delight in eating the words and the complaint about deceptive waters both be recorded?
The words were found and eaten with joy. Solitude and a wound that will not heal lead to a charge of unreliability. One welcome occasion cannot prove a supply dependable through all later times. -/
theorem unreliable (refreshes : Nat → Prop)
    (found wound : Nat)
    (order : found ≤ wound)
    (joy : refreshes found)
    (complaint : ¬ refreshes wound) : found < wound ∧ ¬ ∀ n, found ≤ n → refreshes n := by
  grind

/-! Jer.15.19 Jer.15.20 Jer.15.21 |  | Whose direction of turning is excluded in the promise of a brass wall?
Conversion and separating precious from vile are followed by standing as a mouth. The people may turn to the speaker, but the speaker is not to turn to them. Together with the promise that attackers fail, these are directional constraints. -/
theorem mouth (turns fights wins : Nat → Nat → Prop)
    (people prophet : Nat)
    (direction : turns people prophet ∧ ¬ turns prophet people)
    (wall : fights people prophet ∧ ¬ wins people prophet) :
    people ≠ prophet ∧ ¬ (∀ x y, fights x y → wins x y) := by
  grind

end Bible.JeremiahDrought

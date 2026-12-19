import Bible.Catalog

namespace Bible.EzekielShepherd

/-! Ezk.33.1 Ezk.33.2 Ezk.33.3 Ezk.33.4 Ezk.33.5 Ezk.33.6 Ezk.33.7 Ezk.33.8 Ezk.33.9 Ezk.3.17 Ezk.3.18 Ezk.3.19 | israel | When does the watchman’s liability agree in the civil and prophetic cases?
The first watchman must sound the trumpet on seeing danger. The second must convey a warning to Israel. Hold the danger and an unheeding victim fixed in each. If liability in each case follows omission and is discharged by warning, equal liability is equivalent to equal performance of the warning duty. -/
theorem trumpet (sounds civil : Prop)
    (warns charged : Talmud.Person → Prop)
    (alarm : civil ↔ ¬ sounds)
    (word : charged Catalog.israel ↔ ¬ warns Catalog.israel) :
    (civil ↔ charged Catalog.israel) ↔ (sounds ↔ warns Catalog.israel) := by
  grind

/-! Ezk.33.10 Ezk.33.11 Ezk.33.12 Ezk.33.13 Ezk.33.14 Ezk.33.15 Ezk.33.16 | israel | How can a person under sentence of death answer the question of how to live?
The call to Israel distinguishes trust in former justice from present conduct. The former wrongdoer restores the pledge and what was taken, walking in the precepts of life. The example is sufficient to refute a rule making a prior adverse pronouncement irreversible. -/
theorem pledge (condemned returnsPledge restores walks lives : Talmud.Person → Nat → Prop)
    (change : ∃ p, condemned Catalog.israel p ∧ returnsPledge Catalog.israel p ∧ restores Catalog.israel p ∧ walks Catalog.israel p)
    (promise : ∀ p, returnsPledge Catalog.israel p → restores Catalog.israel p → walks Catalog.israel p → lives Catalog.israel p) :
    ¬ ∀ p, condemned Catalog.israel p → ¬ lives Catalog.israel p := by
  grind

/-! Ezk.33.12 Ezk.33.13 Ezk.33.14 Ezk.33.15 Ezk.33.16 Ezk.33.17 Ezk.33.18 Ezk.33.19 Ezk.33.20 Ezk.18.25 Ezk.18.26 Ezk.18.27 Ezk.18.28 Ezk.18.29 Ezk.18.30 | israel | In what sense is the same standard applied after either change of direction?
Israel questions the equality of the judgement. A just person turning to wrong dies and a wrongdoer turning to justice lives. On those changed cases, survival agrees with final conduct regardless of which status the person formerly held. -/
theorem equal (onceJust nowJust lives : Talmud.Person → Nat → Prop)
    (loss : ∀ p, onceJust Catalog.israel p → ¬ nowJust Catalog.israel p → ¬ lives Catalog.israel p)
    (gain : ∀ p, ¬ onceJust Catalog.israel p → nowJust Catalog.israel p → lives Catalog.israel p) :
    ∀ p, (onceJust Catalog.israel p ↔ ¬ nowJust Catalog.israel p) → (lives Catalog.israel p ↔ nowJust Catalog.israel p) := by
  grind

/-! Ezk.33.21 Ezk.33.22 Ezk.24.25 Ezk.24.26 Ezk.24.27 | jerusalem | What precedes the report from Jerusalem and what is already true at its arrival?
The fugitive reports the ruined city on the fifth day of the tenth month in year twelve. The hand was on the prophet the preceding evening. His mouth is open by the morning report, in accord with the sign. The sequence permits opening before arrival or at arrival, without requiring it afterwards. -/
theorem fugitive (arrival : Catalog.Entry → Nat)
    (evening opening : Nat)
    (prior : evening < arrival Catalog.jerusalem)
    (byMorning : evening ≤ opening ∧ opening ≤ arrival Catalog.jerusalem) :
    ¬ (arrival Catalog.jerusalem < opening) ∧ (opening = arrival Catalog.jerusalem ∨ evening < arrival Catalog.jerusalem ∧ opening < arrival Catalog.jerusalem) := by
  omega

/-! Ezk.33.23 Ezk.33.24 Ezk.33.25 Ezk.33.26 | abraham israel | Does the inheritance of a single Abraham imply possession by any larger group in Israel?
The inhabitants reason from one recipient to many claimants. The reply raises bloodshed, idolatry and conduct. Without a premise making possession increase with group size, a single authorized recipient and a larger unauthorized group are consistent. -/
theorem numbers (number : Talmud.Person → Nat)
    (one : number Catalog.abraham = 1)
    (many : 1 < number Catalog.israel) :
    ∃ inherits : Talmud.Person → Prop, inherits Catalog.abraham ∧ number Catalog.abraham < number Catalog.israel ∧ ¬ inherits Catalog.israel := by
  refine ⟨fun p => number p = 1,one,?_,?_⟩ <;> omega

/-! Ezk.33.27 Ezk.33.28 Ezk.33.29 | israel | Do the ruins, the field and refuges together furnish a safe alternative?
The ruined places meet the sword, the open field the beasts, and strongholds and caves pestilence. Where these alternatives exhaust the locations considered in Israel, the judgement leaves none of them a guaranteed refuge. -/
theorem refuge (ruins field shelter safe : Talmud.Person → Nat → Prop)
    (places : ∀ x, ruins Catalog.israel x ∨ field Catalog.israel x ∨ shelter Catalog.israel x)
    (sword : ∀ x, ruins Catalog.israel x → ¬ safe Catalog.israel x)
    (beasts : ∀ x, field Catalog.israel x → ¬ safe Catalog.israel x)
    (plague : ∀ x, shelter Catalog.israel x → ¬ safe Catalog.israel x) :
    ¬ ∃ x, safe Catalog.israel x := by
  grind

/-! Ezk.33.30 Ezk.33.31 Ezk.33.32 Ezk.33.33 |  | Can appreciation of the prophet’s voice stand in for doing what is heard?
Conversation at doors and along walls brings an audience who listen as to a musical performance and do not act. Fulfilment will bring recognition of a prophet. A listener can therefore recognize the speaker later while having failed to act on the warning earlier. -/
theorem song (listens acts recognizes : Nat → Prop)
    (performance : ∃ p, listens p ∧ ¬ acts p)
    (afterward : ∀ p, listens p → recognizes p) : ∃ p, listens p ∧ recognizes p ∧ ¬ acts p := by
  grind

/-! Ezk.34.1 Ezk.34.2 Ezk.34.3 Ezk.34.4 Ezk.34.5 Ezk.34.6 Ezk.34.7 Ezk.34.8 Ezk.34.9 Ezk.34.10 | israel | How can a flock with appointed shepherds be described as without a shepherd?
The shepherds of Israel consume milk and wear wool while leaving the weak, sick and scattered unaided. The flock goes unsearched and becomes prey. Holding office while failing to feed distinguishes an appointed shepherd from one performing the task, explaining the removal of the office. -/
theorem shepherds (appointed feeds : Talmud.Person → Nat → Prop)
    (holders : ∃ p, appointed Catalog.israel p)
    (neglect : ∀ p, appointed Catalog.israel p → ¬ feeds Catalog.israel p) :
    (∃ p, appointed Catalog.israel p ∧ ¬ feeds Catalog.israel p) ∧ ¬ ∃ p, appointed Catalog.israel p ∧ feeds Catalog.israel p := by
  grind

/-! Ezk.34.4 Ezk.34.11 Ezk.34.12 Ezk.34.13 Ezk.34.14 Ezk.34.15 Ezk.34.16 | israel | How does the list of promised care answer the failures of the shepherds?
Search and gathering lead back to the rivers and mountains of Israel for pasture and rest. In this edition the acts toward the lost, driven, broken and weak answer four earlier omissions in reverse order. The earlier sick category is absent from this exact repetition. -/
theorem reversal (pasture : Talmud.Person → Prop)
    (rivers : pasture Catalog.israel) :
    let failed := ["weak","sick","broken","driven","lost"]
  let cared := ["lost","driven","broken","weak"]
  pasture Catalog.israel ∧ (failed.erase "sick").reverse = cared ∧ "sick" ∉ cared := by
  refine ⟨rivers,?_⟩
  decide

/-! Ezk.34.17 Ezk.34.18 Ezk.34.19 Ezk.34.20 Ezk.34.21 Ezk.34.22 |  | Can the amount first drunk explain all the loss to the sheep downstream?
The strong feed and drink first, trample the pasture and foul the remaining water. They push the weak away. Taking clear water and making a positive part of what remains unusable together reduce the usable supply by more than the amount drunk. The model measures the loss of clean water. -/
theorem troubledWater (total taken fouled : Nat)
    (available : taken + fouled ≤ total)
    (harm : 0 < fouled) :
    let left := total - taken - fouled
  left < total - taken ∧ total - left = taken + fouled := by
  omega

/-! Ezk.34.23 Ezk.34.24 Ezk.34.25 | david | What does appointment of one shepherd imply for the identity of any other claimant to that office?
David is named as shepherd and as prince. The covenant of peace accompanies security in desert and forest. Uniqueness in this appointment forces a second occupant of the same shepherd office to be David, and therefore a prince in the stated sense. -/
theorem one (shepherd prince : Talmud.Person → Prop)
    (appointed : shepherd Catalog.david ∧ prince Catalog.david)
    (one : ∀ a b, shepherd a → shepherd b → a = b) :
    ∀ p, shepherd p → p = Catalog.david ∧ prince p := by
  grind

/-! Ezk.34.25 Ezk.34.26 Ezk.34.27 Ezk.34.28 Ezk.34.29 Ezk.34.30 Ezk.34.31 | israel gentile | How do the showers and the breaking of the yoke answer different needs?
The promise joins rain in season and harvest with release from those who rule over the flock. Food, safety and freedom from the reproach of the Gentiles attend the people of Israel, explicitly identified as the human flock. The proof uses separate premises for provision and deliverance. -/
theorem rain (rain yieldFood released secure : Talmud.Person → Prop)
    (reproach : Catalog.Entry → Talmud.Person → Prop)
    (gifts : rain Catalog.israel ∧ released Catalog.israel)
    (fruit : rain Catalog.israel → yieldFood Catalog.israel)
    (freedom : released Catalog.israel → secure Catalog.israel ∧ ¬ reproach Catalog.gentile Catalog.israel) :
    yieldFood Catalog.israel ∧ secure Catalog.israel ∧ ¬ reproach Catalog.gentile Catalog.israel := by
  grind

/-! Ezk.35.1 Ezk.35.2 Ezk.35.3 Ezk.35.4 Ezk.35.5 Ezk.35.6 Ezk.35.7 Ezk.35.8 Ezk.35.9 | seir-mount israel | Which part of the judgement reaches beyond Mount Seir’s towns?
The address links enduring enmity toward Israel with desolate towns and the loss of travellers. The slain are placed on hills, in valleys and in torrents. Including a torrent outside the towns makes the scope wider than destruction of towns alone. -/
theorem seir (foe : Catalog.Entry → Talmud.Person → Prop)
    (affected : Catalog.Entry → Nat → Prop)
    (town stream : Nat → Prop)
    (enmity : foe Catalog.«seir-mount» Catalog.israel)
    (rangeOfLoss : ∀ x, stream x → affected Catalog.«seir-mount» x)
    (ravine : ∃ x, stream x ∧ ¬ town x) :
    foe Catalog.«seir-mount» Catalog.israel ∧ ¬ ∀ x, affected Catalog.«seir-mount» x → town x := by
  grind

/-! Ezk.35.10 Ezk.35.11 Ezk.35.12 Ezk.35.13 Ezk.35.14 Ezk.35.15 | seir-mount israel edom | What reversal answers the boast of possessing both lands?
The claim on two lands and reproach of Israel’s mountains are heard. As Mount Seir rejoiced over the waste of Israel’s inheritance, so Seir and Idumea are to become waste. The reversal reaches the speaker as well as the wider named territory. -/
theorem rejoicing (exults : Catalog.Entry → Talmud.Person → Prop)
    (waste : Catalog.Entry → Prop)
    (boast : exults Catalog.«seir-mount» Catalog.israel)
    (answer : exults Catalog.«seir-mount» Catalog.israel → waste Catalog.«seir-mount» ∧ waste Catalog.edom) :
    waste Catalog.edom ∧ ∃ p, exults p Catalog.israel ∧ waste p := by
  exact ⟨(answer boast).2,_,boast,(answer boast).1⟩

/-! Ezk.36.1 Ezk.36.2 Ezk.36.3 Ezk.36.4 Ezk.36.5 Ezk.36.6 Ezk.36.7 | edom israel gentile | How does the answer to the enemy’s claim shift the burden of reproach?
Mountains, hills, brooks, valleys and deserted cities in Israel have borne the reproach of neighbouring nations. Edom is singled out for claiming the land. The oath transfers shame to the surrounding Gentiles. Making a claim thus supplies no immunity to the burden formerly borne by the land. -/
theorem mountains (claim : Catalog.Entry → Talmud.Person → Prop)
    (bore : Talmud.Person → Catalog.Entry → Prop)
    (willBear : Catalog.Entry → Prop)
    (enemy : claim Catalog.edom Catalog.israel)
    (reproach : bore Catalog.israel Catalog.gentile)
    (oath : ∀ p, bore Catalog.israel p → willBear p) :
    claim Catalog.edom Catalog.israel ∧ ∃ p, bore Catalog.israel p ∧ willBear p := by
  exact ⟨enemy,_,reproach,oath _ reproach⟩

/-! Ezk.36.8 Ezk.36.9 Ezk.36.10 Ezk.36.11 Ezk.36.12 Ezk.36.13 Ezk.36.14 Ezk.36.15 | israel | Which part of the answer refutes the report that the land consumes every inhabitant?
Fruit, ploughing, sowing, rebuilding and multiplication accompany Israel’s return. The promise that the people will remain supplies a resident whom the land does not destroy. That lasting resident defeats a universal claim even without an estimate of the new population. -/
theorem repopulation (settles remains : Talmud.Person → Nat → Prop)
    (arrival : ∃ p, settles Catalog.israel p)
    (promise : ∀ p, settles Catalog.israel p → remains Catalog.israel p) :
    ¬ ∀ p, settles Catalog.israel p → ¬ remains Catalog.israel p := by
  grind

/-! Ezk.36.16 Ezk.36.17 Ezk.36.18 Ezk.36.19 Ezk.36.20 Ezk.36.21 Ezk.36.22 Ezk.36.23 | israel gentile | Does the announced action for the holy name establish innocence in exile?
Bloodshed and idols precede dispersion. The name is then profaned among the nations. The promise to sanctify the name in the sight of the Gentiles expressly denies that Israel’s merit supplies its ground. Public restoration and past wrongdoing can both be affirmed. -/
theorem motive (defiled : Talmud.Person → Prop)
    (vindicated : Talmud.Person → Catalog.Entry → Prop)
    (wrong : defiled Catalog.israel)
    (publicAct : vindicated Catalog.israel Catalog.gentile) :
    ¬ ∀ p, vindicated p Catalog.gentile → ¬ defiled p := by
  grind

/-! Ezk.36.22 Ezk.36.23 Ezk.36.24 Ezk.36.25 Ezk.36.26 Ezk.36.27 Ezk.36.28 | israel gentile | How do the clean water and the new spirit enter the promise of return?
Gathering Israel from among the Gentiles leads to clean water for cleansing and a new heart and spirit for walking in the ordinances. The promises converge in dwelling and belonging. Each connection is used for its own consequence. -/
theorem cleanWater (gather : Talmud.Person → Catalog.Entry → Prop)
    (washed pure renewed walks dwells : Talmud.Person → Prop)
    (back : gather Catalog.israel Catalog.gentile)
    (gifts : ∀ p, gather p Catalog.gentile → washed p ∧ renewed p ∧ dwells p)
    (clean : ∀ p, washed p → pure p)
    (spirit : ∀ p, renewed p → walks p) :
    pure Catalog.israel ∧ walks Catalog.israel ∧ dwells Catalog.israel := by
  grind

/-! Ezk.36.29 Ezk.36.30 Ezk.36.31 Ezk.36.32 | israel | Does absence of famine imply absence of regret?
Corn, trees and fields supply abundance. Remembrance of wrong and displeasure at past deeds follow, with a repeated denial that Israel earned the gift. The two results give a case of relief from famine without erasure of moral memory. -/
theorem harvest (hungry remembers grieves : Talmud.Person → Prop)
    (harvest : ¬ hungry Catalog.israel)
    (past : remembers Catalog.israel)
    (regret : remembers Catalog.israel → grieves Catalog.israel) :
    ¬ ∀ p, ¬ hungry p → ¬ grieves p := by
  grind

/-! Ezk.36.33 Ezk.36.34 Ezk.36.35 Ezk.36.36 | eden | What can a passer-by distinguish before and after the rebuilding?
The formerly desolate soil is tilled and compared with the garden indexed as Eden. Ruined towns are peopled and fortified. The change concerns the observed condition of a single land. A new likeness to a garden need not change its identity. -/
theorem garden (tilled : Nat → Prop)
    (likeGarden : Catalog.Entry → Nat → Prop)
    (before after : Nat)
    (waste : ¬ tilled before)
    (nowTilled : tilled after)
    (seen : likeGarden Catalog.eden after) :
    before ≠ after ∧ ∃ t, tilled t ∧ likeGarden Catalog.eden t := by
  exact ⟨fun h => waste (h.symm ▸ nowTilled),_,nowTilled,seen⟩

/-! Ezk.36.37 Ezk.36.38 | israel jerusalem | Does the festival comparison specify the exact new population?
People multiplied in Israel are compared with the flocks of Jerusalem at feasts. If the point of comparison is increase and abundance, these conditions allow different totals. Equality of the two counts would require more than a positive increase for each. -/
theorem flock (old : Nat)
    (people : Talmud.Person → Nat)
    (flock : Catalog.Entry → Nat)
    (more : old < people Catalog.israel)
    (many : old < flock Catalog.jerusalem) :
    ∃ n, old < n ∧ n ≠ flock Catalog.jerusalem ∧ people Catalog.israel ≤ n ∧ n ≤ people Catalog.israel + 1 ∧ old < flock Catalog.jerusalem := by
  by_cases h : people Catalog.israel = flock Catalog.jerusalem
  · exact ⟨people Catalog.israel + 1,by omega,by omega,by omega,by omega,many⟩
  · exact ⟨_,more,h,Nat.le_refl _,by omega,many⟩

/-! Ezk.37.1 Ezk.37.2 Ezk.37.3 Ezk.37.4 Ezk.37.5 Ezk.37.6 Ezk.37.7 Ezk.37.8 |  | Which observation keeps the joining of bones distinct from the coming of life?
The valley contains many dry bones. A promise precedes the noise of their coming together, after which sinews, flesh and skin appear. The prophet still observes no spirit at that point. A complete bodily description therefore cannot alone witness the completion of both promises. -/
theorem bones (joined covered spirit : Nat → Prop)
    (stage : ∃ t, joined t ∧ covered t ∧ ¬ spirit t) :
    ¬ ∀ t, joined t → covered t → spirit t := by
  grind

/-! Ezk.37.7 Ezk.37.8 Ezk.37.9 Ezk.37.10 |  | What is added by the second command in the valley?
The first speech is followed by complete bodies lacking spirit. The command to the spirit invokes the four winds. Spirit enters and the company stands as an army. Since the states disagree about spirit, they occupy distinct stages and require at least one transition. -/
theorem breath (breath stands : Nat → Prop)
    (first second : Nat)
    (orderOfEvents : first ≤ second)
    (before : ¬ breath first)
    (afterward : breath second ∧ stands second) : first + 1 ≤ second ∧ stands second := by
  grind

/-! Ezk.37.11 Ezk.37.12 Ezk.37.13 Ezk.37.14 | israel | How does the interpretation answer the claim that hope is lost?
The bones are explicitly identified with the house of Israel. In response to the declaration of being cut off, opening graves, giving spirit and placing the people on their land are promised. These consequences contradict an absolute claim that life in the land is no longer possible. -/
theorem interpretation (graveOpen spirit alive home : Talmud.Person → Prop)
    (action : graveOpen Catalog.israel ∧ spirit Catalog.israel)
    (life : ∀ p, spirit p → alive p)
    (place : ∀ p, graveOpen p → alive p → home p) :
    ¬ (alive Catalog.israel → ¬ home Catalog.israel) := by
  grind

/-! Ezk.37.15 Ezk.37.16 Ezk.37.17 Ezk.37.18 Ezk.37.19 Ezk.37.20 | judah israel joseph ephraim | Does joining the two sticks require losing either inscription?
The stick of Juda names associates from Israel. The other bears Joseph’s name in relation to Ephraim and Israel. Joining two written objects as a single object preserves the four distinct name keys after deduplicating Israel. It leaves no need to identify Juda with Joseph. -/
theorem sticks :
    let first := [Catalog.judah.slug,Catalog.israel.slug]
  let second := [Catalog.joseph.slug,Catalog.ephraim.slug,Catalog.israel.slug]
  let joined := (first ++ second).eraseDups
  joined.length = 4 ∧ first.filter second.contains = [Catalog.israel.slug] ∧ joined = [Catalog.judah.slug,Catalog.israel.slug,Catalog.joseph.slug,Catalog.ephraim.slug] := by
  decide

/-! Ezk.37.21 Ezk.37.22 Ezk.37.23 Ezk.37.24 Ezk.37.25 | israel david | What prevents two returning groups from keeping rival kings in the promised arrangement?
Gathering leads to one nation on Israel’s mountains, cleansing and a single king. David is the shepherd and prince over people and descendants. If both groups belong to that nation, uniqueness of the ruler identifies each group’s king with David. -/
theorem oneKing (among : Talmud.Person → Nat → Prop)
    (king : Nat → Talmud.Person)
    (union : ∀ a b, among Catalog.israel a → among Catalog.israel b → king a = king b)
    (named : ∃ a, among Catalog.israel a ∧ king a = Catalog.david) :
    ∀ b, among Catalog.israel b → king b = Catalog.david := by
  obtain ⟨a,h,k⟩ := named
  exact fun b hb => (union b a hb h).trans k

/-! Ezk.37.26 Ezk.37.27 Ezk.37.28 | israel | What follows about the duration of the sign seen by the nations?
The covenant of peace, enduring sanctuary and tabernacle are promises to Israel. If the sanctuary remains from a given time onward and its presence witnesses sanctification, the witness is available at every later time. No last day of witness can then be specified. -/
theorem sanctuary (present witnessed : Talmud.Person → Nat → Prop)
    (start : Nat)
    (always : ∀ t, start ≤ t → present Catalog.israel t)
    (sign : ∀ t, present Catalog.israel t → witnessed Catalog.israel t) :
    ∀ last, ∃ t, last < t ∧ witnessed Catalog.israel t := by
  intro last
  exact ⟨last + start + 1,by omega,sign _ (always _ (by omega))⟩

end Bible.EzekielShepherd

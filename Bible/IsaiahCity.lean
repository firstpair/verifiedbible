import Bible.Catalog

namespace Bible.IsaiahCity

/-! Isa.24.1 Isa.24.2 Isa.24.3 |  | Do the six comparisons leave a protected side of a transaction?
The desolation is shared by priest and people, servants and masters, buyers and sellers, lenders and borrowers, creditors and debtors. Index each of the six pairs by a position and each partner by a side. Equality of exposure within pairs carries a judgment on one side across the whole table. -/
theorem pairs (exposed : Fin 6 → Bool → Prop)
    (both : ∀ i, exposed i false ↔ exposed i true)
    (first : ∀ i, exposed i false) : ∀ i side, exposed i side := by
  intro i side
  cases side
  · exact first i
  · exact (both i).mp (first i)

/-! Isa.24.4 Isa.24.5 Isa.24.6 |  | Does a curse that touches the whole land require no survivors?
The inhabitants have broken the covenant. The earth fades under the curse and few are left. Taking the last phrase to allow at least one survivor excludes the equation of universal exposure with universal death. -/
theorem few (suffers lives : Nat → Prop)
    (curse : ∀ p, suffers p)
    (few : ∃ p, lives p) : ¬ (∀ p, suffers p → ¬ lives p) := by
  grind

/-! Isa.24.7 Isa.24.8 Isa.24.9 Isa.24.10 Isa.24.11 Isa.24.12 |  | What sound survives the loss of music in the city?
Timbrels and harp cease, the drink is bitter and houses are shut. A cry for wine is still heard in the streets. The lament in the streets rules out complete quiet despite the silence of the instruments. -/
theorem streets (harp drums cry silent : Prop)
    (loss : ¬ harp ∧ ¬ drums)
    (want : cry)
    (quiet : silent → ¬ cry) : ¬ (¬ harp ∧ ¬ drums → silent) := by
  grind

/-! Isa.24.13 Isa.24.14 Isa.24.15 Isa.24.16 | israel | Where is praise heard after the comparison with gleaning?
A few remain as after vintage. Voices rise from the sea, the islands are called to honour the God of Israel, and praise is heard from the ends of the earth. One surviving voice beyond the city suffices to defeat a restriction of praise to the city. -/
theorem gleaning (praiseGodOf : Nat → Talmud.Person → Prop)
    (island inCity : Nat → Prop)
    (remote : ∃ p, island p ∧ praiseGodOf p Catalog.israel)
    (apart : ∀ p, island p → ¬ inCity p) : ¬ (∀ p, praiseGodOf p Catalog.israel → inCity p) := by
  grind

/-! Isa.24.17 Isa.24.18 Isa.24.19 Isa.24.20 |  | What outcomes remain for a person fleeing the first danger?
The fugitive falls into the pit. Whoever comes out is caught in the snare as the floodgates open and the earth shakes. If he either stays or escapes the pit, the two implications leave no path to freedom from both. -/
theorem snare (flees pit out trapped : Prop)
    (first : flees → pit)
    (second : pit → out → trapped) : flees → (pit ∧ ¬ out) ∨ trapped := by
  grind

/-! Isa.24.21 Isa.24.22 Isa.24.23 | jerusalem | When are the rulers visited again after being gathered?
Rulers above and kings below are brought together like prisoners. Many days separate confinement from the following visitation. The concluding glory on Sion supplies the location of the reign. No particular count of days is given. -/
theorem prison (gather visit : Nat)
    (reigns : Catalog.Entry → Prop)
    (interval : 1 < visit - gather)
    (seat : reigns Catalog.jerusalem) :
    reigns Catalog.jerusalem ∧ ∃ t, gather < t ∧ t < visit := by
  exact ⟨seat,gather+1,by omega⟩

/-! Isa.25.1 Isa.25.2 Isa.25.3 Isa.25.4 Isa.25.5 |  | Does the fall of a strong city remove every refuge from the needy?
The ancient counsel reduces fortifications to rubble. The same hymn calls God a refuge from whirlwind and heat. To infer loss of every shelter would require identifying that refuge with the ruined fortifications. -/
theorem wall (stands shelters : Nat → Prop)
    (city refuge : Nat)
    (ruin : ¬ stands city)
    (help : shelters refuge)
    (support : ∀ r, shelters r → stands r) :
    city ≠ refuge ∧ ¬ (¬ stands city → ¬ ∃ r, shelters r) := by
  grind

/-! Isa.25.6 Isa.25.7 Isa.25.8 Isa.25.9 |  | Does the promise about tears reach more than those already rejoicing?
The feast and the removal of the covering concern all peoples. Death is cast down and tears wiped from every face. If any one mourner were excluded from that last action, the universal promise would fail before the final acclamation. -/
theorem faces (face wiped mourns : Nat → Prop)
    (allFaces : ∀ p, face p → wiped p) : ¬ ∃ p, face p ∧ mourns p ∧ ¬ wiped p := by
  grind

/-! Isa.25.10 Isa.25.11 Isa.25.12 | moab | Does the swimmer comparison promise that Moab will escape?
The image describes the stretching out of hands. The surrounding claims concern the lowering of Moab and of high walls. Making the gesture sufficient for escape would conflict with the very lowering it accompanies if escape prevented that outcome. -/
theorem swimmer (low escape : Catalog.Entry → Prop)
    (stroke : Prop)
    (motion : stroke)
    (loss : low Catalog.moab)
    (safe : escape Catalog.moab → ¬ low Catalog.moab) : ¬ (stroke → escape Catalog.moab) := by
  grind

/-! Isa.26.1 Isa.26.2 Isa.26.3 Isa.26.4 | judah jerusalem | Whom does the song in Juda ask to admit to Sion?
The walls are for protection while the gates open for the just nation keeping truth. Hope is linked to peace. A citizen satisfying all three descriptions can enjoy peace inside the city without inferring that an open gate admits everyone. -/
theorem gates (songIn : Talmud.Person → Catalog.Entry → Prop)
    (enters : Nat → Catalog.Entry → Prop)
    (just truthful hopes peace : Nat → Prop)
    (place : songIn Catalog.judah Catalog.jerusalem)
    (gate : ∀ n, just n → truthful n → enters n Catalog.jerusalem)
    (rest : ∀ n, hopes n → peace n) :
    songIn Catalog.judah Catalog.jerusalem ∧ ∀ n, just n ∧ truthful n ∧ hopes n → enters n Catalog.jerusalem ∧ peace n := by
  exact ⟨place,fun n h => ⟨gate n h.1 h.2.1,rest n h.2.2⟩⟩

/-! Isa.26.5 Isa.26.6 Isa.26.7 Isa.26.8 Isa.26.9 |  | How does the height of the city change relative to the feet of the poor?
The lofty city is brought down to dust and the poor tread on it. The poem then follows the path of the just who wait for judgment. A single reference level for the feet makes the change in the city’s height strict. -/
theorem feet (former finalHeight feet : Nat)
    (lofty : feet < former)
    (trampled : finalHeight ≤ feet) : finalHeight < former ∧ 0 < former - finalHeight := by
  omega

/-! Isa.26.9 Isa.26.10 Isa.26.11 Isa.26.12 |  | What is the limitation of showing favour as a means of teaching justice?
The people learn when judgments are abroad. The wicked person shown favour still fails to learn and the song asks for peace. A single case of favour without learning precludes a guarantee for every recipient. -/
theorem pity (favoured learns : Nat → Prop)
    (caseOfWicked : ∃ p, favoured p ∧ ¬ learns p) : ¬ (∀ p, favoured p → learns p) := by
  grind

/-! Isa.26.13 Isa.26.14 Isa.26.15 Isa.26.19 |  | Must the petition against rising and the promise of rising concern the same people?
The first saying follows the mention of former rulers and the destruction of their memory. Verse 19 addresses “thy dead” and distinguishes the land of the giants. Interpreting the two groups separately permits the requested outcome for the first alongside the promise to the second. -/
theorem twoGroups (former yours : Nat → Prop)
    (apart : ∀ p, former p → ¬ yours p) :
    ∃ rises : Nat → Prop, (∀ p, former p → ¬ rises p) ∧ (∀ p, yours p → rises p) := by
  exact ⟨yours,apart,fun _ h => h⟩

/-! Isa.26.16 Isa.26.17 Isa.26.18 Isa.26.19 |  | Does travail by the people explain the promised raising of the slain?
The speakers sought help in distress and compare their pains to labour that produced wind. They expressly deny saving the earth by their efforts. The subsequent promise can hold while their labour remains ineffective. -/
theorem labour (labour savedByUs raised : Prop)
    (confession : labour ∧ ¬ savedByUs)
    (promise : raised) : ¬ (labour ∧ raised → savedByUs) := by
  grind

/-! Isa.26.20 Isa.26.21 |  | Can shutting the doors be read as an order never to leave?
The people are told to hide a little while until indignation passes. The visitation exposes the blood shed on the earth. An interval ending with the passing of indignation admits a schedule of concealment that has an endpoint. -/
theorem chamber (finish : Nat) :
    ∃ hidden : Nat → Prop, (∀ t, t < finish → hidden t) ∧ ∀ t, finish ≤ t → ¬ hidden t := by
  exact ⟨fun t => t < finish,fun _ h => h,fun _ h => Nat.not_lt.mpr h⟩

/-! Isa.27.1 | leviathan | Do two occurrences of Leviathan require two directory entries?
The name is repeated with two descriptions of the serpent before the clause about the creature in the sea. The descriptions can be indexed separately and still project to the same name. That editorial decision leaves the number of creatures open. -/
theorem serpent :
    let straight := (Catalog.leviathan,false)
  let crooked := (Catalog.leviathan,true)
  straight ≠ crooked ∧ straight.1 = crooked.1 := by
  decide

/-! Isa.27.2 Isa.27.3 Isa.27.4 Isa.27.5 Isa.27.6 | israel | When is the vineyard said to be guarded?
The singer promises drink for the vineyard and protection night and day. The alternatives of burning and making peace follow. Israel blossoms and fills the world with seed. In a two-period division, guarding both leaves no uncovered period. -/
theorem vine (guard : Bool → Prop)
    (blossoms : Talmud.Person → Prop)
    (night : guard false)
    (day : guard true)
    (bud : blossoms Catalog.israel) : blossoms Catalog.israel ∧ ¬ ∃ time, ¬ guard time := by
  refine ⟨bud,?_⟩
  rintro ⟨t,h⟩
  cases t <;> contradiction

/-! Isa.27.7 Isa.27.8 Isa.27.9 Isa.27.10 Isa.27.11 | israel | What would a standing altar show about the described removal of iniquity?
Questions about measure lead to the breaking of altar stones in the house of Jacob. The strong city is abandoned and its crop fails. If all altar stones are reduced to pieces in that image of removal, even one intact stone rules out its completion. -/
theorem stones (removed : Talmud.Person → Prop)
    (stone intact : Nat → Prop)
    (breaks : removed Catalog.israel → ∀ i, stone i → ¬ intact i) :
    (∃ i, stone i ∧ intact i) → ¬ removed Catalog.israel := by
  grind

/-! Isa.27.12 Isa.27.13 | israel euphrates brook-of-egypt assyria jerusalem egypt | Are the boundaries of gathering identical to the two places of exile?
The river and the torrent of Egypt delimit the gathering of the children of Israel. The trumpet summons the lost from Assyria and the outcasts from Egypt to Jerusalem. The two countries have one destination. Neither name is the river entry used for a boundary. -/
theorem trumpet (gather : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (comes : Catalog.Entry → Catalog.Entry → Prop)
    (limits : gather Catalog.israel Catalog.euphrates Catalog.«brook-of-egypt»)
    (call : comes Catalog.assyria Catalog.jerusalem ∧ comes Catalog.egypt Catalog.jerusalem) :
    gather Catalog.israel Catalog.euphrates Catalog.«brook-of-egypt» ∧ (∃ d, comes Catalog.assyria d ∧ comes Catalog.egypt d) ∧ Catalog.assyria ≠ Catalog.euphrates ∧ Catalog.egypt ≠ Catalog.«brook-of-egypt» := by
  exact ⟨limits,⟨_,call⟩,by decide⟩

/-! Isa.28.1 Isa.28.2 Isa.28.3 Isa.28.4 Isa.28.5 Isa.28.6 | ephraim | Which crown is trampled and which supplies judgment?
The fading flower and the first ripe fruit illustrate the vulnerability of the proud crown of Ephraim to the storm. The crown for the remnant is associated with judgment and strength. If the second abides while the first falls, the two roles cannot be one enduring crown. -/
theorem crowns (proud : Talmud.Person → Nat)
    (glory : Nat)
    (trampled : Nat → Prop)
    (down : trampled (proud Catalog.ephraim))
    (abides : ¬ trampled glory) : proud Catalog.ephraim ≠ glory := by
  grind

/-! Isa.28.7 Isa.28.8 Isa.28.9 Isa.28.10 Isa.28.11 Isa.28.12 Isa.28.13 |  | Why does hearing repeated commands fall short of finding rest?
Priest and prophet err in judgment. Repeated commands and a strange tongue surround the offer of rest to the weary. Refusal to hear means that even a repeated message can fail to produce acceptance. The ensuing fall is compatible with ample instruction. -/
theorem repetition (hearings : Nat)
    (accept rest : Prop)
    (many : 2 ≤ hearings)
    (refusal : ¬ accept)
    (respond : rest → accept) : ¬ (2 ≤ hearings → rest) := by
  grind

/-! Isa.28.14 Isa.28.15 Isa.28.16 Isa.28.17 Isa.28.18 Isa.28.19 | jerusalem | What observation defeats the rulers’ proposed protection from the overflowing scourge?
The rulers in Jerusalem claim that their league will prevent the scourge from reaching them. The reply places a stone in Sion, measures judgment, sweeps away the refuge and predicts the scourge will overtake them. One such passage defeats the claim about every passage. -/
theorem scourge (foundation : Catalog.Entry → Prop)
    (passes hits : Catalog.Entry → Nat → Prop)
    (stone : foundation Catalog.jerusalem)
    (reply : ∃ t, passes Catalog.jerusalem t ∧ hits Catalog.jerusalem t) :
    foundation Catalog.jerusalem ∧ ¬ (∀ t, passes Catalog.jerusalem t → ¬ hits Catalog.jerusalem t) := by
  grind

/-! Isa.28.20 Isa.28.21 Isa.28.22 | perazim-mount gibeon | What is the shortage in the bed and covering image?
Two cannot be accommodated together. The warning against mockery recalls the mountain of divisions and Gabaon. Even if either person could be sheltered alone, capacity for one leaves a shortfall for the pair. -/
theorem covering (recalls : Catalog.Entry → Prop)
    (casesBefore : recalls Catalog.«perazim-mount» ∧ recalls Catalog.gibeon)
    (capacity : Nat)
    (one : 1 ≤ capacity)
    (short : capacity < 2) :
    recalls Catalog.«perazim-mount» ∧ recalls Catalog.gibeon ∧ 2 - capacity = 1 := by
  exact ⟨casesBefore.1,casesBefore.2,by omega⟩

/-! Isa.28.23 Isa.28.24 Isa.28.25 Isa.28.26 Isa.28.27 Isa.28.28 Isa.28.29 |  | Can a single implement account for all the instruction to the farmer?
Ploughing gives way to several kinds of sowing. Gith is beaten with a rod and cummin with a staff, while bread corn is broken small. Even if both small seeds were grouped together, a rule requiring the heavy tool for every crop would contradict the exception for gith. -/
theorem threshing (heavy : Nat → Prop)
    (gith corn : Nat)
    (rod : ¬ heavy gith)
    (bread : heavy corn) : gith ≠ corn ∧ ¬ (∀ seed, heavy seed) := by
  grind

/-! Isa.29.1 Isa.29.2 Isa.29.3 Isa.29.4 Isa.29.5 Isa.29.6 | david jerusalem | Does the earlier capture by David exclude a later siege?
Ariel, the city David took, becomes the object of works of siege. Speech from the dust precedes the disruption of the surrounding multitude. Possession in David’s time gives no protection against a later encirclement. -/
theorem ariel (took : Talmud.Person → Catalog.Entry → Prop)
    (besieged : Catalog.Entry → Prop)
    (past : took Catalog.david Catalog.jerusalem)
    (trench : besieged Catalog.jerusalem) : ¬ (∀ c, took Catalog.david c → ¬ besieged c) := by
  grind

/-! Isa.29.7 Isa.29.8 | gentile jerusalem | What disappears when the thirsty dreamer wakes?
Eating and drinking in a dream leave the waking person empty. The comparison is applied to the multitude fighting against Sion. In this image a dream of success gives no guarantee that the object is in hand in the morning. -/
theorem dream (attacks : Catalog.Entry → Catalog.Entry → Prop)
    (dreams satisfied : Prop)
    (war : attacks Catalog.gentile Catalog.jerusalem)
    (sleep : dreams)
    (wake : ¬ satisfied) :
    attacks Catalog.gentile Catalog.jerusalem ∧ ¬ (dreams → satisfied) := by
  grind

/-! Isa.29.9 Isa.29.10 Isa.29.11 Isa.29.12 |  | Would breaking the seal remove both obstacles to reading?
The learned reader points to the seal. The other reader says he knows no letters. Treating ability and access as separate requirements makes it possible to remove the first obstacle while leaving the second in place. -/
theorem book (letters canRead : Bool → Prop)
    (condition : ∀ reader, canRead reader → letters reader)
    (difference : letters true ∧ ¬ letters false) : letters true ∧ ¬ canRead false := by
  grind

/-! Isa.29.13 Isa.29.14 Isa.29.15 Isa.29.16 |  | Which inference from outward speech fails before the potter’s image?
Honour by lips coexists with distance of heart. Hiding counsel and denying the maker’s understanding then appear as claims of the work against its maker. A speaker’s outward declaration therefore cannot certify the inner disposition. -/
theorem clay (lips near : Nat → Prop)
    (people : ∃ p, lips p ∧ ¬ near p) : ¬ (∀ p, lips p → near p) := by
  grind

/-! Isa.29.17 Isa.29.18 Isa.29.19 Isa.29.20 Isa.29.21 | lebanon israel | Which earlier obstacle to receiving the book is overcome in the new scene?
The change in Libanus is followed by hearing for the deaf and sight for the blind. The poor rejoice in the Holy One of Israel as the scorner is removed. A former inability to hear need no longer bar access to the words. -/
theorem bookHeard (changed : Catalog.Entry → Prop)
    (joyInHolyOneOf : Talmud.Person → Prop)
    (deaf hears : Nat → Prop)
    (country : changed Catalog.lebanon)
    (joy : joyInHolyOneOf Catalog.israel)
    (opening : ∃ p, deaf p ∧ hears p) :
    changed Catalog.lebanon ∧ joyInHolyOneOf Catalog.israel ∧ ¬ (∀ p, deaf p → ¬ hears p) := by
  grind

/-! Isa.29.22 Isa.29.23 Isa.29.24 | abraham israel | Who was redeemed and who is addressed in the assurance about shame?
The redeemer of Abraham addresses Jacob’s house. The sight of the children is followed by sanctification, understanding and instruction. Keeping the roles separate prevents a change of addressee when Abraham is mentioned. -/
theorem descendants (redeemed addresses : Nat → Talmud.Person → Prop)
    (speaker : Nat)
    (word : redeemed speaker Catalog.abraham ∧ addresses speaker Catalog.israel) :
    ∃ a b, a ≠ b ∧ redeemed speaker a ∧ addresses speaker b := by
  exact ⟨_,_,by decide,word⟩

/-! Isa.30.1 Isa.30.2 Isa.30.3 Isa.30.4 Isa.30.5 | zoan hanes pharaoh-h6547l egypt | What do the visits to Tanis and Hanes establish about the attempt to secure help?
The princes and messengers reach their destinations. Their plan relies on Pharao and the shadow of Egypt without seeking counsel. The stated lack of profit supplies a counterexample to the claim that a completed mission assures protection. -/
theorem envoys (visited protects : Catalog.Entry → Prop)
    (trusts : Talmud.Person → Catalog.Entry → Prop)
    (mission : visited Catalog.zoan ∧ visited Catalog.hanes)
    (hope : trusts Catalog.«pharaoh-h6547l» Catalog.egypt)
    (failure : ¬ protects Catalog.egypt) :
    ¬ (visited Catalog.zoan ∧ visited Catalog.hanes ∧ trusts Catalog.«pharaoh-h6547l» Catalog.egypt → protects Catalog.egypt) := by
  grind

/-! Isa.30.6 Isa.30.7 | negeb egypt | What is lost if costly gifts travel south and the expected aid has no value?
Treasure on the backs of animals crosses the dangerous south for a people unable to help. Valuing the aid from Egypt at zero, any positive cost of carriage through the Negeb increases the loss beyond the value of the gifts alone. -/
theorem loads (cost value : Catalog.Entry → Nat)
    (gifts : Nat)
    (journey : 0 < cost Catalog.negeb)
    (vain : value Catalog.egypt = 0) :
    gifts < gifts + cost Catalog.negeb - value Catalog.egypt := by
  omega

/-! Isa.30.8 Isa.30.9 Isa.30.10 Isa.30.11 | israel | Why is a written testimony useful when the hearers ask to be spared true visions?
An enduring record is ordered while the people ask the seers to turn aside and remove the Holy One of Israel from view. An inscription can remain available even where its first hearers are unwilling to listen. -/
theorem record (recorded refusesWordOf : Talmud.Person → Prop)
    (write : recorded Catalog.israel)
    (request : refusesWordOf Catalog.israel) : ¬ (∀ h, recorded h → ¬ refusesWordOf h) := by
  grind

/-! Isa.30.12 Isa.30.13 Isa.30.14 | israel | How small are the pieces in the Holy One of Israel’s comparison?
The collapsing wall gives way to the image of a broken vessel. No sherd can carry fire from the hearth or draw water from the pit. Even finding one fit for only one of the two purposes would contradict the stated extent of the breakage. -/
theorem sherd (warningTo : Talmud.Person → Prop)
    (sherd fire water : Nat → Prop)
    (word : warningTo Catalog.israel)
    (loss : ∀ s, sherd s → ¬ fire s ∧ ¬ water s) :
    warningTo Catalog.israel ∧ ¬ ∃ s, sherd s ∧ (fire s ∨ water s) := by
  grind

/-! Isa.30.15 Isa.30.16 Isa.30.17 | israel | What can the promise about returning quietly establish once the proposal is refused?
The Holy One of Israel links quiet return with safety. Horses are chosen instead, flight follows and the few left are likened to a mast on a mountain. The conditional alone does not entail destruction from refusal. That warning has its own place in the passage. -/
theorem horses (addresses : Talmud.Person → Prop)
    (word : addresses Catalog.israel) :
    addresses Catalog.israel ∧ ∃ turns quiet rescued : Prop, (turns ∧ quiet → rescued) ∧ ¬ turns ∧ rescued := by
  exact ⟨word,False,False,True,fun _ => trivial,id,trivial⟩

/-! Isa.30.18 Isa.30.19 Isa.30.20 Isa.30.21 Isa.30.22 | jerusalem | Does the promise to answer Jerusalem require an immediate end to scarcity?
The answer to the cry precedes spare bread and short water in the description. The teacher is visible, the warning about turning is heard and the idols are rejected. The combination gives no guarantee that those receiving guidance already have abundant provisions. -/
theorem teacher (answered sparse taught : Catalog.Entry → Prop)
    (response : answered Catalog.jerusalem)
    (portion : sparse Catalog.jerusalem)
    (guide : taught Catalog.jerusalem) : ¬ (∀ c, answered c → taught c → ¬ sparse c) := by
  grind

/-! Isa.30.23 Isa.30.24 Isa.30.25 Isa.30.26 |  | How much greater is the sevenfold light than the original measure?
Rain reaches the seed, animals eat and streams appear on the heights. Taking one ordinary day as the unit in the comparison, seven such units together exceed the original by six. This calculation describes the figure used in the day of healing. -/
theorem light (day newLight : Nat)
    (seven : newLight = 7 * day) : newLight - day = 6 * day ∧ (0 < day → day < newLight) := by
  omega

/-! Isa.30.27 Isa.30.28 Isa.30.29 Isa.30.30 Isa.30.31 Isa.30.32 Isa.30.33 | israel assyria topheth | Does hearing the same voice give everyone the same response?
Between the water rising to the neck and the torrent of brimstone at Topheth, a festival song is compared with an approach to the Mighty One of Israel. The Assyrian fears the rod. The song and the fear belong to distinct responses to the visitation. -/
theorem voices (songToMightyOneOf : Talmud.Person → Prop)
    (fears prepared : Catalog.Entry → Prop)
    (joy : songToMightyOneOf Catalog.israel)
    (rod : fears Catalog.assyria)
    (fire : prepared Catalog.topheth) :
    prepared Catalog.topheth ∧ ¬ (songToMightyOneOf Catalog.israel → ¬ fears Catalog.assyria) := by
  grind

/-! Isa.31.1 Isa.31.2 Isa.31.3 | egypt israel | Does the strength of Egyptian horses put the helper beyond the reach of the same fall?
The reliance on horses in Egypt is contrasted with seeking the Holy One of Israel. The helper falls and the helped person falls with him. If either were left standing, the described joint outcome could not have taken place. -/
theorem helper (trusts helpFalls : Catalog.Entry → Prop)
    (seeksHolyOneOf : Talmud.Person → Prop)
    (helpedFalls judgment : Prop)
    (plan : trusts Catalog.egypt ∧ ¬ seeksHolyOneOf Catalog.israel)
    (outcome : judgment → helpFalls Catalog.egypt ∧ helpedFalls) :
    trusts Catalog.egypt ∧ ¬ seeksHolyOneOf Catalog.israel ∧ (¬ helpFalls Catalog.egypt ∨ ¬ helpedFalls → ¬ judgment) := by
  grind

/-! Isa.31.4 Isa.31.5 | jerusalem | How do the lion and the flying birds relate to one another?
The lion does not yield at the clamour of shepherds. The birds in flight picture protection and deliverance. Both comparisons apply to the defence of Jerusalem, so assigning them to mutually exclusive places would be impossible. -/
theorem birds (lion birds : Catalog.Entry → Prop)
    (hill : lion Catalog.jerusalem)
    (city : birds Catalog.jerusalem) : ¬ (∀ p, lion p → ¬ birds p) := by
  grind

/-! Isa.31.6 Isa.31.7 Isa.31.8 Isa.31.9 | israel assyria jerusalem | What is excluded as the cause of Assyria’s fall?
The call to the children of Israel to return and put away idols precedes the fall by a sword explicitly distinguished from a human sword. The fire and furnace are located in Jerusalem. A sword in the account cannot by itself identify a human wielder. -/
theorem sword (called : Talmud.Person → Prop)
    (sword human furnace : Catalog.Entry → Prop)
    (plea : called Catalog.israel)
    (fall : sword Catalog.assyria ∧ ¬ human Catalog.assyria)
    (fire : furnace Catalog.jerusalem) :
    called Catalog.israel ∧ furnace Catalog.jerusalem ∧ ¬ (∀ c, sword c → human c) := by
  grind

end Bible.IsaiahCity

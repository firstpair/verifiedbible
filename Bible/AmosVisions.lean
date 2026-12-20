import Bible.Catalog

namespace Bible.AmosVisions

/-! Amo.1.1 | amos tekoa uzziah judah jeroboam-h3379h joash-h3101j israel | How far apart are the vision and the earthquake?
Amos dates his vision under two kings. The interval puts the intervening year strictly before the earthquake without assigning either reign an absolute date. -/
theorem dating (vision quake : Int)
    (gap : quake = vision + 2) : vision < vision + 1 ∧ vision + 1 < quake := by
  omega

/-! Amo.1.2 | jerusalem carmel-mount | Does the voice leave the summit green?
The voice from Jerusalem is followed by mourning pastures and a withered summit. Taking greenness to exclude withering rules out an unaffected summit. -/
theorem summit (voice green dry : Prop)
    (effect : voice → dry)
    (incompatible : green → ¬dry) : green → ¬voice := by
  exact fun g v => incompatible g (effect v)

/-! Amo.1.4 Amo.1.5 Amo.1.7 Amo.1.8 Amo.1.10 Amo.1.12 Amo.1.14 Amo.1.15 Amo.2.2 Amo.2.3 Amo.2.5 | damascus gaza tyre teman-h8487h rabbah moab judah hazael ben-hadad-h1130i bozrah jerusalem | How many fire announcements precede the address to Israel?
Follow the fire announcements at Damascus, Gaza, Tyre, Theman, Rabba, Moab and Juda. The wall of Rabba is the target in Ammon. The additional houses and rulers are part of the respective oracles. -/
theorem fires (targets : List (Sum Talmud.Person Catalog.Entry))
    (sequence : targets = [.inr Catalog.damascus,.inr Catalog.gaza,.inr Catalog.tyre,.inr Catalog.«teman-h8487h»,.inr Catalog.rabbah,.inr Catalog.moab,.inl Catalog.judah]) :
    targets.Nodup ∧ targets.length = 7 ∧ targets[4]? = some (.inr Catalog.rabbah) := by
  rw [sequence]
  decide

/-! Amo.1.7 Amo.1.8 | gaza ashdod ashkelon ekron philistia | Does the oracle stop at the wall of Gaza?
After the fire against Gaza the speech singles out three further cities before speaking of the remaining Philistines. -/
theorem cities : [Catalog.ashdod,Catalog.ashkelon,Catalog.ekron].eraseDups.length = 3 ∧ Catalog.gaza ∉ [Catalog.ashdod,Catalog.ashkelon,Catalog.ekron] := by
  decide

/-! Amo.2.7 Amo.2.8 Amo.2.13 Amo.2.14 Amo.2.15 Amo.2.16 |  | Which means of escape survives the charges of oppression?
After the wrongs against the poor and the image of the loaded cart, flight, strength and the horse all fail. The conclusion concerns these three proposed means of rescue. -/
theorem escape (speed strength horse : Prop)
    (slow : ¬speed)
    (weak : ¬strength)
    (caught : ¬horse) : ¬(speed ∨ strength ∨ horse) := by
  exact fun h => h.elim slow (fun r => r.elim weak caught)

/-! Amo.2.10 Amo.2.11 Amo.2.12 Amo.5.25 | egypt amorites nazirites israel | Does the desert question span the whole period of guidance?
The retrospective on guidance after Egypt mentions forty years before recalling the prophets and Nazarites. The later question about sacrifices covers the same duration and leaves the answer open. -/
theorem desert (led asked : Nat)
    (guidance : led = 40)
    (question : asked = 40) : led = asked := by
  omega

/-! Amo.3.1 Amo.3.6 Amo.3.7 Amo.3.8 | israel egypt | How does the argument move from divine action to prophecy?
The family brought out of Egypt hears examples of alarm and response. If revelation of the secret is speech to the prophet, action entails a prophetic response through that disclosure. -/
theorem disclosure (acts reveals speaks prophesies : Prop)
    (secret : acts → reveals)
    (word : reveals → speaks)
    (response : speaks → prophesies) : acts → prophesies := by
  exact fun a => response (word (secret a))

/-! Amo.3.9 Amo.3.13 Amo.3.14 Amo.3.15 | ashdod egypt samaria israel bethel | Where are the witnesses called to look?
The summons reaches Azotus and Egypt. Samaria is the place of observation before the call to testify and the threats against the altar at Bethel and the houses. -/
theorem witnesses (summons : Catalog.Entry → Catalog.Entry → Prop)
    (a : summons Catalog.ashdod Catalog.samaria)
    (e : summons Catalog.egypt Catalog.samaria) : ∃ city, summons Catalog.ashdod city ∧ summons Catalog.egypt city ∧ city ≠ Catalog.bethel := by
  exact ⟨Catalog.samaria,a,e,by decide⟩

/-! Amo.4.2 Amo.4.3 Amo.4.4 Amo.4.5 Amo.4.6 Amo.4.8 Amo.4.9 Amo.4.10 Amo.4.11 | bethel gilgal egypt sodom gomorrah | How often does the refusal to return recur?
After the warning about the breaches and the ironic invitation to worship, the refrain closes reports of hunger, thirst, crop losses, death and overthrow. Only the closing verses are counted. -/
theorem refrain (returns : Nat → Prop)
    (hunger : ¬returns 6)
    (thirst : ¬returns 8)
    (crops : ¬returns 9)
    (death : ¬returns 10)
    (ruin : ¬returns 11) : ∀ n, (n = 6 ∨ 8 ≤ n) → n ≤ 11 → ¬returns n := by
  intro n lo hi; have casesN : n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := (by omega); rcases casesN with rfl|rfl|rfl|rfl|rfl <;> assumption

/-! Amo.5.1 Amo.5.2 Amo.5.3 | israel | Do both cities retain the same proportion?
The lament pairs a thousand with a hundred and a hundred with ten. Both retain one tenth even though the larger city loses ten times as many. -/
theorem tenth : 100 * 10 = 1000 ∧ 10 * 10 = 100 ∧ 1000 - 100 = 10 * (100 - 10) := by
  decide

/-! Amo.5.4 Amo.5.5 Amo.5.21 | israel bethel gilgal beersheba | Can the command to seek be satisfied simply by visiting Bethel?
The promise of life accompanies seeking the Lord. The prohibition against seeking Bethel and the rejection of festivals prevent a rule requiring that visit of every obedient seeker. -/
theorem seek (seek visit live : Prop)
    (obedience : seek ∧ ¬visit)
    (promise : seek → live) : live ∧ ¬(seek → visit) := by
  exact ⟨promise obedience.1,fun h => obedience.2 (h obedience.1)⟩

/-! Amo.5.7 Amo.5.9 Amo.5.10 Amo.6.13 Amo.6.14 |  | Which term moves between the two accusations?
Amid rebuke at the gate and boasts of power, the first accusation turns judgment to wormwood. The second associates wormwood with the fruit of justice and bitterness with judgment. -/
theorem wormwood (first second : String → String)
    (early : first "judgment" = "wormwood")
    (late : second "judgment" = "bitterness") : first ≠ second := by
  intro h; rw [h, late] at early; contradiction

/-! Amo.5.25 Amo.5.26 Amo.5.27 | israel damascus | Is Damascus the endpoint of captivity?
The speech shifts from what was carried in the desert to being carried away beyond Damascus. Along that route the landmark is strictly before the destination. -/
theorem beyond (distance : Catalog.Entry → Nat)
    (endPoint : Catalog.Entry)
    (further : distance Catalog.damascus < distance endPoint) : endPoint ≠ Catalog.damascus := by
  intro h; subst endPoint; omega

/-! Amo.6.1 Amo.6.3 Amo.6.4 Amo.6.5 Amo.6.6 | jerusalem samaria david joseph | Does musical skill ensure concern for Joseph?
Those at ease enjoy fine couches and music compared to David’s while neglecting Joseph’s distress. Their example defeats an implication from musical enjoyment to concern. -/
theorem feast (music grief : Prop)
    (songs : music)
    (unmoved : ¬grief) : ¬(music → grief) := by
  exact fun h => unmoved (h songs)

/-! Amo.6.8 Amo.6.9 Amo.6.10 Amo.6.11 Amo.6.12 | israel | Does the smaller house escape the blow?
The oath against the city leads to a search for survivors and a command of silence. The final order strikes both sizes of house, though the damage is described differently. -/
theorem houses (hit : Bool → Prop)
    (great : hit true)
    (small : hit false) : ∀ size, hit size := by
  intro size; cases size <;> assumption

/-! Amo.7.1 Amo.7.2 Amo.7.3 Amo.7.4 Amo.7.5 Amo.7.6 | israel | Which two visions end in reprieve?
Amos pleads for small Jacob after the locusts and again at the consuming fire. The two withdrawals rule out either threatened outcome in that pair of visions. -/
theorem reprieve (locust fire : Prop)
    (first : ¬locust)
    (second : ¬fire) : ¬(locust ∨ fire) := by
  exact fun h => h.elim first second

/-! Amo.7.7 Amo.7.8 Amo.7.9 Amo.7.10 Amo.7.11 Amo.7.12 | amos amaziah-h0558j jeroboam-h3379h bethel israel judah | Does a sword against the royal house entail the king’s own death?
After the vision of the trowel the threat concerns Jeroboam’s house. Amasias reports a personal death before directing Amos to Juda. A possible blow to another member shows the extra inference. -/
theorem report (kinsman : Talmud.Person)
    (member : Talmud.Person → Prop)
    (other : member kinsman)
    (distinct : kinsman ≠ Catalog.«jeroboam-h3379h») : ∃ struck : Talmud.Person → Prop, (∃ p, member p ∧ struck p) ∧ ¬struck Catalog.«jeroboam-h3379h» := by
  exact ⟨fun p => kinsman = p,⟨kinsman,other,rfl⟩,distinct⟩

/-! Amo.8.1 Amo.8.2 Amo.8.3 Amo.7.7 Amo.7.8 | amos israel | What changes in the answer to the repeated question?
Amos first names a mason’s trowel and later a fruit hook. The second answer introduces the announcement of the end and the scene of silence. -/
theorem answers (answer : Nat → String)
    (wall : answer 7 = "trowel")
    (fruit : answer 8 = "hook") : answer 7 ≠ answer 8 := by
  rw [wall, fruit]; decide

/-! Amo.8.4 Amo.8.5 Amo.8.6 Amo.8.7 | sabbath israel | How do the two changes in the bargain affect the buyer?
The traders waiting for the sabbath to end shrink the measure and raise the price. Cross multiplication shows that a positive original measure now buys less grain per unit of silver. -/
theorem scales (old new price raised : Nat)
    (short : new < old)
    (more : price < raised) : new * price < old * raised := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right price (Nat.le_of_lt short)) (Nat.mul_lt_mul_of_pos_left more (by omega))

/-! Amo.8.9 Amo.8.13 Amo.8.14 | samaria dan beersheba | Does the oath avert the announced fall?
The day brings darkness at noon and thirst among the young. The oath takers fall without rising, which excludes a recovery that requires rising again. -/
theorem fall (swear rise recover : Prop)
    (doom : swear → ¬rise)
    (needed : recover → rise) : swear → ¬recover := by
  exact fun s r => doom s (needed r)

/-! Amo.9.1 Amo.9.2 | sheol | Can either vertical extreme provide escape?
The altar vision denies escape to survivors and then tests descent and ascent. Being retrieved from either extreme excludes hiding there beyond reach. -/
theorem height (down up reached : Prop)
    (under : down → reached)
    (above : up → reached) : ¬reached → ¬(down ∨ up) := by
  exact fun h d => h (d.elim under above)

/-! Amo.9.7 | israel egypt philistia caphtor syria kir-h7024b cush | How many distinct origins figure in the three journeys?
The comparison with the Ethiopians precedes three departures. The directory keys for the Douay readings Cappadocia and Cyrene here are Caphtor and Kir. -/
theorem origins : [Catalog.egypt,Catalog.caphtor,Catalog.«kir-h7024b»].eraseDups.length = 3 := by
  decide

/-! Amo.9.9 Amo.9.10 | israel | Does the image of sifting guarantee immunity to every sinner?
The sieve image precedes a warning against those who deny danger. A sinner covered by the sword warning is enough to refute universal immunity. -/
theorem sieve (sin fall : Nat → Prop)
    (warning : ∀ n, sin n → fall n)
    (someOne : ∃ n, sin n) : ¬(∀ n, ¬fall n) := by
  obtain ⟨n,h⟩ := someOne; exact fun safe => safe n (warning n h)

/-! Amo.9.13 Amo.9.14 Amo.9.15 | israel | How long does the final planting last?
Overlapping harvests and rebuilt cities lead to the promise against further uprooting. Any date after rebuilding and planting remains within that promise when planting precedes it. -/
theorem planting (plant later : Nat)
    (uprooted : Nat → Prop)
    (promise : ∀ t, plant ≤ t → ¬uprooted t)
    (order : plant ≤ later) : ∀ t, later ≤ t → ¬uprooted t := by
  exact fun t h => promise t (Nat.le_trans order h)

end Bible.AmosVisions

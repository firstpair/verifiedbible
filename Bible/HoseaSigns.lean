import Bible.Catalog

namespace Bible.HoseaSigns

/-! Hos.1.1 | hosea beeri-h0882h uzziah jotham ahaz hezekiah jeroboam-h3379h joash-h3101j judah israel | How many kings of Juda date the word to Osee?
The heading lists four kings of Juda and one of Israel. Beeri and Joas enter through parentage. Neither belongs to the four-name sequence. -/
theorem reigns : [Catalog.uzziah,Catalog.jotham,Catalog.ahaz,Catalog.hezekiah].eraseDups.length = 4 ∧ Catalog.«jeroboam-h3379h» ∉ [Catalog.uzziah,Catalog.jotham,Catalog.ahaz,Catalog.hezekiah] := by
  decide

/-! Hos.1.2 Hos.1.3 Hos.1.4 Hos.1.5 | hosea gomer-h1586h diblaim jezreel-h3157k jezreel jezreel-valley jehu israel | Does the naming of Gomer’s son merge three entries?
The child born after the command to Osee takes the name Jezrahel. The oracle also refers to blood at Jezrahel and to a bow broken in its valley. The directory distinguishes all three uses. -/
theorem jezrahel : [Catalog.«jezreel-h3157k».slug,Catalog.jezreel.slug,Catalog.«jezreel-valley».slug].eraseDups.length = 3 := by
  decide

/-! Hos.1.6 Hos.1.7 Hos.1.8 Hos.1.9 Hos.2.1 Hos.2.4 Hos.2.23 | lo-ruhamah lo-ammi judah israel | Can the negative names determine the last word about mercy and belonging?
The daughter is weaned before the son is born. The earlier withholding of mercy contrasts with the later address to the sister and the promise of mercy. The brothers likewise hear an affirmation of belonging. -/
theorem reversal (mercy people : Nat → Prop)
    (daughter : ¬mercy 1)
    (son : ¬people 1)
    (sister : mercy 2)
    (brothers : people 2) : ¬(mercy 1 ↔ mercy 2) ∧ ¬(people 1 ↔ people 2) := by
  exact ⟨fun h => daughter (h.mpr sister),fun h => son (h.mpr brothers)⟩

/-! Hos.2.10 Hos.2.11 Hos.2.12 Hos.2.13 Hos.2.17 | baal sabbath | Do the gifts attributed to lovers guarantee protection?
Vines and fig trees are called rewards, yet no lover can deliver her. The account goes on to remove the remembered names of Baalim. A claim of reward alone cannot secure deliverance. -/
theorem rewards (gift rescue : Prop)
    (claim : gift)
    (exposed : ¬rescue) : ¬(gift → rescue) := by
  exact fun h => exposed (h claim)

/-! Hos.2.18 Hos.2.19 Hos.2.20 |  | How often is the pledge of espousal made?
After the covenant with animals and the end of weapons, the pledge occurs twice in the verse on justice and once in the verse on faith. -/
theorem pledges (justice faith : Nat)
    (first : justice = 2)
    (second : faith = 1) : justice + faith = 3 := by
  omega

/-! Hos.2.21 Hos.2.22 | jezreel | Does the chain of hearing reach the crops through the earth?
The Lord hears the heavens, the heavens hear the earth, the earth hears the crops and the crops hear Jezrahel. This gives a four-step chain without assuming that hearing is transitive. -/
theorem chain (hears : String → String → Prop)
    (a : hears "Lord" "heavens")
    (b : hears "heavens" "earth")
    (c : hears "earth" "crops")
    (d : hears "crops" Catalog.jezreel.slug) : ∃ x y z, hears "Lord" x ∧ hears x y ∧ hears y z ∧ hears z Catalog.jezreel.slug := by
  exact ⟨_,_,_,a,b,c,d⟩

/-! Hos.3.1 Hos.3.2 Hos.3.3 Hos.3.4 Hos.3.5 | israel david teraphim | What is absent during the wait before seeking David?
The renewed command to love and the woman’s wait lead to a parallel interval for Israel. The six absences include two offices, two sacrificial terms and two objects. -/
theorem waiting : ["king","prince","sacrifice","altar","ephod",Catalog.teraphim.slug].eraseDups.length = 6 := by
  decide

/-! Hos.4.1 Hos.4.4 Hos.4.7 Hos.4.8 Hos.4.9 | israel | Can the priest claim exemption from the people’s reckoning?
The dispute over knowledge turns to priestly conduct and announces a visitation for both people and priest. A common rule applies to either role. -/
theorem reckoning (judged : Bool → Prop)
    (priest : judged true)
    (people : judged false) : ∀ role, judged role := by
  intro role; cases role <;> assumption

/-! Hos.4.12 Hos.4.16 Hos.4.17 Hos.4.18 Hos.5.3 Hos.5.4 | israel ephraim | Is knowledge reciprocal in the accusation against Ephraim?
Consultation of wood and attachment to idols precede the declaration that Ephraim is known while the people do not know their God. The relation fails symmetry on this pair. -/
theorem knowledge (knows : String → String → Prop)
    (seen : knows "Lord" Catalog.ephraim.slug)
    (blind : ¬knows Catalog.ephraim.slug "Lord") : ¬(∀ a b, knows a b → knows b a) := by
  exact fun h => blind (h _ _ seen)

/-! Hos.5.5 Hos.5.6 Hos.5.7 Hos.5.8 Hos.5.9 | israel judah ephraim gibeah ramah beth-aven benjamin | How many places receive the alarm?
After the fall and the unsuccessful search with flocks, the alarm moves through Gabaa, Rama and Bethaven. Benjamin is addressed as the warning of desolation follows. -/
theorem alarm : [Catalog.gibeah.slug,Catalog.ramah.slug,Catalog.«beth-aven».slug].eraseDups.length = 3 := by
  decide

/-! Hos.5.12 Hos.5.13 Hos.5.14 Hos.5.15 Hos.6.1 Hos.6.2 Hos.6.3 | ephraim judah | When does the appeal expect revival?
The images of decay and attack give way to withdrawal, return and healing. Counting the first day inclusively puts the third day two days after the start. -/
theorem revival (start third : Nat)
    (ordinal : third + 1 = start + 3) : third - start = 2 := by
  omega

/-! Hos.6.10 Hos.7.1 Hos.7.2 Hos.7.3 Hos.7.4 Hos.7.8 Hos.7.9 Hos.7.10 | israel ephraim samaria | Does exposure of wrongdoing entail awareness of loss?
The attempted healing exposes wrongdoing, and the oven image leads into the unturned cake. Ephraim loses strength without realizing it. Discovery by one observer need not imply recognition by another. -/
theorem cake (seen aware : Prop)
    (discovered : seen)
    (ignorance : ¬aware) : ¬(seen → aware) := by
  exact fun h => ignorance (h discovered)

/-! Hos.7.11 Hos.7.12 Hos.7.14 Hos.7.16 | ephraim egypt assyria | Which appeals are compared to a decoyed dove?
Calling Egypt and going to Assyria lead into the image of a net. The later howling and defective return distinguish such appeals from a wholehearted cry. -/
theorem dove (appeal : String → Prop)
    (call : appeal Catalog.egypt.slug)
    (go : appeal Catalog.assyria.slug) : ∃ x y, appeal x ∧ appeal y ∧ x ≠ y := by
  exact ⟨Catalog.egypt.slug,Catalog.assyria.slug,call,go,by decide⟩

/-! Hos.8.3 Hos.8.4 Hos.8.5 Hos.8.6 Hos.13.1 Hos.13.2 | israel samaria ephraim baal | What follows from the calf being a craftsman’s work?
After the rejection of good and unauthorized rulers comes the calf of Samaria. The later charge again speaks of manufactured images. Excluding crafted objects from deity excludes this calf. -/
theorem calf (made divine : Nat → Prop)
    (work : made 0)
    (rule : ∀ n, made n → ¬divine n) : ∃ n, made n ∧ ¬divine n := by
  exact ⟨0,work,rule 0 work⟩

/-! Hos.8.8 Hos.8.9 Hos.8.10 Hos.8.12 Hos.8.13 Hos.8.14 | israel ephraim assyria judah | Do alliances or sacrifices guarantee acceptance?
Israel hires allies yet faces gathering, treats the laws as foreign and offers sacrifices that are refused. Even the two actions together cannot guarantee acceptance. -/
theorem allies (hire offer accepted : Prop)
    (nations : hire)
    (flesh : offer)
    (refusal : ¬accepted) : ¬(hire ∧ offer → accepted) := by
  exact fun h => refusal (h ⟨nations,flesh⟩)

/-! Hos.9.2 Hos.9.3 Hos.9.4 Hos.9.5 | ephraim egypt assyria | What remains of the feast when both sources fail?
The floor and winepress fail before the questions about exile, offerings and the feast. Any provision requiring one of those sources fails with them. -/
theorem feast (floor press supplied : Prop)
    (grain : ¬floor)
    (wine : ¬press)
    (need : supplied → floor ∨ press) : ¬supplied := by
  exact fun h => (need h).elim grain wine

/-! Hos.9.7 Hos.9.8 Hos.9.9 Hos.10.9 Hos.10.10 | ephraim gibeah israel | Which earlier place recurs in the two charges?
The day of visitation and the watchman’s snare lead to a comparison with Gabaa. The later speech again dates sin from Gabaa before describing chastisement. -/
theorem gabaa (recalls : Nat → Catalog.Entry → Prop)
    (watch : recalls 9 Catalog.gibeah)
    (battle : recalls 10 Catalog.gibeah) : ∃ p, recalls 9 p ∧ recalls 10 p := by
  exact ⟨_,watch,battle⟩

/-! Hos.9.11 Hos.9.12 Hos.9.13 Hos.9.14 Hos.9.15 | ephraim tyre gilgal | Does raising children ensure keeping them?
The image of glory flying away is followed by a conditional loss even if children are reared. The comparison with Tyre and the charge at Galgal frame the lament over children. -/
theorem loss (rear keep : Prop)
    (warning : rear → ¬keep) : ¬(rear ∧ keep) := by
  exact fun h => warning h.1 h.2

/-! Hos.10.1 Hos.10.2 Hos.10.4 Hos.10.6 Hos.10.8 | israel assyria | Does increasing the altars secure their survival?
The fruitful vine multiplies altars. The divided heart and false covenant precede removal to Assyria and ruin of the high places. Increase is compatible with later loss. -/
theorem vine (early peak final : Nat)
    (growth : early < peak)
    (ruin : final = 0) : final < peak := by
  omega

/-! Hos.10.11 Hos.10.14 Hos.11.2 Hos.11.6 Hos.11.7 | ephraim judah israel | Does the trained heifer image end in freedom from the yoke?
The work of the heifer precedes the fall of fortresses. In the next chapter departure in response to calling and the sword in the cities lead to a yoke despite longing for return. -/
theorem yoke (longing bound : Prop)
    (hope : longing)
    (burden : bound) : ¬(longing → ¬bound) := by
  exact fun h => h hope burden

/-! Hos.11.8 Hos.11.9 | ephraim israel admah zeboiim | How many cities are invoked before the refusal to destroy?
Adama and Seboim are the two comparisons in the questions about Ephraim. The turn of heart follows both. -/
theorem cities : [Catalog.admah.slug,Catalog.zeboiim.slug].eraseDups.length = 2 := by
  decide

/-! Hos.11.12 Hos.12.1 Hos.12.8 Hos.12.9 Hos.12.10 | ephraim israel egypt | Does the boast of wealth cancel the accusation of deceit?
Denials and pursuit of wind precede the claim to blameless gain. The reminder of Egypt and the prophets answers the boast. Taking wealth and deceit together refutes a rule inferring innocence from wealth. -/
theorem gain (rich deceit : Prop)
    (claim : rich)
    (charge : deceit) : ¬(rich → ¬deceit) := by
  exact fun h => h claim charge

/-! Hos.12.3 Hos.12.4 Hos.12.5 Hos.12.12 Hos.12.13 Hos.12.14 | israel syria egypt ephraim | Which two lands mark different stages in the account of Jacob and Israel?
After recalling the struggle and the divine name the prophet contrasts Jacob’s flight to Syria with Israel’s departure from Egypt before returning to Ephraim’s provocation. -/
theorem journeys (fled left : String → Prop)
    (service : fled Catalog.syria.slug)
    (prophet : left Catalog.egypt.slug) : ∃ x y, fled x ∧ left y ∧ x ≠ y := by
  exact ⟨Catalog.syria.slug,Catalog.egypt.slug,service,prophet,by decide⟩

/-! Hos.13.4 Hos.13.5 Hos.13.6 Hos.13.7 Hos.13.8 | egypt israel | How does the pasture sequence lead to forgetting?
Care in the wilderness precedes fullness, elevation of heart and forgetting. The animal images follow that sequence. The inference uses both intervening steps. -/
theorem pasture (fed full proud forget : Prop)
    (food : fed → full)
    (heart : full → proud)
    (memory : proud → forget) : fed → forget := by
  exact fun h => memory (heart (food h))

/-! Hos.13.9 Hos.13.10 Hos.13.11 Hos.13.12 Hos.13.13 Hos.14.4 | israel ephraim assyria | Which proposed rescuers are ruled out?
The questions about a king who can be taken away lead into the labour image. The later confession renounces Assyria and horses. If none of the three saves, their disjunction also fails. -/
theorem rescue (king assyria horse : Prop)
    (noKing : ¬king)
    (noEmpire : ¬assyria)
    (noHorse : ¬horse) : ¬(king ∨ assyria ∨ horse) := by
  exact fun h => h.elim noKing (fun r => r.elim noEmpire noHorse)

/-! Hos.14.6 Hos.14.7 Hos.14.8 Hos.14.9 Hos.4.17 | israel lebanon ephraim | Does Ephraim’s earlier partnership with idols persist in the closing speech?
Dew, flowering and the wine of Libanus precede Ephraim’s disavowal of idols. The two statements about attachment require distinct moments. -/
theorem idols (attached : Nat → Prop) (early late : Nat)
    (before : attached early)
    (after : ¬attached late) : early ≠ late := by
  intro h; subst early; exact after before

end Bible.HoseaSigns

import Bible.Catalog
import Bible.HoseaAgreements

namespace Bible.HoseaHouses

/-! Hos.1.1 Hos.1.2 Hos.1.3 | beeri-h0882h hosea diblaim gomer-h1586h judah uzziah jotham ahaz hezekiah israel jeroboam-h3379h joash-h3101j | Which father and child in the opening date the prophecy rather than belong to the prophet’s household?
The book identifies Osee by Beeri, Gomer by Debelaim and the king Jeroboam by Joas. Grouping the pairs by their role keeps the king of Israel apart from the four kings of Judah. -/
theorem parents :
    let family := [(Catalog.«beeri-h0882h»,Catalog.hosea),(Catalog.diblaim,Catalog.«gomer-h1586h»)]
    let datedBy := [(Catalog.judah,Catalog.uzziah),(Catalog.judah,Catalog.jotham),(Catalog.judah,Catalog.ahaz),(Catalog.judah,Catalog.hezekiah),(Catalog.israel,Catalog.«jeroboam-h3379h»)]
    let pairs := family ++ [(Catalog.«joash-h3101j»,Catalog.«jeroboam-h3379h»)]
    (pairs.filter (fun x => (datedBy.map Prod.snd).contains x.2)) = [(Catalog.«joash-h3101j»,Catalog.«jeroboam-h3379h»)] ∧
    (datedBy.filter (fun x => x.1 == Catalog.judah)).length = 4 ∧ (pairs.flatMap (fun p => [p.1,p.2])).Nodup := by
  decide

/-! Hos.1.4 Hos.1.5 Hos.1.6 Hos.1.7 Hos.1.8 Hos.1.9 Hos.1.10 Hos.1.11 | jehu jezreel israel judah jezreel-h3157k lo-ruhamah lo-ammi | Which sign names follow Jezrahel, and which houses gather on the day of Jezrahel?
Jezrahel comes first with a sentence against the house of Jehu. The daughter called Without mercy precedes the boy called Not my people. Israel is compared to the sand of the sea and then joins Judah under one head on the day of Jezrahel. The shared word has separate personal and geographical uses. -/
theorem children (charged : Talmud.Person → Catalog.Entry → Prop)
    (gathered : Talmud.Person → Catalog.Entry → Prop)
    (blood : charged Catalog.jehu Catalog.jezreel)
    (one : gathered Catalog.israel Catalog.jezreel ∧ gathered Catalog.judah Catalog.jezreel) :
    let signs := [(Catalog.«jezreel-h3157k»,"Jezrahel"),(Catalog.«lo-ruhamah»,"Without mercy"),(Catalog.«lo-ammi»,"Not my people")]
    (signs.map Prod.fst).Nodup ∧ (signs.drop 1).map Prod.snd = ["Without mercy","Not my people"] ∧
    ∃ place, charged Catalog.jehu place ∧ gathered Catalog.israel place ∧ gathered Catalog.judah place := by
  exact ⟨by decide,by decide,_,blood,one⟩

/-! Hos.2.15 Hos.3.1 Hos.3.4 Hos.3.5 | achor-valley egypt israel david | How can a time without a king lead to the search for David?
The valley of Achor evokes hope and a song recalling the departure from Egypt. Israel is described first as lacking a king and later seeking David. Seeking a king and already having one are separate predicates. -/
theorem door (recalls : Catalog.Entry → Catalog.Entry → Prop)
    (rules seeks : Talmud.Person → Talmud.Person → Nat → Prop)
    (t u : Nat)
    (song : recalls Catalog.«achor-valley» Catalog.egypt)
    (wait : ¬ ∃ p, rules p Catalog.israel t)
    (turn : seeks Catalog.israel Catalog.david u) :
    recalls Catalog.«achor-valley» Catalog.egypt ∧ ∃ p, seeks Catalog.israel p u ∧ ¬ rules p Catalog.israel t := by
  exact ⟨song,_,turn,fun h => wait ⟨_,h⟩⟩

/-! Hos.4.1 Hos.4.15 Hos.4.16 Hos.5.1 Hos.5.3 Hos.5.5 Hos.5.8 | israel judah beth-aven benjamin gibeah ramah gilgal ramoth tabor-mount | Which destination on the forbidden journey is named again in the alarm to Benjamin?
Israel and Judah receive a warning against visiting Galgal and Bethaven. The net on Thabor and the snare indexed at Ramoth are distinct from the three stations of the alarm. The only repeated destination in the warning and the alarm is Bethaven. -/
theorem alarm (warns : Talmud.Person → Catalog.Entry → Prop)
    (hears : Talmud.Person → Catalog.Entry → Prop)
    (travel : ∀ p ∈ [Catalog.israel,Catalog.judah], warns p Catalog.«beth-aven»)
    (behind : hears Catalog.benjamin Catalog.«beth-aven») :
    let stops := [Catalog.gibeah,Catalog.ramah,Catalog.«beth-aven»]
    let visits := [Catalog.gilgal,Catalog.«beth-aven»]
    visits.filter (fun x => stops.contains x) = [Catalog.«beth-aven»] ∧
    [Catalog.ramoth,Catalog.«tabor-mount»].filter (fun x => stops.contains x) = [] ∧
    ∃ p, warns Catalog.judah p ∧ warns Catalog.israel p ∧ hears Catalog.benjamin p := by
  exact ⟨by decide,by decide,_,travel _ (by decide),travel _ (by decide),behind⟩

/-! Hos.5.5 Hos.5.9 Hos.5.10 Hos.5.11 Hos.5.12 Hos.5.13 Hos.5.14 Hos.6.4 | ephraim judah israel | Do the changing images reverse the order of Ephraim and Judah?
The proclamation to Israel compares the treatment of the two houses to a moth and decay, then a lioness and a young lion, then asks the same question of both before speaking of the dew. The labels change in the same two positions. -/
theorem moth :
    let images := [(Catalog.ephraim,"moth"),(Catalog.judah,"rottenness"),(Catalog.ephraim,"lioness"),(Catalog.judah,"lion’s whelp"),(Catalog.ephraim,"dew"),(Catalog.judah,"dew")]
    let houses := images.map Prod.fst
    houses.take 2 = (houses.drop 2).take 2 ∧ houses.take 2 = houses.drop 4 ∧
    (images.map Prod.snd).eraseDups.length = 5 ∧ Catalog.israel ∉ houses := by
  decide

/-! Hos.5.13 Hos.8.9 Hos.10.6 | tiglath-pileser ephraim assyria judah | Can the king to whom Ephraim sends be inferred to have the power to heal?
Douay calls the recipient the avenging king. STEP groups the royal title with Tiglath-pileser. Take this identification as a premise. The failed cure defeats an inference from the embassy or the later dispatch of a gift to a successful remedy. -/
theorem embassy (king : Talmud.Person)
    (reading : king = Catalog.«tiglath-pileser»)
    (sent : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (heals : Talmud.Person → Talmud.Person → Prop)
    (trip : sent Catalog.ephraim Catalog.assyria king)
    (failure : ¬ heals king Catalog.judah) :
    sent Catalog.ephraim Catalog.assyria Catalog.«tiglath-pileser» ∧ ¬ ∀ p, sent Catalog.ephraim Catalog.assyria p → heals p Catalog.judah := by
  exact ⟨reading ▸ trip,fun rule => failure (rule _ trip)⟩

/-! Hos.6.7 Hos.6.8 Hos.6.9 Hos.6.10 Hos.6.11 Hos.7.1 | israel adam judah ephraim samaria | When the speaker would heal Israel, what comes to light?
The comparison with Adam concerns a breach of covenant. Israel’s defilement and the separate reference to Judah lead into an attempted healing in which faults of Ephraim and Samaria are exposed. The discovery of a fault need not be its beginning. -/
theorem accusation (likeAdam : Talmud.Person → Talmud.Person → Prop)
    (harvest : Talmud.Person → Prop)
    (attempt guilty : Talmud.Person → Prop)
    (crime : Catalog.Entry → Prop)
    (comparison : likeAdam Catalog.israel Catalog.adam)
    (field : harvest Catalog.judah)
    (wish : attempt Catalog.israel)
    (disclosed : attempt Catalog.israel → guilty Catalog.ephraim ∧ crime Catalog.samaria) :
    likeAdam Catalog.israel Catalog.adam ∧ harvest Catalog.judah ∧ ¬ (attempt Catalog.israel → ¬ guilty Catalog.ephraim ∨ ¬ crime Catalog.samaria) := by
  have h := disclosed wish
  exact ⟨comparison,field,fun rule => (rule wish).elim (fun n => n h.1) (fun n => n h.2)⟩

/-! Hos.6.8 Hos.6.9 | gilead shechem | When does the same explanation account for the number and spacing of the refuge cities?
Use separate inputs for homicide at Gilead and on the road to Shechem. Given the same answer for those two regions, the equivalence proved from the Talmud’s two comparisons transfers from one region to the other. -/
theorem refuge (common : Catalog.Entry → Bool)
    (same : common Catalog.gilead = common Catalog.shechem) :
    Talmud.AmbushersOfGileadAndShechem.moreRefuge true (common Catalog.gilead) = true ↔
    Talmud.AmbushersOfGileadAndShechem.nearRefuge true (common Catalog.shechem) = true := by
  simpa only [same] using HoseaAgreements.refuge (common Catalog.gilead)

/-! Hos.7.8 Hos.7.9 Hos.7.10 Hos.7.11 Hos.8.2 Hos.8.3 Hos.8.8 Hos.8.9 Hos.8.11 Hos.8.13 Hos.8.14 | ephraim egypt assyria israel gentile judah | Do two foreign approaches amount to a return to the Lord?
Ephraim calls to Egypt and goes to Assyria. Israel’s cry to know God is followed by the charge of rejecting good. Judah builds fortified cities. Read the dove comparison against the denial of return. -/
theorem dove (calls goes : Talmud.Person → Catalog.Entry → Prop)
    (returns fortified : Talmud.Person → Prop)
    (among : Talmud.Person → Catalog.Entry → Prop)
    (cry : calls Catalog.ephraim Catalog.egypt)
    (flight : goes Catalog.ephraim Catalog.assyria)
    (scattered : among Catalog.israel Catalog.gentile)
    (cities : fortified Catalog.judah)
    (no : ¬ returns Catalog.israel) :
    among Catalog.israel Catalog.gentile ∧ fortified Catalog.judah ∧
    ¬ ((∃ house, calls house Catalog.egypt ∧ goes house Catalog.assyria) → returns Catalog.israel) := by
  exact ⟨scattered,cities,fun h => no (h ⟨_,cry,flight⟩)⟩

/-! Hos.8.5 Hos.8.6 Hos.10.1 Hos.10.5 Hos.10.6 Hos.10.7 Hos.10.8 Hos.10.9 Hos.10.15 | israel samaria beth-aven assyria bethel | Does the lament over the calf tell us where it was made or where it went?
A workman in Israel makes the object. Samaria mourns the loss of the cult at Bethaven and the gift goes to Assyria. The image of the king passing like froth concerns Samaria. The place of mourning and the destination of the object can therefore be distinguished. -/
theorem calf (made : Talmud.Person → Nat → Prop)
    (loss : Catalog.Entry → Catalog.Entry → Prop)
    (sent : Nat → Catalog.Entry → Prop)
    (fall : Catalog.Entry → Prop)
    (calf : Nat)
    (work : made Catalog.israel calf)
    (mourn : loss Catalog.samaria Catalog.«beth-aven»)
    (gift : sent calf Catalog.assyria)
    (froth : fall Catalog.samaria)
    (altar : fall Catalog.bethel) :
    ∃ city destination, loss city Catalog.«beth-aven» ∧ sent calf destination ∧ city ≠ destination ∧
    made Catalog.israel calf ∧ fall city ∧ fall Catalog.bethel := by
  exact ⟨_,_,mourn,gift,by decide,work,froth,altar⟩

/-! Hos.9.1 Hos.9.3 Hos.9.6 Hos.9.7 Hos.9.8 Hos.11.5 Hos.11.10 Hos.11.11 | ephraim egypt memphis israel assyria | Does an oracle against returning to Egypt rule out a return from Egypt?
Ephraim is described as going to Egypt, where Memphis is associated with burial. Another oracle denies a return there and mentions an Assyrian king. The promise about Israel names two points of departure. Directions and occasions must be kept separate. -/
theorem returns (arrives departs : Talmud.Person → Catalog.Entry → Nat → Prop)
    (burial : Catalog.Entry → Catalog.Entry → Prop)
    (t u v : Nat)
    (exile : arrives Catalog.ephraim Catalog.egypt t)
    (denied : ¬ arrives Catalog.ephraim Catalog.egypt u)
    (graves : burial Catalog.memphis Catalog.egypt)
    (bird : departs Catalog.israel Catalog.egypt v)
    (dove : departs Catalog.israel Catalog.assyria v) :
    t ≠ u ∧ burial Catalog.memphis Catalog.egypt ∧ departs Catalog.israel Catalog.assyria v ∧
    ¬ (¬ arrives Catalog.ephraim Catalog.egypt u → ¬ departs Catalog.israel Catalog.egypt v) := by
  exact ⟨fun h => denied (h ▸ exile),graves,dove,fun rule => rule denied bird⟩

/-! Hos.9.10 Hos.9.11 Hos.9.12 Hos.9.13 Hos.9.14 Hos.9.15 Hos.9.16 Hos.10.1 Hos.10.11 | israel ephraim tyre gilgal judah | Do favourable images establish lasting fruitfulness?
Israel once seemed like grapes. Ephraim appeared like Tyre in its beauty. After the charge at Galgal the root is described as dry. The vineyard and heifer images that follow assign different work to Ephraim, Judah and Jacob. The name Israel in the work list stands for Jacob. -/
theorem fruit (seen : Talmud.Person → Catalog.Entry → Prop)
    (charge : Catalog.Entry → Prop)
    (fruitful : Talmud.Person → Nat → Prop)
    (earlier later : Nat)
    (grapes : fruitful Catalog.israel earlier)
    (beauty : seen Catalog.ephraim Catalog.tyre)
    (fault : charge Catalog.gilgal)
    (dry : ¬ fruitful Catalog.ephraim later) :
    let work := [(Catalog.ephraim,"tread"),(Catalog.judah,"plough"),(Catalog.israel,"break the furrows")]
    (work.map Prod.fst).Nodup ∧ charge Catalog.gilgal ∧ fruitful Catalog.israel earlier ∧
    ¬ (∀ p, seen p Catalog.tyre → fruitful p later) := by
  exact ⟨by decide,fault,grapes,fun rule => dry (rule _ beauty)⟩

/-! Hos.10.14 | salmana-hosea shalmaneser beth-arbel | Which participant in the comparison is destroyed in the English and Russian readings?
Douay says that Salmana was destroyed. Russian makes Salman the attacker and Beth-arbel the object. STEP groups Shalman with Shalmaneser. Use that directory key for the attacker in the Russian comparison only. The two readings differ even without settling the historical identities. -/
theorem battle :
    let west := [("Salmana was destroyed",Catalog.«salmana-hosea»),("vastatus est Salmana",Catalog.«salmana-hosea»),("fu distrutto Salmana",Catalog.«salmana-hosea»)]
    let east := ("Салман разрушил Бет-Арбел",Catalog.shalmaneser,Catalog.«beth-arbel»)
    let victims : List (Sum Talmud.Person Catalog.Entry) := (west.map (fun p => .inl p.2)) ++ [.inr east.2.2]
    victims.eraseDups = [.inl Catalog.«salmana-hosea»,.inr Catalog.«beth-arbel»] ∧ .inl east.2.1 ∉ victims := by
  decide

/-! Hos.11.8 Hos.11.9 Hos.11.12 Hos.12.1 Hos.12.2 | admah zeboiim ephraim assyria egypt judah israel | Does a charge against Ephraim settle the extent of the sentence?
The address to Ephraim and Israel refuses the outcome evoked by Adama and Seboim. Both the contrast with Judah and the account of a treaty with Assyria and oil for Egypt leave the refusal intact. Treat complete destruction as the proposed comparison. -/
theorem limits (endLike : Talmud.Person → Catalog.Entry → Prop)
    (destroyed judged : Talmud.Person → Prop)
    (treaty oil : Talmud.Person → Catalog.Entry → Prop)
    (standard : ∀ p, endLike p Catalog.admah ∨ endLike p Catalog.zeboiim → destroyed p)
    (mercy : ¬ destroyed Catalog.ephraim)
    (deal : treaty Catalog.ephraim Catalog.assyria)
    (trade : oil Catalog.ephraim Catalog.egypt)
    (review : judged Catalog.judah ∧ judged Catalog.israel) :
    judged Catalog.judah ∧ judged Catalog.israel ∧ ∃ p, treaty p Catalog.assyria ∧ oil p Catalog.egypt ∧ ¬ endLike p Catalog.admah ∧ ¬ endLike p Catalog.zeboiim := by
  exact ⟨review.1,review.2,_,deal,trade,fun h => mercy (standard _ (.inl h)),fun h => mercy (standard _ (.inr h))⟩

/-! Hos.12.2 Hos.12.3 Hos.12.4 Hos.12.7 Hos.12.8 Hos.12.9 Hos.12.11 Hos.12.12 Hos.12.13 Hos.12.14 | israel bethel syria egypt canaan ephraim gilead gilgal | Do the memories of Jacob’s journey and Israel’s exodus describe a single departure?
The patriarch finds the speaker at Bethel and flees to Syria, whereas the people leave Egypt by a prophet. The contrast with the deceitful balance of Chanaan and Ephraim’s wealth precedes a warning about the altars at Galgal. Distinguish the two uses of Israel by the role of each place. -/
theorem memory (finds flees leaves : Talmud.Person → Catalog.Entry → Prop)
    (weights : Catalog.Entry → Prop)
    (rich : Talmud.Person → Prop)
    (idols vain : Catalog.Entry → Prop)
    (encounter : finds Catalog.israel Catalog.bethel)
    (service : flees Catalog.israel Catalog.syria)
    (exodus : leaves Catalog.israel Catalog.egypt)
    (balance : weights Catalog.canaan)
    (claim : rich Catalog.ephraim)
    (altars : idols Catalog.gilead → vain Catalog.gilgal) :
    finds Catalog.israel Catalog.bethel ∧ weights Catalog.canaan ∧ rich Catalog.ephraim ∧ (¬ vain Catalog.gilgal → ¬ idols Catalog.gilead) ∧
    ∃ a b, flees Catalog.israel a ∧ leaves Catalog.israel b ∧ a ≠ b := by
  exact ⟨encounter,balance,claim,fun h g => h (altars g),_,_,service,exodus,by decide⟩

/-! Hos.13.1 Hos.13.4 Hos.13.7 Hos.13.9 Hos.13.12 Hos.14.1 Hos.14.2 Hos.14.3 Hos.14.4 | israel egypt ephraim samaria assyria | How does the last prayer answer the danger in the way of the Assyrians?
The memory of Egypt introduces the assertion that there is no other saviour. The road in Douay is the way of the Assyrians. The hidden sin of Ephraim and warning to Samaria precede Israel’s response that Assyria cannot save. A promise of help from one source does not apply to every foreign power. -/
theorem help (knows : Talmud.Person → Catalog.Entry → Prop)
    (helps : Catalog.Entry → Talmud.Person → Prop)
    (hidden : Talmud.Person → Prop)
    (warning : Catalog.Entry → Prop)
    (memory : knows Catalog.israel Catalog.egypt)
    (fault : hidden Catalog.ephraim)
    (sentence : warning Catalog.samaria)
    (answer : ¬ helps Catalog.assyria Catalog.israel) :
    knows Catalog.israel Catalog.egypt ∧ hidden Catalog.ephraim ∧ warning Catalog.samaria ∧ ¬ ∀ k, helps k Catalog.israel := by
  exact ⟨memory,fault,sentence,fun h => answer (h _)⟩

/-! Hos.14.6 Hos.14.7 Hos.14.8 Hos.14.9 | israel ephraim lebanon | How many features of the new growth are compared with Lebanon?
First the roots, then the smell and finally the wine recall Lebanon. The blossoming lily, spreading olive and vine have separate roles. The promise to Israel ends with an address to Ephraim about the source of fruit. -/
theorem cedars (blooms renounces : Talmud.Person → Prop)
    (lily : blooms Catalog.israel)
    (idols : renounces Catalog.ephraim) :
    let comparisons := [(6,"root",Catalog.lebanon),(7,"smell",Catalog.lebanon),(8,"wine",Catalog.lebanon)]
    blooms Catalog.israel ∧ renounces Catalog.ephraim ∧ (comparisons.map (fun t => t.2.1)).eraseDups.length = 3 ∧
    (comparisons.map (fun t => t.2.2)).eraseDups = [Catalog.lebanon] := by
  exact ⟨lily,idols,by decide,by decide⟩

end Bible.HoseaHouses

import Bible.Catalog

namespace Bible.BaruchExile

/-! Bar.1.1 Bar.1.2 Bar.1.3 Bar.1.4 | baruch neriah maasias-baruch sedecias-baruch sedei-baruch helcias-baruch babylon sedi-river chaldea jerusalem | How is the author beside the river Sedi related to the first Helcias in the book?
The five successive fathers in the opening identify the writer, who also reads the book in Babylonia. Tagging the place of writing and the river of the reading with that person keeps the address of the audience distinct from Jerusalem, the city burned by the Chaldeans. -/
theorem ancestry (family : List Talmud.Person)
    (fathers : family = [Catalog.baruch,Catalog.neriah,Catalog.«maasias-baruch»,Catalog.«sedecias-baruch»,Catalog.«sedei-baruch»,Catalog.«helcias-baruch»])
    (writes : Talmud.Person → Catalog.Entry → Prop)
    (reads : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (burnt : Catalog.Entry → Catalog.Entry → Prop)
    (author : writes Catalog.baruch Catalog.babylon)
    (reading : reads Catalog.baruch Catalog.babylon Catalog.«sedi-river»)
    (fire : burnt Catalog.chaldea Catalog.jerusalem) :
    family.Nodup ∧ (family.zip family.tail).length = 5 ∧ family.getLast? = some Catalog.«helcias-baruch» ∧
    ∃ p city, family.head? = some p ∧ writes p city ∧ reads p city Catalog.«sedi-river» ∧
      burnt Catalog.chaldea Catalog.jerusalem ∧ city ≠ Catalog.jerusalem := by
  rw [fathers]
  exact ⟨by decide,by decide,rfl,Catalog.baruch,Catalog.babylon,rfl,author,reading,fire,by decide⟩

/-! Bar.1.3 Bar.1.6 Bar.1.7 Bar.1.8 Bar.1.9 | judah jehoiachin jehoiakim joakim-priest helcias-joakim salom-joakim jerusalem nebuchadnezzar babylon | Which Joakim receives the collection, and how does the place of receipt compare with the departure of the captives?
The father of Jechonias and the priest are recorded separately. The priest’s line reaches Salom through Helcias. The money goes to Jerusalem, the point from which Nabuchodonosor had taken Jechonias to Babylon. -/
theorem collection (father : Talmud.Person → Talmud.Person)
    (receives : Talmud.Person → Catalog.Entry → Prop)
    (carried : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (royalHouse : Talmud.Person → Talmud.Person → Prop)
    (judah : royalHouse Catalog.judah Catalog.jehoiachin)
    (royal : father Catalog.jehoiachin = Catalog.jehoiakim)
    (priest : father Catalog.«joakim-priest» = Catalog.«helcias-joakim»)
    (grand : father Catalog.«helcias-joakim» = Catalog.«salom-joakim»)
    (sent : receives Catalog.«joakim-priest» Catalog.jerusalem)
    (earlier : carried Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.babylon) :
    ∃ p city, royalHouse Catalog.judah Catalog.jehoiachin ∧ receives p city ∧ father (father p) = Catalog.«salom-joakim» ∧ p ≠ father Catalog.jehoiachin ∧
    carried Catalog.nebuchadnezzar Catalog.jehoiachin city Catalog.babylon := by
  refine ⟨Catalog.«joakim-priest»,Catalog.jerusalem,judah,sent,?_,?_,earlier⟩
  · rw [priest,grand]
  · rw [royal]; decide

/-! Bar.1.1 Bar.1.7 Bar.1.8 | zedekiah josiah judah sivan sedecias-baruch helcias-baruch helcias-joakim | Does the name Sedecias in the opening line identify the maker of the silver vessels?
The writer’s ancestral list includes a Sedecias. The vessels due back in Juda on the tenth of Sivan are associated with Sedecias son of Josias. The two records and the two occurrences of Helcias stay separate. -/
theorem roles (father : Talmud.Person → Talmud.Person)
    (maker : Talmud.Person)
    (appointment : Talmud.Person → Nat → Catalog.Entry → Prop)
    (silver : maker = Catalog.zedekiah)
    (son : father Catalog.zedekiah = Catalog.josiah)
    (due : appointment Catalog.judah 10 Catalog.sivan) :
    father maker = Catalog.josiah ∧ appointment Catalog.judah 10 Catalog.sivan ∧
    maker ≠ Catalog.«sedecias-baruch» ∧ Catalog.«helcias-baruch» ≠ Catalog.«helcias-joakim» := by
  rw [silver]
  exact ⟨son,due,by decide,by decide⟩

/-! Bar.1.6 Bar.1.7 Bar.1.10 | jerusalem | Can the collection exceed the contributors’ combined means?
The money sent for offerings is collected according to each person’s power. In a two-contributor model, each contribution bounded by its donor’s means yields the corresponding bound on the sum. -/
theorem means (a b x y : Nat)
    (first : a ≤ x)
    (second : b ≤ y) : a + b ≤ x + y := by
  omega

/-! Bar.1.11 Bar.1.12 Bar.1.13 Bar.1.14 | babylon nebuchadnezzar belshazzar | Would prayers only for the rulers of Babylon meet the senders’ request?
The senders request prayer for Nabuchodonosor and his son Balthasar, then for themselves. A list confined to the two rulers would omit the senders. The roles here follow Baruch’s wording. -/
theorem prayer (asked : Catalog.Entry → Option Talmud.Person → Prop)
    (king : asked Catalog.babylon (some Catalog.nebuchadnezzar))
    (son : asked Catalog.babylon (some Catalog.belshazzar))
    (senders : asked Catalog.babylon none) :
    (∀ p ∈ [Catalog.nebuchadnezzar,Catalog.belshazzar], asked Catalog.babylon (some p)) ∧
    ¬ (∀ q, asked Catalog.babylon q → ∃ p, q = some p) := by
  constructor
  · simp [king,son]
  · intro all
    obtain ⟨p,h⟩ := all none senders
    contradiction

/-! Bar.1.15 Bar.1.16 Bar.1.17 Bar.1.18 Bar.2.5 Bar.2.6 Bar.2.7 | judah jerusalem | Who shares in the confession repeated after the account of subjection?
The speakers include all Juda and the inhabitants of Jerusalem in the shame. Read the renewed first-person confession as including the same people. Anyone identified by either description then falls under both confessions. -/
theorem confession (tribe : Talmud.Person → Nat → Prop)
    (inCity : Catalog.Entry → Nat → Prop)
    (ashamed : Nat → Nat → Prop)
    (opening : ∀ n, tribe Catalog.judah n ∨ inCity Catalog.jerusalem n → ashamed 1 n)
    (repeatVoice : ∀ n, ashamed 1 n → ashamed 2 n) :
    ∀ n, tribe Catalog.judah n ∨ inCity Catalog.jerusalem n → ∀ c ∈ [1,2], ashamed c n := by
  intro n group
  have first := opening n group
  simp [first,repeatVoice n first]

/-! Bar.1.19 Bar.1.20 Bar.1.21 Bar.1.22 Bar.2.1 Bar.2.2 Bar.2.3 Bar.2.4 | egypt moses israel judah jerusalem | How can a single warning link the departure from Egypt with later distress in Jerusalem?
The speakers trace disobedience back to Egypt and recall a warning through Moses. They identify its fulfillment in Jerusalem. Under this identification the warning addressed to Israel and Juda reaches the same event, with no need for a separate lawgiver. -/
theorem warning (warned : Talmud.Person → Talmud.Person → Nat → Prop)
    (sinceExit : Catalog.Entry → Nat → Prop)
    (fulfilled : Catalog.Entry → Nat → Prop)
    (words : Nat)
    (departure : sinceExit Catalog.egypt words)
    (first : warned Catalog.moses Catalog.israel words)
    (second : warned Catalog.moses Catalog.judah words)
    (seen : fulfilled Catalog.jerusalem words) :
    ∃ w, sinceExit Catalog.egypt w ∧ (∀ group ∈ [Catalog.israel,Catalog.judah], warned Catalog.moses group w) ∧ fulfilled Catalog.jerusalem w := by
  exact ⟨words,departure,by simp [first,second],seen⟩

/-! Bar.2.8 Bar.2.9 Bar.2.10 Bar.2.11 Bar.2.12 Bar.2.13 Bar.2.14 Bar.2.15 Bar.2.16 | egypt israel | What name connects deliverance from Egypt with the present prayer?
The people who recall the exodus ask that the whole earth recognize whose name is called on Israel and its posterity. The model connects the group in that petition with the one delivered. -/
theorem plea (broughtOut : Talmud.Person → Catalog.Entry → Prop)
    (calledUpon : Talmud.Person → Prop)
    (ancestors people : Talmud.Person)
    (past : broughtOut ancestors Catalog.egypt)
    (present : calledUpon people)
    (first : ancestors = Catalog.israel)
    (second : people = Catalog.israel) :
    ∃ group, broughtOut group Catalog.egypt ∧ calledUpon group := by
  rw [first] at past
  rw [second] at present
  exact ⟨_,past,present⟩

/-! Bar.2.17 Bar.2.18 Bar.2.19 Bar.2.20 |  | Can a sorrowful soul still give glory?
The prayer distinguishes a living soul bowed down by hunger from the dead who give no glory. The plea also disclaims reliance on ancestral merit. Giving glory excludes membership in the first verse’s class of the dead. -/
theorem glory (dead praise : Nat → Prop)
    (silence : ∀ p, dead p → ¬praise p)
    (soul : ∃ p, praise p) : ∃ p, praise p ∧ ¬dead p := by
  obtain ⟨p,h⟩ := soul; exact ⟨p,h,fun d => silence p d h⟩

/-! Bar.2.21 Bar.2.22 Bar.2.23 Bar.2.24 Bar.2.25 Bar.2.26 | babylon judah jerusalem israel | Which branch of the warning about the king of Babylon does the confession select?
The warning contrasts service with expulsion from the cities of Juda and Jerusalem. The confession supplies refusal. The consequent applies to both locations. The lament also names the houses of Israel and Juda in connection with the temple. -/
theorem remain (serve : Catalog.Entry → Prop)
    (leaveCities house : Talmud.Person → Prop)
    (leaveCity : Catalog.Entry → Prop)
    (warning : ¬ serve Catalog.babylon → leaveCities Catalog.judah ∧ leaveCity Catalog.jerusalem)
    (refused : ¬ serve Catalog.babylon)
    (temple : house Catalog.israel ∧ house Catalog.judah) :
    leaveCity Catalog.jerusalem ∧ ∃ p, house p ∧ leaveCities p ∧ p ≠ Catalog.israel := by
  obtain ⟨towns,city⟩ := warning refused
  exact ⟨city,Catalog.judah,temple.2,towns,by decide⟩

/-! Bar.2.27 Bar.2.28 Bar.2.29 Bar.2.30 Bar.2.31 Bar.2.32 Bar.2.33 | moses israel | Does the prediction of refusal contradict the later promise of hearing?
The account attributed to Moses speaks of Israel first refusing to hear and then receiving ears to hear during captivity. If both descriptions hold of that people, the two occasions cannot be the same. -/
theorem ears (hears : Talmud.Person → Nat → Prop)
    (writes : Talmud.Person → Talmud.Person → Prop)
    (law : writes Catalog.moses Catalog.israel)
    (before later : Nat)
    (refusal : ¬ hears Catalog.israel before)
    (promise : hears Catalog.israel later) :
    ∃ p, writes Catalog.moses p ∧ ¬ hears p before ∧ hears p later ∧ before ≠ later := by
  refine ⟨Catalog.israel,law,refusal,promise,?_⟩
  intro eq
  subst before
  exact refusal promise

/-! Bar.2.34 Bar.2.35 | abraham isaac israel | How many names accompany the oath behind the return?
The oath names Abraham, Isaac and Jacob. The final covenant promises permanence for the returned people. The directory uses Israel for Jacob, so counting the later form again would add no fourth patriarch. -/
theorem oath : [Catalog.abraham,Catalog.isaac,Catalog.israel,Catalog.israel].eraseDups.length = 3 := by
  decide

/-! Bar.3.1 Bar.3.2 Bar.3.3 Bar.3.4 Bar.3.5 Bar.3.6 Bar.3.7 Bar.3.8 | israel | Can the appeal for mercy be restricted to the generation of the parents?
The prayer addressed to the God of Israel includes two generations and then asks that earlier offences no longer be remembered. Recording the children separately shows what a request confined to the fathers would miss. -/
theorem exile (petition : Talmud.Person → Nat → Prop)
    (fathers : petition Catalog.israel 0)
    (children : petition Catalog.israel 1) :
    (∀ g ∈ [0,1], petition Catalog.israel g) ∧ ¬ (∀ g, petition Catalog.israel g → g = 0) := by
  constructor
  · simp [fathers,children]
  · exact fun only => (by decide : (1 : Nat) ≠ 0) (only 1 children)

/-! Bar.3.9 Bar.3.10 Bar.3.11 Bar.3.12 Bar.3.13 Bar.3.14 Bar.3.15 | israel | What can Israel’s exile show about the path to peace?
The speaker addresses Israel, asks about life abroad and recalls the abandoned fountain of wisdom. If living among enemies is incompatible with lasting peace, the conditional in verse thirteen rules out having walked in that way. -/
theorem peace (abroad walked peace : Talmud.Person → Prop)
    (captivity : abroad Catalog.israel)
    (loss : ∀ p, abroad p → ¬ peace p)
    (promise : walked Catalog.israel → peace Catalog.israel) :
    ¬ walked Catalog.israel ∧ ∃ p, abroad p ∧ ¬ peace p := by
  have no := loss _ captivity
  exact ⟨mt promise no, _, captivity, no⟩

/-! Bar.3.16 Bar.3.17 Bar.3.18 Bar.3.19 Bar.3.20 Bar.3.21 Bar.3.22 Bar.3.23 | canaan teman-h8487h merrha-place hagar | Does a search for wisdom imply the discovery of its way?
The text distinguishes Chanaan and Theman, where wisdom was not found, from the searches by the children of Agar and the merchants. Theman occurs in both descriptions. A failed search there suffices to disprove the implication. -/
theorem merchants (heard seen trade know : Catalog.Entry → Prop)
    (seek find : Talmud.Person → Prop)
    (report : ¬ heard Catalog.canaan)
    (unseen : ¬ seen Catalog.«teman-h8487h»)
    (merchants : ∀ p ∈ [Catalog.«merrha-place»,Catalog.«teman-h8487h»], trade p ∧ ¬ know p)
    (children : seek Catalog.hagar ∧ ¬ find Catalog.hagar) :
    ¬ heard Catalog.canaan ∧ (∃ p, ¬ seen p ∧ trade p ∧ ¬ know p) ∧ ¬ (∀ p, seek p → find p) := by
  exact ⟨report, ⟨Catalog.«teman-h8487h»,unseen,merchants _ (by simp)⟩,fun rule => children.2 (rule _ children.1)⟩

/-! Bar.3.24 Bar.3.25 Bar.3.26 Bar.3.27 Bar.3.28 | israel | Could strength alone answer Israel’s question about wisdom?
The account addressed to Israel recalls the might of the giants, their lack of wisdom and their fate. If failure to find wisdom accounts for their loss, any mighty example in the account refutes survival by might alone. -/
theorem giants (told : Talmud.Person → Nat → Prop)
    (mighty wise perished : Nat → Prop)
    (report : ∃ g, told Catalog.israel g ∧ mighty g ∧ ¬ wise g)
    (reason : ∀ g, told Catalog.israel g → ¬ wise g → perished g) :
    ¬ (∀ g, mighty g → ¬ perished g) := by
  obtain ⟨g,mentioned,strong,lost⟩ := report
  exact fun guarantee => guarantee g strong (reason g mentioned lost)

/-! Bar.3.29 Bar.3.30 Bar.3.31 Bar.3.32 Bar.3.33 Bar.3.36 Bar.3.37 Bar.3.38 | israel | Do the two names of the recipient require two expeditions in search of wisdom?
The questions about ascending to heaven and crossing the sea give way to a gift. The directory identifies Jacob the servant and Israel the beloved with one person. Given that identification, both descriptions have one recipient, even if no human expedition succeeds. -/
theorem voyage (ascend cross gift know : Talmud.Person → Prop)
    (sky : ¬ ∃ p, ascend p)
    (sea : ¬ ∃ p, cross p)
    (given : gift Catalog.israel)
    (learn : ∀ p, gift p → know p)
    (names : List (String × Talmud.Person))
    (poem : names = [("Jacob",Catalog.israel),("Israel",Catalog.israel)]) :
    (names.map Prod.snd).eraseDups = [Catalog.israel] ∧
    ∃ p, know p ∧ ¬ ascend p ∧ ¬ cross p := by
  rw [poem]
  exact ⟨by decide,Catalog.israel,learn _ given,fun h => sky ⟨_,h⟩,fun h => sea ⟨_,h⟩⟩

/-! Bar.4.1 Bar.4.2 Bar.4.3 Bar.4.4 | israel | Can the two ways in the opening contrast yield opposite outcomes for the same Israel?
The book is addressed to Jacob and then to Israel. Under the single catalog identity, keeping the law leads to life and abandoning it leads to the opposite outcome. The conjunction of those choices is inconsistent under the stated rules. -/
theorem law (keep forsake live : Talmud.Person → Prop)
    (life : ∀ p, keep p → live p)
    (death : ∀ p, forsake p → ¬ live p) :
    ¬ (keep Catalog.israel ∧ forsake Catalog.israel) := by
  exact fun h => death _ h.2 (life _ h.1)

/-! Bar.4.5 Bar.4.6 Bar.4.7 Bar.4.8 Bar.4.9 | israel gentile jerusalem | Does the sale to the nations imply that Israel was meant for destruction?
The passage addresses Israel as a people brought up by Jerusalem and describes the sale as punishment. It expressly excludes destruction as the purpose. Under these premises no general rule can turn every such sale into a purpose to destroy. -/
theorem sold (sold : Talmud.Person → Catalog.Entry → Prop)
    (nursed : Catalog.Entry → Talmud.Person → Prop)
    (destruction : Talmud.Person → Prop)
    (delivery : sold Catalog.israel Catalog.gentile)
    (care : nursed Catalog.jerusalem Catalog.israel)
    (purpose : ¬ destruction Catalog.israel) :
    ¬ (∀ p, nursed Catalog.jerusalem p → sold p Catalog.gentile → destruction p) := by
  exact fun rule => purpose (rule _ care delivery)

/-! Bar.4.10 Bar.4.11 Bar.4.12 Bar.4.13 Bar.4.14 Bar.4.15 Bar.4.16 Bar.4.23 Bar.4.24 | jerusalem | Does Jerusalem name two different groups of witnesses to the captivity and salvation?
The people living near Sion are asked to remember the captivity. The promise says that the same neighbours will see salvation. If the call reaches at least one neighbour, there is a witness to both scenes in that reading. -/
theorem neighbours (near : Catalog.Entry → Nat → Prop)
    (saw willSee : Nat → Prop)
    (audience : ∃ n, near Catalog.jerusalem n)
    (memory : ∀ n, near Catalog.jerusalem n → saw n)
    (promise : ∀ n, near Catalog.jerusalem n → willSee n) :
    ∃ n, near Catalog.jerusalem n ∧ saw n ∧ willSee n := by
  obtain ⟨n,h⟩ := audience
  exact ⟨n,h,memory _ h,promise _ h⟩

/-! Bar.4.17 Bar.4.18 Bar.4.19 Bar.4.20 Bar.4.21 Bar.4.22 Bar.4.25 Bar.4.26 Bar.4.27 Bar.4.28 Bar.4.29 | jerusalem | How much greater is the search after returning?
The mother describes her inability to help, puts on mourning and urges patience on rough paths. The appeal to seek ten times as much implies a strict increase for a positive starting measure. -/
theorem tenfold (before after : Nat)
    (effort : 0 < before)
    (returning : after = 10 * before) : before < after ∧ after - before = 9 * before := by
  omega

/-! Bar.4.30 Bar.4.31 Bar.4.32 Bar.4.33 Bar.4.34 Bar.4.35 | jerusalem | What reverses for the city that rejoiced over Jerusalem?
The city delighted in Jerusalem’s fall and is then threatened with grief over its own desolation. In this reading the two occasions have different responses by the very same city. -/
theorem rejoicing (city : Catalog.Entry)
    (joyOver : Catalog.Entry → Catalog.Entry → Prop)
    (glad : joyOver city Catalog.jerusalem)
    (grief : ¬ joyOver city city) :
    city ≠ Catalog.jerusalem ∧ ¬ ∀ p, joyOver p Catalog.jerusalem → joyOver p p := by
  refine ⟨?_,fun rule => grief (rule _ glad)⟩
  intro eq
  subst city
  exact grief glad

/-! Bar.4.36 Bar.4.37 Bar.5.1 Bar.5.2 Bar.5.3 Bar.5.4 Bar.5.5 Bar.5.6 | jerusalem | Does looking east restrict the returning children to one direction?
The call to Jerusalem to look east occurs twice. The two lines about gathering reach from east to west. The two commands thus use one direction even though the description of the gathering names two. -/
theorem east (look : Catalog.Entry → Nat → String)
    (first : look Catalog.jerusalem 4 = "east")
    (second : look Catalog.jerusalem 5 = "east")
    (bounds : Catalog.Entry → List String)
    (gathering : bounds Catalog.jerusalem = ["east","west"]) :
    look Catalog.jerusalem 4 = look Catalog.jerusalem 5 ∧
    ∃ direction ∈ bounds Catalog.jerusalem, direction ≠ look Catalog.jerusalem 5 := by
  rw [first,second,gathering]
  exact ⟨rfl,"west",by decide,by decide⟩

/-! Bar.5.7 Bar.5.8 Bar.5.9 | israel | How much of the original difference in height remains when mountains and valleys meet the road?
Take the common elevation as that of the road for Israel’s return. The descent from the peak and the rise from the valley are nonnegative, and together they account for the entire difference in height. -/
theorem level (valley peak : Int)
    (road : Talmud.Person → Int)
    (low : valley ≤ road Catalog.israel)
    (high : road Catalog.israel ≤ peak) :
    0 ≤ peak - road Catalog.israel ∧ 0 ≤ road Catalog.israel - valley ∧
    peak - valley = (peak - road Catalog.israel) + (road Catalog.israel - valley) := by
  omega

/-! Bar.6.1 Bar.6.2 Bar.6.3 Bar.6.4 Bar.6.5 Bar.6.6 | nebuchadnezzar babylon gentile | Does the fear inspired by a procession establish a duty to worship its images?
The warning describes the captivity under Nabuchodonosor. In Babylon, the nations fear the images. The command reserves worship for the Lord. Any other image that inspires fear is a counterexample to deriving a duty from that fear. -/
theorem procession (exile : Talmud.Person → Catalog.Entry → Prop)
    (fears : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (worship : Nat → Prop)
    (image lord : Nat)
    (carried : exile Catalog.nebuchadnezzar Catalog.babylon)
    (crowd : fears Catalog.gentile Catalog.babylon image)
    (only : ∀ p, worship p → p = lord)
    (different : image ≠ lord) :
    ∃ place, exile Catalog.nebuchadnezzar place ∧ ¬ (∀ p, fears Catalog.gentile place p → worship p) := by
  exact ⟨Catalog.babylon,carried,fun rule => different (only _ (rule _ crowd))⟩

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

/-! Bar.6.35 Bar.6.36 Bar.6.37 Bar.6.38 Bar.6.39 Bar.6.40 Bar.6.41 | chaldea bel | Does the Chaldeans’ appeal to Bel establish his ability to grant speech?
The appeal asks the image to give a man the power of speech. If the giver must first be able to speak, the image’s silence defeats the inference from a petition to its fulfillment. -/
theorem speech (ask : Catalog.Entry → Catalog.Entry → Prop)
    (speaks grants : Catalog.Entry → Prop)
    (request : ask Catalog.chaldea Catalog.bel)
    (silent : ¬ speaks Catalog.bel)
    (need : ∀ p, grants p → speaks p) :
    ¬ grants Catalog.bel ∧ ¬ (∀ p, ask Catalog.chaldea p → grants p) := by
  have refusal := mt (need _) silent
  exact ⟨refusal,fun rule => refusal (rule _ request)⟩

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

import Bible.Catalog

namespace Bible.PsalmsAscent

/-! Psa.129.1 Psa.129.2 Psa.129.3 Psa.129.4 Psa.129.5 |  | What makes the prayer from the depths an appeal for forgiveness?
The voice asks to be heard, then asks who could stand if every fault were held to account. If marking them all would leave nobody standing, the possibility of a survivor requires a different treatment. Mercy is the ground given for hope. -/
theorem marking (markAll : Prop)
    (stands : Nat → Prop)
    (severity : markAll → ∀ p, ¬ stands p) : (∃ p, stands p) → ¬ markAll := by
  grind

/-! Psa.129.4 Psa.129.5 Psa.129.6 Psa.129.7 Psa.129.8 | israel | How far does the closing hope for Israel extend?
A single soul waits on a word. The whole house is called to hope from the morning watch until night. The final promise extends redemption to all Israel’s iniquities. A remaining unredeemed fault of the house would contradict that scope. -/
theorem allFaults (faultOf redeemedFrom : Talmud.Person → Nat → Prop)
    (promise : ∀ f, faultOf Catalog.israel f → redeemedFrom Catalog.israel f) :
    ¬ ∃ f, faultOf Catalog.israel f ∧ ¬ redeemedFrom Catalog.israel f := by
  grind

/-! Psa.130.1 Psa.130.2 Psa.130.3 | david israel | Whose hope extends beyond the speaker’s comparison with a child?
The David heading in the parallel introduces a denial of lofty ambition and the image of a weaned child. The call at the end extends hope to Israel from now on. A single speaker and a continuing communal charge occupy different positions in the poem. -/
theorem child (callsHouse : Talmud.Person → Talmud.Person → Prop)
    (hope : Talmud.Person → Nat → Prop)
    (now : Nat)
    (appeal : callsHouse Catalog.david Catalog.israel)
    (charge : ∀ t, now ≤ t → hope Catalog.israel t) :
    callsHouse Catalog.david Catalog.israel ∧ ∀ t, now ≤ t → hope Catalog.israel (t+1) := by
  exact ⟨appeal,fun t h => charge _ (by omega)⟩

/-! Psa.131.1 Psa.131.2 Psa.131.3 Psa.131.4 Psa.131.5 | david israel | What condition does David’s vow impose on his own rest?
The prayer recalls David’s oath to the God of Jacob. He withholds sleep and repose until a dwelling has been found. The vow places finding a place no later than the first permitted sleep. It does not require immediate sleep once a place exists. -/
theorem rest (vowsToGodOf : Talmud.Person → Talmud.Person → Prop)
    (find sleep : Talmud.Person → Nat)
    (title : vowsToGodOf Catalog.david Catalog.israel)
    (vow : ∀ t, t < find Catalog.david → t ≠ sleep Catalog.david) :
    vowsToGodOf Catalog.david Catalog.israel ∧ find Catalog.david ≤ sleep Catalog.david := by
  refine ⟨title,?_⟩
  exact Nat.le_of_not_gt (fun h => vow _ h rfl)

/-! Psa.131.5 Psa.131.6 Psa.131.7 Psa.131.8 Psa.131.9 Psa.131.10 | bethlehem kiriath-jearim david | Where is the report heard and where is the object found?
Ephrata is indexed with Bethlehem, while the fields of the wood carry the Kiriath-jearim heading. Hearing and finding precede the invitation to go in and the appeal for the ark and the anointed for David’s sake. The two place headings have different functions. -/
theorem found (heardAt foundAt : Catalog.Entry → Prop)
    (forSakeOf : Talmud.Person → Prop)
    (report : heardAt Catalog.bethlehem)
    (wood : foundAt Catalog.«kiriath-jearim»)
    (prayer : forSakeOf Catalog.david) :
    forSakeOf Catalog.david ∧ ∃ a b, heardAt a ∧ foundAt b ∧ a ≠ b := by
  exact ⟨prayer,_,_,report,wood,by decide⟩

/-! Psa.131.10 Psa.131.11 Psa.131.12 Psa.131.13 Psa.131.14 | david jerusalem | Which part of the promise to David carries a condition about the children?
The divine oath to David names a descendant for the throne. The continuing line is described under the condition of keeping the covenant. The choice of Sion as a dwelling follows. The initial promise and the city’s choice remain stated even before that condition is supplied. -/
theorem twoOaths (heir continuesLine : Talmud.Person → Prop)
    (chosen : Catalog.Entry → Prop)
    (keep : Prop)
    (first : heir Catalog.david)
    (condition : keep → continuesLine Catalog.david)
    (city : chosen Catalog.jerusalem) :
    heir Catalog.david ∧ chosen Catalog.jerusalem ∧ (¬ continuesLine Catalog.david → ¬ keep) := by
  grind

/-! Psa.131.13 Psa.131.14 Psa.131.15 Psa.131.16 Psa.131.17 Psa.131.18 | jerusalem david | What provision accompanies the lamp for the anointed?
The chosen dwelling is Sion. Food for the poor, salvation for priests and joy for the saints precede the horn for David and the lamp. One location links the provisions for the needy and the royal promise. -/
theorem lamp (feedsPoor : Catalog.Entry → Prop)
    (lampFor : Catalog.Entry → Talmud.Person → Prop)
    (bread : feedsPoor Catalog.jerusalem)
    (horn : lampFor Catalog.jerusalem Catalog.david) :
    ∃ p, feedsPoor p ∧ lampFor p Catalog.david := by
  exact ⟨_,bread,horn⟩

/-! Psa.132.1 Psa.132.2 Psa.132.3 | david aaron jerusalem hermon-mount | What direction is common to the two comparisons for unity?
The psalm associated with David in the parallel praises brothers dwelling together. Ointment descends over Aaron’s beard and garment. Dew descends from Hermon to Sion. Both images have a lower endpoint, with a body in one and mountains in the other. -/
theorem dew (singsOf : Talmud.Person → Talmud.Person → Prop)
    (head beard hem : Talmud.Person → Nat)
    (height : Catalog.Entry → Nat)
    (image : singsOf Catalog.david Catalog.aaron)
    (oil : hem Catalog.aaron < beard Catalog.aaron ∧ beard Catalog.aaron < head Catalog.aaron)
    (dew : height Catalog.jerusalem < height Catalog.«hermon-mount») :
    singsOf Catalog.david Catalog.aaron ∧ hem Catalog.aaron < head Catalog.aaron ∧ height Catalog.jerusalem ≠ height Catalog.«hermon-mount» := by
  exact ⟨image,by omega,by omega⟩

/-! Psa.133.1 Psa.133.2 Psa.133.3 | jerusalem | How does the direction of blessing change after the night watch?
Servants standing in the house lift hands and bless the Lord by night. A blessing from Sion is then sought for the person addressed. The servant who blesses can also receive a blessing from the holy place. -/
theorem nightWatch (serves blesses : Nat → Prop)
    (blessedFrom : Nat → Catalog.Entry → Prop)
    (watch : ∃ p, serves p)
    (call : ∀ p, serves p → blesses p)
    (reply : ∀ p, serves p → blessedFrom p Catalog.jerusalem) :
    ∃ p, blesses p ∧ blessedFrom p Catalog.jerusalem := by
  grind

/-! Psa.134.1 Psa.134.2 Psa.134.3 Psa.134.4 Psa.134.5 Psa.134.6 Psa.134.7 | israel | What reaches beyond the courtyards occupied by the singers?
Servants in the courts praise the one who chose Jacob, called Israel. The declared scope of action reaches heaven, earth, seas and depths. Clouds and rain illustrate the passage between domains. The selection of a people does not delimit those domains. -/
theorem domains (chosen : Talmud.Person → Prop)
    (actsIn : Nat → Prop)
    (heaven earth sea deep : Nat)
    (people : chosen Catalog.israel)
    (reach : actsIn heaven ∧ actsIn earth ∧ actsIn sea ∧ actsIn deep) :
    chosen Catalog.israel ∧ ∀ p ∈ [heaven,earth,sea,deep], actsIn p := by
  refine ⟨people,?_⟩
  intro p h
  simp at h
  grind

/-! Psa.134.6 Psa.134.7 Psa.134.8 Psa.134.9 Psa.134.10 Psa.134.11 Psa.134.12 | pharaoh egypt sihon amorites og bashan israel canaan | How do the names in the account distinguish signs from inheritance?
Egypt and Pharao are the setting and recipient of signs. Sehon rules the Amorrhites and Og rules Basan. The kingdoms of Chanaan precede the inheritance given to Israel. The two named kings are different from the earlier ruler of Egypt. -/
theorem kingdoms (signs ruler : Talmud.Person → Catalog.Entry → Prop)
    (inheritance : Talmud.Person → Catalog.Entry → Prop)
    (egyptian : signs Catalog.pharaoh Catalog.egypt)
    (two : ruler Catalog.sihon Catalog.amorites ∧ ruler Catalog.og Catalog.bashan)
    (land : inheritance Catalog.israel Catalog.canaan) :
    ∃ p a b, signs p Catalog.egypt ∧ (ruler a Catalog.amorites ∧ ruler b Catalog.bashan) ∧ [p,a,b].Nodup ∧ inheritance Catalog.israel Catalog.canaan := by
  exact ⟨_,_,_,egyptian,two,by decide,land⟩

/-! Psa.134.12 Psa.134.13 Psa.134.14 Psa.134.15 Psa.134.16 Psa.134.17 Psa.134.18 |  | How is an enduring memorial distinguished from a manufactured mouth?
The name endures through generations and the people are judged. The silver and gold images, though given mouth, eyes and ears, lack speech, sight, hearing and breath. A mouth lacking breath is a counterexample to identifying the presence of a mouth with a living speaker. -/
theorem breath (mouth breath speaks : Nat → Prop)
    (idol : Nat)
    (made : mouth idol)
    (lifeless : ¬ breath idol)
    (required : ∀ p, speaks p → breath p) : mouth idol ∧ ¬ speaks idol := by
  grind

/-! Psa.134.18 Psa.134.19 Psa.134.20 Psa.134.21 | israel aaron levi jerusalem | Which house joins the houses of Israel and Aaron in the closing call?
After the warning to makers of idols the psalm calls the houses of Israel, Aaron and Levi to bless. All who fear join them. The final blessing is located in Sion, named again as Jerusalem. Three ancestral headings share a single place heading. -/
theorem threeHouses (called : Talmud.Person → Prop)
    (blessingAt : Catalog.Entry → Prop)
    (houses : called Catalog.israel ∧ called Catalog.aaron ∧ called Catalog.levi)
    (city : blessingAt Catalog.jerusalem) :
    ∃ a b c, [a,b,c].Nodup ∧ (called a ∧ called b ∧ called c) ∧ blessingAt Catalog.jerusalem := by
  exact ⟨Catalog.israel,Catalog.aaron,Catalog.levi,by decide,houses,city⟩

/-! Psa.135.1 Psa.135.2 Psa.135.3 Psa.135.4 Psa.135.5 Psa.135.6 Psa.135.7 Psa.135.8 Psa.135.9 |  | Which parts of the creation account divide the work of the lights?
Three opening calls to praise lead to creation of heavens and earth above the waters. The great lights are then assigned to day and night. The sun receives one period while moon and stars share the other, with the refrain of mercy following each line. -/
theorem lights (day night : Nat → Prop)
    (sun moon stars : Nat)
    (light : day sun)
    (dark : night moon ∧ night stars)
    (distinct : moon ≠ stars) : day sun ∧ ∃ a b, a ≠ b ∧ night a ∧ night b := by
  exact ⟨light,_,_,distinct,dark⟩

/-! Psa.135.10 Psa.135.11 Psa.135.12 Psa.135.13 Psa.135.14 Psa.135.15 Psa.135.16 | israel egypt red-sea pharaoh | What two outcomes does the song place in the Red Sea?
After the firstborn of Egypt the song recalls Israel’s departure. The sea is divided, Israel brought through and Pharao and his host overthrown there. The water heading is shared while the two outcomes remain distinct. Guidance in the desert follows. -/
theorem oneSea (leaves passes falls : Talmud.Person → Catalog.Entry → Prop)
    (start : leaves Catalog.israel Catalog.egypt)
    (middle : passes Catalog.israel Catalog.«red-sea»)
    (host : falls Catalog.pharaoh Catalog.«red-sea») :
    ∃ a b sea, leaves a Catalog.egypt ∧ passes a sea ∧ falls b sea ∧ a ≠ b := by
  exact ⟨_,_,_,start,middle,host,by decide⟩

/-! Psa.134.10 Psa.134.11 Psa.134.12 Psa.135.16 Psa.135.17 Psa.135.18 Psa.135.19 Psa.135.20 Psa.135.21 Psa.135.22 | sihon amorites og bashan israel | Which pair of kings recurs in the account of inheritance?
Both psalms name Sehon of the Amorrhites before Og of Basan and then give the land to Israel. The repeated identifications give two attestations for each ruler. They do not increase the number of rulers in the named pair. -/
theorem twoKings (namesKing : Nat → Talmud.Person → Catalog.Entry → Prop)
    (giftTo : Nat → Talmud.Person → Prop)
    (lists : ∀ n ∈ [134,135], namesKing n Catalog.sihon Catalog.amorites ∧ namesKing n Catalog.og Catalog.bashan ∧ giftTo n Catalog.israel) :
    ∃ a b, a ≠ b ∧ ∀ n ∈ [134,135], namesKing n a Catalog.amorites ∧ namesKing n b Catalog.bashan ∧ giftTo n Catalog.israel := by
  exact ⟨Catalog.sihon,Catalog.og,by decide,lists⟩

/-! Psa.135.22 Psa.135.23 Psa.135.24 Psa.135.25 Psa.135.26 Psa.135.27 | israel | What is the scope of the provision after the account of a particular inheritance?
Land is given to Israel. Remembrance and rescue of the singers are followed by food given to all flesh. One can apply that wider provision to a person outside the people named as receiving land. Both gifts are followed by the same refrain. -/
theorem food (inherits : Talmud.Person → Prop)
    (ofHouse : Nat → Talmud.Person → Prop)
    (fed : Nat → Prop)
    (land : inherits Catalog.israel)
    (food : ∀ p, fed p)
    (others : ∃ p, ¬ ofHouse p Catalog.israel) :
    inherits Catalog.israel ∧ ∃ p, fed p ∧ ¬ ofHouse p Catalog.israel := by
  grind

/-! Psa.136.1 Psa.136.2 Psa.136.3 Psa.136.4 | babylon jerusalem | Which city is the place of weeping and which the subject of the requested song?
The captives sit by the rivers of Babylon and hang up their instruments. They remember Sion, whose songs are requested by their captors. The place of the request is distinct from the city the song would celebrate. -/
theorem willows (weepsBy remembers : Catalog.Entry → Prop)
    (asksForSongOf : Catalog.Entry → Catalog.Entry → Prop)
    (river : weepsBy Catalog.babylon)
    (memory : remembers Catalog.jerusalem)
    (request : asksForSongOf Catalog.babylon Catalog.jerusalem) :
    ∃ a b, weepsBy a ∧ remembers b ∧ asksForSongOf a b ∧ a ≠ b := by
  exact ⟨_,_,river,memory,request,by decide⟩

/-! Psa.136.3 Psa.136.4 Psa.136.5 Psa.136.6 | jerusalem | Does the refusal to sing in exile imply forgetting the city?
The demand for song is followed by an oath concerning the right hand and tongue if Jerusalem is forgotten. Reading the refusal as fidelity allows silence before the captors alongside recollection of the city. The conditional penalty alone cannot establish forgetfulness. -/
theorem rightHand (remembers singsForCaptors : Catalog.Entry → Prop)
    (penalty : Prop)
    (oath : ¬ remembers Catalog.jerusalem → penalty)
    (hand : ¬ penalty)
    (silence : ¬ singsForCaptors Catalog.jerusalem) :
    remembers Catalog.jerusalem ∧ ¬ singsForCaptors Catalog.jerusalem := by
  grind

/-! Psa.136.6 Psa.136.7 Psa.136.8 Psa.136.9 | edom jerusalem babylon | How do the two addresses in the closing lament differ?
The singer asks for remembrance of the children of Edom on the day of Jerusalem. The next address turns to the daughter of Babylon and imagines violent repayment. The model distinguishes the parties in the lament. It makes no rule licensing violence. -/
theorem appeal (recallsAgainst : Catalog.Entry → Catalog.Entry → Prop)
    (addresses : Catalog.Entry → Prop)
    (day : recallsAgainst Catalog.edom Catalog.jerusalem)
    (cry : addresses Catalog.babylon) :
    ∃ a b, recallsAgainst a Catalog.jerusalem ∧ addresses b ∧ a ≠ b := by
  exact ⟨_,_,day,cry,by decide⟩

/-! Psa.137.1 Psa.137.2 Psa.137.3 Psa.137.4 Psa.137.5 | david | Whose hearing is the reason for praise in each part of the opening?
In the song indexed to David the singer praises because his words were heard. The kings are invited to praise because they have heard the divine words. Hearing thus changes direction between the personal response and the summons to rulers. -/
theorem twoHearings (heardByGod praises : Talmud.Person → Prop)
    (king hears : Talmud.Person → Prop)
    (first : heardByGod Catalog.david)
    (reply : heardByGod Catalog.david → praises Catalog.david)
    (call : ∀ p, king p → hears p → praises p) :
    praises Catalog.david ∧ ∀ p, king p → ¬ praises p → ¬ hears p := by
  grind

/-! Psa.137.5 Psa.137.6 Psa.137.7 Psa.137.8 |  | Does the height of the one addressed place lowly people out of sight?
The high one looks upon the low and knows the high from afar. The singer asks to be sustained in adversity and not abandoned as a work of those hands. Neither end of the stated comparison is hidden. -/
theorem lowly (low high known : Nat → Prop)
    (looks : ∀ p, low p → known p)
    (afar : ∀ p, high p → known p) : ∀ p, ¬ known p → ¬ (low p ∨ high p) := by
  grind

/-! Psa.138.1 Psa.138.2 Psa.138.3 Psa.138.4 Psa.138.5 Psa.138.6 | david | How can a person be known more fully than he understands the knowledge?
The song under David’s name ranges over sitting, rising, thought and speech. The singer cannot reach the height of the knowledge that includes all his ways. Being the object of knowledge does not give the same knowledge to the subject. -/
theorem searched (known grasps : Talmud.Person → Nat → Prop)
    (ways : ∀ w, known Catalog.david w)
    (limit : ∃ w, ¬ grasps Catalog.david w) :
    ∃ w, known Catalog.david w ∧ ¬ grasps Catalog.david w := by
  grind

/-! Psa.138.7 Psa.138.8 Psa.138.9 Psa.138.10 Psa.138.11 Psa.138.12 |  | Is the far side of the sea a refuge from the guiding hand?
Heaven and the depths are followed by flight to the outer sea. Even there a hand leads and holds the traveller. Darkness is as visible as light. Neither distance nor darkness supplies the proposed hiding place. -/
theorem beyondSea (farSea dark led seen : Nat → Prop)
    (hand : ∀ p, farSea p → led p)
    (light : ∀ p, dark p → seen p) : ¬ ∃ p, farSea p ∧ dark p ∧ (¬ led p ∨ ¬ seen p) := by
  grind

/-! Psa.138.12 Psa.138.13 Psa.138.14 Psa.138.15 Psa.138.16 Psa.138.17 Psa.138.18 |  | When does knowledge of the speaker begin in relation to completed formation?
Darkness offers no concealment. The speaker recalls the womb, the making of bone and the sight of an unfinished being before he turns to the comparison with sand. Knowledge of the unfinished state occurs before the end of formation. -/
theorem formation (formed : Nat)
    (known : Nat → Prop)
    (before : ∃ t, t < formed ∧ known t) : ¬ ∀ t, known t → formed ≤ t := by
  grind

/-! Psa.138.17 Psa.138.18 Psa.138.19 Psa.138.20 Psa.138.21 Psa.138.22 Psa.138.23 Psa.138.24 |  | Does condemnation of other people end the request to be examined?
The speaker distinguishes friends from enemies and condemns men of blood. He then asks for his own heart and way to be tried and any way of iniquity exposed. The final test includes the speaker even after those judgments. -/
theorem ownHeart (judges asksExamination : Nat → Prop)
    (me : Nat)
    (charge : judges me)
    (request : asksExamination me) : ¬ (∀ p, judges p → ¬ asksExamination p) := by
  grind

/-! Psa.139.1 Psa.139.2 Psa.139.3 Psa.139.4 Psa.139.5 Psa.139.6 | david | How do the threatened steps differ from the earlier attack by speech?
David’s prayer moves from hidden designs and venomous lips to threats by hand and snares beside the road. A guarantee about speech alone would leave a separate question about bodily safety and footing. -/
theorem weapons (speech hand snare safe : Talmud.Person → Prop)
    (protection : ∀ p, safe p ↔ ¬ speech p ∧ ¬ hand p ∧ ¬ snare p) :
    ¬ speech Catalog.david → (safe Catalog.david ↔ ¬ hand Catalog.david ∧ ¬ snare Catalog.david) := by
  grind

/-! Psa.139.6 Psa.139.7 Psa.139.8 Psa.139.9 Psa.139.10 Psa.139.11 Psa.139.12 Psa.139.13 Psa.139.14 |  | Which two heads are treated differently in the prayer for protection?
During battle a head is shielded. Those who surround the speaker are threatened with the return of their own verbal harm, coals and a fall. The close looks for justice for the poor. Opposite outcomes for speaker and attackers do not require an end to the threat before the plea. -/
theorem heads (shielded overwhelmed : Nat → Prop)
    (singer attackers : Nat)
    (defence : shielded singer ∧ ¬ overwhelmed singer)
    (reversal : overwhelmed attackers) :
    singer ≠ attackers ∧ ∃ p, shielded p ∧ ¬ overwhelmed p := by
  grind

/-! Psa.140.1 Psa.140.2 Psa.140.3 Psa.140.4 Psa.140.5 | david | Does the request for a watch at the lips exclude every spoken correction?
The prayer is compared to incense. The speaker asks for a guard against evil speech and excuses but accepts a just correction in mercy. In David’s prayer speech to be welcomed and speech to be guarded against have different criteria. -/
theorem watch (accepts rejects : Talmud.Person → Nat → Prop)
    (correction excuse : Nat)
    (limits : rejects Catalog.david excuse ∧ ¬ accepts Catalog.david excuse)
    (mercy : accepts Catalog.david correction) :
    correction ≠ excuse ∧ rejects Catalog.david excuse := by
  grind

/-! Psa.140.5 Psa.140.6 Psa.140.7 Psa.140.8 Psa.140.9 Psa.140.10 |  | Whose fall is expected when a net has been laid for the speaker?
After the imagery of rock and scattered bones, the singer looks for refuge, asks to be kept from the snare and pictures the wicked falling into it while he passes. If the plea succeeds, the intended victim and the one caught have to differ. -/
theorem passing (caught passes : Nat → Prop)
    (maker target : Nat)
    (net : caught maker)
    (escape : passes target ∧ ¬ caught target) :
    maker ≠ target ∧ (∃ p, passes p ∧ ¬ caught p) := by
  grind

/-! Psa.141.1 Psa.141.2 Psa.141.3 Psa.141.4 Psa.141.5 | david | How can the path in the cave prayer be both known and the site of a hidden snare?
David pours out his trouble. His path is known to God when his spirit fails. The trap is concealed on that very path, and no helper appears to his right. The hiding of the trap from the traveller does not imply ignorance of the way by God. -/
theorem knownPath (walks : Talmud.Person → Nat → Prop)
    (known trapHidden : Nat → Prop)
    (way : ∃ p, walks Catalog.david p ∧ trapHidden p)
    (sight : ∀ p, walks Catalog.david p → known p) :
    ∃ p, walks Catalog.david p ∧ known p ∧ trapHidden p := by
  grind

/-! Psa.141.4 Psa.141.5 Psa.141.6 Psa.141.7 Psa.141.8 |  | Why ask to be led out of prison instead of relying on flight?
Flight has failed and the pursuers are stronger. The singer names a refuge among the living and seeks release for praise. In the requested sequence release is a prerequisite for the promised public thanksgiving, with no premise that the singer can overpower the pursuers. -/
theorem stronger (own theirs : Nat)
    (released praises : Prop)
    (danger : own < theirs)
    (vow : released → praises) : released → praises ∧ ¬ (theirs ≤ own) := by
  grind

/-! Psa.142.1 Psa.142.2 Psa.142.3 Psa.142.4 Psa.142.5 Psa.142.6 | david | Why can the appeal for justice coexist with a request to avoid judgment?
In the prayer indexed to David the speaker asks to be heard in justice while saying no living person could be justified in judgment. Under persecution he remembers former works and compares his soul to waterless earth. The universal observation applies to the living petitioner. -/
theorem dryEarth (living justified : Talmud.Person → Prop)
    (servant : living Catalog.david)
    (limit : ¬ ∃ p, living p ∧ justified p) : ¬ justified Catalog.david := by
  exact fun h => limit ⟨_,servant,h⟩

/-! Psa.142.6 Psa.142.7 Psa.142.8 Psa.142.9 Psa.142.10 Psa.142.11 Psa.142.12 |  | Which request follows the morning appeal for a path?
Urgent hearing and mercy in the morning lead to a request to know the way, learn the divine will and be conducted into the right land. A destination reached by that route comes after the first appeal for direction. -/
theorem morning (cry morning lesson land : Nat)
    (early : cry ≤ morning)
    (instruction : morning ≤ lesson)
    (journey : lesson < land) : cry < land ∧ morning < land := by
  omega

/-! Psa.143.1 Psa.143.2 Psa.143.3 Psa.143.4 Psa.143.5 Psa.143.6 Psa.143.7 Psa.143.8 | david | What different roles are assigned to hands in the opening movement?
The David heading frames thanks for trained hands and a reflection on human brevity. A hand from on high is then requested against great waters and the deceitful right hand of strangers. A trained hand can still require rescue. -/
theorem hands (trained needsRescue : Talmud.Person → Prop)
    (training : trained Catalog.david)
    (water : needsRescue Catalog.david) : ¬ ∀ p, trained p → ¬ needsRescue p := by
  grind

/-! Psa.143.7 Psa.143.8 Psa.143.9 Psa.143.10 Psa.143.11 | david | Is the request about strangers exhausted by the earlier rescue from a sword?
The speaker promises a new song and credits the giver of salvation to kings with David’s rescue from the sword. The request concerning deceitful strangers then returns. A completed rescue and a further petition can have the same beneficiary. -/
theorem sword (fromSword asksAgain : Talmud.Person → Prop)
    (deliverance : fromSword Catalog.david)
    (hands : asksAgain Catalog.david) : ∃ p, fromSword p ∧ asksAgain p := by
  exact ⟨_,deliverance,hands⟩

/-! Psa.143.11 Psa.143.12 Psa.143.13 Psa.143.14 Psa.143.15 |  | Do full stores by themselves settle the last judgment about happiness?
Children, abundance, livestock and quiet streets precede two descriptions of a happy people. Having the goods in the list and having the Lord as God are separate descriptions. Without a connecting premise the inventory alone cannot entail the second. -/
theorem happy : ¬ ∀ goods allegiance : Prop, goods → allegiance := by
  exact fun h => h True False trivial

/-! Psa.144.1 Psa.144.2 Psa.144.3 Psa.144.4 Psa.144.5 Psa.144.6 Psa.144.7 | david | Does the passing of a generation interrupt the daily praise?
The David heading introduces an undertaking to bless each day and a description of one generation telling another of wonders. A daily undertaking covers the first day after any chosen boundary just as it covers the last day before it. -/
theorem everyDay (blesses : Talmud.Person → Nat → Prop)
    (vow : ∀ day, blesses Catalog.david day) :
    ∀ d, blesses Catalog.david d ∧ blesses Catalog.david (d+1) := by
  exact fun d => ⟨vow _,vow _⟩

/-! Psa.144.7 Psa.144.8 Psa.144.9 Psa.144.10 Psa.144.11 Psa.144.12 Psa.144.13 |  | Which works are included in the call to praise?
Mercy extends over all the works, and all works are called to praise. The saints speak of a kingdom extending across ages. One and the same work can therefore be an object of mercy and an addressee of the summons. -/
theorem allWorks (work receives called : Nat → Prop)
    (mercy : ∀ w, work w → receives w)
    (praise : ∀ w, work w → called w) : ∀ w, work w → receives w ∧ called w := by
  exact fun w h => ⟨mercy _ h,praise _ h⟩

/-! Psa.144.13 Psa.144.14 Psa.144.15 Psa.144.16 Psa.144.17 |  | Does food in season require one feeding time for every creature?
The fallen are raised and the eyes of all wait for food. The opened hand fills every living creature. A provision indexed to each creature’s season can meet that description while the two times differ. -/
theorem season :
    ∃ season : Bool → Nat, ∃ fed : Bool → Nat → Prop, (∀ c, fed c (season c)) ∧ ¬ ∃ t, ∀ c, fed c t := by
  refine ⟨fun c => if c then 1 else 0,fun c t => t = if c then 1 else 0,fun _ => rfl,?_⟩
  rintro ⟨t,h⟩
  have a : t = 0 := h false
  have b : t = 1 := h true
  omega

/-! Psa.144.17 Psa.144.18 Psa.144.19 Psa.144.20 Psa.144.21 |  | What qualification accompanies the call for nearness?
The just Lord is described as near those who call in truth. The singer then distinguishes those who fear and love from the wicked before inviting all flesh to bless. The condition for nearness applies to the caller in truth and cannot be invoked on a bare claim of speech alone. -/
theorem truth (calls truthful near : Nat → Prop)
    (promise : ∀ p, calls p ∧ truthful p → near p) : ∀ p, calls p → ¬ near p → ¬ truthful p := by
  grind

/-! Psa.145.1 Psa.145.2 Psa.145.3 Psa.145.4 Psa.145.5 Psa.145.6 | haggai zechariah-h2148v israel | Why does the psalm associated with Aggeus and Zacharias advise against resting hope on princes?
The plans of rulers perish on the day their spirit departs. The alternative hope is in the God of Jacob, maker of heaven, earth and sea. The title names two prophets while the ground of hope belongs to a third name’s house. -/
theorem princes (heading hopesInGodOf : Talmud.Person → Prop)
    (death planEnd : Nat → Nat)
    (title : heading Catalog.haggai ∧ heading Catalog.«zechariah-h2148v»)
    (hope : hopesInGodOf Catalog.israel)
    (limit : ∀ p, planEnd p = death p) :
    hopesInGodOf Catalog.israel ∧ (∃ a b, (heading a ∧ heading b) ∧ a ≠ b) ∧ ¬ ∃ p, death p < planEnd p := by
  refine ⟨hope,⟨_,_,title,by decide⟩,?_⟩
  rintro ⟨p,h⟩
  rw [limit] at h
  exact Nat.lt_irrefl _ h

/-! Psa.145.5 Psa.145.6 Psa.145.7 Psa.145.8 Psa.145.9 Psa.145.10 | jerusalem | Which reign is said to continue after the works of deliverance?
Judgment for the mistreated, food for the hungry, freedom, sight and care for strangers, orphans and widows precede the address to Sion. The concluding reign over generations cannot be assigned a last generation consistent with that address. -/
theorem generation (reigns : Catalog.Entry → Nat → Prop)
    (endures : ∀ n, reigns Catalog.jerusalem n) :
    ∀ n, ∃ later, n < later ∧ reigns Catalog.jerusalem later := by
  exact fun n => ⟨n+1,Nat.lt_succ_self n,endures _⟩

/-! Psa.146.1 Psa.146.2 Psa.146.3 Psa.146.4 Psa.146.5 Psa.146.6 | israel jerusalem | What two kinds of gathering are associated with rebuilding Jerusalem?
The dispersed of Israel are gathered, the brokenhearted healed and every star known by name. The first concerns displaced people, while numbering the stars supplies a further description of attention to particulars. The destination of a dispersed member is the rebuilt city. -/
theorem gathered (dispersedFrom : Nat → Talmud.Person → Prop)
    (gatheredTo : Nat → Catalog.Entry → Prop)
    (rebuild : ∀ p, dispersedFrom p Catalog.israel → gatheredTo p Catalog.jerusalem) :
    ¬ ∃ p, dispersedFrom p Catalog.israel ∧ ¬ gatheredTo p Catalog.jerusalem := by
  grind

/-! Psa.146.6 Psa.146.7 Psa.146.8 Psa.146.9 Psa.146.10 Psa.146.11 |  | How does the chain from clouds to food differ from the test of favour at the end?
Clouds prepare rain, grass grows and animals are fed, including the calling ravens. Horse and human strength are then dismissed as grounds of delight. Provision to a creature can be traced through the rain without counting its power among the conditions. -/
theorem ravens (rain grass fed strong : Prop)
    (growth : rain → grass)
    (food : grass → fed) : rain ∧ ¬ strong → fed ∧ ¬ strong := by
  grind

/-! Psa.147.1 Psa.147.2 Psa.147.3 Psa.147.4 | jerusalem | Where do secure gates and full stores belong in the double call for praise?
Jerusalem and Sion are two names in the address. Bolts secure the gates, the children are blessed, peace is at the borders and wheat fills the city. The different descriptions can be joined under one city heading. -/
theorem peace (secure peace filled : Catalog.Entry → Prop)
    (gates : secure Catalog.jerusalem)
    (limits : peace Catalog.jerusalem)
    (corn : filled Catalog.jerusalem) : ∃ city, secure city ∧ peace city ∧ filled city := by
  exact ⟨_,gates,limits,corn⟩

/-! Psa.147.4 Psa.147.5 Psa.147.6 Psa.147.7 Psa.147.8 Psa.147.9 | israel | Which two uses of the word are distinguished after the snow and ice?
A word sent to the earth brings thaw, wind and flowing waters. The commandments are then declared to Jacob, also called Israel, with an explicit denial that all nations received them alike. Universal reach of the first action does not imply universal disclosure in the second. -/
theorem thaw (reached receivedLaw : Talmud.Person → Prop)
    (earth : ∀ p, reached p)
    (house : receivedLaw Catalog.israel)
    (limit : ¬ ∀ p, receivedLaw p) : ∃ p, p ≠ Catalog.israel ∧ reached p ∧ ¬ receivedLaw p := by
  apply Classical.byContradiction
  intro h
  apply limit
  intro p
  apply Classical.byContradiction
  intro missing
  exact h ⟨p, fun eq => missing (eq.symm ▸ house), earth p, missing⟩

/-! Psa.148.1 Psa.148.2 Psa.148.3 Psa.148.4 Psa.148.5 Psa.148.6 Psa.148.7 Psa.148.8 |  | Are the waters above the heavens the only waters summoned?
The first call names the hosts and lights, then the waters above. A second call from the earth addresses dragons and the deeps, followed by hail, snow and ice. The two ranges together cover both kinds of water image. -/
theorem upperAndLower (above deep called : Nat → Prop)
    (upper : ∀ w, above w → called w)
    (lower : ∀ w, deep w → called w) : ∀ w, above w ∨ deep w → called w := by
  grind

/-! Psa.148.7 Psa.148.8 Psa.148.9 Psa.148.10 Psa.148.11 Psa.148.12 Psa.148.13 Psa.148.14 | israel | Does the mention of Israel confine the final summons to one age or rank?
From the deeps and mountains the summons reaches animals, kings, judges and old and young. It closes with the people near to God, the children of Israel. Neither end of the human age range is excluded from the larger call. -/
theorem ages (old young called : Nat → Prop)
    (nearHouse : Talmud.Person → Prop)
    (age : ∀ p, old p ∨ young p → called p)
    (people : nearHouse Catalog.israel) :
    nearHouse Catalog.israel ∧ ∀ p, ¬ called p → ¬ old p ∧ ¬ young p := by
  grind

/-! Psa.149.1 Psa.149.2 Psa.149.3 Psa.149.4 Psa.149.5 | israel jerusalem | Where does the new canticle place the joy of Israel?
The assembly praises the maker, and the children of Sion rejoice in their king. Choir and instruments accompany the lifting of the meek. Joy also reaches the place of rest. The two named groups are invited to the same celebration. -/
theorem choir (houseGlad : Talmud.Person → Nat → Prop)
    (cityGlad : Catalog.Entry → Nat → Prop)
    (song : Nat)
    (people : houseGlad Catalog.israel song)
    (children : cityGlad Catalog.jerusalem song) :
    ∃ n, houseGlad Catalog.israel n ∧ cityGlad Catalog.jerusalem n := by
  exact ⟨_,people,children⟩

/-! Psa.149.4 Psa.149.5 Psa.149.6 Psa.149.7 Psa.149.8 Psa.149.9 |  | What limitation is present in the closing description of judgment?
The saints’ joy gives way to praise in the mouth and swords in the hands. The final line describes execution of a written judgment. Restricting the scene to what is written rules out an extension to an unwritten judgment on that basis. -/
theorem writtenJudgment (written inAccount : Nat → Prop)
    (limit : ∀ j, inAccount j → written j) : ∀ j, ¬ written j → ¬ inAccount j := by
  grind

/-! Psa.150.1 Psa.150.2 Psa.150.3 Psa.150.4 Psa.150.5 Psa.150.6 |  | Does the last summons require possession of one of the named instruments?
The psalm moves from holy places and mighty acts to trumpet, harp, timbrel, strings, organs and cymbals. Its last call reaches every spirit. A spirit with no instrument would be included on the same terms as a player. -/
theorem everySpirit (spirit plays called : Nat → Prop)
    (ending : ∀ p, spirit p → called p) : ∀ p, spirit p → ¬ plays p → called p ∧ ¬ plays p := by
  exact fun p h silent => ⟨ending p h,silent⟩

end Bible.PsalmsAscent

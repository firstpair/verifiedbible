import Bible.Catalog

namespace Bible.ExodusCalf

/-! Exo.29.2 Exo.29.3 Exo.29.4 Exo.29.5 Exo.29.6 Exo.29.7 Exo.29.8 Exo.29.9 Exo.29.10 Exo.29.11 | aaron | What goes in the basket?
“Unleavened bread, and a cake without leaven, tempered with oil, wafers also unleavened anointed with oil.” Three kinds of bread, with the calf and two rams. -/
theorem basket (bread : Talmud.Person → List String)
    (contents : bread Catalog.aaron = ["bread","cake","wafers"])
    (calves rams : Nat)
    (c : calves = 1)
    (r : rams = 2) :
    (bread Catalog.aaron).Nodup ∧ (bread Catalog.aaron).length = calves + rams := by
  rw [contents,c,r]
  decide

/-! Exo.29.13 Exo.29.14 |  | What of the sin calf is burnt outside the camp?
The fat, the caul and the two kidneys go on the altar. “The flesh of the calf and the hide and the dung, thou shalt burn abroad.” Nothing of it is eaten: what is on the altar and what is burnt outside cover the whole. -/
theorem sinCalf : (["fat", "caul", "kidneys"] ++ ["flesh", "hide", "dung"]).length = 6 ∧
    (["fat", "caul", "kidneys"] ++ ["flesh", "hide", "dung"]).Nodup := by decide

/-! Exo.29.15 Exo.29.16 Exo.29.17 Exo.29.18 | aaron | How much of the first ram is burnt?
“Thou shalt offer the whole ram for a burnt offering.” The whole is burnt, so nothing remains. -/
theorem wholeRam (ram burnt : Talmud.Person → Nat)
    (total : burnt Catalog.aaron = ram Catalog.aaron) :
    ram Catalog.aaron - burnt Catalog.aaron = 0 ∧ ∀ x, x + burnt Catalog.aaron = ram Catalog.aaron → x = 0 := by
  rw [total]
  simp

/-! Exo.29.19 Exo.29.20 Exo.29.21 | aaron | Where is the blood of the second ram put?
On “the tip of the right ear … and upon the thumbs and great toes of their right hand and foot.” Three places, all on the right. -/
theorem rightSide (marks : Talmud.Person → List (String × String))
    (sites : marks Catalog.aaron = [("ear","right"),("thumb","right"),("toe","right")]) :
    ((marks Catalog.aaron).map Prod.fst).Nodup ∧ (marks Catalog.aaron).map Prod.snd = List.replicate 3 "right" := by
  rw [sites]
  decide

/-! Exo.29.22 Exo.29.23 Exo.29.24 Exo.29.25 | aaron | Which bread is lifted with the fat?
“One roll of bread, a cake tempered with oil, a wafer” — one of each of the three kinds in the basket. -/
theorem oneOfEach (basket raised : Talmud.Person → List String)
    (b : basket Catalog.aaron = ["roll","cake","wafer"])
    (r : raised Catalog.aaron = ["roll","cake","wafer"]) :
    ∀ kind ∈ basket Catalog.aaron, (raised Catalog.aaron).count kind = 1 := by
  rw [b,r]
  decide

/-! Exo.29.26 Exo.29.27 Exo.29.28 Exo.29.29 Exo.29.30 Exo.29.31 Exo.29.32 | aaron israel holy-place | Who succeeds to the vesture?
The holy vesture passes from Aaron to the son who succeeds him in the sanctuary. The seven days attach to the one appointed from among the sons. -/
theorem vesture (next : Talmud.Person → Talmud.Person)
    (vests : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (rule : ∀ x, x = next Catalog.aaron → vests x Catalog.israel Catalog.«holy-place» = 7)
    (son : Talmud.Person)
    (p : son = next Catalog.aaron) :
    vests son Catalog.israel Catalog.«holy-place» = 7 ∧ ∀ x, vests x Catalog.israel Catalog.«holy-place» ≠ 7 → x ≠ next Catalog.aaron := by
  exact ⟨rule _ p,fun x h e => h (rule x e)⟩

/-! Exo.29.35 Exo.29.36 Exo.29.37 | aaron | How many sin calves in the consecration?
Seven days, “a calf for sin every day.” Seven calves. -/
theorem sevenCalves (days calves : Talmud.Person → Nat)
    (week : days Catalog.aaron = 7)
    (one : calves Catalog.aaron = days Catalog.aaron * 1) :
    calves Catalog.aaron = 7 ∧ calves Catalog.aaron ≠ 1 := by
  omega

/-! Exo.29.38 Exo.29.39 Exo.29.40 Exo.29.41 Exo.29.42 |  | How many lambs in a year of the daily offering?
“Two lambs of a year old every day continually. One lamb in the morning and another in the evening.” In seven days that is fourteen lambs, and each lamb has a fourth of a hin of oil and of wine. -/
theorem daily (days : Nat) : 2 * days = days + days ∧ 2 * 7 = 14 := ⟨by omega, by decide⟩

/-! Exo.29.43 Exo.29.44 Exo.29.45 Exo.29.46 | aaron israel egypt | Why did the Lord bring them out of Egypt?
The consecration of Aaron and the sanctuary is followed by the promise of dwelling among the people brought out of Egypt. Read the stated purpose and its fulfillment as separate premises. -/
theorem abide (consecrated dwell : Talmud.Person → Prop)
    (led : Talmud.Person → Catalog.Entry → Prop)
    (priest : consecrated Catalog.aaron)
    (exodus : led Catalog.israel Catalog.egypt)
    (promise : consecrated Catalog.aaron → led Catalog.israel Catalog.egypt → dwell Catalog.israel) :
    dwell Catalog.israel ∧ ¬ (consecrated Catalog.aaron → ¬ dwell Catalog.israel) := by
  grind

/-! Exo.27.1 Exo.30.1 Exo.30.2 Exo.30.3 Exo.30.4 Exo.30.5 Exo.30.6 Exo.30.7 Exo.30.8 Exo.30.9 | aaron | How does the altar of incense compare with the altar of holocausts?
The incense altar is a cubit by a cubit and two high, the altar of holocausts five by five and three high. The base of the one is a twenty-fifth of the other’s. -/
theorem incenseAltar (side height : Talmud.Person → Nat)
    (base : side Catalog.aaron = 1)
    (high : height Catalog.aaron = 2) :
    side Catalog.aaron * side Catalog.aaron * 25 = 5 * 5 ∧ height Catalog.aaron < 3 := by
  rw [base,high]
  decide

/-! Exo.30.11 Exo.30.12 Exo.30.13 Exo.30.14 Exo.30.15 Exo.30.16 | moses israel | What is the half sicle in obols?
Moses sets one rate for everyone numbered in Israel. At twenty obols to the sicle, the same ten obols fall on rich and poor. The total depends only on the count. -/
theorem halfSicle (obols : Talmud.Person → Talmud.Person → Nat → Nat)
    (fixed : ∀ n, 2 * obols Catalog.moses Catalog.israel n = n * 20)
    (rich poor : Nat) :
    obols Catalog.moses Catalog.israel 1 = 10 ∧ obols Catalog.moses Catalog.israel (rich + poor) = 10 * rich + 10 * poor := by
  have a := fixed 1
  have b := fixed (rich + poor)
  omega

/-! Exo.30.17 Exo.30.18 Exo.30.19 Exo.30.20 Exo.30.21 Exo.30.22 | moses aaron | How long is the law of washing?
Moses’ instruction applies to Aaron and continues through his successors. Model succession by generation and propagate the washing requirement by induction. -/
theorem everlasting (wash : Talmud.Person → Talmud.Person → Nat → Prop)
    (first : wash Catalog.moses Catalog.aaron 0)
    (succ : ∀ g, wash Catalog.moses Catalog.aaron g → wash Catalog.moses Catalog.aaron (g+1)) :
    ∀ g, wash Catalog.moses Catalog.aaron g := by
  intro g
  induction g with
  | zero => exact first
  | succ n ih => exact succ _ ih

/-! Exo.30.25 Exo.30.26 Exo.30.27 Exo.30.28 Exo.30.29 Exo.30.30 | aaron | What is anointed with the oil?
The equipment includes both altars, the laver and its base. The anointing of Aaron and his sons is a further instruction. Anointing the entire priestly group includes each son. -/
theorem anointed (priest anoint : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (group : ∀ x, priest x ↔ x = Catalog.aaron ∨ son x Catalog.aaron)
    (rule : ∀ x, priest x → anoint x) :
    anoint Catalog.aaron ∧ ∀ x, son x Catalog.aaron → anoint x := by
  exact ⟨rule _ ((group _).2 (.inl rfl)), fun x h => rule _ ((group _).2 (.inr h))⟩

/-! Exo.30.35 Exo.30.36 Exo.30.38 |  | Who perishes for the incense?
“What man soever shall make the like, to enjoy the smell thereof, he shall perish.” Making it for his own pleasure is the offence. -/
theorem incense (makes forSmell perishes : Prop) (rule : makes ∧ forSmell → perishes) (h1 : makes) (h2 : forSmell) : perishes :=
  rule ⟨h1, h2⟩

/-! Exo.31.1 Exo.31.2 Exo.31.3 Exo.31.4 Exo.31.5 Exo.31.6 | moses bezalel oholiab uri hur ahisamach tribe-judah tribe-dan judah dan | Who are called to build?
Moses is given two lineages. Beseleel is Uri’s son and Hur’s grandson, Ooliab is Achisamech’s son. Distinguish the tribal names from the directory records for Juda and Dan that also cover their descendants. -/
theorem builders (father : Talmud.Person → Talmud.Person)
    (tribe : Talmud.Person → Catalog.Entry)
    (called : Talmud.Person → List Talmud.Person)
    (both : called Catalog.moses = [Catalog.bezalel,Catalog.oholiab])
    (a : father Catalog.bezalel = Catalog.uri)
    (b : father Catalog.uri = Catalog.hur)
    (c : father Catalog.oholiab = Catalog.ahisamach)
    (j : tribe Catalog.bezalel = Catalog.«tribe-judah»)
    (d : tribe Catalog.oholiab = Catalog.«tribe-dan»)
    (ofJudah : tribe Catalog.judah = Catalog.«tribe-judah»)
    (territory : Catalog.Entry → Catalog.Entry)
    (dan : territory Catalog.«tribe-dan» = Catalog.dan) :
    ((called Catalog.moses).map tribe).Nodup ∧ father (father Catalog.bezalel) = Catalog.hur ∧ father Catalog.oholiab ≠ Catalog.uri ∧ tribe Catalog.bezalel = tribe Catalog.judah ∧ territory (tribe Catalog.oholiab) = Catalog.dan := by
  rw [both,a,b,c,j,ofJudah,d,dan]
  simp only [List.map_cons,List.map_nil,j,d]
  decide

/-! Exo.31.7 Exo.31.8 Exo.31.9 Exo.31.10 Exo.31.11 | aaron holy-place | How many works are entrusted to them?
Count the two altars separately, oil and incense separately, and the laver with its base. The holy garments include those of Aaron. Under that grouping eleven commissions are distinct. -/
theorem works (works : Talmud.Person → Catalog.Entry → List String)
    (jobs : works Catalog.aaron Catalog.«holy-place» = ["tent","ark","cover","table","lamp","incense altar","burnt altar","laver","vestments","oil","incense"]) :
    (works Catalog.aaron Catalog.«holy-place»).Nodup ∧ (works Catalog.aaron Catalog.«holy-place»).length = 11 := by
  rw [jobs]
  decide

/-! Exo.31.12 Exo.31.13 Exo.31.14 Exo.31.15 Exo.31.16 Exo.31.17 Exo.31.18 | moses sinai israel | How is the week divided?
The Sabbath instruction to Moses on Sinai divides full weeks into six working days and a seventh day of rest for Israel. -/
theorem week (received : Talmud.Person → Catalog.Entry → Prop)
    (law : received Catalog.moses Catalog.sinai)
    (work rest : Talmud.Person → Nat)
    (weeks : Nat)
    (six : work Catalog.israel = 6 * weeks)
    (one : rest Catalog.israel = weeks) :
    received Catalog.moses Catalog.sinai ∧ work Catalog.israel + rest Catalog.israel = 7 * weeks := by
  exact ⟨law,by omega⟩

/-! Exo.32.1 Exo.32.2 Exo.32.3 Exo.32.4 Exo.32.5 Exo.32.6 | moses israel egypt aaron | Where does the gold come from?
The people refer back to Moses who brought them from Egypt, then bring earrings to Aaron. Adding the gold of wives, sons and daughters counts three sources for a single casting. -/
theorem earrings (leads : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (departure : leads Catalog.moses Catalog.israel Catalog.egypt)
    (gold : Talmud.Person → Nat)
    (wives sons daughters : Nat)
    (gather : gold Catalog.aaron = wives + sons + daughters)
    (extra : 0 < sons + daughters) :
    leads Catalog.moses Catalog.israel Catalog.egypt ∧ wives < gold Catalog.aaron := by
  exact ⟨departure,by omega⟩

/-! Exo.32.7 Exo.32.8 Exo.32.9 Exo.32.10 Exo.32.11 Exo.32.12 Exo.32.13 Exo.32.14 | moses egypt abraham isaac israel | What arguments does Moses give?
Moses appeals to the departure from Egypt and to the promise to Abraham, Isaac and Israel. Remembering all three includes the first and the third without identifying the two. -/
theorem plea (appeal : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (names : appeal Catalog.moses Catalog.egypt = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (heard : Talmud.Person → Prop)
    (rule : ∀ x ∈ appeal Catalog.moses Catalog.egypt, heard x) :
    (appeal Catalog.moses Catalog.egypt).Nodup ∧ heard Catalog.abraham ∧ heard Catalog.israel := by
  rw [names] at rule ⊢
  exact ⟨by decide,rule _ (by decide),rule _ (by decide)⟩

/-! Exo.32.16 Exo.32.17 Exo.32.18 | joshua moses | Is the noise the noise of battle?
Josue says, “The noise of battle.” Moses answers, “It is not the cry of men encouraging to fight, nor the shout of men compelling to flee: but I hear the voice of singers.” -/
theorem singers (hears : Talmud.Person → String)
    (j : hears Catalog.joshua = "battle")
    (choice : hears Catalog.moses ∈ ["victory","defeat","singing"])
    (n1 : hears Catalog.moses ≠ "victory")
    (n2 : hears Catalog.moses ≠ "defeat") :
    hears Catalog.moses = "singing" ∧ hears Catalog.joshua ≠ hears Catalog.moses := by
  simp [n1,n2] at choice
  rw [choice,j]
  decide

/-! Exo.32.4 Exo.32.19 Exo.32.20 Exo.32.21 Exo.32.22 Exo.32.23 Exo.32.24 | aaron moses israel egypt | What does Aaron say came out of the fire?
Aaron’s reply to Moses recalls Israel’s request after leaving Egypt. Given both the casting into the fire and the fashioning in the earlier account, the casting cannot exclude the fashioning. -/
theorem aaronsAccount (answers : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (account : answers Catalog.aaron Catalog.moses Catalog.israel Catalog.egypt)
    (cast fashion : Talmud.Person → Prop)
    (c : cast Catalog.aaron)
    (f : fashion Catalog.aaron) :
    answers Catalog.aaron Catalog.moses Catalog.israel Catalog.egypt ∧ ¬ (cast Catalog.aaron → ¬ fashion Catalog.aaron) := by
  grind

/-! Exo.32.25 Exo.32.26 Exo.32.27 Exo.32.28 Exo.32.29 | aaron moses levi israel | How many fell that day?
After the episode with Aaron the sons of Levi follow Moses’ order in the camp of Israel. Douay, Latin and Italian give about twenty-three thousand. Hebrew and Russian give about three thousand. Compare the rounded numbers without treating either as an exact census. -/
theorem slain (order : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (incident : Talmud.Person → Nat)
    (afterCalf : incident Catalog.aaron < order Catalog.moses Catalog.levi Catalog.israel)
    (western eastern : Nat)
    (w : western = 23 * 1000)
    (e : eastern = 3 * 1000) :
    incident Catalog.aaron ≠ order Catalog.moses Catalog.levi Catalog.israel ∧ western - eastern = 20000 ∧ eastern < western := by
  omega

/-! Exo.32.30 Exo.32.31 Exo.32.32 Exo.32.33 Exo.32.34 Exo.32.35 | moses aaron | Whom will the Lord strike out of his book?
Moses asks for his own name to be erased in place of others. Under a rule restricting erasure to the offender, even an offence by Aaron would not by itself justify the erasure of an innocent Moses. -/
theorem book (sinned struck : Talmud.Person → Prop)
    (only : ∀ x, struck x → sinned x)
    (innocent : ¬ sinned Catalog.moses) :
    ¬ struck Catalog.moses ∧ ¬ (sinned Catalog.aaron ∧ struck Catalog.moses) := by
  exact ⟨fun h => innocent (only _ h),fun h => innocent (only _ h.2)⟩

/-! Exo.33.1 Exo.33.2 Exo.33.3 Exo.33.4 Exo.33.5 Exo.33.6 | abraham isaac israel moses egypt sinai | Will the Lord go up in their midst?
Moses is commanded to lead Israel from Egypt toward the land promised to the fathers. The warning distinguishes sending an angel before the people from going up among them. Israel mourns at Horeb, indexed with Sinai. -/
theorem notGoUp (oath : List Talmud.Person)
    (fathers : oath = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (lead : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (journey : lead Catalog.moses Catalog.israel Catalog.egypt)
    (mourn : Talmud.Person → Catalog.Entry → Prop)
    (loss : mourn Catalog.israel Catalog.sinai)
    (goes destroys angel : Talmud.Person → Prop)
    (before : angel Catalog.israel)
    (danger : goes Catalog.israel → destroys Catalog.israel)
    (spare : ¬ destroys Catalog.israel) :
    oath.Nodup ∧ lead Catalog.moses Catalog.israel Catalog.egypt ∧ mourn Catalog.israel Catalog.sinai ∧ angel Catalog.israel ∧ ¬ goes Catalog.israel := by
  rw [fathers]
  exact ⟨by decide,journey,loss,before,fun h => spare (danger h)⟩

/-! Exo.33.8 Exo.33.9 Exo.33.10 Exo.33.11 | joshua nun moses | Who stays in the tabernacle?
The Lord speaks to Moses “face to face, as a man is wont to speak to his friend.” When Moses returns, “his servant Josue the son of Nun … departed not from the tabernacle.” -/
theorem josue (father : Talmud.Person → Talmud.Person)
    (kin : father Catalog.joshua = Catalog.nun)
    (stays : Talmud.Person → Prop)
    (remains : stays Catalog.joshua)
    (returns : ¬ stays Catalog.moses) :
    ∃ p, father p = Catalog.nun ∧ stays p ∧ p ≠ Catalog.moses := by
  exact ⟨Catalog.joshua,kin,remains,fun e => returns (e ▸ remains)⟩

/-! Exo.33.12 Exo.33.13 Exo.33.14 Exo.33.15 Exo.33.16 Exo.33.17 Exo.33.18 Exo.33.19 Exo.33.20 Exo.33.21 Exo.33.22 | moses | What may Moses see?
“Shew me thy glory.” He is set in a hole of the rock and protected “till I pass.” He sees after the passing, not before. -/
theorem afterPassing (guard sees : Talmud.Person → Nat)
    (pass : Nat)
    (hide : guard Catalog.moses ≤ pass)
    (whenSee : pass < sees Catalog.moses) :
    ¬ sees Catalog.moses ≤ pass ∧ guard Catalog.moses < sees Catalog.moses := by
  omega

/-! Exo.34.1 Exo.34.2 Exo.34.3 Exo.34.4 Exo.34.5 | moses sinai | Who hews the second tables?
Moses hews the second pair before going up Sinai. If the new pair matches the first in number, the change in who cuts them does not change the count. -/
theorem secondTables (hewn carried : Talmud.Person → Nat)
    (onMount : Talmud.Person → Catalog.Entry → Nat)
    (order : hewn Catalog.moses < onMount Catalog.moses Catalog.sinai)
    (first : Nat)
    (pair : first = 2)
    (same : carried Catalog.moses = first) :
    carried Catalog.moses = 2 ∧ ¬ onMount Catalog.moses Catalog.sinai ≤ hewn Catalog.moses := by
  omega

/-! Exo.34.6 Exo.34.7 Exo.34.8 Exo.34.9 Exo.34.10 | moses | How far does mercy reach compared with visiting?
In the proclamation heard by Moses, even one thousand exceeds the fourth generation by a factor of 250. The plural thousands supplies a lower bound in this comparison. -/
theorem mercy (mercy penalty : Talmud.Person → Nat)
    (many : 1000 ≤ mercy Catalog.moses)
    (four : penalty Catalog.moses ≤ 4) :
    250 * penalty Catalog.moses ≤ mercy Catalog.moses ∧ penalty Catalog.moses < mercy Catalog.moses := by
  omega

/-! Exo.33.2 Exo.34.11 Exo.34.12 Exo.34.13 Exo.34.14 Exo.34.15 Exo.34.16 | amorites canaan heth perizzites hivites jebusites | What must be done to their worship?
The six peoples are followed by instructions concerning altars, statues and groves. Applying all three to every group gives eighteen pairs of a group and an instruction. The number of objects remains open. -/
theorem destroy (groups : List (Sum Talmud.Person Catalog.Entry))
    (six : groups = [.inr Catalog.amorites,.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites]) :
    groups.Nodup ∧ (groups.flatMap fun p => ["altars","statues","groves"].map (p,·)).length = 18 := by
  rw [six]
  decide

/-! Exo.34.19 Exo.34.20 Exo.34.21 Exo.34.22 Exo.34.23 Exo.34.24 | israel | How often do the males appear?
“Three times in a year all thy males shall appear.” No man lies in wait for their land while they go up. -/
theorem threeTimes (visits : Talmud.Person → Nat)
    (men : Nat)
    (each : visits Catalog.israel = 3 * men) :
    visits Catalog.israel % 3 = 0 ∧ visits Catalog.israel / 3 = men := by
  omega

/-! Exo.34.29 Exo.34.30 Exo.34.31 Exo.34.32 Exo.34.33 Exo.34.34 Exo.34.35 | moses sinai aaron israel | When does Moses wear the veil?
On the descent from Sinai, Aaron and Israel see Moses’ face. In the repeated sequence Moses removes the veil, speaks and covers his face again. Covering follows the audience. -/
theorem veil (descend : Talmud.Person → Catalog.Entry → Nat)
    (see hear : Talmud.Person → Talmud.Person → Nat)
    (cover : Talmud.Person → Nat)
    (first : descend Catalog.moses Catalog.sinai ≤ see Catalog.aaron Catalog.moses)
    (call : see Catalog.aaron Catalog.moses ≤ hear Catalog.israel Catalog.moses)
    (last : hear Catalog.israel Catalog.moses < cover Catalog.moses) :
    descend Catalog.moses Catalog.sinai < cover Catalog.moses ∧ ¬ cover Catalog.moses ≤ see Catalog.aaron Catalog.moses := by
  omega

end Bible.ExodusCalf

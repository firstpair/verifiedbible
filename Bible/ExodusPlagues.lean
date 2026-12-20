import Bible.Catalog

namespace Bible.ExodusPlagues

-- The plagues of Exodus 7–12 in order, with whether the magicians matched them.
def plagues : List (String × Bool) :=
  [("blood", true), ("frogs", true), ("sciniphs", false), ("flies", false), ("murrain", false),
   ("boils", false), ("hail", false), ("locusts", false), ("darkness", false), ("firstborn", false)]

/-! Exo.8.1 Exo.8.2 Exo.8.3 Exo.8.4 Exo.8.5 Exo.8.6 Exo.8.7 Exo.8.8 Exo.8.9 Exo.8.10 Exo.8.11 Exo.8.12 Exo.8.13 Exo.8.14 Exo.8.15 | aaron nile pharaoh moses egypt | Do the magicians match the frogs?
Aaron stretches out his hand over the waters of Egypt. The magicians bring forth frogs as well, yet Pharao asks Moses and Aaron to remove them. Imitating a sign does not imply that no appeal for relief remains. -/
theorem frogs (uses : Talmud.Person → Catalog.Entry)
    (source : uses Catalog.aaron = Catalog.nile)
    (appeals : Talmud.Person → List Talmud.Person)
    (request : appeals Catalog.pharaoh = [Catalog.moses,Catalog.aaron])
    (matched : Catalog.Entry → String → Prop)
    (copy : matched Catalog.egypt "frogs") :
    plagues.lookup "frogs" = some true ∧ uses Catalog.aaron = Catalog.nile ∧
    ¬ (matched Catalog.egypt "frogs" → appeals Catalog.pharaoh = []) := by
  rw [request]
  exact ⟨by decide,source,fun h => (by decide : [Catalog.moses,Catalog.aaron] ≠ []) (h copy)⟩

/-! Exo.8.16 Exo.8.17 Exo.8.18 Exo.8.19 | moses aaron egypt pharaoh | Where do the magicians fail first?
At Moses’ direction Aaron strikes the dust. The magicians report their failure to Pharao. The run of successes for the magicians of Egypt ends after two plagues. This calculation needs no claim about attempts after the third. -/
theorem sciniphs (directs : Talmud.Person → Talmud.Person)
    (command : directs Catalog.moses = Catalog.aaron)
    (report : Catalog.Entry → Talmud.Person)
    (appeal : report Catalog.egypt = Catalog.pharaoh) :
    directs Catalog.moses ≠ report Catalog.egypt ∧ (plagues.takeWhile (·.2)).length = 2 ∧ plagues[2]? = some ("sciniphs",false) := by
  rw [command,appeal]
  decide

/-! Exo.8.20 Exo.8.21 Exo.8.22 Exo.8.23 Exo.8.24 Exo.9.4 Exo.9.6 Exo.9.7 Exo.9.26 | goshen israel pharaoh egypt | Which plagues spare Gessen by name?
Flies and hail are explicitly excluded from Gessen. The intervening murrain is described by the owners of the cattle. Israel and Egypt are distinguished in each case, but the geographic list of exemptions has two entries. -/
theorem division (exempt : Catalog.Entry → List String)
    (area : exempt Catalog.goshen = ["flies","hail"])
    (herdLoss : Talmud.Person → Nat)
    (inspection : herdLoss Catalog.israel = 0)
    (checks : Talmud.Person → Catalog.Entry)
    (king : checks Catalog.pharaoh = Catalog.egypt) :
    "murrain" ∉ exempt Catalog.goshen ∧ (exempt Catalog.goshen).length = 2 ∧ herdLoss Catalog.israel = 0 ∧ checks Catalog.pharaoh ≠ Catalog.goshen := by
  rw [area,king]
  exact ⟨by decide,rfl,inspection,by decide⟩

/-! Exo.8.25 Exo.8.26 Exo.8.27 Exo.8.28 Exo.8.29 Exo.8.30 Exo.8.31 Exo.8.32 | pharaoh egypt moses aaron | How far does Pharao bargain?
Pharao first offers sacrifice within the land. Moses and Aaron ask for a journey of three days. If a permitted distance is measured in days of travel and is below three, it cannot satisfy the request. -/
theorem bargain (allowed : Talmud.Person → Catalog.Entry → Nat)
    (requested : Talmud.Person → Talmud.Person → Nat)
    (limit : allowed Catalog.pharaoh Catalog.egypt < 3)
    (journey : requested Catalog.moses Catalog.aaron = 3) :
    allowed Catalog.pharaoh Catalog.egypt < requested Catalog.moses Catalog.aaron ∧ requested Catalog.moses Catalog.aaron ≠ allowed Catalog.pharaoh Catalog.egypt := by
  omega

/-! Exo.9.1 Exo.9.2 Exo.9.3 Exo.9.4 Exo.9.5 Exo.9.6 Exo.9.7 | moses pharaoh hebrews egypt israel | Which beasts are struck by the murrain?
Moses speaks for the Hebrews and warns Pharao of a murrain among the livestock in the fields. The enumeration has five classes. The report that the herds of Israel were spared prevents extending the loss to every owner. -/
theorem murrain (speaks : Talmud.Person → Talmud.Person → Catalog.Entry)
    (word : speaks Catalog.moses Catalog.pharaoh = Catalog.hebrews)
    (classes : Catalog.Entry → List String)
    (list : classes Catalog.egypt = ["horses","asses","camels","oxen","sheep"])
    (lost : Talmud.Person → Nat)
    (zero : lost Catalog.israel = 0) :
    speaks Catalog.moses Catalog.pharaoh = Catalog.hebrews ∧ (classes Catalog.egypt).Nodup ∧ (classes Catalog.egypt).length = 5 ∧ ¬ ∀ p, 0 < lost p := by
  rw [list]
  exact ⟨word,by decide,rfl,fun h => (Nat.ne_of_gt (h Catalog.israel)) zero⟩

/-! Exo.9.8 Exo.9.9 Exo.9.10 Exo.9.11 Exo.9.12 | moses aaron pharaoh egypt | Can the magicians still stand before Moses?
Moses and Aaron take ashes and Moses scatters them before Pharao. The magicians in Egypt cannot stand before Moses because of their sores. The table puts this event immediately after the murrain. -/
theorem boils (takes : List Talmud.Person)
    (pair : takes = [Catalog.moses,Catalog.aaron])
    (before : Talmud.Person → Talmud.Person)
    (act : before Catalog.moses = Catalog.pharaoh)
    (canStand : Catalog.Entry → Talmud.Person → Prop)
    (failure : ¬ canStand Catalog.egypt Catalog.moses) :
    before Catalog.moses ∉ takes ∧ ¬ canStand Catalog.egypt Catalog.moses ∧ plagues.idxOf ("boils",false) = plagues.idxOf ("murrain",false) + 1 := by
  rw [pair,act]
  exact ⟨by decide,failure,by decide⟩

/-! Exo.9.13 Exo.9.14 Exo.9.15 Exo.9.16 Exo.9.17 | moses pharaoh hebrews | Why is Pharao raised up?
Moses is sent to Pharao to speak for the Hebrews. The speech links showing power with the proclamation of the name throughout the earth. Read this as the stated purpose, conditionally following the two clauses in order. -/
theorem raised (speaks : Talmud.Person → Talmud.Person → Catalog.Entry)
    (word : speaks Catalog.moses Catalog.pharaoh = Catalog.hebrews)
    (raised shown : Talmud.Person → Prop)
    (spoken : Prop)
    (purpose : raised Catalog.pharaoh → shown Catalog.pharaoh)
    (further : shown Catalog.pharaoh → spoken) :
    speaks Catalog.moses Catalog.pharaoh = Catalog.hebrews ∧ (raised Catalog.pharaoh → spoken) := by
  exact ⟨word,fun h => further (purpose h)⟩

/-! Exo.9.18 Exo.9.19 Exo.9.20 Exo.9.21 | pharaoh egypt | Who saved his cattle from the hail?
Among Pharao’s servants in Egypt some respond to the warning and shelter their servants and cattle, while others leave them in the fields. The two responses require distinct witnesses. -/
theorem fearers (houses : Talmud.Person → Catalog.Entry → List Nat)
    (inside : Nat → Prop)
    (heeded : ∃ p ∈ houses Catalog.pharaoh Catalog.egypt, inside p)
    (ignored : ∃ q ∈ houses Catalog.pharaoh Catalog.egypt, ¬ inside q) :
    ∃ p ∈ houses Catalog.pharaoh Catalog.egypt, ∃ q ∈ houses Catalog.pharaoh Catalog.egypt, p ≠ q := by
  obtain ⟨p,h,a⟩ := heeded
  obtain ⟨q,k,b⟩ := ignored
  exact ⟨p,h,q,k,fun e => b (e ▸ a)⟩

/-! Exo.9.22 Exo.9.23 Exo.9.24 Exo.9.25 | egypt moses | What does the hail strike?
The hail strikes people and animals exposed in the field as well as field plants and trees. The scope of the first pair matters for those who have taken shelter. Count the four categories in Egypt and test the condition of exposure. -/
theorem hail (kinds : Catalog.Entry → List String)
    (rows : kinds Catalog.egypt = ["man","beast","herb","tree"])
    (warn : Talmud.Person → Prop)
    (word : warn Catalog.moses)
    (field struck : Nat → Prop)
    (rule : ∀ p, struck p → field p) :
    warn Catalog.moses ∧ (kinds Catalog.egypt).length = 4 ∧ (∀ p, ¬ field p → ¬ struck p) := by
  rw [rows]
  exact ⟨word,rfl,fun p h hit => h (rule p hit)⟩

/-! Exo.9.27 Exo.9.28 Exo.9.29 Exo.9.30 Exo.9.31 Exo.9.32 Exo.9.33 Exo.9.34 Exo.9.35 | pharaoh moses aaron israel | Does Pharao’s confession last?
Pharao calls Moses and Aaron and admits fault. After the storm stops he again refuses to release Israel. His statement during the storm did not suffice to secure the release. -/
theorem confession (calls : Talmud.Person → List Talmud.Person)
    (pair : calls Catalog.pharaoh = [Catalog.moses,Catalog.aaron])
    (admits : Talmud.Person → Prop)
    (confession : admits Catalog.pharaoh)
    (lets : Talmud.Person → Talmud.Person → Prop)
    (later : ¬ lets Catalog.pharaoh Catalog.israel) :
    (calls Catalog.pharaoh).Nodup ∧ ¬ ∀ p, admits p → lets p Catalog.israel := by
  rw [pair]
  exact ⟨by decide,fun h => later (h _ confession)⟩

/-! Exo.9.31 Exo.9.32 |  | Why were the wheat and spelt not hurt?
Flax and barley are exposed at an earlier stage and are damaged. The wheat and winter corn come later. Equal counts in the two groups still allow the outcome to differ for every crop. -/
theorem crops (struck spared : List String)
    (a : struck = ["flax","barley"])
    (b : spared = ["wheat","winter corn"]) :
    struck.length = spared.length ∧ (struck ++ spared).Nodup ∧ "barley" ∉ spared ∧ "wheat" ∉ struck := by
  rw [a,b]
  decide

/-! Exo.10.1 Exo.10.2 Exo.10.3 Exo.10.4 Exo.10.5 Exo.10.6 Exo.10.7 Exo.10.8 | pharaoh moses aaron egypt hebrews | Do the servants side with Moses?
The servants appeal to Pharao because Egypt is being ruined. Moses and Aaron are summoned again. That recall comes after the warning about locusts but before they arrive. It does not grant all the Hebrews leave to go. -/
theorem servants (calls : Talmud.Person → List Talmud.Person)
    (again : calls Catalog.pharaoh = [Catalog.moses,Catalog.aaron])
    (warn reply : Catalog.Entry → Nat)
    (arrival : Nat)
    (one : warn Catalog.egypt < reply Catalog.hebrews)
    (two : reply Catalog.hebrews < arrival) :
    Catalog.aaron ∈ calls Catalog.pharaoh ∧ warn Catalog.egypt < arrival ∧ reply Catalog.hebrews ≠ arrival := by
  rw [again]
  exact ⟨by decide,by omega,by omega⟩

/-! Exo.10.9 Exo.10.10 Exo.10.11 Exo.10.12 Exo.10.13 Exo.10.14 Exo.10.15 | pharaoh egypt moses | Who may go, on Pharao’s word?
Moses asks to take young and old, sons and daughters, together with the flocks. Pharao’s permission is for men only. If anyone in the requested party is outside that group, the narrower permission leaves someone behind in Egypt. -/
theorem menOnly (count : Talmud.Person → Catalog.Entry → Nat)
    (men others : Nat)
    (offer : count Catalog.pharaoh Catalog.egypt = men)
    (request : count Catalog.moses Catalog.egypt = men + others)
    (extra : 0 < others) :
    count Catalog.pharaoh Catalog.egypt < count Catalog.moses Catalog.egypt ∧ count Catalog.moses Catalog.egypt - count Catalog.pharaoh Catalog.egypt = others := by
  omega

/-! Exo.10.16 Exo.10.17 Exo.10.18 Exo.10.19 Exo.10.20 | pharaoh moses aaron egypt red-sea israel | Does removal of the locusts bring release?
Pharao appeals to Moses and Aaron. The wind carries the locusts into the Red Sea and leaves none on the coasts of Egypt. Yet Israel is still detained. Removal of the plague and release of the people are distinct outcomes. -/
theorem locusts (summons : Talmud.Person → List Talmud.Person)
    (request : summons Catalog.pharaoh = [Catalog.moses,Catalog.aaron])
    (wind : Catalog.Entry → Catalog.Entry)
    (endPoint : wind Catalog.egypt = Catalog.«red-sea»)
    (remaining : Catalog.Entry → Nat)
    (cleared : remaining Catalog.egypt = 0)
    (lets : Talmud.Person → Talmud.Person → Prop)
    (refusal : ¬ lets Catalog.pharaoh Catalog.israel) :
    Catalog.moses ∈ summons Catalog.pharaoh ∧ wind Catalog.egypt ≠ Catalog.egypt ∧ plagues.idxOf ("locusts",false) = 7 ∧ ¬ (remaining Catalog.egypt = 0 → lets Catalog.pharaoh Catalog.israel) := by
  rw [request,endPoint]
  exact ⟨by decide,by decide,by decide,fun h => refusal (h cleared)⟩

/-! Exo.10.21 Exo.10.22 Exo.10.23 | egypt moses israel | How long was the darkness?
Moses stretches out his hand. Egypt is dark for three days while the dwellings of Israel have light. The contrast holds on each of the three days if the given reports cover the whole interval. -/
theorem darkness (starts : Talmud.Person → Nat)
    (dark : Catalog.Entry → Nat → Prop)
    (light : Talmud.Person → Nat → Prop)
    (one : ∀ i < 3, dark Catalog.egypt (starts Catalog.moses + i))
    (two : ∀ i < 3, light Catalog.israel (starts Catalog.moses + i)) :
    ∀ t, starts Catalog.moses ≤ t → t < starts Catalog.moses + 3 → dark Catalog.egypt t ∧ light Catalog.israel t := by
  intro t h k
  obtain ⟨i,h₁,h₂⟩ : ∃ i, i < 3 ∧ t = starts Catalog.moses + i := ⟨t - starts Catalog.moses,by omega,by omega⟩
  rw [h₂]
  exact ⟨one _ h₁,two _ h₁⟩

/-! Exo.10.24 Exo.10.25 Exo.10.26 Exo.10.27 Exo.10.28 Exo.10.29 | pharaoh moses aaron | Will a hoof remain?
Pharao’s offer allows the children to go but retains the flocks. Moses insists on taking every animal. The two plans agree on the number left behind only if there is no flock. Douay names Aaron as well in the summons. -/
theorem noHoof (summoned : Talmud.Person → List Talmud.Person)
    (call : summoned Catalog.pharaoh = [Catalog.moses,Catalog.aaron])
    (leaves : Talmud.Person → Nat)
    (flock : Nat)
    (one : leaves Catalog.pharaoh = flock)
    (two : leaves Catalog.moses = flock - flock) :
    Catalog.aaron ∈ summoned Catalog.pharaoh ∧ leaves Catalog.moses = 0 ∧ (leaves Catalog.pharaoh = leaves Catalog.moses ↔ flock = 0) := by
  rw [call,one,two]
  exact ⟨by decide,by omega,by omega⟩

/-! Exo.11.1 Exo.11.2 Exo.11.3 Exo.11.4 Exo.11.5 Exo.11.6 Exo.11.7 Exo.11.8 Exo.11.9 Exo.11.10 | moses aaron pharaoh egypt israel | Who is struck in the last plague?
The announcement reaches from Pharao’s firstborn to the servant at the mill and the cattle of Egypt. Moses and Aaron have performed the signs. The warning explicitly distinguishes Israel. A rule applying the same outcome everywhere would erase that distinction. -/
theorem lastPlague (speakers : List Talmud.Person)
    (pair : speakers = [Catalog.moses,Catalog.aaron])
    (rules : Talmud.Person → Catalog.Entry)
    (land : rules Catalog.pharaoh = Catalog.egypt)
    (suffers : Catalog.Entry → Prop)
    (spared : Talmud.Person → Prop)
    (warning : suffers Catalog.egypt)
    (escape : spared Catalog.israel) :
    Catalog.pharaoh ∉ speakers ∧ suffers (rules Catalog.pharaoh) ∧ spared Catalog.israel ∧ plagues.getLast? = some ("firstborn",false) := by
  rw [pair,land]
  exact ⟨by decide,warning,escape,by decide⟩

/-! Exo.12.1 Exo.12.2 Exo.12.3 Exo.12.4 Exo.12.5 Exo.12.6 Exo.12.7 Exo.12.8 Exo.12.9 Exo.12.10 Exo.12.11 Exo.12.12 Exo.12.13 | egypt moses aaron israel passover | Where is the blood put?
The instructions to Moses and Aaron for Israel in Egypt specify the two side posts and the upper post. There are three surfaces, with the side-post description repeated. A list of distinct descriptions alone would count two. -/
theorem doorposts (address : Catalog.Entry → List Talmud.Person)
    (pair : address Catalog.egypt = [Catalog.moses,Catalog.aaron])
    (rite : Talmud.Person → Catalog.Entry)
    (name : rite Catalog.israel = Catalog.passover)
    (marks : Catalog.Entry → List String)
    (act : marks Catalog.passover = ["side","side","upper"]) :
    let sites := marks (rite Catalog.israel)
    (address Catalog.egypt).Nodup ∧ sites.length = 3 ∧ sites.eraseDups.length = 2 ∧ sites.count "side" = 2 := by
  rw [pair,name,act]
  decide

/-! Exo.12.14 Exo.12.15 Exo.12.16 Exo.12.17 Exo.12.18 Exo.12.19 Exo.12.20 Exo.12.21 Exo.12.22 Exo.12.23 Exo.12.24 Exo.12.25 Exo.12.26 Exo.12.27 | moses israel egypt | Who is cut off for leaven?
The command communicated by Moses concerns a seven-day interval and includes both stranger and native. If both violate the stated restriction, the same consequence follows for each. Descent alone gives neither group an exemption. -/
theorem leaven (teaches : Talmud.Person → Talmud.Person × Catalog.Entry)
    (memorial : teaches Catalog.moses = (Catalog.israel,Catalog.egypt))
    (eats cutOff : Bool → Prop)
    (law : ∀ native, eats native → cutOff native) :
    teaches Catalog.moses = (Catalog.israel,Catalog.egypt) ∧ (eats false ∧ eats true → cutOff false ∧ cutOff true) := by
  exact ⟨memorial,fun h => ⟨law _ h.1,law _ h.2⟩⟩

/-! Exo.12.28 Exo.12.29 Exo.12.30 Exo.12.31 Exo.12.32 Exo.12.33 Exo.12.34 | pharaoh moses aaron egypt israel | Was any house without its dead?
The statement about the houses of Egypt rules out a count of zero in any of the houses being described. It gives no upper bound. Pharao calls Moses and Aaron and tells them to leave with the children of Israel. -/
theorem everyHouse (calls : Talmud.Person → List Talmud.Person)
    (pair : calls Catalog.pharaoh = [Catalog.moses,Catalog.aaron])
    (house : Catalog.Entry → Nat → Prop)
    (dead : Nat → Nat)
    (report : ∀ h, house Catalog.egypt h → dead h ≠ 0)
    (people : Talmud.Person → Talmud.Person)
    (go : people Catalog.moses = Catalog.israel) :
    Catalog.aaron ∈ calls Catalog.pharaoh ∧ people Catalog.moses = Catalog.israel ∧ ∀ h, house Catalog.egypt h → 1 ≤ dead h := by
  rw [pair]
  exact ⟨by decide,go,fun h p => Nat.pos_of_ne_zero (report h p)⟩

/-! Exo.12.35 Exo.12.36 Exo.12.37 Exo.12.38 Exo.12.39 Exo.12.40 Exo.12.41 Exo.12.42 Exo.12.43 Exo.12.44 Exo.12.45 Exo.12.46 Exo.12.47 Exo.12.48 Exo.12.49 Exo.12.50 Exo.12.51 | israel rameses succoth-h5523h egypt | Who went up with them?
The route starts at Ramesse in Egypt and goes to Socoth. The estimate counts men on foot, excluding children. A mixed multitude also leaves with Israel. Even a positive additional group alone takes the travelling total above that first count. -/
theorem mixed (way : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (route : way Catalog.israel = (Catalog.rameses,Catalog.«succoth-h5523h»))
    (region : Catalog.Entry → Catalog.Entry)
    (place : region Catalog.rameses = Catalog.egypt)
    (men children others : Nat)
    (many : 0 < others) :
    region (way Catalog.israel).1 = Catalog.egypt ∧ (way Catalog.israel).1 ≠ (way Catalog.israel).2 ∧ men < men + children + others := by
  rw [route]
  exact ⟨place,by decide,by omega⟩

/-! Exo.12.43 Exo.12.44 Exo.12.45 Exo.12.46 Exo.12.47 Exo.12.48 Exo.12.49 Exo.12.50 | passover moses aaron israel | Who may eat the Phase?
The instruction to Moses and Aaron for the Phase states one law for the native and the resident stranger. The condition on circumcision of males in the household excludes a household with even one outstanding case under this rule. -/
theorem phase (told : Catalog.Entry → List Talmud.Person)
    (pair : told Catalog.passover = [Catalog.moses,Catalog.aaron])
    (law : Talmud.Person → Bool → Prop)
    (circ : Nat → Prop)
    (rule : ∀ native, law Catalog.israel native → ∀ p, circ p) :
    (told Catalog.passover).length = 2 ∧ ((∃ p, ¬ circ p) → ¬ law Catalog.israel true ∧ ¬ law Catalog.israel false) := by
  rw [pair]
  exact ⟨rfl,fun ⟨p,no⟩ => ⟨fun h => no (rule _ h p),fun h => no (rule _ h p)⟩⟩

/-! Exo.13.1 Exo.13.2 Exo.13.3 Exo.13.4 Exo.13.5 Exo.13.6 Exo.13.7 Exo.13.8 Exo.13.9 Exo.13.10 | moses israel egypt abib canaan heth amorites hivites jebusites | How many days of unleavened bread, and which is the feast?
Moses reminds Israel of the departure from Egypt in Abib. In this list five peoples are named. The seven days of unleavened bread culminate in the feast. Count from the first day inclusively, regardless of the starting date. -/
theorem seventhDay (reminds : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (date : reminds Catalog.moses Catalog.israel = (Catalog.egypt,Catalog.abib))
    (people : List (Sum Talmud.Person Catalog.Entry))
    (roll : people = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.hivites,.inr Catalog.jebusites])
    (start feast : Nat)
    (last : feast = start + 6) :
    (reminds Catalog.moses Catalog.israel).2 = Catalog.abib ∧ people.length = 5 ∧ people.Nodup ∧ feast - start + 1 = 7 := by
  rw [date,roll]
  exact ⟨rfl,rfl,by decide,by omega⟩

/-! Exo.13.11 Exo.13.12 Exo.13.13 Exo.13.14 Exo.13.15 | egypt pharaoh | What happens to an unredeemed firstborn ass?
The explanation for the child recalls Pharao’s refusal and the death of the firstborn in Egypt. In the stated rule for the ass, failure to redeem entails death. Survival therefore implies redemption. -/
theorem firstbornAss (king : Catalog.Entry → Talmud.Person)
    (office : king Catalog.egypt = Catalog.pharaoh)
    (refuses : Talmud.Person → Prop)
    (history : refuses Catalog.pharaoh)
    (redeemed killed : Prop)
    (rule : ¬ redeemed → killed) :
    refuses (king Catalog.egypt) ∧ (¬ killed → redeemed) := by
  rw [office]
  exact ⟨history,fun no => Classical.byContradiction (fun n => no (rule n))⟩

end Bible.ExodusPlagues

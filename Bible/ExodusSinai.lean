import Bible.Catalog

namespace Bible.ExodusSinai

/-! Exo.16.1 Exo.16.2 Exo.16.3 Num.33.3 | israel egypt sin elim sinai moses aaron | When do they reach the desert of Sin?
Israel reaches Sin between Elim and Sinai on day fifteen of month two. Compare the departure from Egypt in Numbers on the fifteenth of the first month. This fixes the difference in calendar months without assuming a number of days. -/
theorem oneMonth (depart arrive : Talmud.Person → Catalog.Entry → Nat × Nat)
    (date : depart Catalog.israel Catalog.egypt = (1,15))
    (next : arrive Catalog.israel Catalog.sin = (2,15))
    (between : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (whereSin : between Catalog.sin Catalog.elim Catalog.sinai)
    (grumble : Talmud.Person → Talmud.Person → Prop)
    (both : grumble Catalog.israel Catalog.moses ∧ grumble Catalog.israel Catalog.aaron) :
    let a := depart Catalog.israel Catalog.egypt
    let b := arrive Catalog.israel Catalog.sin
    (b.1 - a.1,b.2) = (1,a.2) ∧ between Catalog.sin Catalog.elim Catalog.sinai ∧
    ∀ p ∈ [Catalog.aaron,Catalog.moses], grumble Catalog.israel p := by
  simp [date,next,whereSin,both]

/-! Exo.16.6 Exo.16.7 Exo.16.8 Exo.16.9 Exo.16.10 Exo.16.11 Exo.16.12 | israel egypt moses aaron | Against whom do they murmur?
Moses distinguishes the people they address from the one against whom they actually complain. The recollection of Egypt is compatible with addressing both messengers. -/
theorem murmuring (address against : Talmud.Person → Talmud.Person → Prop)
    (remember : Talmud.Person → Catalog.Entry → Prop)
    (god : Talmud.Person → Prop)
    (h : god Catalog.israel)
    (meal : remember Catalog.israel Catalog.egypt)
    (both : address Catalog.israel Catalog.moses ∧ address Catalog.israel Catalog.aaron)
    (only : ∀ p, god Catalog.israel → address Catalog.israel p → ¬ against Catalog.israel p) :
    remember Catalog.israel Catalog.egypt ∧ ∀ p ∈ [Catalog.moses,Catalog.aaron], address Catalog.israel p ∧ ¬ against Catalog.israel p := by
  refine ⟨meal,fun p hp => ?_⟩
  have a : address Catalog.israel p := by
      simp at hp
      exact hp.elim (fun e => e.symm ▸ both.1) (fun e => e.symm ▸ both.2)
  exact ⟨a,only p h a⟩

/-! Exo.16.13 Exo.16.14 Exo.16.15 Exo.16.16 Exo.16.17 Exo.16.18 Exo.16.19 Exo.16.20 Exo.16.21 Exo.16.22 Exo.16.23 Exo.16.24 Exo.16.25 Exo.16.26 Exo.16.27 Exo.16.28 Exo.16.29 Exo.16.30 Exo.16.31 | israel moses | When do the quails and the manna come?
The quails arrive before the morning dew. Moses explains what the people see once the dew disappears. In the narrative order the explanation comes after both provisions. -/
theorem eveningMorning (quails dew : Talmud.Person → Nat)
    (explain : Talmud.Person → Talmud.Person → Nat)
    (first : quails Catalog.israel < dew Catalog.israel)
    (thenBread : dew Catalog.israel ≤ explain Catalog.moses Catalog.israel) :
    quails Catalog.israel < explain Catalog.moses Catalog.israel ∧ explain Catalog.moses Catalog.israel ≠ quails Catalog.israel := by
  omega

/-! Exo.16.16 Exo.16.17 Exo.16.18 | israel | Did anyone gather more than his gomor?
The instruction allows one gomor per person. Households of equal size have the same measured allocation even if they gathered different quantities. -/
theorem gomor (size gather ration : Talmud.Person → Nat → Nat)
    (measure : ∀ h, ration Catalog.israel h = size Catalog.israel h)
    (a b : Nat)
    (same : size Catalog.israel a = size Catalog.israel b)
    (more : gather Catalog.israel b < gather Catalog.israel a) :
    ration Catalog.israel a = ration Catalog.israel b ∧ ¬ ∀ h, gather Catalog.israel h = ration Catalog.israel h := by
  rw [measure,measure,same]
  refine ⟨rfl, fun h => ?_⟩
  rw [h,h,measure,measure,same] at more
  exact (Nat.lt_irrefl _ more)

/-! Exo.16.19 Exo.16.20 Exo.16.21 Exo.16.22 Exo.16.23 Exo.16.24 Exo.16.25 Exo.16.26 Exo.16.27 Exo.16.28 Exo.16.29 Exo.16.30 | moses | When does the kept manna rot?
Moses gives special instructions for the sixth day. Of the first six days’ portions kept overnight, the sixth is the only one protected from spoiling in this reading. -/
theorem rots (keep : Talmud.Person → Nat → Prop)
    (spoils : Nat → Prop)
    (permit : ∀ d, keep Catalog.moses d ↔ d = 6)
    (rule : ∀ d, 1 ≤ d → d ≤ 6 → (spoils d ↔ ¬ keep Catalog.moses d)) :
    ∀ d, 1 ≤ d → d ≤ 6 → (spoils d ↔ d < 6) := by
  intro d lo hi
  rw [rule d lo hi,permit]
  omega

/-! Exo.16.32 Exo.16.33 Exo.16.34 Exo.16.35 Exo.16.36 | israel egypt canaan moses aaron | How much manna is laid up?
Moses directs Aaron to preserve a gomor for future generations. The tenth of an ephi in the vessel is a sample of the food eaten on the way from Egypt to Chanaan. -/
theorem ephi (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (r : route Catalog.israel = (Catalog.egypt,Catalog.canaan))
    (reserve : Talmud.Person → Talmud.Person → Nat)
    (gomor ephi : Nat)
    (jar : reserve Catalog.moses Catalog.aaron = gomor)
    (scale : ephi = 10 * gomor) :
    (route Catalog.israel).1 ≠ (route Catalog.israel).2 ∧ reserve Catalog.moses Catalog.aaron * 10 = ephi := by
  rw [r,jar,scale]
  exact ⟨by decide,Nat.mul_comm _ _⟩

/-! Exo.17.8 Exo.17.9 Exo.17.10 Exo.17.11 Exo.17.12 Exo.17.13 Exo.17.14 Exo.17.15 | joshua amalek israel rephidim moses aaron hur | Who fights and who stands on the hill?
Josue chooses men and fights Amalec, while “Moses, and Aaron, and Hur went up upon the top of the hill.” One commands below and three stand above. Moses builds an altar, “The Lord my exaltation.” -/
theorem hill (fights : Talmud.Person → Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (command : fights Catalog.joshua Catalog.amalek Catalog.israel Catalog.rephidim)
    (hill : List Talmud.Person)
    (party : hill = [Catalog.moses,Catalog.aaron,Catalog.hur]) :
    fights Catalog.joshua Catalog.amalek Catalog.israel Catalog.rephidim ∧ hill.Nodup ∧ hill.length = 3 ∧ Catalog.joshua ∉ hill := by
  rw [party]
  exact ⟨command,by decide⟩

/-! Exo.18.1 Exo.18.2 Exo.18.3 Exo.18.4 Exo.18.5 Exo.18.6 Exo.18.7 | midian jethro israel egypt moses zipporah gershom eliezer pharaoh-h6547i | Whom does Jethro bring to Moses?
The priest of Madian hears of Israel’s deliverance from Egypt and brings Moses his wife and sons. The explanation of Eliezer’s name refers back to the earlier escape from Pharao. -/
theorem family (priest : Catalog.Entry → Talmud.Person)
    (host : priest Catalog.midian = Catalog.jethro)
    (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (news : hears Catalog.jethro Catalog.israel Catalog.egypt)
    (brings : Talmud.Person → Talmud.Person → List Talmud.Person)
    (party : brings Catalog.jethro Catalog.moses = [Catalog.zipporah,Catalog.gershom,Catalog.eliezer])
    (recalls : Talmud.Person → Talmud.Person)
    (name : recalls Catalog.eliezer = Catalog.«pharaoh-h6547i») :
    let party := brings (priest Catalog.midian) Catalog.moses
    hears (priest Catalog.midian) Catalog.israel Catalog.egypt ∧ party.length = 3 ∧ party.Nodup ∧ party.getLast?.map recalls = some Catalog.«pharaoh-h6547i» := by
  simp only [host,party]
  exact ⟨news,rfl,by decide,congrArg some name⟩

/-! Exo.18.8 Exo.18.9 Exo.18.10 | moses jethro israel pharaoh egypt | Why does Jethro bless the Lord?
Hearing Moses’ account of the rescue of Israel from Pharao in Egypt precedes Jethro’s rejoicing, which precedes his blessing. -/
theorem blessing (tells : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (joy bless : Talmud.Person → Nat)
    (t : tells Catalog.moses Catalog.jethro Catalog.israel Catalog.pharaoh Catalog.egypt < joy Catalog.jethro)
    (j : joy Catalog.jethro < bless Catalog.jethro) :
    tells Catalog.moses Catalog.jethro Catalog.israel Catalog.pharaoh Catalog.egypt + 2 ≤ bless Catalog.jethro := by
  omega

/-! Exo.18.13 Exo.18.14 Exo.18.15 Exo.18.16 Exo.18.17 Exo.18.18 Exo.18.19 Exo.18.20 Exo.18.21 Exo.18.22 Exo.18.23 Exo.18.24 Exo.18.25 Exo.18.26 Exo.18.27 | moses israel | How many rulers does each thousand need?
Count offices by rank assuming complete groups of a thousand, a hundred, fifty and ten. The calculation counts seats. It leaves open whether one man serves at two ranks. -/
theorem rulers (offices : Talmud.Person → Talmud.Person → Nat → Nat)
    (blocks : Nat)
    (rule : ∀ n, offices Catalog.moses Catalog.israel n = (1000 * blocks) / n) :
    offices Catalog.moses Catalog.israel 1000 + offices Catalog.moses Catalog.israel 100 + offices Catalog.moses Catalog.israel 50 + offices Catalog.moses Catalog.israel 10 = 131 * blocks := by
  simp only [rule]
  omega

/-! Exo.19.1 Exo.19.2 Exo.19.3 Exo.19.4 Exo.19.5 Exo.19.6 Exo.19.7 | israel egypt sinai-wilderness rephidim moses | When do they come to Sinai?
Israel reaches the wilderness of Sinai from Raphidim in the third month, counting the month of departure from Egypt as the first. Moses conveys a promise conditional on observing the covenant. -/
theorem thirdMonth (since : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (month : since Catalog.israel Catalog.egypt Catalog.«sinai-wilderness» = 3)
    (fromSite : Catalog.Entry → Catalog.Entry)
    (step : fromSite Catalog.«sinai-wilderness» = Catalog.rephidim)
    (keep special : Talmud.Person → Prop)
    (proclaim : Talmud.Person → Talmud.Person → Prop)
    (call : proclaim Catalog.moses Catalog.israel)
    (offer : ∀ x, proclaim Catalog.moses x → keep x → special x) :
    since Catalog.israel Catalog.egypt Catalog.«sinai-wilderness» - 1 = 2 ∧ fromSite Catalog.«sinai-wilderness» ≠ Catalog.«sinai-wilderness» ∧ (¬ special Catalog.israel → ¬ keep Catalog.israel) := by
  rw [month,step]
  exact ⟨rfl,by decide,fun n h => n (offer _ call h)⟩

/-! Exo.19.11 Exo.19.12 Exo.19.13 Exo.19.14 Exo.19.15 Exo.19.16 Exo.19.17 Exo.19.18 | sinai moses | On which day does the Lord come down?
Counting the first preparation day as day one, the third day lies two days later. -/
theorem thirdDay (prepare : Talmud.Person → Nat)
    (descent : Catalog.Entry → Nat)
    (order : descent Catalog.sinai + 1 = prepare Catalog.moses + 3) :
    descent Catalog.sinai - prepare Catalog.moses = 2 ∧ prepare Catalog.moses < descent Catalog.sinai := by
  omega

/-! Exo.19.20 Exo.19.21 Exo.19.22 Exo.19.23 Exo.19.24 Exo.19.25 | sinai moses aaron | Who may come up the mount?
The instruction to Moses singles out Aaron. A priest outside the named pair cannot appeal to this permission on the basis of office alone. -/
theorem limits (allowed : Talmud.Person → Catalog.Entry → Prop)
    (rule : ∀ x, allowed x Catalog.sinai ↔ x ∈ [Catalog.moses,Catalog.aaron]) :
    allowed Catalog.aaron Catalog.sinai ∧ ∀ x, x ≠ Catalog.moses → x ≠ Catalog.aaron → ¬ allowed x Catalog.sinai := by
  simp [rule]
  grind

-- The commandments of the second table, Exodus 20:13–17.
def secondTable : List String := ["kill", "adultery", "steal", "false witness", "covet"]

/-! Exo.20.1 Exo.20.2 Exo.20.3 Exo.20.4 Exo.20.5 Exo.20.6 Exo.20.7 Exo.20.8 Exo.20.9 Exo.20.10 Exo.20.11 Exo.20.12 Exo.20.13 Exo.20.14 Exo.20.15 Exo.20.16 Exo.20.17 | egypt | How many prohibitions close the decalogue?
Count coveting as a single heading with several objects. The five distinct prohibitions in this grouping follow the declaration of deliverance from Egypt. -/
theorem decalogue (prologue : Catalog.Entry → Nat)
    (ban : String → Nat)
    (sequence : ∀ x ∈ secondTable, prologue Catalog.egypt < ban x) :
    secondTable.length = 5 ∧ secondTable.Nodup ∧ prologue Catalog.egypt < ban "covet" := by
  exact ⟨rfl,by decide,sequence _ (by decide)⟩

/-! Exo.20.18 Exo.20.19 Exo.20.20 Exo.20.21 Exo.20.22 | moses israel | Why do the people stand afar off?
The people draw back while Moses approaches the cloud. Their request for a mediator is consistent with keeping their distance. -/
theorem afarOff (distance : Talmud.Person → Nat)
    (boundary : Nat)
    (drawsNear : distance Catalog.moses ≤ boundary)
    (back : boundary < distance Catalog.israel) :
    distance Catalog.moses < distance Catalog.israel ∧ distance Catalog.israel - distance Catalog.moses ≠ 0 := by
  omega

/-! Exo.20.25 Exo.20.26 |  | What defiles an altar of stone?
“If thou lift up a tool upon it, it shall be defiled.” An altar built with a tool is defiled. One built without a tool is not defiled by that cause. -/
theorem altar (tool defiled : Prop) (rule : tool → defiled) (h : tool) : defiled := rule h

/-! Exo.21.9 Exo.21.15 Exo.21.16 Exo.21.17 Exo.21.20 |  | Which offences against parents bring death?
“He that striketh his father or mother … He that curseth his father, or mother, shall die.” Striking and cursing, of either parent, make four cases. The stealer of a man also dies. -/
theorem parents : (["strike", "curse"].flatMap (fun a => ["father", "mother"].map (a, ·))).length = 4 := by decide

/-! Exo.21.26 Exo.21.27 |  | Does a tooth free a servant as an eye does?
For an eye put out he shall let them go free, and for a tooth “in like manner.” The greater and the lesser injury free alike. -/
theorem eyeTooth (free : String → Prop) (eye : free "eye") (tooth : free "tooth") : free "eye" ∧ free "tooth" :=
  ⟨eye, tooth⟩

/-! Exo.22.6 |  | Who pays for the fire?
“He that kindled the fire shall make good the loss.” The loss is paid in full: what is owed equals what was lost. -/
theorem fire (loss paid : Nat) (h : paid = loss) : loss - paid = 0 := by omega

/-! Exo.22.10 Exo.22.12 Exo.22.13 Exo.22.14 Exo.22.15 |  | When does a borrower pay?
A borrower pays if the beast is hurt or dies “the owner not being present.” If the owner is present he does not. -/
theorem borrower (present pays : Prop) (r1 : ¬ present → pays) (r2 : present → ¬ pays) : pays ↔ ¬ present :=
  ⟨fun p h => r2 h p, r1⟩

/-! Exo.22.20 Exo.22.21 Exo.22.22 Exo.22.23 Exo.22.24 Exo.22.25 Exo.22.26 Exo.22.27 | israel egypt | Who will hear the widow’s cry?
The recollection of residence in Egypt precedes the protection of strangers, widows and orphans. If the afflicted cry is heard, denying a hearing is inconsistent with the stated chain of consequences. -/
theorem widows (resident : Talmud.Person → Catalog.Entry → Prop)
    (past : resident Catalog.israel Catalog.egypt)
    (hurt cry heard : Prop)
    (c : hurt → cry)
    (h : cry → heard) :
    resident Catalog.israel Catalog.egypt ∧ (¬ heard → ¬ hurt) := by
  grind

/-! Exo.22.30 |  | When is the firstborn given?
“Seven days let it be with its dam, the eighth day thou shalt give it to me.” The giving day comes after the seven. -/
theorem eighth : 7 < 8 ∧ 7 + 1 = 8 := by decide

/-! Exo.23.6 Exo.23.7 Exo.23.8 Exo.23.9 Exo.23.10 Exo.23.11 | israel egypt | How is the land’s seven-year cycle divided?
The memory of being a stranger in Egypt precedes the instruction to leave the seventh year’s crop for the needy. In complete cycles each year of rest corresponds to six years of sowing. -/
theorem sabbatical (resident : Talmud.Person → Catalog.Entry → Prop)
    (past : resident Catalog.israel Catalog.egypt)
    (years sown rest : Nat)
    (whole : years = 7 * rest)
    (pair : sown + rest = years) :
    resident Catalog.israel Catalog.egypt ∧ sown = 6 * rest := by
  exact ⟨past,by omega⟩

/-! Exo.23.14 Exo.23.15 Exo.23.16 | egypt | How many feasts each year?
Unleavened bread recalls departure from Egypt. Count it once alongside the harvest and ingathering. -/
theorem threeFeasts (departureMonth : Catalog.Entry → Nat)
    (bread : Nat)
    (whenBread : bread = departureMonth Catalog.egypt)
    (year : List String)
    (feasts : year = ["unleavened bread","harvest","ingathering"]) :
    bread = departureMonth Catalog.egypt ∧ year.length = 3 ∧ year.Nodup := by
  rw [feasts]
  exact ⟨whenBread,by decide⟩

/-! Exo.23.20 Exo.23.21 Exo.23.22 Exo.23.23 Exo.23.24 Exo.23.25 Exo.23.26 Exo.23.27 Exo.23.28 Exo.23.29 Exo.23.30 Exo.23.31 Exo.23.32 Exo.23.33 | philistia great-sea amorites heth perizzites canaan hivites jebusites red-sea euphrates | Why not drive them out in one year?
The three groups in the notice about hornets form a proper subset of the six peoples in the promise. The extent of the boundary does not fix a single year for possession. Heth and Chanaan stand for the named groups in this index. -/
theorem littleByLittle (coast : Catalog.Entry → Catalog.Entry)
    (sea : coast Catalog.philistia = Catalog.«great-sea»)
    (years : Nat)
    (gradual : 1 < years) :
    let six : List (Sum Talmud.Person Catalog.Entry) := [.inr Catalog.amorites,.inl Catalog.heth,.inr Catalog.perizzites,.inr Catalog.canaan,.inr Catalog.hivites,.inr Catalog.jebusites]
    let three : List (Sum Talmud.Person Catalog.Entry) := [.inr Catalog.hivites,.inr Catalog.canaan,.inl Catalog.heth]
    three ⊆ six ∧ ¬ six ⊆ three ∧ [Catalog.«red-sea»,coast Catalog.philistia,Catalog.euphrates].Nodup ∧ years ≠ 1 := by
  rw [sea]
  exact ⟨by decide,by decide,by decide,by omega⟩

/-! Exo.24.2 Exo.24.3 Exo.24.4 Exo.24.5 Exo.24.6 Exo.24.7 Exo.24.8 | moses israel | How was the blood divided?
“Moses took half of the blood, and put it into bowls: and the rest he poured upon the altar.” Two equal halves. He built twelve titles for the twelve tribes. -/
theorem halfBlood (blood : Talmud.Person → Nat)
    (even : blood Catalog.moses % 2 = 0)
    (titles tribes : Talmud.Person → Nat)
    (memorial : titles Catalog.moses = tribes Catalog.israel)
    (count : tribes Catalog.israel = 12) :
    blood Catalog.moses / 2 + blood Catalog.moses / 2 = blood Catalog.moses ∧ titles Catalog.moses = 12 := by
  omega

/-! Exo.24.1 Exo.24.9 Exo.24.10 Exo.24.11 Exo.24.12 Exo.24.13 Exo.24.14 Exo.24.15 Exo.24.16 Exo.24.17 Exo.24.18 | israel moses aaron nadab abihu sinai joshua hur | How long was Moses on the mount?
Four are named alongside seventy elders. Assuming disjoint groups, seventy-four are in the first ascent. The later order pairs Josue with Moses, leaving Aaron and Hur to hear disputes. Moses’ stay on Sinai counts forty days. -/
theorem fortyDays (elders : Talmud.Person → List Talmud.Person)
    (n : (elders Catalog.israel).length = 70)
    (separate : ∀ x ∈ elders Catalog.israel, x ∉ [Catalog.moses,Catalog.aaron,Catalog.nadab,Catalog.abihu])
    (stay : Talmud.Person → Catalog.Entry → Nat)
    (days : stay Catalog.moses Catalog.sinai = 40) :
    let named := [Catalog.moses,Catalog.aaron,Catalog.nadab,Catalog.abihu]
    (named ++ elders Catalog.israel).length = 74 ∧ Catalog.aaron ∉ elders Catalog.israel ∧
    (∀ x ∈ [Catalog.moses,Catalog.joshua], x ∉ [Catalog.aaron,Catalog.hur]) ∧ stay Catalog.moses Catalog.sinai - 6 = 34 := by
  refine ⟨by simp [n],fun h => separate _ h (by decide),by decide,by omega⟩

end Bible.ExodusSinai

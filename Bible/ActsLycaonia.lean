import Bible.Catalog

namespace Bible.ActsLycaonia

/-! Act.14.1 Act.14.2 Act.14.3 Act.14.4 | iconium judah greeks-nt gentile | Does a divided city imply identical reactions within either audience?
At Iconium Jews and Greeks believe. Unbelieving Jews stir up Gentiles against the brethren, who stay speaking with confidence. The city divides. The reference to both believing and unbelieving Jews alone excludes a uniform response among them. -/
theorem division (inCity amongGreeks incited : Catalog.Entry → Prop)
    (among : Talmud.Person → Nat → Prop)
    (believes : Nat → Prop)
    (whereAt : inCity Catalog.iconium)
    (yesGroup : ∃ i, among Catalog.judah i ∧ believes i)
    (noGroup : ∃ i, among Catalog.judah i ∧ ¬ believes i)
    (other : amongGreeks Catalog.«greeks-nt» ∧ incited Catalog.gentile) :
    inCity Catalog.iconium ∧ amongGreeks Catalog.«greeks-nt» ∧ incited Catalog.gentile ∧ ∃ i j, i ≠ j ∧ among Catalog.judah i ∧ among Catalog.judah j ∧ believes i ∧ ¬ believes j := by
  obtain ⟨i,a,b⟩ := yesGroup
  obtain ⟨j,c,d⟩ := noGroup
  exact ⟨whereAt,other.1,other.2,i,j,fun h => d (h ▸ b),a,c,b,d⟩

/-! Act.14.5 Act.14.6 | gentile judah lystra lycaonia derbe | Does leaving under threat of stoning end the preaching?
An assault is planned by Gentiles and Jews with their rulers. On learning of it the speakers flee to Lystra, Derbe and the surrounding country. Both named cities lie in Lycaonia and the account continues with preaching there. Two cities share the same regional entry. -/
theorem refuge (threatBy : Catalog.Entry → Prop)
    (threatAmong : Talmud.Person → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (preaching : Catalog.Entry → Prop)
    (danger : threatBy Catalog.gentile ∧ threatAmong Catalog.judah)
    (whereTo : region Catalog.lystra = Catalog.lycaonia ∧ region Catalog.derbe = Catalog.lycaonia)
    (work : preaching Catalog.lycaonia) :
    threatBy Catalog.gentile ∧ threatAmong Catalog.judah ∧ Catalog.lystra ≠ Catalog.derbe ∧ region Catalog.lystra = region Catalog.derbe ∧ preaching (region Catalog.derbe) := by
  rw [whereTo.1,whereTo.2]
  exact ⟨danger.1,danger.2,by decide,rfl,work⟩

/-! Act.14.7 Act.14.8 Act.14.9 Act.14.10 Act.3.2 Act.3.8 | man-beautiful-gate man-lystra lystra paul lycaonia | Which details of the Lystra healing recall the man at the temple gate?
The man in Lystra has never walked. He hears Paul and at the command leaps up and walks. The man at the Beautiful gate was lame from birth and also walks and leaps. The shared sequence belongs to two distinct persons. It is the Lystra event that draws the response in Lycaonian. -/
theorem twoMen (neverWalked leaps : Talmud.Person → Prop)
    (hears : Talmud.Person → Talmud.Person → Prop)
    (city reaction : Talmud.Person → Catalog.Entry)
    (earlier : neverWalked Catalog.«man-beautiful-gate» ∧ leaps Catalog.«man-beautiful-gate»)
    (now : neverWalked Catalog.«man-lystra» ∧ leaps Catalog.«man-lystra»)
    (scene : city Catalog.«man-lystra» = Catalog.lystra ∧ hears Catalog.«man-lystra» Catalog.paul ∧ reaction Catalog.«man-lystra» = Catalog.lycaonia) :
    city Catalog.«man-lystra» = Catalog.lystra ∧ hears Catalog.«man-lystra» Catalog.paul ∧ reaction Catalog.«man-lystra» = Catalog.lycaonia ∧ ∃ p q, p ≠ q ∧ (neverWalked p ∧ leaps p) ∧ (neverWalked q ∧ leaps q) := by
  exact ⟨scene.1,scene.2.1,scene.2.2,Catalog.«man-beautiful-gate»,Catalog.«man-lystra»,by decide,earlier,now⟩

/-! Act.14.10 Act.14.11 Act.14.12 Act.14.13 Act.14.14 | barnabas zeus paul hermes-g2060g | Which of the two speakers does the crowd call Mercury?
The crowd calls Barnabas Jupiter and Paul Mercury because Paul is chief speaker. The priest of Jupiter brings oxen and garlands. The apostles tear their garments and declare their common mortality. The names are attributions by the crowd. Neither attribution establishes that the person accepts it. -/
theorem acclaimed (called : Talmud.Person → Catalog.Entry)
    (speaks mortal : Talmud.Person → Prop)
    (pair : called Catalog.barnabas = Catalog.zeus ∧ called Catalog.paul = Catalog.«hermes-g2060g»)
    (reason : speaks Catalog.paul)
    (answer : mortal Catalog.barnabas ∧ mortal Catalog.paul) :
    called Catalog.barnabas ≠ called Catalog.paul ∧ mortal Catalog.barnabas ∧ ∃ p, speaks p ∧ mortal p ∧ called p = Catalog.«hermes-g2060g» := by
  rw [pair.1,pair.2]
  exact ⟨by decide,answer.1,Catalog.paul,reason,answer.2,pair.2⟩

/-! Act.14.14 Act.14.15 Act.14.16 Act.14.17 |  | How does the appeal to creation relate the sea to the rains?
The speakers name heaven, earth and sea and everything in them as works of the living God. They point to rains, fruitful seasons and food as continuing testimony even while nations went their own ways. The sea belongs to the list of created realms and the rains to the examples of benefit. Neither implies a voyage at Lystra. -/
theorem seaAndRain (heaven earth sea rain harvest food testimony : Prop)
    (maker : heaven ∧ earth ∧ sea)
    (benefit : rain ∧ harvest ∧ food)
    (argument : rain → harvest → food → testimony) :
    sea ∧ testimony ∧ ¬ (rain ∧ harvest ∧ food → ¬ testimony) := by
  grind

/-! Act.14.18 Act.14.19 | antioch-g0490h iconium judah paul derbe barnabas | How does the next day test the attackers’ conclusion?
Opponents from Antioch and Iconium persuade the crowds. Paul is stoned and dragged outside on the supposition that he is dead. He rises, reenters and leaves with Barnabas for Derbe the next day. If the next day’s movement requires life then the supposition fails as a prediction of continued death. -/
theorem supposed (opponentsFrom : Catalog.Entry → Prop)
    (among presumedDead livesNextDay : Talmud.Person → Prop)
    (travels : Talmud.Person → Catalog.Entry → Prop)
    (origin : opponentsFrom Catalog.«antioch-g0490h» ∧ opponentsFrom Catalog.iconium ∧ among Catalog.judah)
    (assumption : presumedDead Catalog.paul)
    (pair : travels Catalog.paul Catalog.derbe ∧ travels Catalog.barnabas Catalog.derbe)
    (requiresLife : ∀ p, travels p Catalog.derbe → livesNextDay p) :
    opponentsFrom Catalog.«antioch-g0490h» ∧ opponentsFrom Catalog.iconium ∧ among Catalog.judah ∧ livesNextDay Catalog.barnabas ∧ ¬ ∀ p, presumedDead p → ¬ livesNextDay p := by
  grind

/-! Act.14.19 Act.14.20 Act.14.21 Act.14.22 Act.13.14 Act.13.51 Act.14.6 | antioch-g0490h iconium lystra derbe | How much of the earlier route is reversed after Derbe?
The journey outward names Pisidian Antioch, Iconium, Lystra and Derbe. After teaching in Derbe they return to Lystra, Iconium and Antioch, strengthening disciples, warning of tribulations and appointing priests. Including Derbe once at the turn makes the return list exactly the reverse of this outward segment. -/
theorem retracing :
    let outward := [Catalog.«antioch-g0490h»,Catalog.iconium,Catalog.lystra,Catalog.derbe]
  let back := [Catalog.derbe,Catalog.lystra,Catalog.iconium,Catalog.«antioch-g0490h»]
  outward.reverse = back ∧ back.Nodup := by
  decide

/-! Act.14.20 Act.14.23 Act.14.24 Act.14.25 Act.14.26 Act.14.27 Act.13.1 Act.13.2 Act.13.3 Act.13.4 | pisidia pamphylia perga attalia antioch barnabas paul gentile antioch-g0490h | Where does the sailing from Attalia close the journey?
After Pisidian Antioch they pass through Pisidia into Pamphylia, speak in Perge and go down to Attalia. The sailing brings them to the Antioch from which the work began. There they report the opening to the Gentiles and stay with the disciples. The return by sea ends at the sending city and differs from the earlier inland stop. -/
theorem returnPort (crosses reportsTo : Catalog.Entry → Prop)
    (downTo sails : Catalog.Entry → Catalog.Entry → Prop)
    (sentFrom : Talmud.Person → Catalog.Entry)
    (openedTo : Catalog.Entry → Prop)
    (regions : crosses Catalog.pisidia ∧ crosses Catalog.pamphylia)
    (coast : downTo Catalog.perga Catalog.attalia ∧ sails Catalog.attalia Catalog.antioch)
    (start : sentFrom Catalog.barnabas = Catalog.antioch ∧ sentFrom Catalog.paul = Catalog.antioch)
    (report : reportsTo Catalog.antioch ∧ openedTo Catalog.gentile) :
    crosses Catalog.pisidia ∧ crosses Catalog.pamphylia ∧ downTo Catalog.perga Catalog.attalia ∧ sails Catalog.attalia (sentFrom Catalog.paul) ∧ reportsTo (sentFrom Catalog.barnabas) ∧ openedTo Catalog.gentile ∧ sentFrom Catalog.paul ≠ Catalog.«antioch-g0490h» := by
  rw [start.1,start.2]
  exact ⟨regions.1,regions.2,coast.1,coast.2,report.1,report.2,by decide⟩

end Bible.ActsLycaonia

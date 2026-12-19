import Bible.Catalog

namespace Bible.LukeEmmaus

/-! Luk.24.1 Luk.24.2 Luk.24.3 Luk.24.4 Luk.24.5 Luk.24.6 Luk.24.7 Luk.24.8 | jesus galilee | What supplies the interpretation of the absence of the body?
The women arrive with spices, find the stone rolled back and do not find Jesus’ body. The two men recall the words spoken in Galilee about delivery, crucifixion and rising on the third day. The women remember. Taking the reminder together with the report that he is risen supplies the missing link to remembering the words. The observation at the tomb alone is a separate premise. -/
theorem reminder (spoke : Talmud.Person → Catalog.Entry → Prop)
    (missing hearsRising : Talmud.Person → Prop)
    (remembered : Talmud.Person → Catalog.Entry → Prop)
    (earlier : spoke Catalog.jesus Catalog.galilee)
    (search : missing Catalog.jesus)
    (message : hearsRising Catalog.jesus)
    (recallWords : ∀ p d, spoke p d → hearsRising p → remembered p d) :
    ∃ p, missing p ∧ hearsRising p ∧ remembered p Catalog.galilee := by
  exact ⟨_,search,message,recallWords _ _ earlier message⟩

/-! Luk.24.9 Luk.24.10 Luk.24.11 Luk.24.12 | mary-g3137k james-g2385h mary-magdalene joanna peter | How many distinct women does Luke name among those who report to the apostles?
Mary Magdalen, Joanna and Mary of James are named, together with other women. The report meets disbelief. Peter goes to the tomb and sees the linen. The three names form a lower bound on the witnesses, while Peter’s visit is a distinct response to their news. -/
theorem women (ofJames : Talmud.Person → Talmud.Person → Prop)
    (reports visits : Talmud.Person → Prop)
    (relation : ofJames Catalog.«mary-g3137k» Catalog.«james-g2385h»)
    (named : reports Catalog.«mary-magdalene» ∧ reports Catalog.joanna ∧ reports Catalog.«mary-g3137k»)
    (response : visits Catalog.peter) :
    let women := [Catalog.«mary-magdalene»,Catalog.joanna,Catalog.«mary-g3137k»]
  women.Nodup ∧ women.length = 3 ∧ Catalog.peter ∉ women ∧ visits Catalog.peter ∧ (∀ p ∈ women, reports p) ∧ (∃ p ∈ women, ofJames p Catalog.«james-g2385h») := by
  exact ⟨by decide,rfl,by decide,response,by simp [named.1,named.2.1,named.2.2],Catalog.«mary-g3137k»,by decide,relation⟩

/-! Luk.24.13 Luk.24.14 Luk.24.15 Luk.24.16 Luk.24.17 Luk.24.18 Luk.24.28 Luk.24.29 Luk.24.33 | cleopas companion-emmaus jesus jerusalem emmaus | What distance would a return by the same route from Emmaus imply?
Cleophas and an unnamed companion walk together. The town is placed sixty furlongs from Jerusalem. Jesus draws near without being recognized. On the stated assumption of travelling the same full distance back, the two legs amount to 120 furlongs for each walker. Luke gives no walking speed. -/
theorem distance (walksWith : Talmud.Person → Talmud.Person → Prop)
    (distance : Catalog.Entry → Catalog.Entry → Nat)
    (pair : walksWith Catalog.cleopas Catalog.«companion-emmaus»)
    (arrival : walksWith Catalog.jesus Catalog.cleopas)
    (outward : distance Catalog.jerusalem Catalog.emmaus = 60)
    (same : distance Catalog.emmaus Catalog.jerusalem = distance Catalog.jerusalem Catalog.emmaus) :
    walksWith Catalog.cleopas Catalog.«companion-emmaus» ∧ walksWith Catalog.jesus Catalog.cleopas ∧ distance Catalog.jerusalem Catalog.emmaus + distance Catalog.emmaus Catalog.jerusalem = 120 := by
  exact ⟨pair,arrival,by omega⟩

/-! Luk.24.15 Luk.24.16 Luk.24.17 Luk.24.18 Luk.24.19 Luk.24.20 Luk.24.21 | cleopas companion-emmaus jesus israel nazareth | Whom do the travellers describe to the very person they fail to recognize?
Cleophas asks whether his companion on the road is a stranger to Jerusalem. The two tell Jesus about Jesus of Nazareth, the sentence and their hope for Israel. Naming the subject of a story correctly does not guarantee recognizing him as its hearer. -/
theorem unknown (describes recognizes : Talmud.Person → Talmud.Person → Prop)
    (origin : Talmud.Person → Catalog.Entry)
    (hopesFor : Talmud.Person → Talmud.Person → Prop)
    (story : ∀ p ∈ [Catalog.cleopas,Catalog.«companion-emmaus»], describes p Catalog.jesus ∧ hopesFor p Catalog.israel ∧ ¬ recognizes p Catalog.jesus)
    (place : origin Catalog.jesus = Catalog.nazareth) :
    ∃ p q, describes p q ∧ origin q = Catalog.nazareth ∧ hopesFor p Catalog.israel ∧ ¬ recognizes p q := by
  have h := story Catalog.cleopas (by simp)
  exact ⟨_,_,h.1,place,h.2⟩

/-! Luk.24.19 Luk.24.20 Luk.24.21 Luk.24.22 Luk.24.23 Luk.24.24 | cleopas companion-emmaus jesus | What part of the women’s report could the later visitors check at the tomb?
The two travellers relate the women’s discovery and their report of a vision saying Jesus is alive. Other visitors found the tomb as described but did not see him. Agreement on what was missing can therefore be reported by both travellers without claiming a sighting by those later visitors. -/
theorem reports (reports : Talmud.Person → Prop)
    (confirmed saw : Talmud.Person → Prop)
    (two : reports Catalog.cleopas ∧ reports Catalog.«companion-emmaus»)
    (tomb : confirmed Catalog.jesus)
    (absence : ¬ saw Catalog.jesus) :
    reports Catalog.cleopas ∧ reports Catalog.«companion-emmaus» ∧ ¬ (∀ p, confirmed p → saw p) := by
  grind

/-! Luk.24.25 Luk.24.26 Luk.24.27 Luk.24.44 Luk.24.45 Luk.24.46 | jesus moses | Where do the road lesson and the later account of fulfilment overlap?
On the road Jesus begins at Moses and the prophets and connects suffering with glory. The later account names the law of Moses, the prophets and the psalms. The lists share their first two named categories. The earlier phrase about all the scriptures need not exclude the third. -/
theorem scriptures (beginsWith : Talmud.Person → Talmud.Person → Prop)
    (first : beginsWith Catalog.jesus Catalog.moses)
    (law prophets psalms : Nat)
    (distinct : psalms ∉ [law,prophets]) :
    beginsWith Catalog.jesus Catalog.moses ∧ [law,prophets,psalms].take 2 = [law,prophets] ∧ psalms ∈ [law,prophets,psalms] ∧ psalms ∉ [law,prophets] := by
  exact ⟨first,rfl,by simp,distinct⟩

/-! Luk.24.28 Luk.24.29 Luk.24.30 Luk.24.31 Luk.24.32 | jesus cleopas companion-emmaus | When do both travellers recognize their companion relative to the conversation on the road?
At their invitation Jesus stays. At table he blesses and breaks bread. The two recognize him and he vanishes. Their later words recall the burning of their hearts while he opened the scriptures. Recollection of the earlier effect comes after the recognition. -/
theorem bread (opensWord breaks : Talmud.Person → Nat)
    (recognizes reflects : Talmud.Person → Nat)
    (road : opensWord Catalog.jesus < breaks Catalog.jesus)
    (table : ∀ p ∈ [Catalog.cleopas,Catalog.«companion-emmaus»], breaks Catalog.jesus ≤ recognizes p ∧ recognizes p < reflects p) :
    ∀ p ∈ [Catalog.cleopas,Catalog.«companion-emmaus»], opensWord Catalog.jesus + 2 ≤ reflects p := by
  intro p hp
  have := table p hp
  omega

/-! Luk.24.33 Luk.24.34 Luk.24.35 Luk.24.36 | cleopas jerusalem companion-emmaus jesus peter | Which report do the two receive when they return to Jerusalem?
Cleophas and his companion find the eleven and the others gathered. They hear of an appearance to Simon and recount their own recognition in the breaking of bread. Jesus stands among them while they speak. The witness named in the first report is distinct from the two travellers in the directory. -/
theorem news (returns : Talmud.Person → Catalog.Entry → Prop)
    (appears : Talmud.Person → Talmud.Person → Prop)
    (pair : returns Catalog.cleopas Catalog.jerusalem ∧ returns Catalog.«companion-emmaus» Catalog.jerusalem)
    (report : appears Catalog.jesus Catalog.peter) :
    appears Catalog.jesus Catalog.peter ∧ Catalog.peter ∉ [Catalog.cleopas,Catalog.«companion-emmaus»] ∧ (∀ p ∈ [Catalog.cleopas,Catalog.«companion-emmaus»], returns p Catalog.jerusalem) := by
  exact ⟨report,by decide,by simp [pair.1,pair.2]⟩

/-! Luk.24.36 Luk.24.37 Luk.24.38 Luk.24.39 Luk.24.40 Luk.24.41 Luk.24.42 Luk.24.43 | jesus | How does the offer of broiled fish extend the response to fear of a spirit?
Jesus first shows hands and feet and invites examination. While the disciples still wonder, he asks for food. They offer broiled fish and a honeycomb. He eats before them and gives back the remains. Under the stated account of flesh and bones the first observation already excludes their initial supposition. The meal adds a further public action. -/
theorem fish (spirit hasBody eats returnsFood : Talmud.Person → Prop)
    (test : ∀ p, spirit p → ¬ hasBody p)
    (hands : hasBody Catalog.jesus)
    (meal : eats Catalog.jesus ∧ returnsFood Catalog.jesus) :
    ∃ p, ¬ spirit p ∧ eats p ∧ returnsFood p := by
  exact ⟨_,fun h => test _ h hands,meal⟩

/-! Luk.24.44 Luk.24.45 Luk.24.46 Luk.24.47 Luk.24.48 Luk.24.49 | jesus moses jerusalem | Does the instruction to remain in the city conflict with beginning a wider mission there?
Jesus speaks of fulfilment in the law of Moses, the prophets and the psalms. Preaching to all nations is to begin at Jerusalem. Waiting in the city is required until the promised power comes. A universal destination and a particular starting place impose different conditions. -/
theorem start (expounds : Talmud.Person → Talmud.Person → Prop)
    (start : Catalog.Entry)
    (power leave : Nat)
    (first : expounds Catalog.jesus Catalog.moses)
    (city : start = Catalog.jerusalem)
    (waitHere : power ≤ leave) :
    expounds Catalog.jesus Catalog.moses ∧ ∃ visit : Catalog.Entry → Nat, visit Catalog.jerusalem ≤ power ∧ (∀ d, d ≠ start → leave ≤ visit d) ∧ (∀ d, power ≤ visit d) := by
  refine ⟨first,fun d => if d = start then power else leave,?_,?_,?_⟩
  · simp [city]
  · intro d h; simp [h]
  · intro d; dsimp; split <;> omega

/-! Luk.24.50 Luk.24.51 Luk.24.52 Luk.24.53 | jesus bethany jerusalem | Which two movements frame the final blessing and the return to the temple?
Jesus leads the group as far as Bethania and departs while blessing them. The disciples worship and return to Jerusalem with joy, continuing in the temple. The outbound endpoint differs from the city of their return. Blessing and worship are assigned to different actors. -/
theorem blessing (leads : Talmud.Person → Catalog.Entry → Prop)
    (blesses adored : Talmud.Person → Prop)
    (back : Catalog.Entry → Prop)
    (road : leads Catalog.jesus Catalog.bethany)
    (departure : blesses Catalog.jesus)
    (response : adored Catalog.jesus ∧ back Catalog.jerusalem) :
    ∃ p d, leads p d ∧ blesses p ∧ adored p ∧ back Catalog.jerusalem ∧ d ≠ Catalog.jerusalem := by
  exact ⟨_,_,road,departure,response.1,response.2,by decide⟩

end Bible.LukeEmmaus

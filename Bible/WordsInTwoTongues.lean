import Bible.Catalog

namespace Bible.WordsInTwoTongues

/-! Est.3.7 Est.9.1 Est.9.26 | hebrew purim abib adar | Which words link the lot to the name of the festival, and how far apart are the two numbered months?
The lot called Phur in the Hebrew wording of the verse gives the days their name Phurim. The casting is in the first month, Nisan. The selected month is the twelfth, Adar, eleven positions later in the same count. -/
theorem phur (lot : Catalog.Entry → String)
    (days : Catalog.Entry → String)
    (word : lot Catalog.hebrew = "Phur")
    (plural : days Catalog.purim = "Phurim")
    (ordinal : Catalog.Entry → Nat)
    (casting : ordinal Catalog.abib = 1)
    (chosen : ordinal Catalog.adar = 12) :
    days Catalog.purim = lot Catalog.hebrew ++ "im" ∧ ordinal Catalog.adar = ordinal Catalog.abib + 11 := by
  rw [plural,word,casting,chosen]
  decide

/-! Neh.6.15 1Ma.14.27 | elul | How much later in Elul is the day of the wall’s completion than the day in Simon’s decree?
The wall is finished on the twenty-fifth after fifty-two days of work. The decree has the eighteenth. Their day numbers differ by seven, with no assumption that the years coincide. -/
theorem elul (wall decree : Nat × Catalog.Entry × Nat)
    (w d : Nat)
    (built : wall = (w,Catalog.elul,25))
    (written : decree = (d,Catalog.elul,18)) :
    wall.2.1 = decree.2.1 ∧ wall.2.2 = decree.2.2 + 7 ∧ wall ≠ decree := by
  rw [built,written]
  simp

/-! Ezr.4.7 Ezr.4.8 Ezr.4.9 | aramaic apharsachite tarpelite persia | Can the two names of the language of the letter be confused with the people listed in it?
The letter is written in Syriac and read in the Syrian tongue. Therphalites occurs between two other peoples in the list. The catalog groups the two language labels under Aramaic and assigns the three terms in the list separate keys. -/
theorem letter (written readAloud : Catalog.Entry)
    (script : written = Catalog.aramaic)
    (speech : readAloud = Catalog.aramaic) :
    let names := [Catalog.apharsachite,Catalog.tarpelite,Catalog.persia]
    written = readAloud ∧ readAloud ∉ names ∧ names.Nodup := by
  rw [script,speech]
  decide

/-! 2Ki.18.26 2Ki.18.28 Isa.36.11 Isa.36.13 | aramaic hebrew | How do Kings and Isaiah agree on the request at the wall and the answer given to it?
The officers request Syriac in Kings and the Syrian tongue in Isaiah, to keep the speech from the people on the wall. In each account Rabsaces instead cries out in the Jews’ language. The two requested forms have one language key and the replies have another. -/
theorem wall (request response : Bool → Catalog.Entry)
    (kings : request false = Catalog.aramaic)
    (isaiah : request true = Catalog.aramaic)
    (cry : response false = Catalog.hebrew)
    (parallel : response true = Catalog.hebrew) :
    ∀ reading, request reading = request (!reading) ∧
    response reading = response (!reading) ∧ request reading ≠ response reading := by
  intro b
  cases b <;> simp only [Bool.not_true,Bool.not_false,kings,isaiah,cry,parallel] <;> decide

/-! Neh.13.23 Neh.13.24 Act.21.40 Act.22.2 | ashdod hebrew | Does the same language label tell us whether a group can speak or understand the language?
Nehemias reports children using the speech of Azotus who could not speak the Jews’ language. Paul’s audience grows quieter on hearing Hebrew. Hearing and speaking are separate predicates, and the response in Acts belongs to a different audience. -/
theorem hearing (language : Catalog.Entry → Catalog.Entry)
    (childrenSpeak crowdHear : Catalog.Entry → Prop)
    (home : childrenSpeak (language Catalog.ashdod))
    (unable : ¬ childrenSpeak Catalog.hebrew)
    (address : crowdHear Catalog.hebrew) :
    language Catalog.ashdod ≠ Catalog.hebrew ∧ ¬ ∀ k, crowdHear k → childrenSpeak k := by
  refine ⟨?_,fun all => unable (all _ address)⟩
  intro eq
  rw [eq] at home
  exact unable home

/-! Jhn.5.2 Jhn.19.13 Jhn.19.17 Rev.16.16 | bethesda gabbatha golgotha megiddo hebrew | Does the formula “in Hebrew” distinguish the pool, pavement, place of crucifixion and place of assembly?
Bethsaida, Gabbatha, Golgotha and Armagedon are the printed names in these four clauses. The final entry follows the concordance link to Megiddo. The four spellings and the four place keys are distinct even though every introduction uses the same language label. -/
theorem hebrewPlaces :
    let forms := [("Bethsaida",Catalog.bethesda),("Gabbatha",Catalog.gabbatha),
      ("Golgotha",Catalog.golgotha),("Armagedon",Catalog.megiddo)]
    let headings := forms.map fun row => (Catalog.hebrew,row)
    (headings.map Prod.fst).eraseDups = [Catalog.hebrew] ∧
    (forms.map Prod.fst).Nodup ∧ (forms.map Prod.snd).Nodup := by
  decide

/-! Jhn.6.25 Jhn.20.16 | jesus rabbi aramaic | Do “Rabbi” at the lake and “Rabboni” in Mary’s answer address different people?
The crowd in the crossing story and Mary in the garden address Jesus. Both words are indexed with the teacher title. John supplies “Master” as the interpretation of Mary’s answer. The language label attached to it by STEP is separate from the printed title. -/
theorem teacher (address : String → Talmud.Person × Catalog.Entry)
    (language : String → Catalog.Entry)
    (shore : address "Rabbi" = (Catalog.jesus,Catalog.rabbi))
    (garden : address "Rabboni" = (Catalog.jesus,Catalog.rabbi))
    (gloss : language "Rabboni" = Catalog.aramaic) :
    address "Rabbi" = address "Rabboni" ∧
    language "Rabboni" ≠ (address "Rabboni").2 ∧ ¬ Function.Injective address := by
  have eq := shore.trans garden.symm
  refine ⟨eq,?_,fun h => (by decide : "Rabbi" ≠ "Rabboni") (h eq)⟩
  rw [gloss,garden]
  decide

end Bible.WordsInTwoTongues

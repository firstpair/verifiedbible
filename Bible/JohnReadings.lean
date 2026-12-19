import Bible.Catalog

namespace Bible.JohnReadings

/-! Jhn.1.28 Jhn.11.1 Jhn.11.18 | bethany-jordan bethany | Which five printed forms point to the baptism site beyond the Jordan?
English and Latin have Bethania and Italian has Betania. The Russian and Greek readers have forms of Bethabara. The position beyond the Jordan keeps all five together, separate from Bethany near Jerusalem in the account of Lazarus. There are four distinct printed strings here because English and Latin agree. -/
theorem bethany :
    let forms := ["Bethania","Bethania","Betania","Вифаваре","βηθαβαρα"]
  forms.length = 5 ∧ forms.eraseDups.length = 4 ∧ Catalog.«bethany-jordan» ≠ Catalog.bethany := by
  decide

/-! Jhn.5.2 Jhn.1.44 | bethesda bethsaida | Which pool is meant where the English form also names a town?
The first three readings use Bethsaida or Betsaida. The Russian and Greek forms have Bethesda. The accompanying expressions for five porches mark the Jerusalem pool, while the place in the call of Philip has a different entry. The list follows English, Latin, Italian, Russian and Greek order. -/
theorem porches :
    let readings := [("Bethsaida","five porches"),("Bethsaida","quinque porticus"),("Betsaida","cinque porticati"),("Вифезда","пять крытых ходов"),("βηθεσδα","πεντε στοας")]
  (readings.map Prod.fst).eraseDups.length = 4 ∧ (readings.map Prod.snd).Nodup ∧ Catalog.bethesda ≠ Catalog.bethsaida := by
  decide

/-! Jhn.6.19 |  | Which two distance estimates are preserved across the five accounts of the boat?
The five phrases name alternative estimates. The reader assigns the smaller and larger numbers to each phrase. On that transcription the span of the estimates is five in each edition. This arithmetic does not convert ancient units to modern distances. -/
theorem oars :
    let estimates := [("five and twenty or thirty",25,30),("viginti quinque aut triginta",25,30),("venticinque, o trenta",25,30),("двадцати пяти или тридцати",25,30),("εικοσιπεντε η τριακοντα",25,30)]
  (estimates.map Prod.fst).Nodup ∧ (estimates.map fun r => r.2.2 - r.2.1) = [5,5,5,5,5] := by
  decide

/-! Jhn.6.51 Jhn.6.52 Jhn.6.72 | judas simon-g4613l | How does the single joined verse affect the name at the end of the discourse?
All five start the living bread saying at verse 51. The end of the saying is in 52 in English, Latin and Italian and still in 51 in Russian and Greek. Subtracting that one-verse difference from the last English address yields the corresponding verse for Judas son of Simon. -/
theorem joining :
    let endings := [52,52,52,51,51]
  (endings.map fun v => 72 - (52 - v)) = [72,72,72,71,71] ∧ Catalog.judas ≠ Catalog.«simon-g4613l» := by
  decide

/-! Jhn.9.7 | shelah-h7975a bethesda | How do the five editions explain the name of the pool where the man washes?
Every reading gives an interpretation after the name of the pool. English and Italian share the spelling Siloe but have different words in the explanation. Latin has a diaeresis. A test for identical explanatory strings would miss the correspondence. -/
theorem sent :
    let readings := [("Siloe","Sent"),("Siloë","Missus"),("Siloe","Messo"),("Силоам","посланный"),("σιλωαμ","απεσταλμενος")]
  (readings.filter fun r => r.1 == "Siloe").map Prod.snd = ["Sent","Messo"] ∧ (readings.map Prod.snd).Nodup ∧ Catalog.«shelah-h7975a» ≠ Catalog.bethesda := by
  decide

/-! Jhn.10.40 Jhn.10.41 Jhn.10.42 |  | Where is the second mention of John in the report beyond the Jordan?
In all five readings the denial of a sign is at verse 41. English, Latin and Italian have the second mention of John at 42. Russian and Greek have both at 41. The address of a second mention can agree with the first even though it introduces a different assertion. -/
theorem twoMentions :
    let pairs := [(41,42),(41,42),(41,42),(41,41),(41,41)]
  (pairs.filter fun p => p.1 == p.2).length = 2 ∧ (pairs.map Prod.snd).eraseDups = [42,41] := by
  decide

/-! Jhn.11.45 Jhn.12.4 | martha mary-g3137j simon-g4613l peter | Which two name differences run in opposite directions across the same editions?
English, Latin and Italian name both sisters among those visited and leave Simon out of the description of Judas at the anointing. The Russian and Greek readers name Mary alone among the sisters there and supply Simon with Judas in the next chapter. A single rule dropping both names would lose a reference. -/
theorem opposite :
    let pairs := [("Martha",""),("Martham",""),("Marta",""),("","Симонов"),("","σιμωνος")]
  (pairs.map fun p => (p.1.isEmpty,p.2.isEmpty)).eraseDups = [(false,true),(true,false)] ∧ Catalog.martha ≠ Catalog.«mary-g3137j» ∧ Catalog.«simon-g4613l» ≠ Catalog.peter := by
  decide

/-! Jhn.18.1 | kidron jordan | How many distinct printed names for the brook occur in the five accounts of the crossing?
The English, Latin and Italian readings share the exact string Cedron. The remaining editions supply their own forms. All five place the garden beyond the brook. This spelling comparison keeps that crossing distinct from the baptism site beyond the Jordan. -/
theorem cedron :
    let streams := ["Cedron","Cedron","Cedron","Кедрон","κεδρων"]
  streams.eraseDups.length = 3 ∧ (streams.filter fun s => s == "Cedron").length = 3 ∧ Catalog.kidron ≠ Catalog.jordan := by
  decide

/-! Jhn.21.8 Jhn.21.11 |  | What do the numbers in the two verses measure in each edition?
One expression concerns the approximate distance to land in cubits, the other the number of large fish. The pairs preserve the unusual Italian form dugento. The assigned numbers have identical values across the editions. Their units preclude adding them to obtain a larger catch. -/
theorem net :
    let distance := [("two hundred",200),("ducentis",200),("dugento",200),("двухсот",200),("διακοσιων",200)]
  let fish := [("one hundred and fifty-three",153),("centum quinquaginta tribus",153),("cento cinquantatre",153),("сто пятьдесят три",153),("εκατον πεντηκοντατριων",153)]
  (distance.zip fish).length = 5 ∧ ((distance.zip fish).map fun p => (p.1.2,p.2.2)).eraseDups = [(200,153)] := by
  decide

/-! Jhn.21.15 Jhn.21.16 Jhn.21.17 Jhn.1.42 | john-g2491k john john-g2491h | How does the father’s name read in the first question after breakfast?
English, Latin and Italian use forms of John and Russian and Greek have forms of Jona. In the directory both sets of readings refer to Simon Peter’s father. Neither the Baptist nor the son of Zebedee should be added to the speakers because of this patronymic. -/
theorem patronymic :
    let forms := [("John",true),("Joannis",true),("Giovanni",true),("Ионин",false),("ιωνα",false)]
  (forms.filter Prod.snd).length = 3 ∧ (forms.map Prod.fst).Nodup ∧ Catalog.«john-g2491k» ≠ Catalog.john ∧ Catalog.«john-g2491k» ≠ Catalog.«john-g2491h» := by
  decide

end Bible.JohnReadings

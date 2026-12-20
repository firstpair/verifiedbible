import Bible.Catalog

namespace Bible.JoelTrumpets

/-! Jol.1.1 Jol.2.1 Jol.2.3 Jol.2.15 Jol.2.23 | joel-h3100t pethuel eden jerusalem | Can the two trumpet calls at Sion be distinguished by location alone?
Joel son of Phatuel describes the loss of a land like Eden. Both the alarm and the assembly use the trumpet in the same place. The later call to rejoice brings rain into the picture without changing the audience’s location. -/
theorem calls (son : Talmud.Person → Talmud.Person → Prop)
    (message : Talmud.Person → Catalog.Entry → Nat → Prop)
    (likeBefore likeAfter : Catalog.Entry → Prop)
    (heading : son Catalog.«joel-h3100t» Catalog.pethuel)
    (loss : likeBefore Catalog.eden ∧ ¬ likeAfter Catalog.eden)
    (alarm : message Catalog.«joel-h3100t» Catalog.jerusalem 1)
    (fast : message Catalog.«joel-h3100t» Catalog.jerusalem 15)
    (rain : message Catalog.«joel-h3100t» Catalog.jerusalem 23) :
    ∃ p, son p Catalog.pethuel ∧ likeBefore Catalog.eden ∧ ¬ likeAfter Catalog.eden ∧ message p Catalog.jerusalem 23 ∧
    ¬ ∀ place a b, message p place a → message p place b → a = b := by
  exact ⟨_,heading,loss.1,loss.2,rain,fun h => (by decide : 1 ≠ 15) (h _ _ _ alarm fast)⟩

/-! Jol.2.27 Jol.2.32 Jol.3.1 Jol.3.2 Jol.3.9 Jol.3.12 Jol.3.16 Jol.3.17 | judah jerusalem gentile kidron israel | Does the gathering for judgment put the scattered people in the same role as the nations?
The promise places the Lord in Israel’s midst and names Jerusalem as a place of rescue. The nations assemble for judgment about the scattering of Israel. The index follows STEP in grouping the valley of Josaphat with the Kidron. The argument needs only the same valley in both summonses. -/
theorem valley (restores : Talmud.Person → Catalog.Entry → Prop)
    (gathers : Catalog.Entry → Catalog.Entry → Prop)
    (pleads : Talmud.Person → Catalog.Entry → Prop)
    (refuge : Catalog.Entry → Talmud.Person → Prop)
    (returning : restores Catalog.judah Catalog.jerusalem)
    (parties : gathers Catalog.gentile Catalog.kidron)
    (cause : pleads Catalog.israel Catalog.kidron)
    (hope : refuge Catalog.jerusalem Catalog.israel) :
    ∃ city valley, city ≠ valley ∧ restores Catalog.judah city ∧ refuge city Catalog.israel ∧
    gathers Catalog.gentile valley ∧ pleads Catalog.israel valley := by
  exact ⟨Catalog.jerusalem,Catalog.kidron,by decide,returning,hope,parties,cause⟩

/-! Jol.3.4 Jol.3.5 Jol.3.6 Jol.3.7 Jol.3.8 | tyre sidon philistia jerusalem judah javan sheba-h7614g | What changes when the sale of captives is reversed?
Tyre, Sidon and the Philistine coast hear the charge about the children of Judah and Jerusalem. In the announced reversal, Judah goes from the people sold to the people making the sale. The Greek and Sabean buyers differ. The personal names on the two edges index their descendants. -/
theorem trade (charge : Catalog.Entry → Catalog.Entry → Prop)
    (accused : ∀ p ∈ [Catalog.tyre,Catalog.sidon,Catalog.philistia], charge p Catalog.jerusalem)
    (soldTo : Talmud.Person → Talmud.Person → Prop)
    (sellsTo : Talmud.Person → Talmud.Person → Prop)
    (away : soldTo Catalog.judah Catalog.javan)
    (back : sellsTo Catalog.judah Catalog.«sheba-h7614g») :
    charge Catalog.tyre Catalog.jerusalem ∧ charge Catalog.sidon Catalog.jerusalem ∧ charge Catalog.philistia Catalog.jerusalem ∧
    ∃ a b, soldTo Catalog.judah a ∧ sellsTo Catalog.judah b ∧ a ≠ b := by
  exact ⟨accused _ (by decide),accused _ (by decide),accused _ (by decide),_,_,away,back,by decide⟩

/-! Jol.3.18 | judah shittim-valley | How can one trace the outlet of the spring in all five editions?
The English torrent of thorns corresponds to phrases about thorns in Latin and Italian, to Shittim in Russian and to the Hebrew phrase indexed under the valley of Shittim. All five passages also name the streams of Judah. Hebrew places the verse in chapter four. -/
theorem thorn :
    let readings := [("torrent of thorns",3),("torrentem spinarum",3),("valle delle spine",3),("долину Ситтим",3),("נַ֥חַל הַשִּׁטִּֽים",4)]
    let rows := readings.map fun x => ((x.2,18),Catalog.judah,Catalog.«shittim-valley»)
    (rows.map Prod.fst).eraseDups = [(3,18),(4,18)] ∧ (rows.map Prod.snd).eraseDups = [(Catalog.judah,Catalog.«shittim-valley»)] ∧
    (rows.filter (fun p => p.1.1 == 3)).length = 4 := by
  decide

/-! Jol.3.18 Jol.3.19 Jol.3.20 Jol.3.21 | judah shittim-valley egypt edom jerusalem | Does the prediction that all the rivers of Judah flow extend to every land mentioned in the next line?
The fountain waters a particular valley. In the contrasting description Egypt and Edom are desolate while Judah and Jerusalem are inhabited. A statement about every stream in Judah alone supplies no water to those two regions. -/
theorem streams (stream : Talmud.Person → Catalog.Entry → Prop)
    (wet empty inhabited : Catalog.Entry → Prop)
    (flows : ∀ r, stream Catalog.judah r → wet r)
    (fountain : wet Catalog.«shittim-valley»)
    (waste : empty Catalog.egypt ∧ empty Catalog.edom)
    (city : inhabited Catalog.jerusalem) :
    inhabited Catalog.jerusalem ∧ wet Catalog.«shittim-valley» ∧ empty Catalog.egypt ∧ empty Catalog.edom ∧
    ∀ r, ¬ wet r → ¬ stream Catalog.judah r := by
  exact ⟨city,fountain,waste.1,waste.2,fun r dry within => dry (flows r within)⟩

end Bible.JoelTrumpets

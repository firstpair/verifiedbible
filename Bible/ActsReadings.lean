import Bible.Catalog

namespace Bible.ActsReadings

/-! Act.7.14 Gen.46.27 | joseph israel | Is the difference in the household totals confined to one translation of Acts?
The five readings of Acts use these expressions for seventy-five. Each assigned count exceeds the Genesis household total of seventy by five. The variation therefore remains even when the edition of Acts changes. -/
theorem household :
    let readings := [("seventy-five",75),("septuaginta quinque",75),("settantacinque",75),("семьдесят пять",75),("εβδομηκοντα πεντε",75)]
  readings.length = 5 ∧ readings.all (fun item => item.2 == 70 + 5) = true := by
  decide

/-! Act.7.16 Jos.24.32 | abraham israel | Which name is given as the buyer across the five readings of Acts?
All five forms denote Abraham. The report about Joseph’s bones in Josue names Jacob as purchaser of the field. Mapping spellings to the same person in Acts still leaves the two named buyers distinct. -/
theorem buyer :
    let buyers := [("Abraham",Catalog.abraham),("Abraham",Catalog.abraham),("Abramo",Catalog.abraham),("Авраам",Catalog.abraham),("αβρααμ",Catalog.abraham)]
  buyers.map Prod.snd = List.replicate 5 Catalog.abraham ∧ Catalog.israel ∉ buyers.map Prod.snd := by
  decide

/-! Act.7.45 Act.7.55 | joshua jesus | How can the name Jesus designate Josue in the tabernacle narrative?
The five printed forms in the account of the entry into the land are indexed under Josue. The subsequent vision names Jesus standing at the right hand of God. Identical or related spellings across the two contexts do not remove the difference of referent. -/
theorem bearer :
    let bearers := [("Jesus",Catalog.joshua),("Jesu",Catalog.joshua),("Gesù",Catalog.joshua),("Иисусом",Catalog.joshua),("ιησου",Catalog.joshua)]
  bearers.length = 5 ∧ (bearers.map Prod.snd).eraseDups = [Catalog.joshua] ∧ Catalog.jesus ∉ bearers.map Prod.snd := by
  decide

/-! Act.9.11 | straight tarsus | Which name in the directions to Ananias identifies a street?
The English form is Strait. Latin, Italian, Russian and Greek each give another form of the street name. All five point to the same address in Damascus, which must be distinguished from Tarsus, the city of Saul’s origin. -/
theorem street :
    let names := [("Strait",Catalog.straight),("Rectus",Catalog.straight),("Diritta",Catalog.straight),("Прямую",Catalog.straight),("ευθειαν",Catalog.straight)]
  (names.map Prod.fst).eraseDups.length = 5 ∧ (names.map Prod.snd).eraseDups = [Catalog.straight] ∧ Catalog.straight ≠ Catalog.tarsus := by
  decide

/-! Act.15.34 | jerusalem judas-g2455m silas | How widely is Judas’s destination stated at the dismissal?
The first four readings name Jerusalem, with the clause in parentheses in Russian. The Greek reading here has only the decision of Silas to stay. An empty field means no corresponding city name in that verse. The lack of that clause gives no competing destination. -/
theorem departure :
    let destinations := ["Jerusalem","Jerusalem","Gerusalemme","Иерусалим",""]
  (destinations.filter (fun s => s != "")).length = 4 ∧ destinations.getLast? = some "" := by
  decide

/-! Act.18.21 Act.18.22 | jerusalem ephesus | Are the Jerusalem references attached to the same verse in every edition?
At the departure from Ephesus, Russian and Greek mention Jerusalem in the explanation of the journey. In the following verse English and Russian name the city on the visit. Russian has both, Latin and Italian neither. Relative order is English, Latin, Italian, Russian, Greek. The empty string marks absence of the name. -/
theorem city :
    let first := ["","","","Иерусалиме","ιεροσολυμα"]
  let second := ["Jerusalem","","","Иерусалим",""]
  (first.zip second).map (fun p => (p.1 != "",p.2 != "")) = [(false,true),(false,false),(false,false),(true,true),(true,false)] := by
  decide

/-! Act.20.15 | samos trogyllium miletus | Which editions name an additional stop after Samos?
English, Latin and Italian leave the Trogyllium field empty. Russian and Greek name it before Miletus. Removing that one name from the longer pair of routes preserves the order of the surrounding points. -/
theorem islands :
    let forms := ["","","","Трогиллии","τρωγυλλιω"]
  (forms.map (fun s => s != "")) = [false,false,false,true,true] ∧ [Catalog.samos,Catalog.trogyllium,Catalog.miletus].erase Catalog.trogyllium = [Catalog.samos,Catalog.miletus] := by
  decide

/-! Act.27.2 Act.27.5 Act.27.6 | ship-adramyttium ship-wrecked adramyttium alexandria | What connects the forms of the first ship’s designation with the second ship’s origin?
Each form in the first embarkation describes the vessel of Adrumetum. The second ship is from Alexandria. The directory can attach every first form to one vessel without treating that name as a description of the vessel used after the change in Lycia. -/
theorem vessel :
    let forms := [("Adrumetum",Catalog.«ship-adramyttium»),("Adrumetinam",Catalog.«ship-adramyttium»),("Adrumeto",Catalog.«ship-adramyttium»),("Адрамитский",Catalog.«ship-adramyttium»),("αδραμυττηνω",Catalog.«ship-adramyttium»)]
  (forms.map Prod.snd).eraseDups = [Catalog.«ship-adramyttium»] ∧ Catalog.«ship-wrecked» ∉ forms.map Prod.snd ∧ Catalog.adramyttium ≠ Catalog.alexandria := by
  decide

/-! Act.27.5 Act.14.6 | myra lystra lycia lycaonia | How many city names must be distinguished when the Lycian port is called Lystra?
The English, Latin and Italian forms resemble Lystra. Russian and Greek give forms of Myra. All five refer to the port in Lycia. The earlier city of the same English name is in Lycaonia. The shared key for the port does not extend to the inland city. -/
theorem myra :
    let forms := [("Lystra",Catalog.myra),("Lystram",Catalog.myra),("Listra",Catalog.myra),("Миры",Catalog.myra),("μυρα",Catalog.myra)]
  (forms.map Prod.snd).eraseDups = [Catalog.myra] ∧ Catalog.lystra ∉ forms.map Prod.snd ∧ Catalog.lycia ≠ Catalog.lycaonia := by
  decide

/-! Act.27.8 | lasea fair-havens | Which landmark do Thalassa and Lasea name in relation to Good-havens?
The five printed forms identify the neighbouring city, using Thalassa or Talassa in the first three readings and forms of Lasea in the other two. The city is distinct from the haven. -/
theorem nearby :
    let cities := [("Thalassa",Catalog.lasea),("Thalassa",Catalog.lasea),("Talassa",Catalog.lasea),("Ласея",Catalog.lasea),("λασαια",Catalog.lasea)]
  (cities.map Prod.fst).eraseDups.length = 4 ∧ (cities.map Prod.snd).eraseDups = [Catalog.lasea] ∧ Catalog.«fair-havens» ∉ cities.map Prod.snd := by
  decide

/-! Act.27.13 Act.20.13 | asson-crete assos | Which readings print the capitalized form Asson near Crete?
English, Latin and Italian print Asson. The Russian passage describes proximity to Crete and the Greek has the form ασσον. The test counts the exact printed string. It makes no inference of a new arrival at the port where Paul boarded earlier. -/
theorem asson :
    let forms := ["Asson","Asson","Asson","поблизости","ασσον"]
  (forms.filter (fun s => s == "Asson")).length = 3 ∧ Catalog.«asson-crete» ≠ Catalog.assos := by
  decide

/-! Act.27.14 Act.27.15 | wind-euroaquilo | How many printed forms describe the tempest that overcomes the ship?
English and Latin share Euroaquilo. Italian prints two words. The Russian and Greek forms correspond to Euroclydon. Each belongs to the same storm following the gentle south wind. Counting distinct printed strings gives four forms for one wind. -/
theorem wind :
    let forms := [("Euroaquilo",Catalog.«wind-euroaquilo»),("Euroaquilo",Catalog.«wind-euroaquilo»),("Euro aquilone",Catalog.«wind-euroaquilo»),("эвроклидон",Catalog.«wind-euroaquilo»),("ευροκλυδων",Catalog.«wind-euroaquilo»)]
  (forms.map Prod.fst).eraseDups.length = 4 ∧ (forms.map Prod.snd).eraseDups = [Catalog.«wind-euroaquilo»] := by
  decide

/-! Act.27.37 |  | Do the five written numbers assign different totals to the people aboard?
The assigned readings all yield 276. English uses three scores between two hundred and sixteen. The other forms, including the joined Italian word, are preserved here. The count concerns the whole ship’s company. -/
theorem count :
    let counts := [("two hundred threescore and sixteen",276),("ducentæ septuaginta sex",276),("dugensettantasei",276),("двести семьдесят шесть",276),("διακοσιαι εβδομηκονταεξ",276)]
  counts.length = 5 ∧ counts.map Prod.snd = List.replicate 5 (200 + 3 * 20 + 16) := by
  decide

/-! Act.28.11 | ship-castors ship-wrecked | What makes the Castors a useful index term after the wreck?
The five forms associate the ship wintering on Malta with the Castors. The Russian text uses the name Dioscuri. The other vessel from Alexandria has a separate entry. Only the replacement receives these forms in this comparison. -/
theorem sign :
    let forms := [("Castors",Catalog.«ship-castors»),("Castorum",Catalog.«ship-castors»),("Castori",Catalog.«ship-castors»),("Диоскуры",Catalog.«ship-castors»),("διοσκουροις",Catalog.«ship-castors»)]
  (forms.map Prod.fst).Nodup ∧ (forms.map Prod.snd).eraseDups = [Catalog.«ship-castors»] ∧ Catalog.«ship-wrecked» ∉ forms.map Prod.snd := by
  decide

end Bible.ActsReadings

import Bible.Catalog

namespace Bible.GreekWordsForTheDepths

def gehenna (k : Catalog.Entry) := if k = Catalog.sheol then ["γεενναν","γεεννη","γεεννης"] else []

def hades (k : Catalog.Entry) := if k = Catalog.sheol then ["αδου","αδη","αδης"] else []

/-! Mat.5.22 Mat.5.29 Mat.5.30 Mat.10.28 Mat.11.23 Mat.16.18 Mat.18.9 Mat.23.15 Mat.23.33 | sheol | How many different Greek forms are indexed under the same English word in Matthew?
In canonical order seven passages have a form of Gehenna. The warning to Capharnaum and the saying about the gates have a form of Hades. The two families of forms are disjoint. The count concerns verse links under the heading, not geographical locations. -/
theorem matthew :
    let words := ["γεενναν","γεενναν","γεενναν","γεεννη","αδου","αδου","γεενναν","γεεννης","γεεννης"]
    let a := words.filter (gehenna Catalog.sheol).contains
    let b := words.filter (hades Catalog.sheol).contains
    a.length = 7 ∧ b = ["αδου","αδου"] ∧ a.eraseDups = gehenna Catalog.sheol ∧
      (a.filter b.contains).isEmpty ∧ words.eraseDups.length = 4 := by
  decide

/-! Mat.23.15 Mat.23.25 Mat.23.33 | sheol | Which of the three warnings contains both the sea crossing and the reference to Gehenna?
The Greek verse about the proselyte contains both sea and land and ends with a clause about Gehenna. The cup and dish in verse 25 use a different pair. The judgment in verse 33 contains the same genitive as verse 15. This resolves the address in the inherited index. -/
theorem seaAndLand :
    let route := ["περιαγετε","την","θαλασσαν","και","την","ξηραν"]
    let warning := ["ποιειτε","αυτον","υιον","γεεννης","διπλοτερον","υμων"]
    let cup := ["του","ποτηριου","και","της","παροψιδος"]
    let judgment := ["της","κρισεως","της","γεεννης"]
    route[2]? = some "θαλασσαν" ∧ route.getLast? = some "ξηραν" ∧
      warning[3]? = judgment.getLast? ∧ warning.filter (gehenna Catalog.sheol).contains = ["γεεννης"] ∧
      cup.filter (gehenna Catalog.sheol).contains = [] := by
  decide

/-! Mat.5.29 Mat.5.30 Mat.18.9 Mrk.9.42 Mrk.9.44 Mrk.9.46 Luk.12.5 | sheol | How do the three repeated warnings in Mark move between the two numberings?
The hand, foot and eye sayings are numbered one higher in Greek than in Douay. Each contains the same inflected form as the warning in Luke. Matthew has the eye and hand together and the eye again later. Changing the address preserves the sequence of the three terms. -/
theorem mark :
    let douay := [(42,"hand"),(44,"foot"),(46,"eye")]
    let greek := [(43,"hand","γεενναν"),(45,"foot","γεενναν"),(47,"eye","γεενναν")]
    douay.map (fun r => (r.1 + 1,r.2)) = greek.map (fun r => (r.1,r.2.1)) ∧
      greek.map (·.2.2) = List.replicate 3 ((gehenna Catalog.sheol).headD "") ∧
      greek.map (·.2.1) = ["hand","foot","eye"] := by
  decide

/-! Mat.11.23 Mat.16.18 Luk.10.15 | sheol | Does the phrase about the gates use the same word as the warning to Capharnaum?
The repeated Greek warning moves from heaven to Hades. The clause about the gates shares the genitive. The word before it differs. The English rendering alone does not show the distinction between these and the Gehenna sayings. -/
theorem gates :
    let city := ["εως","του","ουρανου","υψωθεισα","εως","αδου","καταβιβασθηση"]
    let gates := ["πυλαι","αδου","ου","κατισχυσουσιν","αυτης"]
    city[5]? = gates[1]? ∧ city[4]? ≠ gates[0]? ∧
      "αδου" ∈ hades Catalog.sheol ∧ "αδου" ∉ gehenna Catalog.sheol := by
  decide

/-! Luk.16.22 Luk.16.23 | sheol | On which side of the verse break does the phrase about Hades fall?
Douay, Latin and Italian end the burial sentence with the phrase. Greek and Russian open the following verse with it. The Greek mention of Abraham and Lazarus still belongs in verse 23. Only the location of the phrase changes in this comparison. -/
theorem boundary :
    let breaks := [("en",22),("la",22),("it",22),("el",23),("ru",23)]
    let first := ["και","ο","πλουσιος","και","εταφη"]
    let next := ["και","εν","τω","αδη","επαρας","τους","οφθαλμους"]
    (breaks.filter fun r => r.2 == 23).map Prod.fst = ["el","ru"] ∧
      first.filter (hades Catalog.sheol).contains = [] ∧ next.filter (hades Catalog.sheol).contains = ["αδη"] := by
  decide

/-! Act.2.24 Act.2.27 Act.2.31 Psa.15.10 Rev.1.18 | sheol | Does the Greek in Acts use the same noun in all three references to hell in Douay?
The announcement of resurrection uses the pangs of death. The quotation from the Psalm and its interpretation use Hades. The keys in the Apocalypse are associated with both Hades and death in the Greek text. -/
theorem death :
    let pangs := ["ωδινας","του","θανατου"]
    let psalm := ["ψυχην","μου","εις","αδου"]
    let comment := ["ψυχη","αυτου","εις","αδου"]
    let keys := ["κλεις","του","αδου","και","του","θανατου"]
    [pangs,psalm,comment,keys].map (fun l => (l.filter (hades Catalog.sheol).contains).length) =
        [0,1,1,1] ∧ pangs.getLast? = keys.getLast? ∧ psalm.drop 2 = comment.drop 2 := by
  decide

/-! Hos.13.14 1Co.15.55 | sheol | Which question in the Greek edition addresses Hades?
The supplied Greek and Russian versions put the sting first and victory second. The second address in Greek is to Hades. Douay repeats death and places victory first. The comparison in Osee also has two different forms of address. -/
theorem victory :
    let greek := ["που","σου","θανατε","το","κεντρον","που","σου","αδη","το","νικος"]
    let douay := [("death","victory"),("death","sting")]
    greek[2]? ≠ greek[7]? ∧ greek[7]? = some "αδη" ∧ "αδη" ∈ hades Catalog.sheol ∧
      greek.getLast? = some "νικος" ∧ (douay.map Prod.fst).eraseDups = ["death"] ∧
      (douay.map Prod.snd).reverse = ["sting","victory"] := by
  decide

/-! 2Pe.2.4 Jas.3.6 | sheol | Are the angels in Second Peter described by the same word as the tongue in James?
The passage about the angels has a participle. James uses the genitive of Gehenna for the fire. The comparative entry in the name index does not make that participle a form of either Greek noun. -/
theorem tartarus :
    let angels := ["σειραις","ζοφου","ταρταρωσας","παρεδωκεν"]
    let nouns := gehenna Catalog.sheol ++ hades Catalog.sheol
    angels[2]? = some "ταρταρωσας" ∧ "ταρταρωσας" ∉ nouns ∧ "γεεννης" ∈ nouns := by
  decide

end Bible.GreekWordsForTheDepths

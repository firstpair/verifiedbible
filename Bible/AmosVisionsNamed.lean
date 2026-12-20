import Bible.Catalog

namespace Bible.AmosVisionsNamed

/-! Amo.7.2 Amo.7.5 Amo.7.8 Amo.7.9 Amo.7.10 Amo.7.11 Amo.8.2 Amo.8.7 | amos israel amaziah-h0558j bethel jeroboam-h3379h | Does the report to Jeroboam follow simply from a threat against his house?
Amos twice intercedes for Jacob. Later he hears that Israel will no longer be passed by. The priest of Bethel tells the king that he will die by the sword. A threat against a house, even if fulfilled by one death, requires an additional premise to identify the victim. -/
theorem sword (priest : Talmud.Person → Catalog.Entry → Prop)
    (reports : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (intercedes : Talmud.Person → Talmud.Person → Prop)
    (other : Talmud.Person)
    (member : Talmud.Person → Talmud.Person → Prop)
    (petition : intercedes Catalog.amos Catalog.israel)
    (office : priest Catalog.«amaziah-h0558j» Catalog.bethel)
    (message : reports Catalog.«amaziah-h0558j» Catalog.«jeroboam-h3379h» Catalog.amos)
    (dynasty : member other Catalog.«jeroboam-h3379h»)
    (different : other ≠ Catalog.«jeroboam-h3379h») :
    intercedes Catalog.amos Catalog.israel ∧ priest Catalog.«amaziah-h0558j» Catalog.bethel ∧ reports Catalog.«amaziah-h0558j» Catalog.«jeroboam-h3379h» Catalog.amos ∧
    ∃ struck : Talmud.Person → Prop, (∃ x, member x Catalog.«jeroboam-h3379h» ∧ struck x) ∧ ¬ struck Catalog.«jeroboam-h3379h» := by
  exact ⟨petition,office,message,(fun p => other = p),⟨other,dynasty,rfl⟩,different⟩

/-! Amo.7.9 Amo.7.12 Amo.7.13 Amo.7.14 Amo.7.15 Amo.7.16 Amo.7.17 | amaziah-h0558j amos judah bethel israel isaac | Is a command to go to Judah the same as the commission Amos reports?
Amasias orders Amos to leave Bethel for Judah. Amos reports a command concerning the people of Israel. The command to stop speaking refers to Israel and, in the Hebrew and Russian text, the house of Isaac. A restriction in one place and a restriction on an audience have different scopes. -/
theorem audience (directs : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (barredAt : Talmud.Person → Catalog.Entry → Prop)
    (calledTo forbidden : Talmud.Person → Talmud.Person → Prop)
    (go : directs Catalog.«amaziah-h0558j» Catalog.amos Catalog.judah)
    (site : barredAt Catalog.amos Catalog.bethel)
    (commission : calledTo Catalog.amos Catalog.israel)
    (stop : forbidden Catalog.amos Catalog.israel ∧ forbidden Catalog.amos Catalog.isaac) :
    directs Catalog.«amaziah-h0558j» Catalog.amos Catalog.judah ∧ barredAt Catalog.amos Catalog.bethel ∧ forbidden Catalog.amos Catalog.isaac ∧
    ∃ p, p ≠ Catalog.judah ∧ calledTo Catalog.amos p ∧ forbidden Catalog.amos p := by
  exact ⟨go,site,stop.2,Catalog.israel,by decide,commission,stop.1⟩

/-! Amo.8.8 Amo.9.3 Amo.9.5 | egypt nile carmel-mount | Where is the image of the rise and fall of the river repeated?
The land rises and subsides like the river of Egypt in two descriptions. In the intervening flight the alternatives are the top of Carmel and the depth of the sea. The river belongs to the comparison with the trembling earth. -/
theorem river :
    let changes := [((8,8),Catalog.egypt,Catalog.nile),((9,5),Catalog.egypt,Catalog.nile)]
    let refuges : List (String × Option Catalog.Entry) := [("top",some Catalog.«carmel-mount»),("depth",none)]
    (changes.map Prod.fst).Nodup ∧ (changes.map Prod.snd).eraseDups = [(Catalog.egypt,Catalog.nile)] ∧
    Catalog.nile ∉ refuges.filterMap Prod.snd := by
  decide

/-! Amo.1.5 Amo.9.7 Amo.9.8 Amo.9.9 | israel egypt philistia caphtor syria kir-h7024b cush | Which destination in the opening oracle reappears as a point of departure?
The later passage compares the children of Israel with the children of Ethiopia. It recalls three movements, naming Kir as Cyrene and Caphtor as Cappadocia in Douay. Syria’s movement in the opening warning runs the other way. The comparison with Ethiopia supplies no fourth departure. -/
theorem journeys :
    let returns : List (Sum Talmud.Person Catalog.Entry × Catalog.Entry) := [(.inl Catalog.israel,Catalog.egypt),(.inr Catalog.philistia,Catalog.caphtor),(.inr Catalog.syria,Catalog.«kir-h7024b»)]
    let exile := (Catalog.syria,Catalog.«kir-h7024b»)
    (returns.map Prod.snd).Nodup ∧ .inr Catalog.cush ∉ returns.map Prod.fst ∧
    (returns.filter (fun p => p.2 == exile.2)).map Prod.fst = [.inr exile.1] := by
  decide

/-! Amo.9.8 Amo.9.9 Amo.9.11 Amo.9.12 Amo.9.13 Amo.9.14 | david israel edom | Must the end of the sinful kingdom mean the end of the people?
The denial of complete destruction concerns the house of Jacob. The final image joins the rebuilding of David’s fallen booth, possession of the remnant of Edom and Israel’s return to plant. A single member remaining to plant suffices to exclude complete disappearance. -/
theorem sieve (restored : Talmud.Person → Prop)
    (possesses : Talmud.Person → Catalog.Entry → Prop)
    (plants : Talmud.Person → Nat → Prop)
    (booth : restored Catalog.david)
    (inheritance : possesses Catalog.israel Catalog.edom)
    (vineyard : restored Catalog.david → ∃ x, plants Catalog.israel x) :
    possesses Catalog.israel Catalog.edom ∧ ¬ (∀ x, ¬ plants Catalog.israel x) := by
  obtain ⟨p,h⟩ := vineyard booth
  exact ⟨inheritance,fun none => none p h⟩

end Bible.AmosVisionsNamed

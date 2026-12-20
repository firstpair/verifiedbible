import Bible.Catalog
import VerifiedTalmud.AsaAndTheConscripts

namespace Bible.RoyalAnnals

def byHeading (source : Catalog.Entry) (heading : String) (rows : List (Talmud.Person × String)) :=
    if source = Catalog.chronicles then (rows.filter (fun r => r.2 == heading)).map Prod.fst else []

/-! 1Ki.11.41 1Ki.14.19 1Ki.14.29 1Ki.15.7 1Ki.15.23 1Ki.15.31 1Ki.16.5 1Ki.16.14 1Ki.16.20 1Ki.16.27 1Ki.22.39 1Ki.22.46 | solomon jeroboam rehoboam abijah asa nadab-h5070h baasha elah zimri omri ahab jehoshaphat chronicles | How many of the twelve notices in the first book assign the record to each kingdom?
The title for Solomon ends with his own name. From Jeroboam to Josaphat the eleven remaining formulas divide seven to four. The headings below give the last name of each title in Douay. A king mentioned as an opponent does not change the title. -/
theorem firstBook :
    let reports := [(Catalog.solomon,"Solomon"),(Catalog.jeroboam,"Israel"),(Catalog.rehoboam,"Juda"),
      (Catalog.abijah,"Juda"),(Catalog.asa,"Juda"),(Catalog.«nadab-h5070h»,"Israel"),(Catalog.baasha,"Israel"),
      (Catalog.elah,"Israel"),(Catalog.zimri,"Israel"),(Catalog.omri,"Israel"),(Catalog.ahab,"Israel"),(Catalog.jehoshaphat,"Juda")]
    (byHeading Catalog.chronicles "Israel" reports).length = 7 ∧
      byHeading Catalog.chronicles "Juda" reports = [Catalog.rehoboam,Catalog.abijah,Catalog.asa,Catalog.jehoshaphat] ∧
      byHeading Catalog.chronicles "Solomon" reports = [Catalog.solomon] ∧ (reports.map Prod.fst).Nodup := by
  decide

/-! 1Ki.15.22 1Ki.15.23 | chronicles asa | Where does the quotation about Asa’s feet begin in relation to the annals formula?
The final words of the title name Juda. What follows is quoted in the discussion of the king who conscripted all Juda. The discussion includes the bridal couple in the levy. The comparison checks both the boundary of the quotation and the consequence for the two exemptions. -/
theorem asa (groom bride : Bool) :
    let closing := ["ספר","דברי","הימים","למלכי","יהודה","רק","לעת","זקנתו","חלה","את","רגליו"]
    (byHeading Catalog.chronicles "Juda" [(Catalog.asa,"Juda")] = [Catalog.asa] ∧
      closing.drop 5 = (Talmud.AsaAndTheConscripts.paragraph14.drop 7).take 6 ∧
      Talmud.AsaAndTheConscripts.exemptions groom bride = 0) ↔
      groom = false ∧ bride = false := by
  dsimp only
  rw [and_iff_right (by decide), and_iff_right (by decide)]
  constructor
  · cases groom <;> cases bride <;> decide
  · rintro ⟨rfl,rfl⟩
    exact Talmud.AsaAndTheConscripts.consequence.2

/-! 2Ki.1.18 2Ki.8.23 2Ki.10.34 2Ki.12.19 2Ki.13.8 2Ki.13.12 2Ki.14.15 2Ki.14.18 2Ki.14.28 2Ki.15.6 2Ki.15.11 2Ki.15.15 2Ki.15.21 2Ki.15.26 2Ki.15.31 2Ki.15.36 2Ki.16.19 2Ki.20.20 2Ki.21.17 2Ki.21.25 2Ki.23.28 2Ki.24.5 | ahaziah-h0274g jehoram jehu joash jehoahaz joash-h3101j amaziah jeroboam-h3379h uzziah zechariah-h2148p shallum-h7967g menahem pekahiah pekah jotham ahaz hezekiah manasseh-h4519h amon josiah jehoiakim chronicles | Why do the two equal groups of annals notices in the second book represent unequal numbers of kings?
The twenty-two notices divide eleven and eleven. Joas of Israel appears twice with the war against Amasias. Counting the kings once in each group leaves ten for Israel and eleven for Juda. Joas of Juda has his own entry. -/
theorem secondBook :
    let reports := [(Catalog.«ahaziah-h0274g»,"Israel"),(Catalog.jehoram,"Juda"),(Catalog.jehu,"Israel"),
      (Catalog.joash,"Juda"),(Catalog.jehoahaz,"Israel"),(Catalog.«joash-h3101j»,"Israel"),(Catalog.«joash-h3101j»,"Israel"),
      (Catalog.amaziah,"Juda"),(Catalog.«jeroboam-h3379h»,"Israel"),(Catalog.uzziah,"Juda"),(Catalog.«zechariah-h2148p»,"Israel"),
      (Catalog.«shallum-h7967g»,"Israel"),(Catalog.menahem,"Israel"),(Catalog.pekahiah,"Israel"),(Catalog.pekah,"Israel"),
      (Catalog.jotham,"Juda"),(Catalog.ahaz,"Juda"),(Catalog.hezekiah,"Juda"),(Catalog.«manasseh-h4519h»,"Juda"),
      (Catalog.amon,"Juda"),(Catalog.josiah,"Juda"),(Catalog.jehoiakim,"Juda")]
    let north := byHeading Catalog.chronicles "Israel" reports
    let south := byHeading Catalog.chronicles "Juda" reports
    north.length = 11 ∧ north.eraseDups.length = 10 ∧
      north.count Catalog.«joash-h3101j» = 2 ∧ Catalog.joash ∉ north ∧
      south.length = 11 ∧ south.Nodup ∧ Catalog.joash ∈ south ∧ Catalog.«joash-h3101j» ∉ south := by
  decide

/-! 2Ki.13.12 2Ki.14.15 | chronicles joash-h3101j | Are the two Hebrew notices of the war of Joas identical copies?
One spells the king’s name יואש and the other יהואש. The adversary’s name also varies. Both finish with the same book title for Israel. The comparison therefore keeps separate text addresses for one war. -/
theorem war :
    let first := ["יואש","וכל","אשר","עשה","וגבורתו","אשר","נלחם","עם","אמציה","מלך","יהודה",
      "הלוא","הם","כתובים","על","ספר","דברי","הימים","למלכי","ישראל"]
    let other := ["יהואש","אשר","עשה","וגבורתו","ואשר","נלחם","עם","אמציהו","מלך","יהודה",
      "הלא","הם","כתובים","על","ספר","דברי","הימים","למלכי","ישראל"]
    first.head? ≠ other.head? ∧ first[8]? ≠ other[7]? ∧ first.drop 15 = other.drop 14 ∧
      byHeading Catalog.chronicles "ישראל" [(Catalog.«joash-h3101j»,first.getLastD ""),
        (Catalog.«joash-h3101j»,other.getLastD "")] = [Catalog.«joash-h3101j»,Catalog.«joash-h3101j»] := by
  decide

/-! 2Ki.20.20 2Ch.32.30 2Ch.32.32 | chronicles hezekiah | Which acts bring water into the city in the annals notice for Ezechias?
Kings puts the pool, the conduit and the bringing of water in the account referred to the annals of Juda. In the parallel narrative the upper spring of Gihon is stopped and the water directed. An entry about mercies in the joint record alone does not specify those works. -/
theorem water (records : Catalog.Entry → Talmud.Person → String → Prop)
    (pool : records Catalog.chronicles Catalog.hezekiah "pool")
    (channel : records Catalog.chronicles Catalog.hezekiah "conduit")
    (flow : records Catalog.chronicles Catalog.hezekiah "waters into the city") :
    ∀ w ∈ ["pool","conduit","waters into the city"], records Catalog.chronicles Catalog.hezekiah w := by
  intro w h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> assumption

/-! 1Ch.9.1 1Ch.27.24 Neh.12.22 Neh.12.23 | joab chronicles | Does undertaking a count ensure its entry in a register?
The opening notice of the genealogies reports a recorded total. Joab’s count is begun and left out of David’s chronicles. Nehemiah separately records heads of Levitical families. A universal rule from beginning a count to registering it fails already in Joab’s case. -/
theorem returns (began : Talmud.Person → Prop)
    (entered : Catalog.Entry → Talmud.Person → Prop)
    (count : began Catalog.joab)
    (omitted : ¬ entered Catalog.chronicles Catalog.joab) :
    ¬ ∀ p, began p → entered Catalog.chronicles p := by
  exact fun h => omitted (h _ count)

/-! 1Ch.29.29 2Ch.9.29 2Ch.12.15 2Ch.13.22 | samuel nathan gad-h1410h ahijah iddo-h5714i shemaiah chronicles | Which writers are common to successive notices from David through Abia?
The lists of authorities name Samuel, Nathan and Gad for David, then Nathan, Ahias and Addo for Solomon. They name Semeias and Addo for Roboam and Addo for Abia. The intersection changes after the second list. -/
theorem sources :
    let reports := [(Catalog.samuel,"David"),(Catalog.nathan,"David"),(Catalog.«gad-h1410h»,"David"),
      (Catalog.nathan,"Solomon"),(Catalog.ahijah,"Solomon"),(Catalog.«iddo-h5714i»,"Solomon"),
      (Catalog.shemaiah,"Roboam"),(Catalog.«iddo-h5714i»,"Roboam"),(Catalog.«iddo-h5714i»,"Abia")]
    let writers := fun name => byHeading Catalog.chronicles name reports
    (writers "David").filter (writers "Solomon").contains = [Catalog.nathan] ∧
      (writers "Solomon").filter (writers "Roboam").contains = writers "Abia" ∧
      writers "Abia" = [Catalog.«iddo-h5714i»] ∧ Catalog.«iddo-h5714i» ∉ writers "David" := by
  decide

/-! 2Ch.16.11 2Ch.25.26 2Ch.27.7 2Ch.28.26 2Ch.32.32 2Ch.35.27 2Ch.36.8 | asa amaziah jotham ahaz hezekiah josiah jehoiakim chronicles | Is the order of the two kingdoms constant in the seven notices in Second Paralipomenon?
In the references for Asa, Amasias, Achaz, Ezechias, Josias and Joakim the title names Juda first. Joatham’s title gives the opposite order. Both kingdoms occur in each formula. -/
theorem twoKingdoms :
    let forms := [(Catalog.asa,"Juda"),(Catalog.amaziah,"Juda"),(Catalog.jotham,"Israel"),(Catalog.ahaz,"Juda"),
      (Catalog.hezekiah,"Juda"),(Catalog.josiah,"Juda"),(Catalog.jehoiakim,"Juda")]
    byHeading Catalog.chronicles "Israel" forms = [Catalog.jotham] ∧
      (byHeading Catalog.chronicles "Juda" forms).length = 6 ∧ (forms.map Prod.fst).Nodup := by
  decide

/-! 2Ch.20.34 2Ch.24.27 2Ch.26.22 | jehu-h3058g chronicles isaiah | Does every notice name both a writer and a collection?
The notice about Josaphat names Jehu and the books of the kings. The notice about the repairs under Joas names the book of kings. That about Ozias names Isaias. These three patterns distinguish attribution from a named collection. -/
theorem attribution :
    let records : List (Option Talmud.Person × Option Catalog.Entry) :=
      [(some Catalog.«jehu-h3058g»,some Catalog.chronicles),(none,some Catalog.chronicles),(some Catalog.isaiah,none)]
    records.filterMap Prod.fst = [Catalog.«jehu-h3058g»,Catalog.isaiah] ∧
      records.filterMap Prod.snd = [Catalog.chronicles,Catalog.chronicles] ∧
      (records.filter fun r => r.1.isSome && r.2.isSome).length = 1 := by
  decide

/-! Neh.12.23 Est.2.23 Est.6.1 Est.6.2 Est.10.2 Est.12.4 | chronicles | Are the words for the written record identical every time the king’s annals are mentioned?
The account of the plot uses an attached preposition. In the account of the sleepless night the word for remembrances intervenes. The closing account of Mardochai’s greatness shares three consecutive Hebrew words with the register of the Levites. The longer Douay Esther also distinguishes the king’s record from Mardochai’s own writing. -/
theorem reading :
    let levites := ["על","ספר","דברי","הימים","ועד"]
    let plot := ["בספר","דברי","הימים","לפני","המלך"]
    let night := ["ספר","הזכרנות","דברי","הימים"]
    let close := ["על","ספר","דברי","הימים","למלכי","מדי","ופרס"]
    let title := fun (k : Catalog.Entry) => if k = Catalog.chronicles then ["ספר","דברי","הימים"] else []
    (levites.drop 1).take 3 = title Catalog.chronicles ∧ (close.drop 1).take 3 = title Catalog.chronicles ∧
      plot.take 3 ≠ title Catalog.chronicles ∧ night.take 3 ≠ title Catalog.chronicles ∧
      night.drop 2 = (plot.drop 1).take 2 := by
  decide

/-! 1Ma.16.23 1Ma.16.24 | chronicles john-simon | What lower bound does the closing reference to the book of John’s priesthood give?
The final two verses refer the wars, deeds and wall building to a record beginning at the accession after his father. An act assigned to that interval must be at least as late as the accession. The elapsed years count from that lower bound. -/
theorem priesthood (begins : Talmud.Person → Nat)
    (included : Catalog.Entry → Nat → Prop)
    (bound : ∀ t, included Catalog.chronicles t → begins Catalog.«john-simon» ≤ t) :
    ∀ n, included Catalog.chronicles n → ∃ elapsed, n = begins Catalog.«john-simon» + elapsed := by
  intro n h
  have lower := bound n h
  exact ⟨n - begins Catalog.«john-simon»,by omega⟩

end Bible.RoyalAnnals

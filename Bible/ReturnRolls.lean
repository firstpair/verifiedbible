import Bible.Catalog
import Bible.EzraReturn
import Bible.NehemiahWall

namespace Bible.ReturnRolls

-- Each group gives Ezra 2 verse numbers for one line of Nehemiah 7:8–38, in the latter order.
  def matchesInEzra : List (List Nat) :=
    [[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[19],[17],[18],[20],[21,22],[23],[24],[25],[26],[27],[28],[29],[31],[32],[34],[33],[35]]

def ezraLines := EzraReturn.laity.map Prod.snd
  def nehemiahLines := NehemiahWall.laity.map Prod.snd

def earlier (vv : List Nat) : Nat :=
    (vv.map fun v => ezraLines[v - 3]?.getD 0).sum

def paired := (matchesInEzra.map earlier).zip nehemiahLines

/-! Ezr.2.3 Ezr.2.4 Ezr.2.5 Ezr.2.6 Ezr.2.7 Ezr.2.8 Ezr.2.9 Ezr.2.10 Ezr.2.11 Ezr.2.12 Ezr.2.13 Ezr.2.14 Ezr.2.15 Ezr.2.16 Ezr.2.17 Ezr.2.18 Ezr.2.19 Ezr.2.20 Ezr.2.21 Ezr.2.22 Ezr.2.23 Ezr.2.24 Ezr.2.25 Ezr.2.26 Ezr.2.27 Ezr.2.28 Ezr.2.29 Ezr.2.30 Ezr.2.31 Ezr.2.32 Ezr.2.33 Ezr.2.34 Ezr.2.35 Neh.7.8 Neh.7.9 Neh.7.10 Neh.7.11 Neh.7.12 Neh.7.13 Neh.7.14 Neh.7.15 Neh.7.16 Neh.7.17 Neh.7.18 Neh.7.19 Neh.7.20 Neh.7.21 Neh.7.22 Neh.7.23 Neh.7.24 Neh.7.25 Neh.7.26 Neh.7.27 Neh.7.28 Neh.7.29 Neh.7.30 Neh.7.31 Neh.7.32 Neh.7.33 Neh.7.34 Neh.7.35 Neh.7.36 Neh.7.37 Neh.7.38 | bethlehem netophah magbish | How much of the earlier register can be paired by heading with Nehemias?
Aligning the headings is an editorial choice. The check uses Ezra chapter 2 verse numbers in the order of Nehemiah 7. The only pair of earlier verses joined is Bethlehem and Netupha. Megbis at verse 30 remains separate. Every earlier verse is used exactly once when that entry is restored. -/
theorem alignment :
    matchesInEzra.length = nehemiahLines.length ∧
    matchesInEzra.filter (fun vv => vv.length ≠ 1) = [[21,22]] ∧
    (30 :: matchesInEzra.flatten).length = ezraLines.length ∧
    (List.range' 3 ezraLines.length).all (fun v => (30 :: matchesInEzra.flatten).count v == 1) = true ∧
    paired.length = 31 ∧ earlier [30] = 156 ∧ (paired.map Prod.fst).sum + earlier [30] = ezraLines.sum := by
  decide

/-! Ezr.2.21 Ezr.2.22 Ezr.2.33 Ezr.2.34 Ezr.2.35 Neh.7.26 Neh.7.36 Neh.7.37 Neh.7.38 | bethlehem netophah jericho lod hadid ono | Which quantities change when a town pair becomes a single heading and two rows change order?
The earlier counts for Bethlehem and Netupha give 179 together, nine fewer than the later 188. Matching Jericho by place preserves its 345. Lod, Hadid and Ono decrease by four, and Senaa increases by three hundred. -/
theorem towns (towns : List Catalog.Entry → Nat)
    (pair : towns [Catalog.bethlehem,Catalog.netophah] = 26)
    (city : towns [Catalog.jericho] = 36)
    (group : towns [Catalog.lod,Catalog.hadid,Catalog.ono] = 37) :
    paired[towns [Catalog.bethlehem,Catalog.netophah] - 8]? = some (179,188) ∧
    paired[towns [Catalog.jericho] - 8]? = some (345,345) ∧
    paired[towns [Catalog.lod,Catalog.hadid,Catalog.ono] - 8]? = some (725,721) ∧
    paired.getLast? = some (3630,3930) := by
  rw [pair,city,group]
  decide

/-! Ezr.2.3 Ezr.2.4 Ezr.2.5 Ezr.2.6 Ezr.2.7 Ezr.2.8 Ezr.2.9 Ezr.2.10 Ezr.2.11 Ezr.2.12 Ezr.2.13 Ezr.2.14 Ezr.2.15 Ezr.2.16 Ezr.2.17 Ezr.2.18 Ezr.2.19 Ezr.2.20 Ezr.2.21 Ezr.2.22 Ezr.2.23 Ezr.2.24 Ezr.2.25 Ezr.2.26 Ezr.2.27 Ezr.2.28 Ezr.2.29 Ezr.2.30 Ezr.2.31 Ezr.2.32 Ezr.2.33 Ezr.2.34 Ezr.2.35 Neh.7.8 Neh.7.9 Neh.7.10 Neh.7.11 Neh.7.12 Neh.7.13 Neh.7.14 Neh.7.15 Neh.7.16 Neh.7.17 Neh.7.18 Neh.7.19 Neh.7.20 Neh.7.21 Neh.7.22 Neh.7.23 Neh.7.24 Neh.7.25 Neh.7.26 Neh.7.27 Neh.7.28 Neh.7.29 Neh.7.30 Neh.7.31 Neh.7.32 Neh.7.33 Neh.7.34 Neh.7.35 Neh.7.36 Neh.7.37 Neh.7.38 | magbish | How do the increases and decreases account for the difference in the two family lists?
Sixteen of the thirty-one aligned amounts are equal. The increases total 1,745 and the decreases 327. Allowing for the unmatched 156 in the earlier list leaves a net increase of 1,262. This arithmetic settles no question about which individual figure to prefer. -/
theorem balance :
    let up := (paired.map (fun (a,b) => b-a)).sum
    let down := (paired.map (fun (a,b) => a-b)).sum
    (paired.filter (fun (a,b) => a == b)).length = 16 ∧ up = 1745 ∧ down = 327 ∧
    nehemiahLines.sum + down + earlier [30] = ezraLines.sum + up ∧
    nehemiahLines.sum = ezraLines.sum + 1262 := by
  decide

/-! Ezr.2.36 Ezr.2.37 Ezr.2.38 Ezr.2.39 Ezr.2.40 Ezr.2.41 Ezr.2.42 Ezr.2.43 Ezr.2.44 Ezr.2.45 Ezr.2.46 Ezr.2.47 Ezr.2.48 Ezr.2.49 Ezr.2.50 Ezr.2.51 Ezr.2.52 Ezr.2.53 Ezr.2.54 Ezr.2.55 Ezr.2.56 Ezr.2.57 Ezr.2.58 Ezr.2.59 Ezr.2.60 Neh.7.39 Neh.7.40 Neh.7.41 Neh.7.42 Neh.7.43 Neh.7.44 Neh.7.45 Neh.7.46 Neh.7.47 Neh.7.48 Neh.7.49 Neh.7.50 Neh.7.51 Neh.7.52 Neh.7.53 Neh.7.54 Neh.7.55 Neh.7.56 Neh.7.57 Neh.7.58 Neh.7.59 Neh.7.60 Neh.7.61 Neh.7.62 | jedaiah-h3048h immer pashhur harim levi asaph nathinites-temple solomon delaiah tobiah-h2900h nekoda-h5353h | Where do the later subtotals diverge after the thirty-one entries?
The four priestly houses and the Levites agree, as does the joint count for the Nathinites and the servants of Solomon. The children of Asaph increase by twenty, the porters decrease by one, and the three families without documented ancestry decrease by ten. The later sum is nine greater. -/
theorem afterFamilies :
    let first := EzraReturn.clergy.map Prod.snd
    let second := NehemiahWall.clergy
    first.take 5 = second.take 5 ∧
    ((first.zip second).drop 5) = [(128,148),(139,138),(392,392),(652,642)] ∧
    first.sum = 5674 ∧ second.sum = first.sum + 9 := by
  decide

/-! Ezr.2.3 Ezr.2.4 Ezr.2.5 Ezr.2.6 Ezr.2.7 Ezr.2.8 Ezr.2.9 Ezr.2.10 Ezr.2.11 Ezr.2.12 Ezr.2.13 Ezr.2.14 Ezr.2.15 Ezr.2.16 Ezr.2.17 Ezr.2.18 Ezr.2.19 Ezr.2.20 Ezr.2.21 Ezr.2.22 Ezr.2.23 Ezr.2.24 Ezr.2.25 Ezr.2.26 Ezr.2.27 Ezr.2.28 Ezr.2.29 Ezr.2.30 Ezr.2.31 Ezr.2.32 Ezr.2.33 Ezr.2.34 Ezr.2.35 Ezr.2.36 Ezr.2.37 Ezr.2.38 Ezr.2.39 Ezr.2.40 Ezr.2.41 Ezr.2.42 Ezr.2.43 Ezr.2.44 Ezr.2.45 Ezr.2.46 Ezr.2.47 Ezr.2.48 Ezr.2.49 Ezr.2.50 Ezr.2.51 Ezr.2.52 Ezr.2.53 Ezr.2.54 Ezr.2.55 Ezr.2.56 Ezr.2.57 Ezr.2.58 Ezr.2.59 Ezr.2.60 Ezr.2.61 Ezr.2.62 Ezr.2.63 Ezr.2.64 Ezr.2.65 Ezr.2.66 Ezr.2.67 Neh.7.8 Neh.7.9 Neh.7.10 Neh.7.11 Neh.7.12 Neh.7.13 Neh.7.14 Neh.7.15 Neh.7.16 Neh.7.17 Neh.7.18 Neh.7.19 Neh.7.20 Neh.7.21 Neh.7.22 Neh.7.23 Neh.7.24 Neh.7.25 Neh.7.26 Neh.7.27 Neh.7.28 Neh.7.29 Neh.7.30 Neh.7.31 Neh.7.32 Neh.7.33 Neh.7.34 Neh.7.35 Neh.7.36 Neh.7.37 Neh.7.38 Neh.7.39 Neh.7.40 Neh.7.41 Neh.7.42 Neh.7.43 Neh.7.44 Neh.7.45 Neh.7.46 Neh.7.47 Neh.7.48 Neh.7.49 Neh.7.50 Neh.7.51 Neh.7.52 Neh.7.53 Neh.7.54 Neh.7.55 Neh.7.56 Neh.7.57 Neh.7.58 Neh.7.59 Neh.7.60 Neh.7.61 Neh.7.62 Neh.7.63 Neh.7.64 Neh.7.65 Neh.7.66 Neh.7.67 Neh.7.68 Neh.7.69 |  | How can the announced total agree while the itemized returns differ?
The family lists differ by 1,262 and the remaining numbered entries by nine. With the same total of 42,360, the two unallocated amounts differ by 1,271 in the other direction. Neither difference is an estimate of a population outside the text. -/
theorem assembly :
    let first := ezraLines.sum + (EzraReturn.clergy.map Prod.snd).sum
    let second := nehemiahLines.sum + NehemiahWall.clergy.sum
    first = 29818 ∧ second = 31089 ∧ first + 1271 = second ∧
    42360 - second + 1271 = 42360 - first ∧ 42360 - second = 11271 := by
  have a := balance
  have b := afterFamilies
  have c := EzraReturn.total
  dsimp only [ezraLines, nehemiahLines] at *
  omega

/-! Ezr.2.64 Ezr.2.65 Ezr.2.66 Ezr.2.67 Neh.7.66 Neh.7.67 Neh.7.68 Neh.7.69 |  | Can the singing men and women be added again to the figures for servants?
In both accounts the singers are counted among the 7,337 servants. Separating them leaves 7,137 in one case and 7,092 in the other. Both accounts give the same four animal counts. This group of singers is separate from the earlier list of Asaph’s children. -/
theorem servants (servants singersA singersB : Nat)
    (n : servants = 7337)
    (a : singersA = 200)
    (b : singersB = 245)
    (animalsA animalsB : List Nat)
    (one : animalsA = [736,245,435,6720])
    (two : animalsB = [736,245,435,6720]) :
    servants - singersA = 7137 ∧ servants - singersB = 7092 ∧
    (servants - singersA) - (servants - singersB) = 45 ∧
    servants - singersA + singersA = servants - singersB + singersB ∧
    animalsA = animalsB ∧ animalsA.sum = 8136 := by
  rw [n,a,b,one,two]
  decide

end Bible.ReturnRolls

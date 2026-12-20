import Bible.Catalog
import Bible.NumbersCensus
import VerifiedTalmud.DaughtersOfZelophehadAdvised
import VerifiedTalmud.InheritanceSectionMerit

namespace Bible.MoabRoll

open NumbersCensus Talmud

/-! Num.26.1 Num.26.2 Num.26.3 Num.26.4 Num.26.63 Num.26.64 Num.26.65 | moses sinai-wilderness aaron moab-plains eleazar jordan jericho israel egypt caleb jephunneh joshua nun | Who appears in both counts of men fit for war?
At Sinai Aaron assists Moses. In the plains of Moab across the Jordan from Jericho it is Eleazar, his son. Restrict the exception to the men counted in the earlier army after the departure from Egypt. If only the specified pairs remain, the overlap contains at most two people. -/
theorem overlap (aide : Talmud.Person → Catalog.Entry → Talmud.Person)
    (first : aide Catalog.moses Catalog.«sinai-wilderness» = Catalog.aaron)
    (second : aide Catalog.moses Catalog.«moab-plains» = Catalog.eleazar)
    (bank : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (whereAt : bank Catalog.«moab-plains» = (Catalog.jordan,Catalog.jericho))
    (cameFrom : Talmud.Person → Catalog.Entry)
    (origin : cameFrom Catalog.israel = Catalog.egypt)
    (inBoth : List (Talmud.Person × Talmud.Person))
    (unique : inBoth.Nodup)
    (only : ∀ p ∈ inBoth, p ∈ [(Catalog.caleb,Catalog.jephunneh),(Catalog.joshua,Catalog.nun)]) :
    aide Catalog.moses Catalog.«sinai-wilderness» ≠ aide Catalog.moses Catalog.«moab-plains» ∧
  (bank Catalog.«moab-plains»).2 ≠ cameFrom Catalog.israel ∧ inBoth.length ≤ 2 := by
  rw [first,second,whereAt,origin]
  exact ⟨by decide,by decide,unique.length_le_of_subset (l₂ := [(Catalog.caleb,Catalog.jephunneh),(Catalog.joshua,Catalog.nun)]) (fun {_} h => only _ h)⟩

/-! Num.26.5 Num.26.6 Num.26.7 Num.26.8 Num.26.9 Num.26.10 Num.26.11 Num.26.12 Num.26.13 Num.26.14 | reuben hanoch pallu hezron-h2696g carmi eliab-h0446h nemuel dathan abiram simeon jemuel jamin jachin zerah-h2226l shaul-h7586h | Which Namuel belongs to Simeon and which to the line of Ruben?
Ruben has four leading families. Through Phallu and Eliab the record reaches Namuel, Dathan and Abiron. The following list starts again with Namuel under Simeon. Compare the nine family heads with the three sons of Eliab and check that the two men named Namuel are distinct. -/
theorem namuel (sons : Talmud.Person → List Talmud.Person)
    (r : sons Catalog.reuben = [Catalog.hanoch,Catalog.pallu,Catalog.«hezron-h2696g»,Catalog.carmi])
    (p : sons Catalog.pallu = [Catalog.«eliab-h0446h»])
    (e : sons Catalog.«eliab-h0446h» = [Catalog.nemuel,Catalog.dathan,Catalog.abiram])
    (s : sons Catalog.simeon = [Catalog.jemuel,Catalog.jamin,Catalog.jachin,Catalog.«zerah-h2226l»,Catalog.«shaul-h7586h»]) :
    (sons Catalog.reuben ++ sons Catalog.simeon).length = 9 ∧ (sons Catalog.pallu).head? = some Catalog.«eliab-h0446h» ∧
  (sons Catalog.«eliab-h0446h»).head? ≠ (sons Catalog.simeon).head? ∧
  (sons Catalog.reuben ++ sons Catalog.«eliab-h0446h» ++ sons Catalog.simeon).Nodup := by
  rw [r,p,e,s]
  decide

/-! Num.26.8 Num.26.9 Num.26.10 Num.26.11 | moses aaron dathan abiram korah | Can the fate of Core be extended to every member of his house?
Dathan and Abiron oppose Moses and Aaron in the company of Core. The account expressly distinguishes Core’s sons from their father. A surviving son is a counterexample to extending the judgment to the whole house. -/
theorem core (opposed : Talmud.Person → Talmud.Person → List Talmud.Person)
    (company : opposed Catalog.moses Catalog.aaron = [Catalog.dathan,Catalog.abiram])
    (lost : Talmud.Person → Prop)
    (father : lost Catalog.korah)
    (son : Talmud.Person → Talmud.Person → Prop)
    (survives : ∃ x, son x Catalog.korah ∧ ¬ lost x) :
    Catalog.korah ∉ opposed Catalog.moses Catalog.aaron ∧ lost Catalog.korah ∧ ¬ ∀ x, son x Catalog.korah → lost x := by
  obtain ⟨x,h,a⟩ := survives
  exact ⟨by rw [company]; decide,father,fun rule => a (rule x h)⟩

/-! Num.26.15 Num.26.16 Num.26.17 Num.26.18 Num.26.19 Num.26.20 Num.26.21 Num.26.22 Num.26.23 Num.26.24 Num.26.25 Num.26.26 Num.26.27 | gad ziphion haggi shuni ezbon eri arod areli issachar tola puah jashub shimron zebulun sered elon-h0356h jahleel judah shelah-h7956 perez zerah hezron hamul canaan er onan | Is each family in these verses a surviving son of the tribal ancestor?
Gad has seven named lines, Issachar four and Zabulon three. Juda’s record recalls two deaths in Chanaan and counts three sons and two branches through Phares. Counting family labels alone therefore obscures a generation. -/
theorem families (heads : Talmud.Person → List Talmud.Person)
    (g : heads Catalog.gad = [Catalog.ziphion,Catalog.haggi,Catalog.shuni,Catalog.ezbon,Catalog.eri,Catalog.arod,Catalog.areli])
    (i : heads Catalog.issachar = [Catalog.tola,Catalog.puah,Catalog.jashub,Catalog.shimron])
    (z : heads Catalog.zebulun = [Catalog.sered,Catalog.«elon-h0356h»,Catalog.jahleel])
    (j : heads Catalog.judah = [Catalog.«shelah-h7956»,Catalog.perez,Catalog.zerah])
    (p : heads Catalog.perez = [Catalog.hezron,Catalog.hamul])
    (died : Catalog.Entry → List Talmud.Person)
    (lost : died Catalog.canaan = [Catalog.er,Catalog.onan]) :
    ([Catalog.gad,Catalog.issachar,Catalog.zebulun].map fun x => (heads x).length) = [7,4,3] ∧
  (heads Catalog.judah ++ heads Catalog.perez).length = 5 ∧
  (heads Catalog.judah ++ heads Catalog.perez ++ died Catalog.canaan).Nodup ∧ Catalog.hezron ∉ heads Catalog.judah := by
  simp only [List.map_cons,List.map_nil,g,i,z,j,p,lost]
  decide

/-! Num.26.28 Num.26.29 Num.26.30 Num.26.31 Num.26.32 Num.26.33 Num.26.34 Num.26.35 Num.26.36 Num.26.37 Num.26.38 | joseph manasseh ephraim machir gilead-h1568h gileadites abiezer helek asriel shechem-h7928g shemida hepher shuthelah becher-h1071h tahan-h8465g eran | How do the two branches of Joseph fare between the counts?
Trace the branch of Manasses through Machir and Galaad to six family heads including Hepher. Ephraim has three sons listed here and a further branch through Suthala. Manasses passes Ephraim between the registers. Together the two divisions grow by 12,500. -/
theorem joseph (sons : Talmud.Person → List Talmud.Person)
    (branches : sons Catalog.joseph = [Catalog.manasseh,Catalog.ephraim])
    (m : sons Catalog.manasseh = [Catalog.machir])
    (next : sons Catalog.machir = [Catalog.«gilead-h1568h»])
    (line : Catalog.Entry → Talmud.Person)
    (family : line Catalog.gileadites = Catalog.«gilead-h1568h»)
    (six : sons Catalog.«gilead-h1568h» = [Catalog.abiezer,Catalog.helek,Catalog.asriel,Catalog.«shechem-h7928g»,Catalog.shemida,Catalog.hepher])
    (e : sons Catalog.ephraim = [Catalog.shuthelah,Catalog.«becher-h1071h»,Catalog.«tahan-h8465g»])
    (s : sons Catalog.shuthelah = [Catalog.eran]) :
    (sons Catalog.joseph).length = 2 ∧ (sons Catalog.manasseh).flatMap sons = [line Catalog.gileadites] ∧
  (sons (line Catalog.gileadites)).length = 6 ∧ Catalog.hepher ∈ sons (line Catalog.gileadites) ∧
  (sons Catalog.ephraim ++ sons Catalog.shuthelah).length = 4 ∧
  count sinai "Manasses" < count sinai "Ephraim" ∧ count moab "Ephraim" < count moab "Manasses" ∧
  count moab "Manasses" + count moab "Ephraim" = count sinai "Manasses" + count sinai "Ephraim" + 12500 := by
  rw [branches,m,family,six,e,s]
  simp only [List.flatMap_cons,List.flatMap_nil,next]
  decide

/-! Num.26.33 Num.27.1 Num.27.2 Num.27.3 Num.27.4 Num.27.5 Num.27.6 Num.27.7 Num.36.6 Num.36.10 Num.36.11 Num.36.12 | zelophehad hepher mahlah noah-h5270 hoglah milcah-h4435h tirzah-h8656g | Do the three lists of Salphaad’s daughters give the same five women?
The census and petition give the same sequence. The marriage account puts Thersa second and Noa last. The change is a permutation of five separate people, each with her own key in the Verified Talmud. -/
theorem order (house : Talmud.Person → Talmud.Person)
    (parent : house Catalog.zelophehad = Catalog.hepher)
    (census petition marriage : Talmud.Person → List Talmud.Person)
    (a : census Catalog.zelophehad = [Catalog.mahlah,Catalog.«noah-h5270»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«tirzah-h8656g»])
    (b : petition Catalog.zelophehad = [Catalog.mahlah,Catalog.«noah-h5270»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«tirzah-h8656g»])
    (c : marriage Catalog.zelophehad = [Catalog.mahlah,Catalog.«tirzah-h8656g»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«noah-h5270»]) :
    census Catalog.zelophehad = petition Catalog.zelophehad ∧ (census Catalog.zelophehad).length = 5 ∧
  house Catalog.zelophehad ∉ marriage Catalog.zelophehad ∧ (marriage Catalog.zelophehad).Nodup ∧
  petition Catalog.zelophehad ≠ marriage Catalog.zelophehad ∧
  (petition Catalog.zelophehad).Perm (marriage Catalog.zelophehad) := by
  rw [a,b,c,parent]
  decide

/-! Num.27.1 Num.27.2 Num.27.3 Num.27.4 Num.27.5 Num.27.6 Num.27.7 Num.36.6 | zelophehad mahlah noah-h5270 hoglah milcah-h4435h tirzah-h8656g | Does a marriage within the tribe by itself show that other marriages were forbidden?
The text reports the daughters’ choice within the tribe. The discussion in Bava Batra distinguishes permission from advice. For any of the five petitioners, fittingness determines advice in this reading, regardless of the husband’s tribe. -/
theorem advice (petition : Talmud.Person → List Talmud.Person)
    (five : petition Catalog.zelophehad = [Catalog.mahlah,Catalog.«noah-h5270»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«tirzah-h8656g»])
    (advised : Talmud.Person → Bool → Bool → Prop)
    (reading : ∀ p ∈ petition Catalog.zelophehad, ∀ same fit, advised p same fit ↔ DaughtersOfZelophehadAdvised.status same fit = 2)
    (same fit : Bool) :
    (∀ p ∈ petition Catalog.zelophehad, advised p same fit) ↔ fit = true := by
  have rule : DaughtersOfZelophehadAdvised.status same fit = 2 ↔ fit = true := by
    cases fit
    · rw [(DaughtersOfZelophehadAdvised.consequence same).2.2]
      decide
    · rw [(DaughtersOfZelophehadAdvised.consequence same).2.1]
      decide
  constructor
  · intro all
    have m : Catalog.mahlah ∈ petition Catalog.zelophehad := by rw [five]; decide
    exact rule.mp ((reading _ m _ _).mp (all _ m))
  · exact fun h p m => (reading p m _ _).mpr (rule.mpr h)

/-! Num.27.1 Num.27.2 Num.27.3 Num.27.4 Num.27.5 Num.27.6 | moses zelophehad | Why is referring the petition to Moses compatible with crediting the daughters?
The narrative names Moses as the one referring the case for judgment. The Talmudic model has a separate question about who occasioned the inheritance section. Grant the referral in both directions of the comparison. -/
theorem merit (refers : Talmud.Person → Talmud.Person → Prop)
    (case : refers Catalog.moses Catalog.zelophehad)
    (merit : Bool) :
    (refers Catalog.moses Catalog.zelophehad ∧ InheritanceSectionMerit.throughMoses merit = false) ↔ merit = true := by
  rw [(InheritanceSectionMerit.textualCase merit).2]
  exact ⟨And.right,fun h => ⟨case,h⟩⟩

/-! Num.26.38 Num.26.39 Num.26.40 Num.26.41 Num.26.42 Num.26.43 | benjamin bela ashbel ahiram muppim huppim ard-h0714h naaman-h5283h dan hushim | Do the numbers of family names put Benjamin above Dan in the census?
Benjamin’s five lines are followed by two grandsons through Bela. Dan has a single named line under Suham. Compare the two counts of men. Here the division with fewer named families has more men. -/
theorem benjamin (sons : Talmud.Person → List Talmud.Person)
    (b : sons Catalog.benjamin = [Catalog.bela,Catalog.ashbel,Catalog.ahiram,Catalog.muppim,Catalog.huppim])
    (below : sons Catalog.bela = [Catalog.«ard-h0714h»,Catalog.«naaman-h5283h»])
    (families : Catalog.Entry → List Talmud.Person)
    (d : families Catalog.dan = [Catalog.hushim]) :
    (sons Catalog.benjamin ++ sons Catalog.bela).Nodup ∧ (families Catalog.dan).length < (sons Catalog.benjamin).length ∧
  count moab "Benjamin" + 18800 = count moab "Dan" := by
  rw [b,below,d]
  decide

/-! Num.26.44 Num.26.45 Num.26.46 Num.26.47 Num.26.48 Num.26.49 Num.26.50 | asher imnah-h3232g ishvi beriah heber malchiel naphtali jahzeel guni jezer shillem serah | Which member of Aser’s household is named separately from the family heads?
The three sons of Aser are followed by Heber and Melchiel of the next generation and by his daughter Sara. She has a separate entry. Compare Nephtali’s four lines and the two totals. -/
theorem asher (sons : Talmud.Person → List Talmud.Person)
    (a : sons Catalog.asher = [Catalog.«imnah-h3232g»,Catalog.ishvi,Catalog.beriah])
    (b : sons Catalog.beriah = [Catalog.heber,Catalog.malchiel])
    (n : sons Catalog.naphtali = [Catalog.jahzeel,Catalog.guni,Catalog.jezer,Catalog.shillem])
    (daughter : Talmud.Person → Talmud.Person)
    (named : daughter Catalog.asher = Catalog.serah) :
    daughter Catalog.asher ∉ sons Catalog.asher ++ sons Catalog.beriah ∧
  (sons Catalog.asher ++ sons Catalog.beriah).length = (sons Catalog.naphtali).length + 1 ∧
  count moab "Aser" = count moab "Nephtali" + 8000 := by
  rw [named,a,b,n]
  decide

/-! Num.26.57 Num.26.58 Num.26.59 Num.26.60 Num.26.61 Num.26.62 | levi gershon kohath merari libni hebron-h2275b mahli mushi korah amram jochebed egypt aaron moses miriam nadab abihu eleazar ithamar | Which sons of Aaron remain after the deaths recorded here?
Begin with the three branches of Levi and five named families. Jochabed, born in Egypt, bears Aaron, Moses and Mary to Amram in the line of Caath. Removing Nadab and Abiu from Aaron’s four sons leaves Eleazar and Ithamar. -/
theorem priests (sons : Talmud.Person → List Talmud.Person)
    (levi : sons Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (families : Talmud.Person → List Talmud.Person)
    (clans : families Catalog.levi = [Catalog.libni,Catalog.«hebron-h2275b»,Catalog.mahli,Catalog.mushi,Catalog.korah])
    (father : Talmud.Person → Talmud.Person)
    (caath : father Catalog.amram = Catalog.kohath)
    (born : Talmud.Person → Catalog.Entry)
    (egypt : born Catalog.jochebed = Catalog.egypt)
    (children : Talmud.Person → Talmud.Person → List Talmud.Person)
    (home : children Catalog.amram Catalog.jochebed = [Catalog.aaron,Catalog.moses,Catalog.miriam])
    (four : sons Catalog.aaron = [Catalog.nadab,Catalog.abihu,Catalog.eleazar,Catalog.ithamar])
    (dead : List Talmud.Person)
    (fire : dead = [Catalog.nadab,Catalog.abihu]) :
    (families Catalog.levi).length = (sons Catalog.levi).length + 2 ∧ father Catalog.amram ∈ sons Catalog.levi ∧
  born Catalog.jochebed = Catalog.egypt ∧ Catalog.aaron ∈ children Catalog.amram Catalog.jochebed ∧
  (sons Catalog.aaron).filter (fun p => !dead.contains p) = [Catalog.eleazar,Catalog.ithamar] := by
  rw [levi,clans,caath,egypt,home,four,fire]
  decide

end Bible.MoabRoll

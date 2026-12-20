import Bible.Catalog

namespace Bible.GenesisEgypt

-- The souls of Jacob's house in Genesis 46, counted by mother as the text totals them.
def souls : List (String × Nat) := [("Lia", 33), ("Zelpha", 16), ("Rachel", 14), ("Bala", 7)]

-- Jacob's sons in the order of the blessing in Genesis 49.
def blessed : List String :=
  ["Ruben", "Simeon", "Levi", "Juda", "Zabulon", "Issachar", "Dan", "Gad", "Aser", "Nephtali", "Joseph", "Benjamin"]

/-! Gen.35.22 Gen.35.23 Gen.35.24 Gen.35.25 Gen.35.26 Gen.42.1 Gen.42.2 Gen.42.3 Gen.42.4 Gen.42.5 Gen.42.6 Gen.42.7 Gen.42.8 | israel reuben simeon levi judah issachar zebulun joseph benjamin dan-h1835h naphtali gad asher canaan egypt | How many brothers went down?
Israel sends his sons from Chanaan for food in Egypt. Joseph is already there, and Benjamin is kept at home. Removing these two from the twelve leaves ten travellers. -/
theorem tenWent (sons : Talmud.Person → List Talmud.Person)
    (family : sons Catalog.israel = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun,Catalog.joseph,Catalog.benjamin,Catalog.«dan-h1835h»,Catalog.naphtali,Catalog.gad,Catalog.asher])
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (order : route Catalog.israel = (Catalog.canaan,Catalog.egypt)) :
    let party := ((sons Catalog.israel).erase Catalog.joseph).erase Catalog.benjamin
    (route Catalog.israel).1 ≠ (route Catalog.israel).2 ∧ party.Nodup ∧ party.length = 10 ∧ Catalog.joseph ∉ party ∧ Catalog.benjamin ∉ party := by
  rw [family,order]
  decide

/-! Gen.42.9 Gen.42.10 Gen.42.11 Gen.42.12 Gen.42.13 Gen.42.14 Gen.42.15 Gen.42.16 Gen.42.17 Gen.42.18 Gen.42.19 Gen.42.20 | joseph pharaoh-h6547h canaan benjamin | What proof did Joseph demand?
Joseph swears by the life of Pharao to test the report from Chanaan. The first proposal sends one to fetch Benjamin. Three days later one is kept and the rest may return. Of ten men, eight more can leave under the second proposal. -/
theorem oneStays (invokes : Talmud.Person → Talmud.Person)
    (oath : invokes Catalog.joseph = Catalog.«pharaoh-h6547h»)
    (fetch : Catalog.Entry → Talmud.Person)
    (youngest : fetch Catalog.canaan = Catalog.benjamin)
    (first kept : Nat)
    (a : first = 1)
    (b : kept = 1) :
    invokes Catalog.joseph ≠ fetch Catalog.canaan ∧ 10 - kept = 9 ∧ (10 - kept) - first = 8 := by
  rw [oath,youngest,a,b]
  decide

/-! Gen.42.21 Gen.42.22 Gen.42.23 Gen.42.24 | joseph reuben | Why did the brothers think they suffered?
Ruben recalls his warning about the boy. Joseph understands the brothers even though he has used an interpreter. A conversation intended to exclude one listener can still reach him. -/
theorem deserved (understands believes : Talmud.Person → Talmud.Person → Prop)
    (hears : understands Catalog.joseph Catalog.reuben)
    (mistake : ¬ believes Catalog.reuben Catalog.joseph) :
    ¬ ∀ p q, understands p q → believes q p := by
  exact fun all => mistake (all _ _ hears)

/-! Gen.42.25 Gen.42.26 Gen.42.27 Gen.42.28 Gen.42.29 Gen.42.30 Gen.42.31 Gen.42.32 Gen.42.33 Gen.42.34 Gen.42.35 | joseph simeon israel canaan | What did they find in their sacks?
Joseph binds Simeon, provides grain and has each man’s money put back. The brothers return to Jacob in Chanaan. Finding one purse on the road is compatible with the discovery of all the purses at home. -/
theorem everySack (holds : Talmud.Person → Talmud.Person)
    (left : holds Catalog.joseph = Catalog.simeon)
    (home : Talmud.Person → Catalog.Entry)
    (here : home Catalog.israel = Catalog.canaan)
    (bags : List Nat)
    (first : Nat)
    (one : first ∈ bags)
    (money : Nat → Prop)
    (all : ∀ b ∈ bags, money b) :
    home Catalog.israel = Catalog.canaan ∧ holds Catalog.joseph ≠ Catalog.israel ∧ money first ∧ ¬ ∃ b ∈ bags, ¬ money b := by
  rw [here,left]
  exact ⟨rfl,by decide,all first one,fun ⟨b,h,n⟩ => n (all b h)⟩

/-! Gen.42.36 Gen.42.37 Gen.42.38 | israel joseph simeon reuben benjamin | What did Ruben offer?
Jacob names Joseph and Simeon before speaking of the danger to Benjamin. Ruben offers his two sons if Benjamin fails to return. The conditional offer gives no guarantee of his return. -/
theorem twoSons (missing : Talmud.Person → List Talmud.Person)
    (report : missing Catalog.israel = [Catalog.joseph,Catalog.simeon])
    (pledge : Talmud.Person → Talmud.Person → Nat)
    (offer : pledge Catalog.reuben Catalog.benjamin = 2) :
    Catalog.benjamin ∉ missing Catalog.israel ∧ (missing Catalog.israel).length = pledge Catalog.reuben Catalog.benjamin ∧ Catalog.reuben ∉ missing Catalog.israel := by
  rw [report,offer]
  decide

/-! Gen.43.1 Gen.43.2 Gen.43.3 Gen.43.4 Gen.43.5 Gen.43.6 Gen.43.7 Gen.43.8 Gen.43.9 Gen.44.32 | israel egypt benjamin judah | Who stood surety for Benjamin?
Juda offers himself to Israel as surety for the youngest brother when they must return to Egypt. Failure to bring Benjamin back makes Juda liable under his undertaking. -/
theorem surety (sends : Talmud.Person → Catalog.Entry)
    (destination : sends Catalog.israel = Catalog.egypt)
    (returns liable : Talmud.Person → Prop)
    (pledge : ¬ returns Catalog.benjamin → liable Catalog.judah) :
    sends Catalog.israel = Catalog.egypt ∧ (¬ liable Catalog.judah → returns Catalog.benjamin) := by
  exact ⟨destination,fun no => Classical.byContradiction (fun lost => no (pledge lost))⟩

/-! Gen.43.10 Gen.43.11 Gen.43.12 Gen.43.13 Gen.43.14 Gen.43.15 | israel benjamin joseph egypt | What did they carry back?
Israel sends Benjamin to Joseph in Egypt with the party. Take the two sums as the purchase price and the returned money. If both equal the former price, removing the returned amount leaves exactly one price. -/
theorem doubleMoney (send : Talmud.Person → Talmud.Person → Talmud.Person × Catalog.Entry)
    (way : send Catalog.israel Catalog.benjamin = (Catalog.joseph,Catalog.egypt))
    (price found carried : Nat)
    (cash : found = price)
    (pack : carried = price + found) :
    (send Catalog.israel Catalog.benjamin).1 ≠ Catalog.benjamin ∧ carried = 2 * price ∧ carried - found = price := by
  rw [way]
  exact ⟨by decide,by omega,by omega⟩

/-! Gen.43.16 Gen.43.17 Gen.43.18 Gen.43.19 Gen.43.20 Gen.43.21 Gen.43.22 Gen.43.23 Gen.43.24 Gen.43.25 | joseph benjamin simeon | Why were the brothers afraid at Joseph’s house?
The brothers fear an accusation over the money. The steward reassures them and brings out Simeon. Joseph’s invitation at the sight of Benjamin thus brings the absent brother back to the group. -/
theorem afraid (sees : Talmud.Person → Talmud.Person → Prop)
    (seen : sees Catalog.joseph Catalog.benjamin)
    (before after : List Talmud.Person)
    (absent : Catalog.simeon ∉ before)
    (arrival : after = List.cons Catalog.simeon before) :
    sees Catalog.joseph Catalog.benjamin ∧ Catalog.simeon ∈ after ∧ Catalog.simeon ∉ before ∧ after ≠ before ∧ after.length = before.length + 1 := by
  rw [arrival]
  exact ⟨seen,by simp,absent,fun eq => absurd (congrArg List.length eq) (by simp),rfl⟩

/-! Gen.43.26 Gen.43.27 Gen.43.28 Gen.43.29 Gen.43.30 Gen.43.31 Gen.43.32 Gen.43.33 Gen.43.34 | joseph hebrews egypt reuben benjamin | How were the brothers seated?
Three parties eat separately, Joseph, his Hebrew brothers and the Egyptians. The brothers sit by birth order, yet Benjamin receives the larger portion. Seat order alone cannot predict a smaller share for the youngest. -/
theorem byAge (table : List (Sum Talmud.Person Catalog.Entry))
    (groups : table = [.inl Catalog.joseph,.inr Catalog.hebrews,.inr Catalog.egypt])
    (seat portion : Talmud.Person → Nat)
    (order : seat Catalog.reuben < seat Catalog.benjamin)
    (gift : portion Catalog.reuben < portion Catalog.benjamin) :
    table.Nodup ∧ table.length = 3 ∧ ¬ (∀ p q, seat p < seat q → portion q ≤ portion p) := by
  rw [groups]
  exact ⟨by decide,rfl,fun h => Nat.not_le_of_gt gift (h _ _ order)⟩

/-! Gen.44.1 Gen.44.2 Gen.44.3 Gen.44.4 Gen.44.5 Gen.44.6 | joseph benjamin | Where was the cup put?
Joseph gives orders about both the returned money and the cup. All the sacks receive money, but only Benjamin’s is specified for the cup. The marked sack therefore has two features. -/
theorem youngest (marks : Talmud.Person → Talmud.Person)
    (target : marks Catalog.joseph = Catalog.benjamin)
    (bags : List Talmud.Person)
    (one : Catalog.benjamin ∈ bags)
    (money : Talmud.Person → Prop)
    (all : ∀ p ∈ bags, money p) :
    marks Catalog.joseph ∈ bags ∧ money (marks Catalog.joseph) := by
  rw [target]
  exact ⟨one,all _ one⟩

/-! Gen.44.7 Gen.44.8 Gen.44.9 Gen.44.10 Gen.44.11 Gen.44.12 Gen.44.13 | canaan benjamin | Where was the cup found?
The brothers cite the silver they brought back from Chanaan. The search goes from oldest to youngest. With the cup in the last sack and each man searched only once, no earlier sack is Benjamin’s. -/
theorem lastSearched (origin : Catalog.Entry)
    (land : origin = Catalog.canaan)
    (earlier : List Talmud.Person)
    (all : (earlier ++ [Catalog.benjamin]).Nodup) :
    origin = Catalog.canaan ∧ Catalog.benjamin ∉ earlier ∧ (earlier ++ [Catalog.benjamin]).getLast? = some Catalog.benjamin := by
  exact ⟨land,fun h => (List.nodup_append.mp all).2.2 _ h _ (by simp) rfl,by rw [List.getLast?_append]; rfl⟩

/-! Gen.44.12 Gen.44.14 Gen.44.15 Gen.44.16 Gen.44.17 Gen.44.18 Gen.44.19 Gen.44.20 Gen.44.21 Gen.44.22 Gen.44.23 | joseph pharaoh-h6547h benjamin judah | Who shall be a bondman?
Juda offers all the brothers as servants and addresses Joseph as next to Pharao. Joseph singles out only the man with the cup. Under that decision Juda is free and Benjamin is held. -/
theorem oneKept (rank : Talmud.Person → Nat)
    (next : rank Catalog.joseph = rank Catalog.«pharaoh-h6547h» + 1)
    (held : Talmud.Person → Prop)
    (rule : ∀ p, held p ↔ p = Catalog.benjamin) :
    rank Catalog.«pharaoh-h6547h» < rank Catalog.joseph ∧ held Catalog.benjamin ∧ ¬ held Catalog.judah := by
  exact ⟨by omega,(rule _).mpr rfl,fun h => (by decide : Catalog.judah ≠ Catalog.benjamin) ((rule _).mp h)⟩

/-! Gen.44.18 Gen.44.24 Gen.44.25 Gen.44.26 Gen.44.27 Gen.44.28 Gen.44.29 Gen.44.30 Gen.44.31 Gen.44.32 | joseph benjamin israel | What does Juda fear for his father?
Juda reports that Jacob already regards one son as lost and fears for the other. In Juda’s argument the sight of the party without Benjamin would bring the father down in sorrow. This is his prediction. -/
theorem secondLoss (lost returns grieves : Talmud.Person → Prop)
    (first : lost Catalog.joseph)
    (warning : lost Catalog.joseph → ¬ returns Catalog.benjamin → grieves Catalog.israel) :
    ¬ grieves Catalog.israel → returns Catalog.benjamin := by
  exact fun no => Classical.byContradiction (fun n => no (warning first n))

/-! Gen.44.32 Gen.44.33 Gen.44.34 | judah benjamin | What does Juda offer?
Juda proposes a substitution under his guarantee. If only one man remains and Juda takes that place, Benjamin is released. The offer alone does not say that Joseph accepted it. -/
theorem insteadOfTheBoy (stays : Talmud.Person → Prop)
    (unique : ∀ p q, stays p → stays q → p = q) :
    stays Catalog.judah → ¬ stays Catalog.benjamin := by
  exact fun j b => (by decide : Catalog.judah ≠ Catalog.benjamin) (unique _ _ j b)

/-! Gen.45.1 Gen.45.2 Gen.45.3 Gen.45.4 Gen.45.5 Gen.45.6 Gen.45.7 Gen.45.8 | joseph pharaoh-h6547h egypt | How long would the famine last?
Joseph discloses his identity to his brothers after two years of famine. He explains his place in Pharao’s house and the land of Egypt. Five years remain, and the two intervals recover the full seven. -/
theorem famineSeven (office : Talmud.Person → Talmud.Person × Catalog.Entry)
    (rule : office Catalog.joseph = (Catalog.«pharaoh-h6547h»,Catalog.egypt))
    (elapsed left : Nat)
    (a : elapsed = 2)
    (b : left = 5) :
    (office Catalog.joseph).1 ≠ Catalog.joseph ∧ elapsed + left = 7 ∧ elapsed < left := by
  rw [rule]
  exact ⟨by decide,by omega,by omega⟩

/-! Gen.45.9 Gen.45.10 Gen.45.11 Gen.45.12 Gen.45.13 | joseph israel goshen egypt benjamin | Where will Jacob dwell?
Joseph sends word to Jacob and calls Benjamin as a witness to his voice. The invitation specifies Gessen in Egypt. Joseph promises provision for the remaining five years. -/
theorem fiveRemaining (invite : Talmud.Person → Talmud.Person → Catalog.Entry)
    (call : invite Catalog.joseph Catalog.israel = Catalog.goshen)
    (region : Catalog.Entry → Catalog.Entry)
    (inEgypt : region Catalog.goshen = Catalog.egypt)
    (hears : Talmud.Person → Talmud.Person → Prop)
    (voice : hears Catalog.benjamin Catalog.joseph)
    (years : Nat)
    (forecast : 2 + years = 7) :
    region (invite Catalog.joseph Catalog.israel) = Catalog.egypt ∧ hears Catalog.benjamin Catalog.joseph ∧ years = 5 := by
  rw [call]
  exact ⟨inEgypt,voice,by omega⟩

/-! Gen.45.14 Gen.45.15 Gen.45.16 Gen.45.17 Gen.45.18 Gen.45.19 Gen.45.20 Gen.45.23 Gen.45.24 | joseph benjamin pharaoh-h6547h egypt canaan | What did Pharao send?
Joseph embraces Benjamin before the brothers carry Pharao’s invitation. They are to take wagons from Egypt to Chanaan and bring the family back. The point of departure of the return leg is the destination of the first. -/
theorem wagons (embraces : Talmud.Person → Talmud.Person → Prop)
    (one : embraces Catalog.joseph Catalog.benjamin)
    (order : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (trip : order Catalog.«pharaoh-h6547h» Catalog.joseph = [Catalog.egypt,Catalog.canaan,Catalog.egypt]) :
    let route := order Catalog.«pharaoh-h6547h» Catalog.joseph
    embraces Catalog.joseph Catalog.benjamin ∧ route.head? = route.getLast? ∧ route[1]? = some Catalog.canaan ∧ route.head? ≠ route[1]? := by
  rw [trip]
  exact ⟨one,rfl,rfl,by decide⟩

/-! Gen.45.21 Gen.45.22 | joseph pharaoh-h6547h benjamin israel | What did Benjamin receive?
Joseph supplies wagons at Pharao’s order for the sons of Israel. Count Benjamin’s five robes as his entire allotment and compare it to the ordinary two. He receives three more, along with three hundred pieces of silver. -/
theorem benjaminMore (actsFor : Talmud.Person → Talmud.Person)
    (order : actsFor Catalog.joseph = Catalog.«pharaoh-h6547h»)
    (gift : Talmud.Person → Talmud.Person → Nat × Nat)
    (special : gift Catalog.joseph Catalog.benjamin = (5,300))
    (ordinary : Nat)
    (usual : ordinary = 2) :
    actsFor Catalog.joseph ≠ Catalog.israel ∧ (gift Catalog.joseph Catalog.benjamin).1 - ordinary = 3 ∧ (gift Catalog.joseph Catalog.benjamin).2 = 300 := by
  rw [order,special,usual]
  decide

/-! Gen.45.25 Gen.45.26 Gen.45.27 Gen.45.28 | israel canaan joseph egypt | When did Jacob believe?
The brothers return to Jacob in Chanaan and say Joseph is alive and rules in Egypt. Jacob’s initial disbelief precedes the sight of the wagons. Compare the report and the change of mind in order. -/
theorem sawWagons (place : Talmud.Person → Catalog.Entry)
    (father : place Catalog.israel = Catalog.canaan)
    (son : place Catalog.joseph = Catalog.egypt)
    (report sight assent : Nat)
    (before : report < sight)
    (thenSeen : sight ≤ assent) :
    place Catalog.israel ≠ place Catalog.joseph ∧ report < assent ∧ report ≠ assent := by
  rw [father,son]
  exact ⟨by decide,by omega,by omega⟩

/-! Gen.46.1 Gen.46.2 Gen.46.3 Gen.46.4 Gen.46.5 Gen.46.6 Gen.46.7 | israel canaan beersheba egypt isaac joseph pharaoh-h6547h | Who went down?
On the way from Chanaan to Egypt, Israel sacrifices at Bersabee to the God of Isaac. The promise speaks of Joseph and his hand at the close of Jacob’s life. The wagons supplied by Pharao carry the whole family forward. -/
theorem allSeed (way : Talmud.Person → List Catalog.Entry)
    (order : way Catalog.israel = [Catalog.canaan,Catalog.beersheba,Catalog.egypt])
    (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.israel = Catalog.isaac)
    (b : father Catalog.joseph = Catalog.israel)
    (wagons : Talmud.Person → Talmud.Person)
    (source : wagons Catalog.israel = Catalog.«pharaoh-h6547h») :
    (way (father Catalog.joseph))[1]? = some Catalog.beersheba ∧ (way Catalog.israel).getLast? = some Catalog.egypt ∧ father Catalog.israel ≠ wagons Catalog.israel ∧ souls.length = 4 := by
  rw [b,order,a,source]
  decide

/-! Gen.46.8 Gen.46.9 Gen.46.10 Gen.46.11 Gen.46.12 Gen.46.13 Gen.46.14 Gen.46.15 | leah reuben simeon levi judah issachar zebulun dinah hanoch pallu hezron-h2696g carmi jemuel jamin ohad jachin zerah-h2226l shaul-h7586h gershon kohath merari er onan shelah-h7956 perez zerah hezron hamul tola puah jashub shimron sered elon-h0356h jahleel israel | How many souls from Lia?
Six sons and Dina are followed through the branches of Lia. The list names Her and Onan, who had died in Chanaan. Removing those two leaves 32 named descendants. One way to recover the reported 33 counts Jacob himself under this first heading. The calculation distinguishes that choice from the subtotal of descendants. -/
theorem liaThirtyThree (branch : Talmud.Person → List Talmud.Person)
    (one : branch Catalog.leah = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.issachar,Catalog.zebulun,Catalog.dinah])
    (a : branch Catalog.reuben = [Catalog.hanoch,Catalog.pallu,Catalog.«hezron-h2696g»,Catalog.carmi])
    (b : branch Catalog.simeon = [Catalog.jemuel,Catalog.jamin,Catalog.ohad,Catalog.jachin,Catalog.«zerah-h2226l»,Catalog.«shaul-h7586h»])
    (c : branch Catalog.levi = [Catalog.gershon,Catalog.kohath,Catalog.merari])
    (d : branch Catalog.judah = [Catalog.er,Catalog.onan,Catalog.«shelah-h7956»,Catalog.perez,Catalog.zerah])
    (e : branch Catalog.perez = [Catalog.hezron,Catalog.hamul])
    (f : branch Catalog.issachar = [Catalog.tola,Catalog.puah,Catalog.jashub,Catalog.shimron])
    (g : branch Catalog.zebulun = [Catalog.sered,Catalog.«elon-h0356h»,Catalog.jahleel]) :
    let named := branch Catalog.leah ++ branch Catalog.reuben ++ branch Catalog.simeon ++ branch Catalog.levi ++ branch Catalog.judah ++ branch Catalog.perez ++ branch Catalog.issachar ++ branch Catalog.zebulun
    let living := (named.erase Catalog.er).erase Catalog.onan
    named.length = 34 ∧ living.length = 32 ∧ Catalog.israel ∉ living ∧ (List.cons Catalog.israel living).length = 33 ∧ souls.head? = some ("Lia",33) := by
  rw [one,a,b,c,d,e,f,g]
  decide

/-! Gen.46.16 Gen.46.17 Gen.46.18 Gen.46.19 Gen.46.20 Gen.46.21 Gen.46.22 Gen.46.23 Gen.46.24 Gen.46.25 | zilpah gad ziphion haggi shuni ezbon eri arod areli asher imnah-h3232g ishvah ishvi beriah serah heber malchiel rachel joseph benjamin manasseh ephraim bela becher ashbel gera-h1617g naaman-h5283g ahiram rosh muppim huppim ard bilhah dan-h1835h hushim naphtali jahzeel guni jezer shillem | How many from the others?
Count the remaining three branches separately. Zelpha’s sixteen include Sara, the sister of Aser’s sons. Rachel’s fourteen include Joseph’s two sons already born in Egypt. Bala’s branch adds seven. -/
theorem othersThirtySeven (branch : Talmud.Person → List Talmud.Person)
    (a : branch Catalog.zilpah = [Catalog.gad,Catalog.ziphion,Catalog.haggi,Catalog.shuni,Catalog.ezbon,Catalog.eri,Catalog.arod,Catalog.areli,Catalog.asher,Catalog.«imnah-h3232g»,Catalog.ishvah,Catalog.ishvi,Catalog.beriah,Catalog.serah,Catalog.heber,Catalog.malchiel])
    (b : branch Catalog.rachel = [Catalog.joseph,Catalog.benjamin,Catalog.manasseh,Catalog.ephraim,Catalog.bela,Catalog.becher,Catalog.ashbel,Catalog.«gera-h1617g»,Catalog.«naaman-h5283g»,Catalog.ahiram,Catalog.rosh,Catalog.muppim,Catalog.huppim,Catalog.ard])
    (c : branch Catalog.bilhah = [Catalog.«dan-h1835h»,Catalog.hushim,Catalog.naphtali,Catalog.jahzeel,Catalog.guni,Catalog.jezer,Catalog.shillem]) :
    let groups := [branch Catalog.zilpah,branch Catalog.rachel,branch Catalog.bilhah]
    groups.map List.length = [16,14,7] ∧ groups.flatten.length = 37 ∧ Catalog.serah ∈ branch Catalog.zilpah ∧ Catalog.ephraim ∈ branch Catalog.rachel ∧ Catalog.hushim ∈ branch Catalog.bilhah := by
  rw [a,b,c]
  decide

/-! Gen.46.19 Gen.46.20 Gen.46.26 Gen.46.27 | joseph egypt manasseh ephraim israel | How many came with Jacob?
Take the four branch totals as seventy. To count travelling descendants, leave out Jacob himself, Joseph already in Egypt, and Manasses and Ephraim born there. The passage separately excludes the sons’ wives. Those exclusions do not require subtracting any wives from the four branches. -/
theorem sixtySix (there : Talmud.Person → Catalog.Entry)
    (father : there Catalog.joseph = Catalog.egypt)
    (a : there Catalog.manasseh = Catalog.egypt)
    (b : there Catalog.ephraim = Catalog.egypt) :
    let removed := [Catalog.israel,Catalog.joseph,Catalog.manasseh,Catalog.ephraim]
    removed.Nodup ∧ removed.tail.map there = [Catalog.egypt,Catalog.egypt,Catalog.egypt] ∧ (souls.map Prod.snd).sum = 70 ∧
    (souls.map Prod.snd).sum - removed.length = 66 ∧ 70 - 4 = 66 := by
  simp only [List.tail_cons,List.map,father,a,b]
  decide

/-! Gen.46.28 Gen.46.29 Gen.46.30 Gen.46.31 Gen.46.32 Gen.46.33 Gen.46.34 | judah joseph goshen egypt pharaoh-h6547h israel canaan | Why ask for Gessen?
Juda goes ahead to Joseph in Gessen. The family from Chanaan tends flocks. Joseph advises them how to describe that occupation to Pharao in order to settle in Gessen. Check that the proposed settlement lies in the country of arrival. -/
theorem apart (precedes : Talmud.Person → Talmud.Person → Catalog.Entry)
    (first : precedes Catalog.judah Catalog.joseph = Catalog.goshen)
    (region : Catalog.Entry → Catalog.Entry)
    (inEgypt : region Catalog.goshen = Catalog.egypt)
    (petition : Talmud.Person → Talmud.Person → Catalog.Entry)
    (request : petition Catalog.joseph Catalog.«pharaoh-h6547h» = Catalog.goshen)
    (leaves : Talmud.Person → Catalog.Entry)
    (start : leaves Catalog.israel = Catalog.canaan) :
    precedes Catalog.judah Catalog.joseph = petition Catalog.joseph Catalog.«pharaoh-h6547h» ∧ region (petition Catalog.joseph Catalog.«pharaoh-h6547h») ≠ leaves Catalog.israel := by
  rw [first,request,inEgypt,start]
  decide

/-! Gen.47.1 Gen.47.2 Gen.47.3 Gen.47.4 Gen.47.5 Gen.47.6 | joseph pharaoh-h6547h goshen egypt canaan | How many brothers did Joseph present?
Joseph presents five of his brothers to Pharao. Compare that delegation with the eleven brothers including Benjamin. The request for Gessen concerns a larger party that has come from Chanaan to Egypt. -/
theorem fivePresented (audience : Talmud.Person → Talmud.Person → List Talmud.Person)
    (size : (audience Catalog.joseph Catalog.«pharaoh-h6547h»).length = 5)
    (region : Catalog.Entry → Catalog.Entry)
    (here : region Catalog.goshen = Catalog.egypt) :
    region Catalog.goshen ≠ Catalog.canaan ∧ (audience Catalog.joseph Catalog.«pharaoh-h6547h»).length < 11 ∧ 11 - (audience Catalog.joseph Catalog.«pharaoh-h6547h»).length = 6 := by
  rw [here,size]
  decide

/-! Gen.25.7 Gen.35.28 Gen.47.7 Gen.47.8 Gen.47.9 Gen.47.10 | joseph pharaoh-h6547h israel abraham isaac | How old was Jacob before Pharao?
Joseph presents his father before Pharao. Jacob calls the 130 years of his pilgrimage few compared with his fathers’ days. Compare his age at the audience with the lifetimes already given for Abraham and Isaac. -/
theorem fewDays (presents : Talmud.Person → Talmud.Person → Talmud.Person)
    (audience : presents Catalog.joseph Catalog.«pharaoh-h6547h» = Catalog.israel)
    (age : Talmud.Person → Nat)
    (now : age Catalog.israel = 130)
    (a : age Catalog.abraham = 175)
    (b : age Catalog.isaac = 180) :
    age Catalog.abraham - age (presents Catalog.joseph Catalog.«pharaoh-h6547h») = 45 ∧ age Catalog.isaac - age Catalog.israel = 50 := by
  rw [audience,now,a,b]
  decide

/-! Gen.47.11 Gen.47.12 Gen.47.13 Gen.47.14 Gen.47.15 Gen.47.16 Gen.47.17 Gen.47.18 Gen.47.19 Gen.47.20 Gen.47.21 | joseph rameses egypt pharaoh-h6547h canaan | What did Egypt give for food?
Pharao places Joseph’s family at Ramesses. Egypt and Chanaan suffer famine. The account describes money, then livestock, then land given for food. It distinguishes the family settlement from the later transfer of land to Pharao. -/
theorem threePayments (gives : Talmud.Person → Catalog.Entry)
    (home : gives Catalog.joseph = Catalog.rameses)
    (region : Catalog.Entry → Catalog.Entry)
    (country : region Catalog.rameses = Catalog.egypt)
    (payments : Talmud.Person → Talmud.Person → List String)
    (sequence : payments Catalog.joseph Catalog.«pharaoh-h6547h» = ["money","cattle","land"]) :
    region (gives Catalog.joseph) ∈ [Catalog.egypt,Catalog.canaan] ∧ (payments Catalog.joseph Catalog.«pharaoh-h6547h»).length = 3 ∧ (payments Catalog.joseph Catalog.«pharaoh-h6547h»).getLast? = some "land" := by
  rw [home,country,sequence]
  decide

/-! Gen.47.22 Gen.47.23 Gen.47.24 Gen.47.25 Gen.47.26 | joseph egypt pharaoh-h6547h | What share went to Pharao?
Joseph’s rule for the land in Egypt assigns one share of five to Pharao and leaves four for food and seed. For a harvest in five equal shares, the two allocations exhaust it. The priests’ land stands outside the sale. -/
theorem aFifth (levy : Talmud.Person → Catalog.Entry → Talmud.Person → Nat)
    (share harvest : Nat)
    (crop : harvest = 5 * share)
    (king : levy Catalog.joseph Catalog.egypt Catalog.«pharaoh-h6547h» = share) :
    harvest - levy Catalog.joseph Catalog.egypt Catalog.«pharaoh-h6547h» = 4 * share ∧ 5 * levy Catalog.joseph Catalog.egypt Catalog.«pharaoh-h6547h» = harvest := by
  omega

/-! Gen.47.9 Gen.47.27 Gen.47.28 Gen.47.29 Gen.47.30 Gen.47.31 | israel goshen egypt joseph | How long did Jacob live in Egypt?
After the family settles at Gessen, Israel lives seventeen more years in Egypt. The age of 130 given to Pharao brings his lifetime to 147. The promise he requires from Joseph concerns burial away from Egypt. -/
theorem seventeen (place : Talmud.Person → Catalog.Entry)
    (live : place Catalog.israel = Catalog.goshen)
    (region : Catalog.Entry → Catalog.Entry)
    (country : region Catalog.goshen = Catalog.egypt)
    (promisedPlace : Talmud.Person → Catalog.Entry)
    (pledge : promisedPlace Catalog.joseph ≠ Catalog.egypt)
    (arrival years : Nat)
    (a : arrival = 130)
    (b : years = 17) :
    region (place Catalog.israel) ≠ promisedPlace Catalog.joseph ∧ arrival + years = 147 := by
  rw [live,country]
  exact ⟨Ne.symm pledge,by omega⟩

/-! Gen.48.1 Gen.48.2 Gen.48.3 Gen.48.5 Gen.48.6 Gen.48.7 | joseph manasseh ephraim israel bethel canaan reuben simeon egypt | Whose are Ephraim and Manasses?
Joseph brings his two sons to Israel. Israel gives the two born in Egypt the standing of Ruben and Simeon. His recollection of Bethel in Chanaan concerns the promise of descendants. The comparison of standing preserves four distinct names. -/
theorem asRubenSimeon (sons : Talmud.Person → List Talmud.Person)
    (birth : sons Catalog.joseph = [Catalog.manasseh,Catalog.ephraim])
    (reckons : Talmud.Person → List Talmud.Person)
    (claim : reckons Catalog.israel = [Catalog.ephraim,Catalog.manasseh])
    (region : Catalog.Entry → Catalog.Entry)
    (promise : region Catalog.bethel = Catalog.canaan) :
    reckons Catalog.israel = (sons Catalog.joseph).reverse ∧ (reckons Catalog.israel).length = [Catalog.reuben,Catalog.simeon].length ∧
    (reckons Catalog.israel ++ [Catalog.reuben,Catalog.simeon]).Nodup ∧ region Catalog.bethel ≠ Catalog.egypt := by
  rw [birth,claim,promise]
  decide

/-! Gen.48.8 Gen.48.9 Gen.48.11 Gen.48.12 Gen.48.13 Gen.48.14 Gen.48.15 Gen.48.16 Gen.48.17 | joseph manasseh ephraim israel abraham isaac | How did Jacob lay his hands?
Joseph arranges his sons facing Jacob so that the elder is near Jacob’s right hand. Jacob crosses his hands and puts his right on Ephraim. The blessing names Abraham and Isaac. Compare the two orders from Jacob’s viewpoint. -/
theorem crossed (near : Talmud.Person → Talmud.Person × Talmud.Person)
    (placed : near Catalog.joseph = (Catalog.manasseh,Catalog.ephraim))
    (hands : Talmud.Person → Talmud.Person × Talmud.Person)
    (act : hands Catalog.israel = (Catalog.ephraim,Catalog.manasseh))
    (remember : Talmud.Person → List Talmud.Person)
    (prayer : remember Catalog.israel = [Catalog.abraham,Catalog.isaac]) :
    hands Catalog.israel = (near Catalog.joseph).swap ∧ (hands Catalog.israel).1 ≠ (near Catalog.joseph).1 ∧ (hands Catalog.israel).1 ∉ remember Catalog.israel := by
  rw [placed,act,prayer]
  decide

/-! Gen.48.18 Gen.48.20 Gen.48.21 Gen.48.22 | israel ephraim manasseh amorites joseph | Who was set first?
Joseph objects to the right hand on the younger son. Jacob maintains the order of blessing. The additional portion taken from the Amorrhite is addressed to Joseph. Distinguish the father from the two names in that order. -/
theorem ephraimFirst (blesses : Talmud.Person → List Talmud.Person)
    (words : blesses Catalog.israel = [Catalog.ephraim,Catalog.manasseh])
    (gift : Catalog.Entry → Talmud.Person)
    (extra : gift Catalog.amorites = Catalog.joseph) :
    (blesses Catalog.israel).head? = some Catalog.ephraim ∧ (blesses Catalog.israel).getLast? = some Catalog.manasseh ∧ gift Catalog.amorites ∉ blesses Catalog.israel := by
  rw [words,extra]
  decide

/-! Gen.49.1 Gen.49.2 Gen.49.3 Gen.49.4 Gen.49.13 Gen.49.17 Gen.49.22 Gen.49.28 | israel reuben simeon levi judah zebulun issachar dan-h1835h gad asher naphtali joseph benjamin | How many sons are blessed?
Jacob calls his sons and speaks to the tribes one after another. The list begins with Ruben and ends with Benjamin. Counting Joseph as one entry and keeping Levi yields twelve distinct names. -/
theorem twelveBlessed (order : Talmud.Person → List Talmud.Person)
    (roll : order Catalog.israel = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah,Catalog.zebulun,Catalog.issachar,Catalog.«dan-h1835h»,Catalog.gad,Catalog.asher,Catalog.naphtali,Catalog.joseph,Catalog.benjamin]) :
    (order Catalog.israel).Nodup ∧ (order Catalog.israel).length = blessed.length ∧ blessed.length = 12 ∧ (order Catalog.israel).head? = some Catalog.reuben ∧ (order Catalog.israel).getLast? = some Catalog.benjamin := by
  rw [roll]
  decide

/-! Gen.49.5 Gen.49.6 Gen.49.7 | israel simeon levi | What is said of Simeon and Levi?
Simeon and Levi are addressed together. The speech places their division within Jacob and scattering within Israel. The naming at the ford lets those two expressions refer to the same person. -/
theorem simeonLevi (bearer : String → Talmud.Person)
    (a : bearer "Jacob" = Catalog.israel)
    (b : bearer "Israel" = Catalog.israel)
    (pair : Talmud.Person → List Talmud.Person)
    (order : pair Catalog.israel = [Catalog.simeon,Catalog.levi]) :
    pair (bearer "Jacob") = pair (bearer "Israel") ∧ (pair Catalog.israel).Nodup ∧ (pair Catalog.israel).length = ((blessed.take 3).drop 1).length := by
  rw [a,b,order]
  decide

/-! Gen.49.3 Gen.49.4 Gen.49.5 Gen.49.6 Gen.49.7 Gen.49.8 Gen.49.9 Gen.49.10 Gen.49.11 Gen.49.12 | reuben simeon levi judah shiloh-h7886 | Who shall praise Juda?
Juda follows Ruben, Simeon and Levi. The index preserves the Hebrew term Shiloh in the verse about the sceptre. Douay renders it with a description of the one to be sent. No identification with a specific later figure is required for the order of blessing. -/
theorem judaFourth (first : List Talmud.Person)
    (sequence : first = [Catalog.reuben,Catalog.simeon,Catalog.levi,Catalog.judah])
    (under : Talmud.Person → Talmud.Person)
    (term : under Catalog.«shiloh-h7886» = Catalog.judah) :
    first[3]? = some (under Catalog.«shiloh-h7886») ∧ Catalog.judah ∉ first.take 3 ∧ blessed.idxOf "Juda" = 3 := by
  rw [term,sequence]
  decide

/-! Gen.49.13 Gen.49.14 Gen.49.15 Gen.49.16 Gen.49.17 | israel zebulun issachar dan-h1835h sidon | Which sons follow Zabulon?
After the blessing of Zabulon on the sea road to Sidon come Issachar and Dan. Trace the neighbor of the ship passage in the order of the blessings. Dan is numbered among the tribes of Israel. -/
theorem afterZabulon (names : Talmud.Person → List Talmud.Person)
    (portion : names Catalog.israel = [Catalog.zebulun,Catalog.issachar,Catalog.«dan-h1835h»])
    (coast : Talmud.Person → Catalog.Entry)
    (ships : coast Catalog.zebulun = Catalog.sidon) :
    (names Catalog.israel).head?.map coast = some Catalog.sidon ∧ (names Catalog.israel).tail = [Catalog.issachar,Catalog.«dan-h1835h»] ∧ (blessed.drop 5).take 2 = ["Issachar","Dan"] := by
  rw [portion]
  exact ⟨congrArg some ships,rfl,by decide⟩

/-! Gen.35.25 Gen.35.26 Gen.49.16 Gen.49.17 Gen.49.18 Gen.49.19 Gen.49.20 Gen.49.21 | dan-h1835h bilhah gad zilpah asher naphtali | Which handmaids’ sons come after Dan?
After Dan come Gad, Aser and Nephtali. The first two are sons of Zelpha. The third has the same mother as Dan. The blessing thus returns to Bala’s line after an intervening pair. -/
theorem handmaidsSons (mother : Talmud.Person → Talmud.Person)
    (a : mother Catalog.«dan-h1835h» = Catalog.bilhah)
    (b : mother Catalog.gad = Catalog.zilpah)
    (c : mother Catalog.asher = Catalog.zilpah)
    (d : mother Catalog.naphtali = Catalog.bilhah) :
    mother Catalog.«dan-h1835h» = mother Catalog.naphtali ∧ mother Catalog.gad = mother Catalog.asher ∧ mother Catalog.asher ≠ mother Catalog.naphtali ∧ (blessed.drop 7).take 3 = ["Gad","Aser","Nephtali"] := by
  rw [a,b,c,d]
  decide

/-! Gen.35.24 Gen.49.22 Gen.49.23 Gen.49.24 Gen.49.25 Gen.49.26 Gen.49.27 | israel joseph benjamin rachel | Who are blessed last?
Israel ends with Joseph and Benjamin. Both are Rachel’s sons. The register of the household and the final pair in the blessings thus agree in order. -/
theorem lastTwo (ending : Talmud.Person → List Talmud.Person)
    (last : ending Catalog.israel = [Catalog.joseph,Catalog.benjamin])
    (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.rachel = [Catalog.joseph,Catalog.benjamin]) :
    ending Catalog.israel = sons Catalog.rachel ∧ (ending Catalog.israel).Nodup ∧ blessed.drop 10 = ["Joseph","Benjamin"] := by
  rw [last,line]
  decide

/-! Gen.49.28 Gen.49.29 Gen.49.30 Gen.49.31 Gen.49.32 Gen.50.12 Gen.50.13 | abraham sarah isaac rebekah leah ephron machpelah heth mamre canaan israel | Who lies in the double cave?
Jacob names five people already buried in the double cave. His burial adds a sixth. Follow the purchase from Ephron the Hethite and the description opposite Mambre in Chanaan to locate the grave. -/
theorem doubleCave (already : List Talmud.Person)
    (dead : already = [Catalog.abraham,Catalog.sarah,Catalog.isaac,Catalog.rebekah,Catalog.leah])
    (bought : Talmud.Person → Talmud.Person → Catalog.Entry)
    (purchase : bought Catalog.abraham Catalog.ephron = Catalog.machpelah)
    (house : Talmud.Person → Talmud.Person)
    (kin : house Catalog.ephron = Catalog.heth)
    (location : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (place : location Catalog.machpelah = (Catalog.mamre,Catalog.canaan)) :
    location (bought Catalog.abraham Catalog.ephron) = (Catalog.mamre,Catalog.canaan) ∧ house Catalog.ephron = Catalog.heth ∧ Catalog.israel ∉ already ∧
    (already ++ [Catalog.israel]).Nodup ∧ (already ++ [Catalog.israel]).length = 6 := by
  rw [purchase,dead]
  exact ⟨place,kin,by decide,by decide,rfl⟩

/-! Gen.50.1 Gen.50.2 Gen.50.3 Gen.50.4 Gen.50.5 Gen.50.6 Gen.50.7 | egypt israel pharaoh-h6547h joseph canaan | How long was Jacob mourned?
Joseph orders the embalming of Israel. The account gives forty days for embalming and seventy for mourning in Egypt. The difference is thirty days. Adding them as consecutive periods would require a separate premise. Joseph asks to leave for Chanaan after the mourning. -/
theorem mourning (days : Catalog.Entry → Nat)
    (length : days Catalog.egypt = 70)
    (embalm : Talmud.Person → Nat)
    (time : embalm Catalog.israel = 40)
    (grants : Talmud.Person → Talmud.Person → Catalog.Entry)
    (leave : grants Catalog.«pharaoh-h6547h» Catalog.joseph = Catalog.canaan) :
    days Catalog.egypt - embalm Catalog.israel = 30 ∧ embalm Catalog.israel < days Catalog.egypt ∧ grants Catalog.«pharaoh-h6547h» Catalog.joseph ≠ Catalog.egypt := by
  rw [length,time,leave]
  decide

/-! Gen.50.3 Gen.50.7 Gen.50.8 Gen.50.9 Gen.50.10 Gen.50.11 Gen.50.12 Gen.50.13 Gen.50.14 | joseph egypt atad canaan jordan goshen | How long was the mourning at Atad?
Joseph leaves the children and herds in Gessen. The procession mourns at Atad beyond the Jordan, then buries Jacob in Chanaan and returns to Egypt. The seven days at the threshing floor are additional to the mourning in Egypt. Travel time remains unspecified. -/
theorem sevenDays (route : Talmud.Person → List Catalog.Entry)
    (way : route Catalog.joseph = [Catalog.egypt,Catalog.atad,Catalog.canaan,Catalog.egypt])
    (beyond : Catalog.Entry → Catalog.Entry)
    (river : beyond Catalog.atad = Catalog.jordan)
    (childrenLeftBy : Talmud.Person → Catalog.Entry)
    (children : childrenLeftBy Catalog.joseph = Catalog.goshen)
    (days : Catalog.Entry → Nat)
    (a : days Catalog.egypt = 70)
    (b : days Catalog.atad = 7) :
    ((route Catalog.joseph)[1]?).map beyond = some Catalog.jordan ∧ childrenLeftBy Catalog.joseph ≠ Catalog.atad ∧
    (route Catalog.joseph).head? = (route Catalog.joseph).getLast? ∧ days Catalog.egypt + days Catalog.atad = 77 := by
  rw [way,children,a,b]
  exact ⟨congrArg some river,by decide,rfl,rfl⟩

/-! Gen.50.15 Gen.50.16 Gen.50.17 Gen.50.18 Gen.50.19 Gen.50.20 Gen.50.21 | joseph | Did Joseph take revenge?
Joseph contrasts the brothers’ intention with the preservation of many lives. In this account a good outcome is compatible with an intention to harm him. That case invalidates an inference from the outcome back to a good intention. -/
theorem turnedToGood (harm good : Talmud.Person → Prop)
    (intent : harm Catalog.joseph)
    (result : good Catalog.joseph) :
    ¬ ∀ p, good p → ¬ harm p := by
  exact fun h => h _ result intent

/-! Gen.41.46 Gen.50.22 Gen.50.23 Gen.50.25 | joseph machir manasseh ephraim abraham isaac israel egypt | How long did Joseph live?
Joseph lives to 110 in Egypt and sees the descendants of Ephraim and the children of Machir son of Manasses. He recalls the oath to Abraham, Isaac and Jacob. A coffin in Egypt is consistent with a later removal of his bones. Eighty years separate the two given ages. -/
theorem josephTotal (age : Talmud.Person → Nat)
    (endAge : age Catalog.joseph = 110)
    (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.machir = Catalog.manasseh)
    (two : father Catalog.manasseh = Catalog.joseph)
    (three : father Catalog.ephraim = Catalog.joseph)
    (promise : List Talmud.Person)
    (list : promise = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (coffin : Talmud.Person → Catalog.Entry)
    (home : coffin Catalog.joseph = Catalog.egypt) :
    age Catalog.joseph - 30 = 80 ∧ father (father Catalog.machir) = father Catalog.ephraim ∧ Catalog.joseph ∉ promise ∧ coffin Catalog.joseph = Catalog.egypt := by
  rw [endAge,one,two,three,list,home]
  decide

end Bible.GenesisEgypt

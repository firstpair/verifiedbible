namespace Bible.Chronicles

/-! 1Ch.2.22 1Ch.2.23 |  | May the two city counts be added?
Jair has twenty-three cities. The next notice names sixty and mentions Jair’s towns. If the smaller group is included in the larger, only thirty-seven lie outside it. Eighty-three distinct cities would require no overlap. -/
theorem cities (shared : Nat) (bound : shared ≤ 23) : (23 + 60 - shared = 83 ↔ shared = 0) ∧ (shared = 23 → 60 - shared = 37) := by omega

/-! 1Ch.3.4 | david jerusalem | What does the half year at Hebron contribute?
Convert the two reigns to months on a twelve-month convention. Seven years and six months followed by thirty-three years give forty years and six months. This calculation uses the durations as printed. -/
theorem reign (hebron city : Nat) (a : hebron = 7*12+6) (b : city = 33*12) : hebron + city = 40*12+6 := by omega

/-! 1Ch.4.42 |  | Does the list of captains raise the count above five hundred?
Four leaders are named. If they are already included, the party remains five hundred. Counting them separately raises it by four. The arithmetic leaves the membership question open. -/
theorem captains (included : Nat) (limit : included ≤ 4) : (500+4-included = 500 ↔ included = 4) ∧ 500 ≤ 500+4-included := by omega

/-! 1Ch.7.2 1Ch.7.4 | david | How large could the combined family register be?
The notices give 22,600 and 36,000. Without a rule about overlapping family lists, their union is bounded by the larger count and the sum. The upper bound requires distinct membership. -/
theorem families (overlap : Nat) (h : overlap ≤ 22600) : 36000 ≤ 22600+36000-overlap ∧ (22600+36000-overlap = 58600 ↔ overlap = 0) := by omega

/-! 1Ch.8.40 |  | Does the reported total give a separate count for each generation?
Read the 150 as a joint count of sons and grandsons. Equal numbers would force seventy-five in each generation. The text supplies no such equality. -/
theorem generations (sons grandsons : Nat) (count : sons + grandsons = 150) : sons = grandsons ↔ sons = 75 := by omega

/-! 1Ch.9.6 1Ch.9.9 | jerusalem | How much larger is the second group in the register?
Compare the two local totals of 690 and 956. Their difference is independent of whether the names of individual heads have been included consistently, though its interpretation depends on that convention. -/
theorem residents (first second : Nat) (a : first = 690) (b : second = 956) : second = first + 266 := by omega

/-! 1Ch.10.13 1Ch.10.14 | david | Does the transfer to David leave Saul’s rule unchanged?
Read transfer as a change of ruler. The two descriptions of the same office then require different occasions. -/
theorem succession {King : Type} (rules : Nat → King) (a b : Nat) (saul david : King) (different : saul ≠ david) (before : rules a = saul) (after : rules b = david) : a ≠ b := fun h => different (before.symm.trans ((congrArg rules h).trans after))

/-! 1Ch.15.5 1Ch.15.6 1Ch.15.7 1Ch.15.8 1Ch.15.9 1Ch.15.10 | david | How many brethren accompany the six chiefs for the ark?
Sum the six numbers attached to the brethren. They give 862. If all six named chiefs stand outside those counts, the party numbers 868. This ark is the covenant chest. -/
theorem ark (brethren : Nat) (list : brethren = 120+220+130+200+80+112) : brethren = 862 ∧ brethren+6 = 868 := by omega

/-! 1Ch.17.11 1Ch.17.12 1Ch.22.9 1Ch.22.10 1Ch.28.6 | david solomon | How do the three accounts identify the builder?
The first promise speaks of a son who will build. David later names Solomon and repeats the choice to the assembly. Under a unique appointment the promised builder and Solomon must coincide. -/
theorem builder {Person : Type} (chosen : Person → Prop) (son solomon : Person) (only : ∀ a b, chosen a → chosen b → a = b) (promise : chosen son) (named : chosen solomon) : son = solomon := only son solomon promise named

/-! 1Ch.20.6 |  | How does the reported total test the count on each hand and foot?
There are four extremities in the account. If each has the same number of digits, twenty-four in all determines that number uniquely. -/
theorem digits (each : Nat) : 4*each = 24 ↔ each = 6 := by omega

/-! 1Ch.23.3 1Ch.23.4 1Ch.23.5 | david | Does the division of Levites account for the census?
The first two assignments use 24,000 and 6,000. Porters number 4,000 and the singers are said to be as many. Assuming disjoint assignments, exactly 4,000 singers close the register. -/
theorem levites (singers : Nat) : 24000+6000+4000+singers = 38000 ↔ singers = 4000 := by omega

/-! 1Ch.24.4 1Ch.24.18 |  | How do the two family totals explain the final lot?
Sixteen principal men from one line and eight from the other give twenty-four. The first contributes twice the second under the one-lot-per-head reading. -/
theorem courses (a b : Nat) (first : a = 16) (second : b = 8) : a+b = 24 ∧ a = 2*b := by omega

/-! 1Ch.25.7 1Ch.25.9 1Ch.25.10 1Ch.25.31 |  | What size must the first musical group be?
The register gives 288 teachers and twenty-four lots. Count twelve for each of the other twenty-three lots. The total then supplies the number needed for the first. -/
theorem singers (first : Nat) : first + 23*12 = 288 ↔ first = 12 := by omega

/-! 1Ch.27.1 1Ch.27.2 1Ch.27.15 | david | How many monthly places are assigned over a year?
Twelve monthly courses of 24,000 give 288,000 places. A count of distinct people equals that figure only if nobody occupies a second place. Repeats count appearances beyond each person’s first. -/
theorem months (people repeats : Nat) (places : people + repeats = 12*24000) : people = 288000 ↔ repeats = 0 := by omega

/-! 2Ch.3.3 | solomon | How does the temple footprint compare with a square of its width?
Sixty by twenty cubits under the first measure gives a rectangle equal to three twenty-by-twenty squares. This treats the foundation as a rectangle and ignores any additional structures. -/
theorem floor (length : Nat) (l : length = 60) : length*20 = 3*(20*20) := by omega

/-! 2Ch.5.12 |  | Does the count of priests include everyone making music?
The 120 priests are mentioned alongside Levite singers. Count the singers separately. If at least one singer is outside the priestly group the combined number is greater than 120. -/
theorem trumpets (others : Nat) : 120 < 120+others ↔ 0 < others := by omega

/-! 2Ch.10.4 2Ch.10.14 |  | Can the announced increase satisfy the request for relief?
The petition seeks a lighter burden and the answer promises a heavier one. On a common scale no new burden can satisfy both descriptions. -/
theorem burden (old newLoad : Nat) (increase : old < newLoad) : ¬ newLoad < old := by omega

/-! 2Ch.11.17 2Ch.12.1 2Ch.12.2 | jerusalem | How does the fifth year relate to the first three years?
Counting from the beginning of the reign, the third and fifth year labels differ by two. Only the fourth lies strictly between. This does not date the change of conduct to a particular day. -/
theorem fifth (year : Nat) : (3 < year ∧ year < 5) ↔ year = 4 := by omega

/-! 2Ch.13.5 2Ch.21.7 | david | Why can the house survive a ruler’s misconduct?
The appeal to an enduring covenant concerns David’s line. If the promise preserves the line even in this reign, misconduct in the reign cannot by itself entail the end of the dynasty. -/
theorem house (promise misconduct survives : Prop) (pledge : promise) (effect : promise → survives) (fault : misconduct) : ¬ (misconduct → ¬ survives) := fun rule => rule fault (effect pledge)

/-! 2Ch.14.1 2Ch.16.9 |  | Do ten quiet years contradict the later warning of wars?
The initial interval covers ten years. A warning applying after that interval can concern a later period without shortening the initial rest. Model the first year as year one. -/
theorem quiet (year : Nat) (later : 10 < year) : ¬ (1 ≤ year ∧ year ≤ 10) := by omega

/-! 2Ch.17.11 |  | How many animals does the expression “as many” add?
The Arabian gift names 7,700 rams and an equal number of goats. The silver belongs to another gift and does not enter this count. -/
theorem tribute (rams goats : Nat) (a : rams = 7700) (b : goats = rams) : rams+goats = 15400 := by omega

/-! 2Ch.19.2 2Ch.19.3 |  | Does the rebuke exclude every good work?
The seer censures one choice and acknowledges good works in the same person. That combination defeats an inference from a fault to the absence of all good. -/
theorem rebuke (fault good : Prop) (censure : fault) (credit : good) : ¬ (fault → ¬ good) := fun rule => rule censure credit

/-! 2Ch.22.11 2Ch.22.12 2Ch.23.1 |  | When does the seventh year begin relative to six years in hiding?
The child remains hidden during six years. The next chapter opens in year seven. With the same starting point and one-based labels, six completed years lead to the beginning of the seventh. -/
theorem hidden (completed : Nat) (h : completed = 6) : completed + 1 = 7 := by omega

/-! 2Ch.24.15 2Ch.24.16 |  | Does burial among kings establish that someone was king?
The account gives good service as the reason for the priest’s burial among kings. Taking his priestly office and absence of kingship as premises yields a counterexample to inferring rank from burial place. -/
theorem burial {Person : Type} (royalBurial king : Person → Prop) (priest : Person) (honor : royalBurial priest) (office : ¬ king priest) : ¬ ∀ p, royalBurial p → king p := fun all => office (all priest honor)

/-! 2Ch.25.1 2Ch.27.1 | jerusalem | Does a common age at accession imply equal reigns?
Both kings begin at twenty-five. Their stated reigns of twenty-nine and sixteen years differ by thirteen. Adding a common starting age preserves the difference without supplying exact birthdays. -/
theorem accession (start : Nat) : (start+29)-(start+16) = 13 := by omega

/-! 2Ch.27.5 |  | How much tribute accumulates in three equal installments?
Repeat the first payment in the second and third years. Silver is counted in talents and the two grains in measures. Preserve each unit and combine only the grain counts. -/
theorem grain (wheat barley silver : Nat) (a : wheat = 3*10000) (b : barley = wheat) (c : silver = 3*100) : wheat+barley = 60000 ∧ silver = 300 := by omega

/-! 2Ch.31.7 |  | How many month labels does the collection span?
From month three through month seven there are four steps and five inclusive labels. The first and last days are unspecified. -/
theorem heaps (first last : Nat) (a : first = 3) (b : last = 7) : last-first = 4 ∧ last-first+1 = 5 := by omega

/-! 2Ch.36.2 2Ch.36.5 | jerusalem | How do the reigns measured in months and years compare?
Compare three months with eleven years on a convention of twelve months per year. The longer reign is forty-four times the shorter under that convention. -/
theorem kings (short long : Nat) (a : short = 3) (b : long = 11*12) : long = 44*short := by omega

/-! 1Ch.23.3 1Ch.23.24 1Ch.23.25 1Ch.23.26 1Ch.23.27 | david jerusalem | Who qualifies under the later age threshold alone?
The first count begins at thirty. The closing instruction begins at twenty as the work changes. Holding all other qualifications fixed, only ages twenty through twenty-nine meet the later threshold alone. The earlier census gives no count for that band. -/
theorem ages (age : Nat) : (20 ≤ age ∧ ¬ 30 ≤ age) ↔ (20 ≤ age ∧ age ≤ 29) := by omega

/-! 2Ch.14.4 2Ch.14.5 2Ch.14.6 2Ch.14.7 |  | How does Asa connect peace to the opportunity to build?
Asa attributes rest to seeking the Lord. He presents that rest as an opportunity to build without interruption. On those two premises seeking leads to opportunity, while completing the work still requires action. -/
theorem building (seek rest opportunity : Prop) (reason : seek → rest) (opening : rest → opportunity) : seek → opportunity := fun h => opening (reason h)

end Bible.Chronicles

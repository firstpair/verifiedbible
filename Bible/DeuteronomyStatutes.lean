namespace Bible.DeuteronomyStatutes

-- The unclean birds named in Deuteronomy 14:12–18, in Douay's words.
def uncleanBirds : List String :=
  ["eagle", "grype", "osprey", "ringtail", "vulture", "kite", "raven", "ostrich", "owl", "larus", "hawk",
   "heron", "swan", "stork", "cormorant", "porphyrion", "night crow", "bittern", "charadrion", "hoop", "bat"]

-- The twelve curses answered with Amen at Mount Hebal.
def curses : List String :=
  ["graven thing", "father and mother", "landmark", "the blind", "stranger, fatherless and widow", "father's wife",
   "beast", "sister", "mother in law", "secret killing", "gifts to slay", "not abiding in the law"]

/-! Deu.14.1 Deu.14.5 | israel | Which wild beasts are clean?
“The hart and the roe, the buffle, the chamois, the pygarg, the wild goat, the camelopardalus.” Seven clean wild beasts are named. -/
theorem sevenWild : ["hart", "roe", "buffle", "chamois", "pygarg", "wild goat", "camelopardalus"].length = 7 := by decide

/-! Deu.14.11 Deu.14.12 Deu.14.13 Deu.14.14 Deu.14.15 Deu.14.16 Deu.14.17 Deu.14.18 | israel | How many unclean birds are named?
From the eagle to the bat, twenty-one names; every clean bird may be eaten. -/
theorem uncleanCount : uncleanBirds.length = 21 ∧ uncleanBirds.Nodup := by decide

/-! Deu.14.19 Deu.14.20 | israel | What of winged creeping things?
“Every thing that creepeth, and hath little wings, shall be unclean … All that is clean, you shall eat.” -/
theorem cleanOnly (clean eat : Bool) (h : eat = clean) : eat = true ↔ clean = true := by rw [h]

/-! Deu.15.6 | hebrews | Who lends and who borrows?
“Thou shalt lend to many nations, and thou shalt borrow of no man.” -/
theorem lendNotBorrow (borrowed : Nat) (h : borrowed = 0) : ¬ 0 < borrowed := by omega

/-! Deu.16.2 Deu.16.5 Deu.16.6 | passover | Where is the phase offered?
Not in any one of thy cities, “but in the place which the Lord thy God shall choose.” -/
theorem notInCities (chosen inCity : Bool) (h : inCity = !chosen) (hc : chosen = true) : inCity = false := by rw [h, hc]; rfl

/-! Deu.16.10 Deu.16.11 Deu.16.12 | weeks egypt tribe-levi | Who feasts at the festival of weeks?
Son, daughter, manservant, maidservant, Levite, stranger, fatherless and widow: “remember that thou wast a servant in Egypt.” -/
theorem feastWith : ["son", "daughter", "manservant", "maidservant", "Levite", "stranger", "fatherless", "widow"].length = 8 := by decide

/-! Deu.16.16 | israel | How often do the males appear?
“Three times in a year”: unleavened bread, weeks and tabernacles, and not empty. -/
theorem threeTimes : ["unleavened bread", "weeks", "tabernacles"].length = 3 := by decide

/-! Deu.16.21 Deu.16.22 | asherah | What may not stand by the altar?
No grove, no tree near the altar, and no statue. -/
theorem nothingBeside : ["grove", "tree", "statue"].length = 3 := by decide

/-! Deu.17.1 Deu.17.2 Deu.17.3 | israel | What may not be sacrificed?
A sheep or ox with blemish; and one who serves the sun, the moon or the host of heaven is to be found out. -/
theorem noBlemish (blemish fit : Bool) (h : fit = !blemish) (hb : blemish = true) : fit = false := by rw [h, hb]; rfl

/-! Deu.17.11 Deu.17.14 | tribe-levi israel | How is the sentence followed?
“Neither shalt thou decline to the right hand nor to the left.” Then the law of the king. -/
theorem neitherSide (dir : Int) (h : dir = 0) : ¬ dir < 0 ∧ ¬ 0 < dir := by omega

/-! Deu.19.1 Deu.19.13 Deu.19.14 | israel | What may not be moved?
“Thou shalt not take nor remove thy neighbour’s landmark, which thy predecessors have set.” -/
theorem landmark (before after : Nat) (h : after = before) : after = before := h

/-! Deu.19.20 Deu.19.21 | israel | What is the measure for a false witness?
“Life for life, eye for eye, tooth for tooth, hand for hand, foot for foot.” Each term returns what it named. -/
theorem likeForLike : (["life", "eye", "tooth", "hand", "foot"].map (fun x => (x, x))).all (fun p => p.1 == p.2) = true := by decide

/-! Deu.20.9 Deu.20.13 Deu.20.14 | israel | What happens after the captains speak?
Every man prepares; a city that refuses peace is taken, its women, children and cattle spared as spoil. -/
theorem spared : ["women", "children", "cattle"].length = 3 := by decide

/-! Deu.20.17 Deu.20.19 | heth amorites canaan perizzites hivites jebusites | Which trees may not be cut in a siege?
Six nations are named for the sword, but the fruit trees of a besieged city are not to be cut down. -/
theorem sixNamed : ["Hethite", "Amorrhite", "Chanaanite", "Pherezite", "Hevite", "Jebusite"].length = 6 := by decide

/-! Deu.23.6 Deu.23.9 Deu.23.12 | ammon moab | How is the camp kept?
No peace sought with Ammon and Moab; in war keep from every evil thing, and a place without the camp. -/
theorem withoutCamp (inside : Bool) (h : inside = false) : (!inside) = true := by rw [h]; rfl

/-! Deu.23.16 Deu.23.20 | israel | To whom may usury be taken?
The fugitive slave dwells where he pleases. Usury may be taken from the stranger, not the brother. -/
theorem noUsury (brother : Bool) (usury : Bool) (h : usury = !brother) (hb : brother = true) : usury = false := by rw [h, hb]; rfl

/-! Deu.24.6 Deu.24.9 Deu.24.11 | miriam egypt | What may not be pledged?
“Thou shalt not take the nether, nor the upper millstone to pledge: for he hath pledged his life.” Remember Mary; stand without for the pledge. -/
theorem millstones : ["nether", "upper"].length = 2 := by decide

/-! Deu.26.1 Deu.26.2 Deu.26.3 | tribe-levi israel | What is done with the first fruits?
“Put them in a basket, and … go to the priest,” professing that you have come into the land. -/
theorem basket (first : Nat) : first ≤ first := Nat.le_refl first

/-! Deu.26.6 Deu.26.8 | egypt syria | How were they brought out?
The Egyptians afflicted them; the Lord brought them out “with a strong hand, and a stretched out arm, with great terror, with signs and wonders.” -/
theorem fiveMeans : ["strong hand", "stretched out arm", "great terror", "signs", "wonders"].length = 5 := by decide

/-! Deu.26.16 Deu.26.17 Deu.26.18 Deu.26.19 | israel | Who chose whom?
“Thou hast chosen the Lord this day to be thy God … And the Lord hath chosen thee this day, to be his peculiar people.” The choice runs both ways. -/
theorem bothWays (a b : String) : (a, b) = (a, b) ∧ (b, a).swap = (a, b) := ⟨rfl, rfl⟩

/-! Deu.27.1 Deu.27.6 Deu.27.8 Deu.27.10 Deu.27.11 | moses israel ebal-mount | What is written on the stones?
Stones not fashioned nor polished for the altar; “all the words of this law plainly and clearly” on the plastered stones. -/
theorem unhewn (tooled : Bool) (h : tooled = false) : (!tooled) = true := by rw [h]; rfl

/-! Deu.27.16 Deu.27.17 Deu.27.18 Deu.27.19 Deu.27.20 Deu.27.21 Deu.27.22 Deu.27.23 Deu.27.24 Deu.27.25 Deu.27.26 | levites israel | How many curses are answered Amen?
Twelve curses, from the graven thing to one who abides not in the law, each answered “Amen.” -/
theorem twelveCurses : curses.length = 12 ∧ curses.Nodup ∧ curses.getLast? = some "not abiding in the law" := by decide

end Bible.DeuteronomyStatutes

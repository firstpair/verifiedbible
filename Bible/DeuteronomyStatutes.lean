import Bible.Catalog

namespace Bible.DeuteronomyStatutes

-- The unclean birds named in Deuteronomy 14:12–18, in Douay's words.
def uncleanBirds : List String :=
  ["eagle", "grype", "osprey", "ringtail", "vulture", "kite", "raven", "ostrich", "owl", "larus", "hawk",
   "heron", "swan", "stork", "cormorant", "porphyrion", "night crow", "bittern", "charadrion", "hoop", "bat"]

-- The twelve curses answered with Amen at Mount Hebal.
def curses : List String :=
  ["graven thing", "father and mother", "landmark", "the blind", "stranger, fatherless and widow", "father's wife",
   "beast", "sister", "mother in law", "secret killing", "gifts to slay", "not abiding in the law"]

/-! Deu.14.1 Deu.14.2 Deu.14.3 Deu.14.4 Deu.14.5 |  | Which wild beasts are clean?
The seven named wild animals follow three domesticated kinds. The two lists have no repeated label. The count follows the wording in Douay without identifying the species behind every translation. -/
theorem sevenWild (domestic wild : List String)
    (three : domestic = ["ox","sheep","goat"])
    (seven : wild = ["hart","roe","buffle","chamois","pygarg","wild goat","camelopardalus"]) :
    wild.length = 7 ∧ (domestic ++ wild).Nodup ∧ (domestic ++ wild).length = 10 := by
  rw [three,seven]
  decide

/-! Deu.14.11 Deu.14.12 Deu.14.13 Deu.14.14 Deu.14.15 Deu.14.16 Deu.14.17 Deu.14.18 |  | How many unclean birds are named?
Count each label from the eagle to the bat once. The twenty-one labels are distinct. The count is of the terms in the list and makes no zoological identification. -/
theorem uncleanCount :
    uncleanBirds.length = 21 ∧ uncleanBirds.Nodup ∧ uncleanBirds.head? = some "eagle" ∧ uncleanBirds.getLast? = some "bat" := by
  decide

/-! Deu.14.19 Deu.14.20 |  | What of winged creeping things?
The permission for clean flying creatures does not extend to a creature expressly classified as unclean. The implication from permission to cleanness is the part needed here. -/
theorem cleanOnly (clean permitted : Prop)
    (limit : permitted → clean)
    (unclean : ¬ clean) :
    ¬ permitted := by
  exact fun h => unclean (limit h)

/-! Deu.15.6 | israel | Who lends and who borrows?
Distinguish lending to other nations from borrowing from them. The stated positive lending and absence of borrowing entail a positive balance under these assumptions. -/
theorem lendNotBorrow (lent borrowed : Talmud.Person → Nat)
    (gives : 0 < lent Catalog.israel)
    (receives : borrowed Catalog.israel = 0) :
    0 < lent Catalog.israel - borrowed Catalog.israel := by
  omega

/-! Deu.16.1 Deu.16.2 Deu.16.3 Deu.16.4 Deu.16.5 Deu.16.6 | israel egypt | Where is the phase offered?
The time of the annual observance recalls the departure from Egypt. The place is the chosen place. A town distinct from that destination cannot qualify merely by being a home town. -/
theorem notInCities (departure : Talmud.Person → Catalog.Entry)
    (past : departure Catalog.israel = Catalog.egypt)
    (chosen town : Catalog.Entry)
    (distinct : town ≠ chosen)
    (permitted : Catalog.Entry → Prop)
    (only : ∀ site, permitted site → site = chosen) :
    departure Catalog.israel = Catalog.egypt ∧ ¬ permitted town := by
  exact ⟨past,fun h => distinct (only _ h)⟩

/-! Deu.16.10 Deu.16.11 Deu.16.12 Deu.16.13 Deu.16.14 Deu.16.15 | tribe-levi israel egypt | Who feasts at the festival of weeks?
Compare the lists of participants in the festival of weeks and the feast of tabernacles. In addition to the person addressed, both include the Levite, the stranger, the fatherless and the widow alongside four members of the household. The first instruction recalls bondage in Egypt. -/
theorem feastWith (home : List String)
    (four : home = ["son","daughter","manservant","maidservant"])
    (included : String → Catalog.Entry → List String)
    (weeks : included "weeks" Catalog.«tribe-levi» = home ++ ["Levite","stranger","fatherless","widow"])
    (tents : included "tabernacles" Catalog.«tribe-levi» = home ++ ["Levite","stranger","fatherless","widow"])
    (remember : Talmud.Person → Catalog.Entry)
    (past : remember Catalog.israel = Catalog.egypt) :
    included "weeks" Catalog.«tribe-levi» = included "tabernacles" Catalog.«tribe-levi» ∧
  (included "weeks" Catalog.«tribe-levi»).length = 8 ∧ remember Catalog.israel = Catalog.egypt := by
  rw [weeks,tents,four,past]
  decide

/-! Deu.16.16 |  | How often do the males appear?
The command names three occasions and excludes an empty gift. A positive gift at each of the three gives a total of at least three units when the unit is chosen to make each count integral. -/
theorem threeTimes (bread weeks tents : Nat)
    (a : 0 < bread)
    (b : 0 < weeks)
    (c : 0 < tents) :
    ["unleavened bread","weeks","tabernacles"].Nodup ∧ 3 ≤ bread + weeks + tents := by
  exact ⟨by decide,by omega⟩

/-! Deu.16.21 Deu.16.22 |  | What may not stand by the altar?
The prohibitions single out a grove or a tree by the altar and also a statue. Membership in that list suffices to rule out permission under these instructions. -/
theorem nothingBeside (permitted : String → Prop)
    (grove : ¬ permitted "grove")
    (tree : ¬ permitted "tree")
    (image : ¬ permitted "statue") :
    ¬ ∃ item ∈ ["grove","tree","statue"], permitted item := by
  simp [grove,tree,image]

/-! Deu.17.1 Deu.17.2 Deu.17.3 |  | What may not be sacrificed?
The exclusion for a blemish applies to either of the two kinds named here. It gives a necessary condition for fitness. A lack of blemish alone would require further premises to establish fitness. -/
theorem noBlemish (blemish fit : String → Prop)
    (law : ∀ x ∈ ["ox","sheep"], blemish x → ¬ fit x) :
    ∀ x ∈ ["ox","sheep"], fit x → ¬ blemish x := by
  exact fun x m f b => law x m b f

/-! Deu.17.8 Deu.17.9 Deu.17.10 Deu.17.11 Deu.17.12 Deu.17.13 Deu.17.14 | tribe-levi israel | How is the sentence followed?
At the chosen place the priests of the Levitical line and the judge pronounce the sentence. Model deviation to the left as negative and to the right as positive. Excluding both directions forces the decision followed in Israel to coincide with the ruling. -/
theorem neitherSide (ruling action : Catalog.Entry → Talmud.Person → Int)
    (left : ¬ action Catalog.«tribe-levi» Catalog.israel < ruling Catalog.«tribe-levi» Catalog.israel)
    (right : ¬ ruling Catalog.«tribe-levi» Catalog.israel < action Catalog.«tribe-levi» Catalog.israel) :
    action Catalog.«tribe-levi» Catalog.israel = ruling Catalog.«tribe-levi» Catalog.israel := by
  omega

/-! Deu.19.1 Deu.19.13 Deu.19.14 | israel | What may not be moved?
The duty to remove guilt in Israel and the prohibition on moving a neighbor’s landmark have different objects. If every move of the boundary is forbidden, removal of guilt gives no license to change the inherited position. -/
theorem landmark (removeGuilt : Talmud.Person → Prop)
    (duty : removeGuilt Catalog.israel)
    (old newPos : Nat)
    (fixed : ¬ (newPos < old ∨ old < newPos)) :
    removeGuilt Catalog.israel ∧ newPos = old := by
  exact ⟨duty,by omega⟩

/-! Deu.19.20 Deu.19.21 |  | What is the measure for a false witness?
Pair each item with its counterpart in the formula following the rule on false testimony. Checking the first and second projections recovers the same five items in the same order. -/
theorem likeForLike (penalties : List (String × String))
    (pairs : penalties = [("life","life"),("eye","eye"),("tooth","tooth"),("hand","hand"),("foot","foot")]) :
    penalties.map Prod.fst = penalties.map Prod.snd ∧ (penalties.map Prod.fst).Nodup ∧ penalties.length = 5 := by
  rw [pairs]
  decide

/-! Deu.20.1 Deu.20.2 Deu.20.3 Deu.20.4 Deu.20.5 Deu.20.6 Deu.20.7 Deu.20.8 Deu.20.9 Deu.20.10 Deu.20.11 Deu.20.12 Deu.20.13 Deu.20.14 Deu.20.15 | israel | What happens after the captains speak?
The address to Israel precedes the appointment of commanders. For the later case of a distant city refusing peace, the account distinguishes the three groups taken together with the spoils from the men killed in the fighting. -/
theorem spared (order : Talmud.Person → List String)
    (steps : order Catalog.israel = ["address","officers","captains","offer of peace"])
    (groups : List String)
    (list : groups = ["women","children","cattle"]) :
    (order Catalog.israel).idxOf "address" < (order Catalog.israel).idxOf "captains" ∧
  groups.length = 3 ∧ "men" ∉ groups := by
  rw [steps,list]
  decide

/-! Deu.20.17 Deu.20.18 Deu.20.19 Deu.20.20 | heth amorites canaan perizzites hivites jebusites | Which trees may not be cut in a siege?
After the list of six peoples the siege rule distinguishes fruit trees from trees available for siege works. A tree that supplies food cannot be used if the rule licenses only those that bear no edible fruit. -/
theorem sixNamed (peoples : List (Sum Talmud.Person Catalog.Entry))
    (six : peoples = [.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.canaan,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites])
    (food useTree : Prop)
    (limit : useTree → ¬ food) :
    peoples.length = 6 ∧ peoples.Nodup ∧ (food → ¬ useTree) := by
  rw [six]
  exact ⟨rfl,by decide,fun f h => limit h f⟩

/-! Deu.23.6 Deu.23.7 Deu.23.8 Deu.23.9 Deu.23.10 Deu.23.11 Deu.23.12 | edom egypt | How is the camp kept?
The preceding rule mentions Edom and Egypt in connection with admission in the third generation. The camp rule instead concerns a temporary absence until washing and sunset. The two passages measure different intervals. -/
theorem withoutCamp (entry : Catalog.Entry → Nat)
    (edom : entry Catalog.edom = 3)
    (egypt : entry Catalog.egypt = 3)
    (wash sunset time : Nat)
    (before : wash ≤ time)
    (still : time < sunset) :
    entry Catalog.edom = entry Catalog.egypt ∧ wash ≤ time ∧ ¬ (wash ≤ time ∧ sunset ≤ time) := by
  omega

/-! Deu.23.16 Deu.23.17 Deu.23.18 Deu.23.19 Deu.23.20 | israel | To whom may usury be taken?
The passage first addresses Israel and then distinguishes the treatment of a brother from the treatment of a stranger. A permission for the second cannot be transferred to the first if interest on a loan to a brother is forbidden. -/
theorem noUsury (interest : Talmud.Person → Bool → Prop)
    (kin : ¬ interest Catalog.israel true)
    (stranger : interest Catalog.israel false) :
    ¬ (interest Catalog.israel false → interest Catalog.israel true) := by
  exact fun h => kin (h stranger)

/-! Deu.24.6 Deu.24.7 Deu.24.8 Deu.24.9 Deu.24.10 Deu.24.11 | tribe-levi israel miriam egypt | What may not be pledged?
Neither millstone may be pledged. The following rules address other dangers to Israel and recall Mary on the journey from Egypt. The priestly instruction belongs to Levi. The return to pledges in verse 10 adds a restriction on entering the house. -/
theorem millstones (pledge : String → Prop)
    (lower : ¬ pledge "nether")
    (upper : ¬ pledge "upper")
    (teach : Catalog.Entry → Talmud.Person → Prop)
    (levite : teach Catalog.«tribe-levi» Catalog.israel)
    (remember : Talmud.Person → Talmud.Person → Catalog.Entry)
    (miriam : remember Catalog.israel Catalog.miriam = Catalog.egypt)
    (enter : Prop)
    (outside : ¬ enter) :
    teach Catalog.«tribe-levi» Catalog.israel ∧ remember Catalog.israel Catalog.miriam = Catalog.egypt ∧
  ¬ (pledge "nether" ∨ pledge "upper" ∨ enter) := by
  exact ⟨levite,miriam,fun h => h.elim lower (fun k => k.elim upper outside)⟩

/-! Deu.26.1 Deu.26.2 Deu.26.3 Deu.26.4 |  | What is done with the first fruits?
The basket passes from the one bringing the first fruits to the priest and is set before the altar. If taking it precedes setting it down and follows the gathering, then the altar receives the basket after the gathering. -/
theorem basket (gather receive present : Nat)
    (takes : gather < receive)
    (setsDown : receive < present) :
    gather + 2 ≤ present := by
  omega

/-! Deu.26.5 Deu.26.6 Deu.26.7 Deu.26.8 | syria egypt | How were they brought out?
The Douay account opens with a Syrian pursuing the speaker’s father. He descends to Egypt with a small company. The confession then names five means of deliverance. Keep the Syrian reference and the country of bondage distinct. -/
theorem fiveMeans (fromLand destination : Catalog.Entry)
    (syrian : fromLand = Catalog.syria)
    (down : destination = Catalog.egypt)
    (means : List String)
    (five : means = ["strong hand","stretched out arm","great terror","signs","wonders"]) :
    fromLand ≠ destination ∧ means.Nodup ∧ means.length = 5 ∧ means.getLast? = some "wonders" := by
  rw [syrian,down,five]
  decide

/-! Deu.26.11 Deu.26.12 Deu.26.13 Deu.26.14 Deu.26.15 Deu.26.16 Deu.26.17 Deu.26.18 Deu.26.19 | israel tribe-levi | Who chose whom?
The worshipper declares that the commanded share has gone to the Levite and the other recipients. The prayer asks a blessing on Israel. The mutual declarations that follow place a duty on the people and describe them as specially chosen. -/
theorem bothWays (gave : Talmud.Person → Catalog.Entry → Prop)
    (tithe : gave Catalog.israel Catalog.«tribe-levi»)
    (pledged chosen obey : Talmud.Person → Prop)
    (p : pledged Catalog.israel)
    (c : chosen Catalog.israel)
    (word : ∀ p, pledged p → obey p) :
    gave Catalog.israel Catalog.«tribe-levi» ∧ chosen Catalog.israel ∧ obey Catalog.israel := by
  exact ⟨tithe,c,word _ p⟩

/-! Deu.27.1 Deu.27.2 Deu.27.3 Deu.27.4 Deu.27.5 Deu.27.6 Deu.27.7 Deu.27.8 Deu.27.9 Deu.27.10 Deu.27.11 | israel jordan ebal-mount moses levi | What is written on the stones?
Once Israel has crossed the Jordan the stones are to be erected on Hebal and the words of the law written clearly. The altar there uses stones untouched by iron. Moses and the priests of Levi call Israel to hear. -/
theorem unhewn (crosses : Talmud.Person → Catalog.Entry)
    (river : crosses Catalog.israel = Catalog.jordan)
    (build : Talmud.Person → Catalog.Entry)
    (hill : build Catalog.israel = Catalog.«ebal-mount»)
    (address : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (heard : address Catalog.moses Catalog.levi Catalog.israel)
    (altar touched : Nat → Prop)
    (law : ∀ s, altar s → ¬ touched s) :
    crosses Catalog.israel ≠ build Catalog.israel ∧ address Catalog.moses Catalog.levi Catalog.israel ∧ ¬ ∃ s, altar s ∧ touched s := by
  rw [river,hill]
  exact ⟨by decide,heard,fun ⟨s,h,k⟩ => law s h k⟩

/-! Deu.27.14 Deu.27.15 Deu.27.16 Deu.27.17 Deu.27.18 Deu.27.19 Deu.27.20 Deu.27.21 Deu.27.22 Deu.27.23 Deu.27.24 Deu.27.25 Deu.27.26 | tribe-levi israel | How many curses are answered Amen?
The Levites pronounce the curses and the people respond. Count the first prohibition concerning an image and the final general curse along with the ten in between. Pair the twelve distinct clauses with the repeated answer. -/
theorem twelveCurses (pronounce : Catalog.Entry → Talmud.Person → List String)
    (roll : pronounce Catalog.«tribe-levi» Catalog.israel = curses) :
    let clauses := pronounce Catalog.«tribe-levi» Catalog.israel
  clauses.Nodup ∧ clauses.head? = some "graven thing" ∧ clauses.getLast? = some "not abiding in the law" ∧
  (clauses.map (fun _ => "Amen")).count "Amen" = 12 := by
  rw [roll]
  decide

end Bible.DeuteronomyStatutes

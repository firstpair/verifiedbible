import Bible.Catalog

namespace Bible.IsaiahIslands

/-! Isa.5.30 Isa.17.12 Isa.17.13 Isa.57.20 | isaiah | What does the sea illustrate in the two comparisons?
One comparison stresses the sound of a crowd, the other the inability to rest. Sharing the image does not require the same feature to be selected. -/
theorem noise  : ∃ sound restlessness : Bool → Prop,
    sound true ∧ restlessness false ∧ ¬ ∀ x, sound x ↔ restlessness x := by
  refine ⟨fun b => b = true,fun b => b = false,rfl,rfl,?_⟩
  intro same
  exact Bool.noConfusion ((same true).mp rfl)

/-! Isa.10.22 Isa.11.11 Isa.11.14 | israel egypt cush elam philistia | Can a numerous population and a remnant both be described?
The comparison to sand concerns the total population. The gathering concerns those left in many places, including the islands. The coast of Philistia appears later in a separate geographic list. Any positive number outside the remnant makes the total larger. -/
theorem remnant (gathered elsewhere total : Nat) (count : total = gathered + elsewhere) :
    gathered < total ↔ 0 < elsewhere := by
  omega

/-! Isa.10.26 Isa.43.16 Isa.51.10 Isa.63.11 Isa.63.12 | moses egypt israel | What earlier passage is recalled by the questions about a path?
The questions look back to a people brought through divided water with Moses. Given that both references identify the earlier passage, a property of that passage can be used in either recollection. -/
theorem precedents {Event : Type} (crossing remembered questioned : Event) (path : Event → Prop)
    (first : remembered = crossing) (second : questioned = crossing) :
    path remembered ↔ path questioned := by
  rw [first,second]

/-! Isa.18.1 Isa.18.2 Isa.18.7 | cush sion isaiah | Which journey is actually associated with the bulrush vessels?
The account mentions envoys on the waters and later a gift brought to Sion. Even if the same people are meant, the stated mode of travel for the envoys leaves the gift’s route open. -/
theorem envoys {Journey : Type} (embassy gift : Journey) (apart : embassy ≠ gift) :
    ∃ byBoat : Journey → Prop, byBoat embassy ∧ ¬ byBoat gift :=
  ⟨fun j => j = embassy,rfl,Ne.symm apart⟩

/-! Isa.18.2 Isa.33.21 Isa.33.23 | jerusalem isaiah | Does the restriction on the broad streams rule out every vessel?
The passage names oared ships and great galleys. The rule excludes the union of those classes. Extending it to another vessel requires a premise placing that vessel in one of them. -/
theorem galley {Boat : Type} (oared galley passes : Boat → Prop) :
    (∀ b, oared b ∨ galley b → ¬ passes b) ↔
    (∀ b, oared b → ¬ passes b) ∧ (∀ b, galley b → ¬ passes b) := by
  constructor
  · exact fun h => ⟨fun b a => h b (.inl a),fun b a => h b (.inr a)⟩
  · exact fun h b cases => cases.elim (h.1 b) (h.2 b)

/-! Isa.19.5 Isa.19.6 Isa.19.7 Isa.19.8 | nile egypt | How does the loss of water affect the river occupations?
The text names failing water, exposed banks and grief among fishers. Given that fishing here needs a flowing river, a dried channel excludes carrying on that occupation there. -/
theorem river {Place : Type} (flows fishing : Place → Prop) (river : Place)
    (needed : ∀ p, fishing p → flows p) (dry : ¬ flows river) :
    ¬ fishing river ∧ ¬ (∀ p, fishing p) :=
  ⟨fun h => dry (needed _ h),fun all => dry (needed _ (all river))⟩

/-! Isa.20.5 Isa.20.6 | egypt assyria cush | What premise would turn the islanders’ question into a conclusion?
The people see their chosen refuge fail. To infer that escape is impossible they would need the additional premise that every escape depends on that refuge. The equivalence displays that premise in both forms. -/
theorem refuge (escape refuge : Prop) : (escape → refuge) ↔ (¬ refuge → ¬ escape) :=
  ⟨fun h no e => no (h e),fun h e => Classical.byContradiction (fun no => h no e)⟩

/-! Isa.24.14 Isa.24.15 Isa.42.10 Isa.42.12 | isaiah | Who joins the song from the sea?
The invitation names those going down to sea and those dwelling on islands. The combined call includes a person in either group and does not require both descriptions. -/
theorem voices {Person : Type} (sails island sings : Person → Prop) :
    (∀ p, sails p ∨ island p → sings p) ↔
    (∀ p, sails p → sings p) ∧ (∀ p, island p → sings p) := by
  constructor
  · exact fun h => ⟨fun p a => h p (.inl a),fun p a => h p (.inr a)⟩
  · exact fun h p a => a.elim (h.1 p) (h.2 p)

/-! Isa.25.11 | moab | Does the swimmer comparison specify a body of water?
The comparison identifies a gesture. Two subjects may stretch out their hands alike even if only one is swimming. Thus the simile does not locate a second swimmer. -/
theorem swimmer  : ∃ stretches swims : Bool → Prop,
    stretches true ∧ stretches false ∧ swims true ∧ ¬ swims false :=
  ⟨fun _ => True,fun b => b = true,trivial,trivial,rfl,by decide⟩

/-! Isa.28.15 Isa.28.17 | isaiah | Does the proposed refuge survive the test in the next lines?
The speakers predict shelter from the passing scourge. The answer describes hail and water sweeping away the hiding place. If effective refuge would remain standing, the answer rules it out. -/
theorem shelter (effective remains : Prop) (test : effective → remains) (swept : ¬ remains) :
    ¬ effective ∧ ¬ (effective ∨ remains) :=
  ⟨fun e => swept (test e),fun a => a.elim (fun e => swept (test e)) swept⟩

/-! Isa.30.25 Isa.41.17 Isa.41.18 | isaiah | Would water confined to the valleys meet the promise?
The text names both heights and plains. If even one hill is outside the plains, water on every hill contradicts confinement to the plains. -/
theorem heights {Place : Type} (hill plain water : Place → Prop) (high : Place)
    (a : hill high) (b : ¬ plain high) (all : ∀ p, hill p → water p) :
    ¬ ∀ p, water p → plain p :=
  fun only => b (only _ (all high a))

/-! Isa.34.9 Isa.35.6 Isa.35.7 Isa.42.15 Isa.44.27 | isaiah | How can one oracle announce dry rivers and another springs?
An oracle about a stream becoming pitch and a promise of pools in dry land concern different settings. A single condition cannot be both dry and watered in the same sense at once. Opposite outcomes therefore require a change of setting, time or sense. -/
theorem reversal {Setting : Type} (water : Setting → Prop) (dry wet : Setting)
    (a : ¬ water dry) (b : water wet) : dry ≠ wet :=
  fun h => a (h.symm ▸ b)

/-! Isa.40.12 Isa.40.15 | isaiah | Does comparison to a drop require the nations to count as nothing?
Model a drop as a positive amount smaller than a full bucket. On that premise the image conveys smallness while preserving a nonzero contribution. -/
theorem drop (drop bucket : Nat) (positive : 0 < drop) (small : drop < bucket) :
    drop ≠ 0 ∧ 0 < bucket - drop ∧ bucket - drop < bucket := by
  omega

/-! Isa.41.1 Isa.41.5 Isa.42.4 Isa.49.1 Isa.51.5 | isaiah | Why can the islands be told to keep silence and also to speak?
The first instruction orders silence before approach and speech. The islands later draw near, listen and wait. Separating the stages makes the initial silence compatible with later speech. -/
theorem hearing (quiet approach speech : Nat) (a : quiet < approach) (b : approach < speech) :
    ∃ speaks : Nat → Prop, ¬ speaks quiet ∧ speaks speech :=
  ⟨fun t => approach < t,by omega,b⟩

/-! Isa.43.16 Isa.43.19 Isa.43.20 Isa.48.21 | israel | How is the new way different from the remembered way?
The remembered path runs through water. The new promise brings water into a wilderness. The memory of water from a rock gives a second provision image. Matching the theme does not reverse the two roles. -/
theorem newPath {Role : Type} (path water : Role) (apart : path ≠ water) :
    (path,water) ≠ (water,path) :=
  fun same => apart (congrArg Prod.fst same)

/-! Isa.44.3 Isa.44.4 | jacob israel | How does the promise move from thirsty soil to descendants?
Water is promised to the ground and blessing to the descendants, who are compared to willows. Pairing the two promises establishes both recipients while leaving their gifts distinct. -/
theorem willows {Gift Target : Type} (given : Gift → Target → Prop) (water blessing : Gift)
    (ground family : Target) (a : given water ground) (b : given blessing family)
    (different : water ≠ blessing) :
    ∃ x y, given x ground ∧ given y family ∧ x ≠ y :=
  ⟨water,blessing,a,b,different⟩

/-! Isa.48.1 | jacob israel judah | Does bearing the name of Israel guarantee truthful speech?
The hearers bear the name and swear by the Lord while the line denies truth and justice. They refute a proposed sufficient condition based on the name alone. -/
theorem name {Group : Type} (named swears truthful : Group → Prop) (house : Group)
    (a : named house) (b : swears house) (c : ¬ truthful house) :
    ¬ ∀ g, named g → swears g → truthful g :=
  fun rule => c (rule house a b)

/-! Isa.49.10 Isa.49.12 Isa.59.18 Isa.59.19 | isaiah | Does the reference to the west limit the whole audience?
One passage mentions arrivals from several directions. Another pairs west with sunrise. Even if both groups share the response, a respondent outside the west rules out limiting it to the west. -/
theorem directions {Place : Type} (west responds : Place → Prop) (east : Place)
    (other : ¬ west east) (answer : responds east) :
    ¬ ∀ p, responds p → west p :=
  fun only => other (only east answer)

/-! Isa.51.10 Isa.51.15 Isa.64.1 Isa.64.2 | isaiah | Must the actions on water take place at one instant?
Making a way through the deep is recalled as past. Stirring the waves describes power, while the melting image belongs to a plea. The earlier crossing and a subsequent disturbance need not occupy the same moment. -/
theorem waves (past now : Nat) (earlier : past < now) :
    ∃ turbulent : Nat → Prop, ¬ turbulent past ∧ turbulent now :=
  ⟨fun t => past < t,Nat.lt_irrefl _,earlier⟩

/-! Isa.60.5 Isa.60.8 Isa.60.9 | tarshish jerusalem | Does a multitude from the sea identify each vessel’s cargo?
The account names ships, returning children, silver and gold. A fleet carrying people and goods can distribute them among different ships. The collective description alone does not put both on each ship. -/
theorem returning  : ∃ people goods : Bool → Prop,
    (∃ b, people b) ∧ (∃ b, goods b) ∧ ¬ ∃ b, people b ∧ goods b := by
  refine ⟨fun b => b = true,fun b => b = false,⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  rintro ⟨b,rfl,h⟩
  contradiction

/-! Isa.48.18 Isa.66.12 | jerusalem israel | Is the river of peace introduced in the same way twice?
In chapter 48 the comparison occurs in a conditional lament. Chapter 66 presents a promise to Jerusalem. A conditional alone can hold without its conclusion, so the later promise adds something. -/
theorem peace (listened : Prop) (missed : ¬ listened) :
    ∃ peace : Prop, (listened → peace) ∧ ¬ peace :=
  ⟨False,missed,id⟩

def en : List (String × String) := [
  ("", "sea"),
  ("africa", "Africa"),
  ("lydia-region", "Lydia"),
  ("italy", "Italy"),
  ("greece", "Greece")
]

def it : List (String × String) := [
  ("", "mare"),
  ("africa", "Africa"),
  ("lydia-region", "Lidia"),
  ("italy", "Italia"),
  ("greece", "Grecia")
]

def la : List (String × String) := [
  ("", "mare"),
  ("africa", "Africam"),
  ("lydia-region", "Lydiam"),
  ("italy", "Italiam"),
  ("greece", "Græciam")
]

def ru : List (String × String) := [
  ("tarshish", "Фарсис"),
  ("libya", "Пулу"),
  ("lud", "Луду"),
  ("tubal", "Тубалу"),
  ("greece", "Явану")
]

def he : List (String × String) := [
  ("tarshish", "תַּרְשִׁ֨ישׁ"),
  ("libya", "פּ֥וּל"),
  ("lud", "וְל֛וּד"),
  ("tubal", "תֻּבַ֣ל"),
  ("greece", "וְיָוָ֑ן")
]

def readings (xs : List (String × String)) := xs.map Prod.fst

/-! Isa.66.19 | tarshish africa libya lydia-region italy lud tubal greece | Where do the five readings agree on the order of the destinations?
Compare five expressions between the reference to the nations and the distant islands. The Douay, Martini and Clementine editions open with the sea. The Russian and Hebrew editions open with Tarshish. Within each group the five directory keys occur in the same order. The sea has no personal or place key. -/
theorem destinations  : readings en = readings it ∧ readings it = readings la ∧
    readings ru = readings he ∧ (readings en).head? = some "" ∧
    (readings he).head? = some "tarshish" ∧ en.length = 5 ∧ he.length = 5 := by
  decide

/-! Isa.66.19 | lydia-region italy lud tubal greece | Which slots contain Lydia and Italy?
The two expressions following Africa in Douay line up with Lud and Tubal in Hebrew. The comparison concerns their positions and the names printed in the texts. It leaves historical identification open. -/
theorem pairs  : ((readings en).zip (readings he)).drop 2 =
      [("lydia-region","lud"),("italy","tubal"),("greece","greece")] ∧
    (en.map Prod.snd).drop 2 = ["Lydia","Italy","Greece"] := by
  decide

end Bible.IsaiahIslands

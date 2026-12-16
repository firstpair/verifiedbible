
namespace Bible.StormProphets

/-! Isa.4.6 Isa.25.4 Isa.32.2 | isaiah | What connects shade, shelter and a river in dry country?
Isaiah compares protection in several forms. Assume that shade answers heat, cover answers a storm and water answers drought. A refuge supplying all three meets whichever of those three needs arises. -/
theorem refuge (heat storm drought safe : Prop) (shade : heat → safe) (cover : storm → safe)
    (river : drought → safe) : heat ∨ storm ∨ drought → safe :=
  fun need => need.elim shade (fun other => other.elim cover river)

/-! Isa.5.28 Isa.66.15 Jer.4.13 Zec.9.14 | isaiah jeremiah zechariah-h2148v | Can the whirlwind comparison identify a speaker by itself?
The image recurs under different prophetic names. Two uses by different voices suffice to show that the image alone cannot identify the book. The descriptions need not refer to the same event. -/
theorem simile {Book : Type} (uses : Book → Prop) (a b : Book) (different : a ≠ b)
    (first : uses a) (second : uses b) : ¬ ∃ x, ∀ y, uses y → y = x := by
  rintro ⟨x, only⟩
  exact different ((only a first).trans (only b second).symm)

/-! Isa.17.13 Isa.40.24 Isa.41.16 Hos.13.3 | isaiah hosea | Can the initial noise of the waters establish lasting strength?
The nations sound like rushing water before being compared with scattered chaff. Like the cloud and dew in Hosea, an impressive appearance may pass quickly. One example with a later dispersal defeats the inference to permanence. -/
theorem dispersal {Group : Type} (loud scattered : Group → Prop) (nations : Group)
    (rush : loud nations) (later : scattered nations) : ¬ ∀ g, loud g → ¬ scattered g :=
  fun always => always nations rush later

/-! Isa.21.1 Ezk.1.4 Job.37.9 | isaiah ezekiel job | Does every whirlwind description specify the same point of origin?
Isaiah compares an arrival to whirlwinds from the south. Ezekiel sees one from the north. Given distinct directions the two reports cannot support a single fixed origin. Job also distinguishes the tempest from the northern cold. -/
theorem directions {Direction : Type} (south north : Direction) (apart : south ≠ north) :
    ¬ ∃ d, d = south ∧ d = north := by
  rintro ⟨d, a, b⟩
  exact apart (a.symm.trans b)

/-! Isa.24.18 | isaiah | Does escape from the pit end the sequence of dangers?
The verse pairs flight with falling into the pit and emergence with encountering the snare. On the additional assumption that a person escapes any pit reached, flight leads through both stages. Without that assumption the first conditional alone does not complete the chain. -/
theorem pit (flee pit out snare : Prop) (first : flee → pit) (second : out → snare)
    (escape : pit → out) : ¬ snare → ¬ flee :=
  fun safe flight => safe (second (escape (first flight)))

/-! Isa.28.2 Isa.29.6 Isa.30.28 Isa.30.30 | isaiah | Must a single image exhaust the descriptions of judgment?
The passages use hail, overflowing water and thunder. Treat the pairing of water and hail as a single comparison with two features. It supplies a counterexample to an exclusive classification. -/
theorem signs {Image : Type} (hail water : Image → Prop) (pair : ∃ x, hail x ∧ water x) :
    ¬ ∀ x, hail x → ¬ water x := by
  obtain ⟨x, h, w⟩ := pair
  exact fun only => only x h w

/-! Isa.54.11 Isa.54.12 Isa.54.13 | isaiah | Does the promise to the storm-tossed city end at rebuilding its gates?
The address includes both the material work and a promise of teaching and peace for the children. A reading that allows the gates while excluding peace fails to preserve the whole promise. -/
theorem rebuilding (gates teaching peace : Prop) (pledge : gates ∧ teaching ∧ peace) :
    ¬ (gates → ¬ peace) :=
  fun limit => limit pledge.1 pledge.2.2

/-! Jer.46.7 Jer.46.8 | jeremiah egypt | What answers the question about the rising flood?
The next line explicitly names Egypt. Identifying the rising subject with Egypt transfers the question’s river comparison to that named subject. The analogy alone would not select a country. -/
theorem question {Country : Type} (rises : Country → Prop) (subject egypt : Country)
    (question : rises subject) (answer : subject = egypt) : rises egypt :=
  answer ▸ question

/-! Jer.23.19 Jer.25.32 Jer.30.23 | jeremiah | What connects the two whirlwinds addressed to the wicked?
Both descriptions specify a recipient. If an intervening oracle speaks of a wider movement among nations, that alone cannot make the two explicitly named recipients different. -/
theorem parallel {Group : Type} (early late wicked : Group) (first : early = wicked)
    (second : late = wicked) : early = late :=
  first.trans second.symm

/-! Ezk.13.10 Ezk.13.11 Ezk.13.12 Ezk.13.13 Ezk.13.14 Ezk.13.15 | ezekiel | Why does a finished surface fail as evidence of a secure wall?
The builders apply a coating. The announced shower brings the wall down and exposes the foundation. Within that forecast, assuming the coating guaranteed survival yields a contradiction. The opening claim of peace has the same gap between appearance and reality. -/
theorem wall (coated rain fallen peace said : Prop) (surface : coated) (storm : rain)
    (failure : rain → fallen) (message : said) (reality : ¬ peace) :
    (¬ (coated → ¬ fallen)) ∧ ¬ (said → peace) :=
  ⟨fun guarantee => guarantee surface (failure storm), fun trust => reality (trust message)⟩

/-! Ezk.38.9 Dan.11.10 Hab.3.14 | ezekiel daniel habakkuk | Do the storm and flood comparisons make the same assertion?
Read the cloud covering the land as an image of extent, the flood as haste and the whirlwind as scattering. If each use has its own emphasis, sharing weather imagery does not identify a single emphasis. -/
theorem figures {Image Sense : Type} (meaning : Image → Sense) (cloud flood : Image)
    (extent haste : Sense) (different : extent ≠ haste)
    (wide : meaning cloud = extent) (swift : meaning flood = haste) : cloud ≠ flood :=
  fun same => different (wide.symm.trans ((congrArg meaning same).trans swift))

/-! Hos.8.7 | hosea | What if the crop does yield meal after all?
Hosea first describes failure, then allows the hypothetical yield to be taken by strangers. In either case the sowers receive nothing if receiving any share requires both a yield and a share left for them. -/
theorem harvest (yielded taken kept : Prop) (alternative : yielded → taken)
    (needed : kept → yielded ∧ ¬ taken) : ¬ kept :=
  fun share => (needed share).2 (alternative (needed share).1)

/-! Jol.2.2 Amo.1.14 Zep.1.15 | joel-h3100t amos zephaniah-h6846h | Can a shared description of a day establish that two passages name the same date?
Clouds and whirlwinds mark a day of distress in more than one oracle. A possible calendar with two such days is enough to defeat identification by weather imagery alone. -/
theorem day (storm : Nat → Prop) (a b : Nat) (order : a < b) (early : storm a) (later : storm b) :
    ¬ ∀ m n, storm m → storm n → m = n :=
  fun unique => (Nat.ne_of_lt order) (unique a b early later)

/-! Nam.1.3 Nam.1.8 | nahum-h5151 | Does patience imply exemption from judgment?
Nahum pairs patience with refusal to acquit and an image of an overwhelming flood. Reading patience as delay allows eventual judgment. A later outcome refutes any claim that delay means permanent exemption. -/
theorem patience (day : Nat) (judged : Nat → Prop) (later : ∃ t, day < t ∧ judged t) :
    ¬ ∀ t, day ≤ t → ¬ judged t := by
  obtain ⟨t, h, event⟩ := later
  exact fun never => never t (Nat.le_of_lt h) event

/-! Mal.3.10 Mal.3.11 | malachi | What does the promised abundance imply for the harvest?
Read the opening of the floodgates and the protection of fruit as joint consequences of the full offering in this address. The loss of fruit covered by the promise would challenge the conjunction of its conditions. -/
theorem tithe (whole stored blessing protectedFruit : Prop)
    (promise : whole ∧ stored → blessing ∧ protectedFruit) :
    ¬ protectedFruit → stored → ¬ whole :=
  fun loss store all => loss (promise ⟨all, store⟩).2

/-! 1Ma.6.11 1Ma.6.12 1Ma.6.13 | antiochus-illustrious | What does the speaker add to his account of sorrow?
He remembers earlier actions and interprets his present suffering in their light. The explanation follows within his stated understanding of responsibility. The feeling of sorrow alone supplies no universal rule about its cause. -/
theorem regret (memory sorrow attributed : Prop) (remembered : memory) (flood : sorrow)
    (reading : memory ∧ sorrow → attributed) : attributed :=
  reading ⟨remembered, flood⟩

end Bible.StormProphets

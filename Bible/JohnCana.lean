import Bible.Catalog

namespace Bible.JohnCana

/-! Jhn.2.1 Jhn.2.2 Jhn.2.3 Jhn.2.4 Jhn.2.5 | mary cana jesus galilee waiters-cana | Whose directions do the waiters receive after the shortage is reported?
Jesus and his disciples are invited to the wedding in Cana of Galilee. His mother tells him there is no wine and directs the waiters to do what he tells them. The recipient of her report becomes the source of their instructions. The passage uses the relationship mother, which the directory links with Mary. -/
theorem request (atWedding : Talmud.Person → Catalog.Entry → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (tells : Talmud.Person → Talmud.Person → Prop)
    (directs : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (guests : atWedding Catalog.mary Catalog.cana ∧ atWedding Catalog.jesus Catalog.cana)
    (district : region Catalog.cana = Catalog.galilee)
    (shortage : tells Catalog.mary Catalog.jesus)
    (order : directs Catalog.mary Catalog.«waiters-cana» Catalog.jesus) :
    ∃ a b t, atWedding a t ∧ atWedding b t ∧ region t = Catalog.galilee ∧ tells a b ∧ directs a Catalog.«waiters-cana» b := by
  exact ⟨_,_,_,guests.1,guests.2,district,shortage,order⟩

/-! Jhn.2.6 Jhn.2.7 | judah waiters-cana jesus | Can each integral total from twelve to eighteen measures be realized by the six jars?
The stone waterpots are for Jewish purification. Taking two or three as the two possible capacities and filling all six to the brim gives two per jar plus one for every larger jar. Conversely any total in the interval determines a possible count of three-measure jars. The measure is left in the units of the text. -/
theorem measures (custom : Talmud.Person → Prop)
    (fills : Catalog.Entry → Talmud.Person → Prop)
    (use : custom Catalog.judah)
    (order : fills Catalog.«waiters-cana» Catalog.jesus)
    (total : Nat) :
    custom Catalog.judah ∧ fills Catalog.«waiters-cana» Catalog.jesus ∧ ((∃ small large : Nat, small + large = 6 ∧ 2 * small + 3 * large = total) ↔ 12 ≤ total ∧ total ≤ 18) := by
  refine ⟨use,order,?_⟩
  constructor
  · rintro ⟨a,b,h,k⟩; omega
  · intro h; exact ⟨18-total,total-12,by omega,by omega⟩

/-! Jhn.2.7 Jhn.2.8 Jhn.2.9 Jhn.2.10 | jesus waiters-cana steward-cana bridegroom-cana | Who can testify to the wine’s origin and who judges its quality?
At Jesus’ instruction the waiters draw and take the drink to the chief steward. They know its origin. The steward tastes it without that knowledge and addresses the bridegroom about its quality. The person making the comparison and the group supplying the drink have different information. -/
theorem source (sends : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (knowsGroup : Catalog.Entry → Prop)
    (knows tastes : Talmud.Person → Prop)
    (direction : sends Catalog.jesus Catalog.«waiters-cana» Catalog.«steward-cana»)
    (witness : knowsGroup Catalog.«waiters-cana»)
    (judgment : tastes Catalog.«steward-cana» ∧ ¬ knows Catalog.«steward-cana»)
    (speech : addresses Catalog.«steward-cana» Catalog.«bridegroom-cana») :
    ∃ group judge, sends Catalog.jesus group judge ∧ knowsGroup group ∧ addresses judge Catalog.«bridegroom-cana» ∧ tastes judge ∧ ¬ knows judge := by
  exact ⟨_,_,direction,witness,speech,judgment⟩

/-! Jhn.2.9 Jhn.2.10 Jhn.2.11 | steward-cana bridegroom-cana | What order of service surprises the chief steward?
He describes an ordinary sequence in which the good wine precedes the inferior one. He congratulates the bridegroom on keeping the good until now. Under a strict comparison between the two servings the ordering he reports cannot also be the order he gave as usual. -/
theorem later (speaks : Talmud.Person → Talmud.Person → Prop)
    (words : speaks Catalog.«steward-cana» Catalog.«bridegroom-cana»)
    (first later : Nat)
    (kept : first < later) :
    speaks Catalog.«steward-cana» Catalog.«bridegroom-cana» ∧ ¬ later < first := by
  exact ⟨words,Nat.not_lt_of_gt kept⟩

/-! Jhn.2.11 Jhn.2.12 Jhn.2.13 | cana galilee mary capernaum judah jesus jerusalem | What stop intervenes between the sign at Cana and the visit to Jerusalem?
The first sign in Cana of Galilee is followed by a short stay at Capharnaum with his mother, brothers and disciples. The pasch of the Jews provides the occasion to go up to Jerusalem. The three towns remain distinct even though the middle stay is described as short. -/
theorem route (time : Talmud.Person → Catalog.Entry → Nat)
    (region : Catalog.Entry → Catalog.Entry)
    (travels : Talmud.Person → Catalog.Entry → Prop)
    (festival : Talmud.Person → Prop)
    (home : region Catalog.cana = Catalog.galilee)
    (group : travels Catalog.mary Catalog.capernaum)
    (occasion : festival Catalog.judah)
    (way : time Catalog.jesus Catalog.cana < time Catalog.jesus Catalog.capernaum ∧ time Catalog.jesus Catalog.capernaum < time Catalog.jesus Catalog.jerusalem) :
    region Catalog.cana = Catalog.galilee ∧ travels Catalog.mary Catalog.capernaum ∧ festival Catalog.judah ∧ [Catalog.cana,Catalog.capernaum,Catalog.jerusalem].Nodup ∧ time Catalog.jesus Catalog.cana + 2 ≤ time Catalog.jesus Catalog.jerusalem := by
  exact ⟨home,group,occasion,by decide,by omega⟩

/-! Jhn.2.13 Jhn.2.14 Jhn.2.15 Jhn.2.16 Jhn.2.17 Psa.68.10 |  | Does the disciples’ recollection concern the merchandise or the house?
The sellers, their animals and the money changers are in the temple. After the expulsion the injunction concerns making the Father’s house a house of traffic. The remembered line from the Psalm speaks of zeal for the house. The place described by both is distinguished from any place reserved exclusively for trade. -/
theorem zeal (injunction remembered market : Nat)
    (house : injunction = remembered)
    (trade : market ≠ injunction) :
    remembered ≠ market ∧ ∃ site, injunction = site ∧ remembered = site := by
  exact ⟨house ▸ Ne.symm trade,_,house,rfl⟩

/-! Jhn.2.18 Jhn.2.19 Jhn.2.20 Jhn.2.21 Jhn.2.22 | judah jesus | Do three days and forty-six years answer the same construction question?
The Jews ask Jesus for a sign. They refer his answer to the building they describe as forty-six years in construction. The narrator explains the three-day statement by the body and locates the disciples’ recollection after the rising. Two referents prevent the durations from being competing estimates of one construction. -/
theorem temple (asks : Talmud.Person → Talmud.Person → Prop)
    (challenge : asks Catalog.judah Catalog.jesus)
    (building body : Nat)
    (years days : Nat)
    (contrast : building ≠ body)
    (figures : years = 46 ∧ days = 3)
    (means hears : Nat)
    (explanation : means = body ∧ hears = building) :
    asks Catalog.judah Catalog.jesus ∧ means ≠ hears ∧ (hears,years) = (building,46) ∧ (means,days) = (body,3) := by
  exact ⟨challenge,by grind,by rw [explanation.2,figures.1],by rw [explanation.1,figures.2]⟩

/-! Jhn.2.23 Jhn.2.24 Jhn.2.25 | jesus jerusalem | Does belief in Jesus imply that he entrusts himself to the believer?
At the feast in Jerusalem many believe because of signs. Jesus knows what is in a person and does not entrust himself to them. The passage therefore distinguishes the direction of their belief from the direction of his trust. The two need not be reciprocal. -/
theorem trust (signs : Talmud.Person → Catalog.Entry → Prop)
    (believes trusts : Talmud.Person → Talmud.Person → Prop)
    (city : signs Catalog.jesus Catalog.jerusalem)
    (response : ∃ p, believes p Catalog.jesus ∧ ¬ trusts Catalog.jesus p) :
    signs Catalog.jesus Catalog.jerusalem ∧ ¬ ∀ p, believes p Catalog.jesus → trusts Catalog.jesus p := by
  grind

end Bible.JohnCana

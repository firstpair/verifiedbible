import VerifiedTalmud.YochananEndsTheBookOfJob
import VerifiedTalmud.BetterTheHouseOfMourning
import VerifiedTalmud.WhoEulogizesWillBeEulogized
import VerifiedTalmud.BrothersWhoDivided
import VerifiedTalmud.AsafoetidaOnAnEmptyStomach
import VerifiedTalmud.MadDogContact
import VerifiedTalmud.AherAsksRabbiMeirOnCounterparts
import VerifiedTalmud.FearOfHeavenAndGarlic
import VerifiedTalmud.SprinklingMeasureAndSolomonsWisdom
import VerifiedTalmud.BitterThanDeathLikeYourMother
import VerifiedTalmud.NahmansDaughtersAndKohelet
import VerifiedTalmud.JudahWineReply
import VerifiedTalmud.VersesOnMosesDeath
import VerifiedTalmud.CommandmentAndDecree
import VerifiedTalmud.JoyOfAMitzvaAndTheShekhina

namespace Bible.KoheletAgreements
open Talmud

/-! Ecc.7.2 |  | Why does Rabbi Yohanan quote a good name when finishing Job?
The saying looks back over a life. Its praise joins growing up in Torah to leaving the world with a good name. The latter is assessed at the end of life. -/
theorem name (study reputation : Bool) :
    YochananEndsTheBookOfJob.happyEnd study reputation = true ↔ study = true ∧ reputation = true := by
  exact (YochananEndsTheBookOfJob.textualCase study reputation).2

/-! Ecc.7.3 Ecc.7.5 |  | Does access to a feast make up for exclusion from mourning?
The discussion treats both occasions as ties to a community. Even if a woman may attend a feast, a restriction on visiting mourners still counts as shutting her out. -/
theorem mourning (barred : Bool) :
    BetterTheHouseOfMourning.lockedOut false barred = true ↔ barred = true := by
  exact (BetterTheHouseOfMourning.textualCase barred).2

/-! Ecc.7.3 |  | What does the living person take to heart in this reading?
The discussion interprets the verse through reciprocal care. It counts eulogy and burial separately. The two acts together yield two corresponding kindnesses in the teaching. -/
theorem kindness (count : Nat) :
    count = WhoEulogizesWillBeEulogized.returned true true ↔ count = 2 := by
  rw [WhoEulogizesWillBeEulogized.textualCase.2.1]

/-! Pro.25.7 |  | What distinction follows the teaching about reciprocal care?
The same discussion turns to an invitation to move higher. The reading joins declining self-promotion with deliberately choosing the lower place. -/
theorem humility (exalts low : Bool) :
    WhoEulogizesWillBeEulogized.raised exalts low = true ↔ exalts = false ∧ low = true := by
  exact (WhoEulogizesWillBeEulogized.consequence exalts low).2

/-! Ecc.7.12 Lev.25.13 |  | Why cite wisdom with an inheritance during a dispute about brothers?
The phrase prompts a comment on an inherited teaching. The legal issue turns on the meaning of return at the Jubilee. On the interpretation that return voids the earlier division, the division no longer stands. -/
theorem inheritance (voids : Bool) :
    BrothersWhoDivided.divisionStands voids = false ↔ voids = true := by
  exact (BrothersWhoDivided.consequence voids).2

/-! Ecc.7.13 |  | What kind of claim is Rabbi Abbahu making about wisdom?
The speaker contrasts his own remembered experience with an imagined alternative. The two labels in the inherited account distinguish what he describes from what he feared. This comparison records the logic of an ancient anecdote and has no clinical application. -/
theorem anecdote (actual : Bool) :
    AsafoetidaOnAnEmptyStomach.endangered 1 actual = false ↔ actual = true := by
  cases actual
  · rw [AsafoetidaOnAnEmptyStomach.consequence.2.1]
    decide
  · rw [AsafoetidaOnAnEmptyStomach.consequence.2.2]
    decide

/-! Ecc.7.13 |  | Why does another story close with the same line about wisdom?
The account distinguishes two encounters and assigns them different outcomes. The highest of its three narrative codes depends on the second event. The codes describe the ancient story only. -/
theorem encounter (first second : Bool) :
    MadDogContact.outcome first second = 2 ↔ second = true := by
  exact (MadDogContact.consequence first second).2

/-! Ecc.7.15 |  | How do seas and rivers illustrate the reading about counterparts?
Rabbi Meir pairs mountains with hills and seas with rivers. If each kind has two members, adding one more kind adds two examples. The count formalizes the analogy without claiming that the examples exhaust creation. -/
theorem counterparts (kinds total : Nat) :
    total = AherAsksRabbiMeirOnCounterparts.creations (kinds+1) ↔ total = AherAsksRabbiMeirOnCounterparts.creations kinds + 2 := by
  rw [(AherAsksRabbiMeirOnCounterparts.consequence (kinds+1)).2, (AherAsksRabbiMeirOnCounterparts.consequence kinds).2]
  omega

/-! Ecc.7.15 |  | How many examples appear in the two pairs?
The discussion names two landforms and two bodies of water. Holding each pair together gives four individual examples. -/
theorem pairs (count : Nat) :
    count = AherAsksRabbiMeirOnCounterparts.creations 2 ↔ count = 4 := by
  rw [AherAsksRabbiMeirOnCounterparts.textualCase.2]

/-! Ecc.7.18 |  | Does a warning against excess give permission to add a little more?
Rav Ulla compares a past wrong to garlic already eaten. A second helping adds to the effect. For any positive addition the total exceeds the earlier amount, so the earlier act cannot make the next one inconsequential. -/
theorem garlic (more : Nat) :
    FearOfHeavenAndGarlic.odour 1 0 < FearOfHeavenAndGarlic.odour 1 more ↔ 0 < more := by
  constructor
  · unfold FearOfHeavenAndGarlic.odour
    omega
  · intro h
    exact Nat.lt_of_lt_of_le FearOfHeavenAndGarlic.consequence.2 (by unfold FearOfHeavenAndGarlic.odour; omega)

/-! Ecc.7.19 Deu.10.12 |  | Which quality does the neighbouring saying call a treasure?
The discussion turns to fear of heaven. Its particular test singles out that quality even when another virtue is present. -/
theorem treasure (fear other : Bool) :
    FearOfHeavenAndGarlic.treasured fear other = true ↔ fear = true := by
  exact (FearOfHeavenAndGarlic.textualCase fear other).2

/-! Ecc.7.24 Ecc.7.25 | solomon | Where does the discussion of a measure draw a distinction?
The passage on the limits of wisdom appears in a dispute about purification. On the view that the sprinkling itself has no minimum, the measurement question remains for water in the vessel. -/
theorem vessel (inVessel : Bool) :
    SprinklingMeasureAndSolomonsWisdom.needsMeasure inVessel true = true ↔ inVessel = true := by
  exact (SprinklingMeasureAndSolomonsWisdom.textualCase inVessel).2

/-! Ecc.7.27 |  | Who asks for an example in Rav Yehuda’s exchange?
Rav Yitzhak asks his father to identify an example. The answer is specific to that exchange. Its direction matters and the anecdote cannot establish a claim about all women. -/
theorem exampleReply (reply : String) :
    reply = BitterThanDeathLikeYourMother.exampleFor Catalog.«rav-yitzhak-b-rav-yehudah» Catalog.«rav-yehudah-b-yechezkel» ↔
    reply = "your mother" := by
  rw [BitterThanDeathLikeYourMother.consequence.2.1]

/-! Ecc.7.28 Ecc.7.29 |  | What premise would make Rav Nahman’s daughters a counterexample in the debate?
The discussion grants the reported outcome but questions its cause. The proposed challenge to the verse needs an additional attribution to merit. The observation alone does not supply it. -/
theorem daughters (merit : Bool) :
    NahmansDaughtersAndKohelet.refutesVerse true merit = true ↔ merit = true := by
  exact (NahmansDaughtersAndKohelet.textualCase merit).2

/-! Ecc.8.1 |  | Why does Rabbi Yehuda speak of wisdom lighting a face?
A woman asks about his appearance. In reply he distinguishes the occasions on which he drinks wine from the explanation he gives for his bright face. The list counts three occasions, even though one involves four cups. -/
theorem occasions (n : Nat) :
    n = (JudahWineReply.occasions Catalog.«rabbi-yehudah-b-ilai»).length ↔ n = 3 := by
  rw [JudahWineReply.festivals.2.2]

/-! Ecc.7.30 Job.28.12 Deu.34.5 | moses | Which sayings are brought together at the death of Moses?
Shmuel cites the question about a wise interpreter. Rabbi Yohanan asks with Job where wisdom can be found. Rav Nahman cites the death of Moses. The three speakers are assigned distinct texts. -/
theorem sayings (n : Nat) :
    (n = VersesOnMosesDeath.cites Catalog.«shmuel-(amora)» ∧ n ≠ VersesOnMosesDeath.cites Catalog.«rabbi-yochanan-b-napacha» ∧
     n ≠ VersesOnMosesDeath.cites Catalog.«rav-nachman-b-yaakov») ↔ n = VersesOnMosesDeath.cites Catalog.«shmuel-(amora)» := by
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl,VersesOnMosesDeath.textualCase.2.1,VersesOnMosesDeath.textualCase.2.2.2⟩

/-! Ecc.8.4 Ecc.8.5 |  | Why read the keeper of a commandment beside the power of a king?
The discussion sets the authority of a decree beside a saying about its annulment. A decree can fail to stand either because none was issued or because an issued decree was annulled. -/
theorem decree (issued annulled : Bool) :
    CommandmentAndDecree.stands issued annulled = false ↔ issued = false ∨ annulled = true := by
  exact (CommandmentAndDecree.consequence issued annulled).2

/-! Ecc.2.2 Ecc.7.4 Ecc.8.15 2Ki.3.15 | elisha | How can Ecclesiastes both question mirth and commend it?
The discussion distinguishes idle pleasure from joy in fulfilling a commandment. The account of the musician before Elisha supplies another example in the discussion of joy and the divine presence. -/
theorem joy (glad duty : Bool) :
    JoyOfAMitzvaAndTheShekhina.shekhinaRests glad duty = true ↔ glad = true ∧ duty = true := by
  exact (JoyOfAMitzvaAndTheShekhina.consequence glad duty).2


end Bible.KoheletAgreements

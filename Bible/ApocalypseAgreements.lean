import Bible.Catalog
import VerifiedTalmud.ShittimAndTheCallToSacrifices
import VerifiedTalmud.ThreeBooksFromTwoVerses
import VerifiedTalmud.SkyBlueLikeTheThrone
import VerifiedTalmud.FirmamentAboveTheCreatures
import VerifiedTalmud.FourWingsAndSixInTheTwoVisions
import VerifiedTalmud.SaidButNotExplained
import VerifiedTalmud.BuriedInTheLandAsUnderTheAltar
import VerifiedTalmud.SixtyRunnersAndTheMorningMeal
import VerifiedTalmud.ThreeKeysNotEntrusted
import VerifiedTalmud.OneWitnessInference
import VerifiedTalmud.SongLikeHallelOrLikeShema
import VerifiedTalmud.LionBearAndWickedRulerOverPurim
import VerifiedTalmud.NoTradeLowerThanLand
import VerifiedTalmud.TeachingInBothWorlds
import VerifiedTalmud.OnyxAndJasperPinnacles
import VerifiedTalmud.AllotmentsOfTheWorldToCome
import VerifiedTalmud.RiverFromTheHolyOfHolies
import VerifiedTalmud.BoatsOnTheFutureRiver
import VerifiedTalmud.TorahAndKindnessEarnTwoPortions

namespace Bible.ApocalypseAgreements

open Talmud

/-! Rev.2.14 Num.25.1 Num.25.2 Num.31.16 | balaam balak israel | How does the dispute about the invitation to sacrifice differ from the one about the name Shittim?
The letter to Pergamus recalls the enticement to eat. Bekhorot 5b distinguishes the two readings of Shittim from two interpretations of the encounter in the next verse. The pair of ordered codes retains both disagreements without attributing either interpretation of the encounter to the letter. -/
theorem shittim (a b : Nat) :
    ShittimAndTheCallToSacrifices.reading Talmud.Catalog.«rabbi-eliezer-b-hyrcanus» 1 = 0 ∧ ShittimAndTheCallToSacrifices.reading Talmud.Catalog.«rabbi-yehoshua-b-hananyah» 1 = 1 ∧ ShittimAndTheCallToSacrifices.reading Talmud.Catalog.«rabbi-eliezer-b-hyrcanus» 2 = a ∧ ShittimAndTheCallToSacrifices.reading Talmud.Catalog.«rabbi-yehoshua-b-hananyah» 2 = b ↔ (a,b) = (2,3) := by
  obtain ⟨x,y⟩ := ShittimAndTheCallToSacrifices.textualCase.2
  obtain ⟨u,v⟩ := ShittimAndTheCallToSacrifices.consequence.2
  rw [x,y,u,v]
  simp [eq_comm]

/-! Rev.3.5 Rev.20.12 Exo.32.32 Psa.68.29 | moses | Does the rabbinic count of three books fix a number for the unnamed books before the throne?
The promise at Sardis speaks of retaining a name. The judgment distinguishes books from the book of life. Rosh Hashanah 16b reads three classes in the Psalm and cites Moses' request in Exodus as a second source. This checks the three classes and the Exodus chapter in that reading. Revelation does not give a total for the books here. -/
theorem books (n chapter : Nat) :
    ThreeBooksFromTwoVerses.books 1 1 1 = n ∧ ThreeBooksFromTwoVerses.sourceChapter Talmud.Catalog.«rav-nahman-b-yitzhak» = chapter ↔ n = 3 ∧ chapter = 32 := by
  rw [(ThreeBooksFromTwoVerses.textualCase 1 1 1).2 rfl rfl rfl,ThreeBooksFromTwoVerses.consequence.2]
  simp [eq_comm]

/-! Rev.4.2 Rev.4.3 Rev.4.4 Rev.4.5 Rev.4.6 Exo.24.10 Ezk.1.26 |  | Which comparison goes between the sea and the throne in the chain of resemblances?
The vision places a glassy sea in sight of the throne. Sotah 17a cites the sapphire descriptions when comparing the fringe colour to the sea, sea to sky, and sky to the Throne of Glory. The intermediate comparisons are present even though the first colour and the throne are not adjacent in the imported relation. -/
theorem likeness (direct : Bool) :
    SkyBlueLikeTheThrone.resembles "sea" "sky" = true ∧ SkyBlueLikeTheThrone.resembles "sky" "Throne of Glory" = true ∧ SkyBlueLikeTheThrone.resembles "sky-blue" "Throne of Glory" = direct ↔ direct = false := by
  obtain ⟨a,b,c⟩ := SkyBlueLikeTheThrone.consequence.2
  rw [a,b,c]
  simp [eq_comm]

/-! Rev.4.6 Ezk.1.22 |  | Where does the extra firmament in the comparison with crystal come from?
Ezekiel compares what is above the creatures to crystal. John uses crystal of the sea in sight of the throne. Chagigah 13a interprets Ezekiel as supplying one more firmament above seven. The extra one in that count is independent of the comparison John makes about the sea. -/
theorem crystal (n : Nat) : FirmamentAboveTheCreatures.firmaments 7 1 = n ↔ n = 8 := by
  rw [(FirmamentAboveTheCreatures.textualCase 1).2 rfl,eq_comm]

/-! Rev.4.6 Rev.4.7 Rev.4.8 Ezk.1.6 Isa.6.2 |  | How many four-winged creatures give the same count as the four with six wings apiece?
Chagigah 13b compares Isaiah's six wings with Ezekiel's four. The imported result allows different numbers of creatures. Putting four on the six-wing side of the relation forces six on the four-wing side. Holding the number of creatures fixed at four would instead reduce the total by eight. -/
theorem wings (m : Nat) :
    FourWingsAndSixInTheTwoVisions.wings true 4 - FourWingsAndSixInTheTwoVisions.wings false 4 = 8 ∧ FourWingsAndSixInTheTwoVisions.wings true 4 = FourWingsAndSixInTheTwoVisions.wings false m ↔ m = 6 := by
  have d := (FourWingsAndSixInTheTwoVisions.textualCase 4).2.1
  rw [(FourWingsAndSixInTheTwoVisions.consequence 4 m).2]
  constructor
  · rintro ⟨_,k,a,b⟩
    omega
  · rintro rfl
    exact ⟨d,2,rfl,rfl⟩

/-! Rev.5.1 Ezk.2.9 | ezekiel david | Which prophet in the Eruvin comparison is associated with a scroll written on both sides?
The scroll with seven seals is written within and without. The Douay verse in Ezekiel contains the account divided across the Hebrew boundary. Eruvin 21a names Ezekiel after David and Job. The imported proof distinguishes Ezekiel from David while classifying his report with theirs. -/
theorem scroll (v : Bool) :
    SaidButNotExplained.saidWithoutExplaining Catalog.ezekiel = v ∧ (decide (Catalog.david = Catalog.ezekiel)) = false ↔ v = true := by
  obtain ⟨a,b⟩ := SaidButNotExplained.consequence.2
  exact ⟨fun h => h.1.symm.trans a,fun h => ⟨a.trans h.symm,b⟩⟩

/-! Rev.6.9 Rev.6.10 Rev.6.11 Deu.32.43 Exo.20.24 |  | What condition does the Ketubot comparison with burial under the altar add?
The fifth opening shows witnesses under the altar. Ketubot 111a uses the altar of earth and the expression about the land in Deuteronomy for a comparison concerning burial. With the altar premise fixed, the tested conclusion there turns on burial in the land. The location in the vision alone does not assert such a burial. -/
theorem altar (inLand : Bool) : BuriedInTheLandAsUnderTheAltar.atoned inLand true = true ↔ inLand = true := by
  rw [(BuriedInTheLandAsUnderTheAltar.textualCase inLand).2]

/-! Rev.7.16 Rev.7.17 Isa.49.10 |  | What does the comparison with Isaiah say about heat in the absence of hunger?
The promise at the fountains joins freedom from hunger and thirst to protection from heat. Bava Metzia 107b invokes Isaiah when discussing a morning meal. In that model, with the exposure variable held fixed, removing hunger removes the adverse result. A difference between hungry and satisfied cases is possible precisely under exposure. -/
theorem heat (exposed : Bool) :
    SixtyRunnersAndTheMorningMeal.struck true exposed ≠ SixtyRunnersAndTheMorningMeal.struck false exposed ↔ exposed = true := by
  obtain ⟨a,b⟩ := (SixtyRunnersAndTheMorningMeal.consequence exposed).2
  rw [a,b]
  cases exposed <;> decide

/-! Rev.11.3 Rev.11.4 Deu.19.15 | two-witnesses | How does the count of witnesses compare with the minimum in the legal text?
The vision gives two witnesses. The comparison in Sotah 3b takes a threshold of two from Deuteronomy and transfers the number under a stated analogy. With that common threshold the pair reaches the minimum and a single witness falls short. This is a comparison of counts and does not make the prophetic scene a court hearing. -/
theorem two (size : Catalog.Entry → Nat)
    (threshold : Nat)
    (witnesses : size Catalog.«two-witnesses» = 2)
    (same : threshold = size Catalog.«two-witnesses»)
    (n : Nat) : 1 < threshold ∧ n < threshold ↔ n = 0 ∨ n = 1 := by
  have h := (OneWitnessInference.consequence (size Catalog.«two-witnesses») threshold).2 witnesses same
  exact ⟨fun a => by omega,fun a => ⟨h,by omega⟩⟩

/-! Rev.11.6 Rev.11.7 Rev.11.11 1Ki.17.17 1Ki.18.1 | elijah two-witnesses | Does a comparison of rain and revival name either witness as Elias?
The witnesses can shut the heavens and later receive life. Sanhedrin 113a links the account of Elias to a discussion of three keys, two of which would leave the master with one. The imported attribution identifies the subject of that discussion. The pair in Revelation is still unnamed. -/
theorem keys (master : Nat) :
    ThreeKeysNotEntrusted.expoundedAbout Talmud.Catalog.«rabbi-yose-b-chalafta» = some Catalog.elijah ∧ 3 - 2 = master ↔ master = 1 := by
  have who : ThreeKeysNotEntrusted.expoundedAbout Talmud.Catalog.«rabbi-yose-b-chalafta» = some Catalog.elijah := ThreeKeysNotEntrusted.consequence.2
  have count := (ThreeKeysNotEntrusted.textualCase 3 2).2 rfl rfl
  exact ⟨fun h => h.2.symm.trans count,fun h => ⟨who,count.trans h.symm⟩⟩

/-! Rev.13.1 Rev.13.2 Dan.7.5 | sea-beast | Does the bear comparison give a list of four traits of the sea beast?
The sea beast has feet like a bear. In a reading of Daniel, Megillah 11a develops four traits in the comparison with a bear. With one count for each of the four, the number in that reading exceeds the one named body part here by three. It does not add the other traits to the description in Revelation. -/
theorem bear (gap : Nat) : LionBearAndWickedRulerOverPurim.bearTraits 1 1 1 1 = 1 + gap ↔ gap = 3 := by
  rw [(LionBearAndWickedRulerOverPurim.textualCase 1 1 1 1).2 rfl rfl rfl rfl]
  omega

/-! Rev.15.2 Rev.15.3 Rev.15.4 Exo.15.1 | moses the-lamb | Does the title Song of Moses settle whether the singers answered phrase by phrase or sang in unison?
Sotah 27b contrasts the response after Moses with the manner of reciting the Shema. Test a response after each phrase and the option of unison under the same Hallel flag. When Hallel is selected, the first test succeeds. Otherwise only the Shema option can make the second test succeed. The song by the sea of glass does not itself specify these alternatives. -/
theorem moses (hallel shema : Bool) :
    SongLikeHallelOrLikeShema.inPassage Catalog.moses = true ∧ (SongLikeHallelOrLikeShema.respondsAfter hallel true = true ∨ SongLikeHallelOrLikeShema.inUnison shema hallel = true) ↔ hallel = true ∨ shema = true := by
  have m : SongLikeHallelOrLikeShema.inPassage Catalog.moses = true := (SongLikeHallelOrLikeShema.textualCase hallel true).1.2.1
  rw [m,(SongLikeHallelOrLikeShema.textualCase hallel true).2,(SongLikeHallelOrLikeShema.consequence shema hallel).2.2]
  cases hallel <;> cases shema <;> decide

/-! Rev.18.17 Rev.18.18 Rev.18.19 Ezk.27.29 | mariners-babylon tyre | What do the two laments say about the mariners' location?
Ezekiel describes the mariners coming down from the ships and standing on land. Revelation places its mariners at a distance. Yevamot 63a uses the line from Ezekiel in a reading about people with trades standing on the land. With that future situation and the reported distance fixed, the combined condition turns on the occupational premise alone. The text about distance does not itself identify the shore. -/
theorem ashore (craft far : Bool) :
    NoTradeLowerThanLand.worksLand craft true = true ∧ far = true ↔ craft = true ∧ far = true := by
  rw [(NoTradeLowerThanLand.textualCase craft).2]

/-! Rev.20.4 Rev.20.5 Rev.20.6 Dan.12.2 | jesus | What additional premise does the interpretation about teaching in the world to come require?
Revelation speaks of living and reigning with Christ. Daniel describes awakening from the dust. In the discussion citing Daniel, Sanhedrin 92a relates teaching in this world to teaching in the next. With a share in the first resurrection also required, the comparison still needs the teaching premise. The condition of participation does not by itself supply it. -/
theorem worlds (here share : Bool) :
    share = true ∧ TeachingInBothWorlds.teachesThere here = true ↔ here = true ∧ share = true := by
  rw [(TeachingInBothWorlds.textualCase here).2,and_comm]

/-! Rev.21.12 Rev.21.13 Rev.21.14 Ezk.48.29 Ezk.48.31 | israel | How does the distinction between tribes and individual recipients affect the comparison of city gates?
Revelation names the twelve tribes at its gates. Ezekiel gives names on the north side. Bava Batra 122a distinguishes a tribal division from an allocation directly to individuals and also speaks of mountain, lowland and valley. Requiring both the tribal division and the three kinds of terrain makes direct allocation fail and still requires the valley. -/
theorem tribes (direct valley : Bool) :
    AllotmentsOfTheWorldToCome.dividedByTribe true direct = true ∧ AllotmentsOfTheWorldToCome.holdsAll true true valley = true ↔ direct = false ∧ valley = true := by
  have d : AllotmentsOfTheWorldToCome.dividedByTribe true direct = true ↔ direct = false := ⟨(AllotmentsOfTheWorldToCome.consequence true direct).2,fun e => by subst direct; decide⟩
  rw [d,(AllotmentsOfTheWorldToCome.textualCase true true valley).2]
  simp

/-! Rev.12.7 Rev.21.18 Rev.21.19 Rev.21.23 Rev.21.24 Dan.8.16 Isa.60.3 | gabriel michael | Which two angel names are common to these visions and a report about the stones of Jerusalem?
Daniel names Gabriel and Revelation names Michael. The passage of Bava Batra 75a that quotes Isaiah on the light of the city also gives two attributions of a dispute about the stones. The angelic attribution names Gabriel and Michael. Its conclusion combines the two materials. The comparison checks those same two person keys, leaving the separate version about human teachers intact. -/
theorem angels (result : Bool) :
    OnyxAndJasperPinnacles.inPassage Catalog.gabriel = true ∧ OnyxAndJasperPinnacles.inPassage Catalog.michael = true ∧ OnyxAndJasperPinnacles.pinnacles true true = result ∧ OnyxAndJasperPinnacles.pinnacles true false = false ∧ OnyxAndJasperPinnacles.pinnacles false true = false ↔ result = true := by
  obtain ⟨⟨_,a,b,_⟩,c,d,e⟩ := OnyxAndJasperPinnacles.consequence
  exact ⟨fun h => h.2.2.1.symm.trans c,fun h => ⟨a,b,c.trans h.symm,d,e⟩⟩

/-! Rev.21.23 Rev.21.24 Rev.21.25 Rev.21.26 Isa.60.3 | the-lamb gentile | What two features accompany the light by which the nations walk in the Bava Batra account?
The vision says the glory of God gives light and the Lamb is the lamp. Isaiah speaks of nations and kings walking by light. Bava Batra 75a cites that line in a story of a covering for the walls and light reaching from one end of the world to the other. The model for that account requires both features. Their source belongs to that reading, without adding a covering to Revelation. -/
theorem nations (walls reach : Bool) :
    OnyxAndJasperPinnacles.lightForNations walls reach = true ↔ walls = true ∧ reach = true := by
  exact (OnyxAndJasperPinnacles.textualCase walls reach).2

/-! Rev.22.1 Rev.22.2 Ezk.47.1 Ezk.47.12 | the-lamb | What support is given for the river issuing from the sanctuary?
The two accounts describe fruit by the water, a monthly yield and leaves used in healing. Revelation gives the throne as the source. In Sanhedrin 100a the reading of Ezekiel proposes a stream from the Holy of Holies. With the verse supplied, the model requires the reported agreement of the sage. It does not require a temple building in the city of Revelation. -/
theorem banks (agrees : Bool) : RiverFromTheHolyOfHolies.supported true agrees = true ↔ agrees = true := by
  rw [(RiverFromTheHolyOfHolies.textualCase agrees).2]

/-! Rev.22.1 Rev.22.2 Ezk.47.5 Isa.33.21 |  | Do the two banks imply that a crossing by swimming or boat is available?
A river with banks on both sides is described in both visions. Yoma 77b uses Ezekiel and Isaiah to exclude swimming, the small boat and the large ship in its reading of the future river. In its test of exclusions the only passing combination is the one with none of those means asserted. This does not describe a proposed voyage in Revelation. -/
theorem boats (swimming boat ship : Bool) :
    BoatsOnTheFutureRiver.crossable swimming boat ship = true ↔ swimming = false ∧ boat = false ∧ ship = false := by
  obtain ⟨noneAllowed,s,b⟩ := (BoatsOnTheFutureRiver.textualCase swimming boat ship).2
  cases swimming
  · cases boat
    · cases ship
      · simp [noneAllowed]
      · decide
    · simp [b]
  · simp [s]

/-! Rev.22.16 Rev.22.17 Isa.55.1 Hos.10.12 | joseph issachar jesus david | Does the offer of water without payment settle the conditions for the two portions in Bava Kamma?
The invitation to the thirsty has a parallel in Isaiah. Bava Kamma 17a cites the verse in a discussion of Torah and acts of kindness, with Joseph and Issachar attached to the two portions. With Torah present, the two-portion reading still tests kindness. This additional condition belongs to the interpretation of inheritance and does not set a price for the water. -/
theorem thirst (kindness : Bool) :
    TorahAndKindnessEarnTwoPortions.inPassage Catalog.joseph = true ∧ TorahAndKindnessEarnTwoPortions.inPassage Catalog.issachar = true ∧ TorahAndKindnessEarnTwoPortions.portions 1 1 = 2 ∧ TorahAndKindnessEarnTwoPortions.inherits true kindness = true ↔ kindness = true := by
  obtain ⟨⟨_,_,j,i,_⟩,two,_⟩ := TorahAndKindnessEarnTwoPortions.textualCase 1
  obtain ⟨yes,no⟩ := (TorahAndKindnessEarnTwoPortions.consequence true).2
  cases kindness
  · exact ⟨fun h => (Bool.false_ne_true (no.symm.trans h.2.2.2)).elim,fun h => (Bool.false_ne_true h).elim⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨j,i,two,yes⟩⟩

end Bible.ApocalypseAgreements
